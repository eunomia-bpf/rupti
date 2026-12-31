use core::cell::UnsafeCell;
use core::ffi::{c_char, c_int, c_void};
use core::mem::{offset_of, size_of};
use core::ptr::{null, null_mut};
use core::sync::atomic::{
    AtomicBool, AtomicI32, AtomicPtr, AtomicU32, AtomicU64, AtomicU8, AtomicUsize, Ordering,
};

use rupti::activity::{self, KernelExtra, KernelResources, Work};
use rupti::cupti_ops;

use crate::common;
use crate::state::{self, Dimensions, DriverLaunchConfig};
use crate::{etbl, graphs, loader, registries};

const NAME_CAP: usize = 8192;
const SNAPSHOT_CAP: usize = 65536;
const CGA_CACHE_CAP: usize = 1024;
const GRAPH_CLUSTER_CAP: usize = 65536;

#[repr(C)]
#[derive(Clone, Copy)]
struct SymbolExtra {
    cu_func: *mut c_void,
    dev: u32,
    max_dyn_smem: u32,
    carveout_req: u8,
    is_carveout_req: u8,
    has_attrs: u8,
    pad: u8,
    pad2: u32,
}

const _: () = assert!(size_of::<SymbolExtra>() == 24 && offset_of!(SymbolExtra, pad2) == 20);

impl SymbolExtra {
    const fn empty() -> Self {
        Self {
            cu_func: null_mut(),
            dev: 0,
            max_dyn_smem: 0,
            carveout_req: 0,
            is_carveout_req: 0,
            has_attrs: 0,
            pad: 0,
            pad2: 0,
        }
    }
}

#[repr(C)]
pub(crate) struct Symbol {
    static_bytes_plus_one: AtomicU32,
    pub(crate) resources: KernelResources,
    extra: SymbolExtra,
    pub(crate) name: [u8; 1024],
}

impl Symbol {
    const fn empty() -> Self {
        Self {
            static_bytes_plus_one: AtomicU32::new(0),
            resources: KernelResources {
                registers_per_thread: 0,
                shared_memory_config: 0,
                cache_config: 0,
                static_shared_memory: 0,
                local_memory_per_thread: 0,
                shared_memory_executed: 0,
                cluster: [0; 3],
                padding: 0,
            },
            extra: SymbolExtra::empty(),
            name: [0u8; 1024],
        }
    }
}

struct BindingMeta {
    owner: *mut c_void,
    library: bool,
    pending: u64,
    given: *const c_char,
}

impl BindingMeta {
    const fn empty() -> Self {
        Self {
            owner: null_mut(),
            library: false,
            pending: 0,
            given: null(),
        }
    }
}

struct Binding {
    key: AtomicUsize,
    symbol: AtomicPtr<Symbol>,
    domain: AtomicU32,
    ordinal: AtomicU32,
    meta: UnsafeCell<BindingMeta>,
}
unsafe impl Sync for Binding {}

impl Binding {
    const fn empty() -> Self {
        Self {
            key: AtomicUsize::new(0),
            symbol: AtomicPtr::new(null_mut()),
            domain: AtomicU32::new(0),
            ordinal: AtomicU32::new(0),
            meta: UnsafeCell::new(BindingMeta::empty()),
        }
    }
}

struct SyncSnapshots(UnsafeCell<[Symbol; SNAPSHOT_CAP]>);
unsafe impl Sync for SyncSnapshots {}

struct SyncSnapIndex(UnsafeCell<[u32; SNAPSHOT_CAP]>);
unsafe impl Sync for SyncSnapIndex {}

static NAMES: [Binding; NAME_CAP] = [const { Binding::empty() }; NAME_CAP];
static SNAPSHOTS: SyncSnapshots =
    SyncSnapshots(UnsafeCell::new([const { Symbol::empty() }; SNAPSHOT_CAP]));
static SNAPSHOT_INDEX: SyncSnapIndex = SyncSnapIndex(UnsafeCell::new([0u32; SNAPSHOT_CAP]));
static SNAPSHOT_COUNT: AtomicU32 = AtomicU32::new(0);
static BINDING_SERIAL: AtomicU64 = AtomicU64::new(0);
static SYMBOL_LOCK: AtomicBool = AtomicBool::new(false);
pub(crate) static SYMBOL_EPOCH: AtomicU32 = AtomicU32::new(0);

#[derive(Clone, Copy)]
struct DevPropsData {
    cc_major: u32,
    cc_minor: u32,
    mp_count: u32,
    max_threads_per_mp: u32,
    max_smem_optin: u32,
    max_smem_per_block: u32,
}

impl DevPropsData {
    const fn empty() -> Self {
        Self {
            cc_major: 0,
            cc_minor: 0,
            mp_count: 0,
            max_threads_per_mp: 0,
            max_smem_optin: 0,
            max_smem_per_block: 0,
        }
    }
}

pub(crate) struct DevPropsSlot {
    state: AtomicU8,
    data: UnsafeCell<DevPropsData>,
    stack_limit: AtomicU64,
}
unsafe impl Sync for DevPropsSlot {}

impl DevPropsSlot {
    const fn new() -> Self {
        Self {
            state: AtomicU8::new(0),
            data: UnsafeCell::new(DevPropsData::empty()),
            stack_limit: AtomicU64::new(0),
        }
    }
}

static DEV_PROPS: [DevPropsSlot; 256] = [const { DevPropsSlot::new() }; 256];
static CTX_CACHE_CFG: AtomicI32 = AtomicI32::new(-1);
static CTX_SHMEM_CFG: AtomicI32 = AtomicI32::new(-1);

#[derive(Clone, Copy)]
struct CgaData {
    key: u64,
    packed: u64,
}

struct CgaSlot {
    busy: AtomicBool,
    data: UnsafeCell<CgaData>,
}
unsafe impl Sync for CgaSlot {}

impl CgaSlot {
    const fn new() -> Self {
        Self {
            busy: AtomicBool::new(false),
            data: UnsafeCell::new(CgaData { key: 0, packed: 0 }),
        }
    }
}

static CGA_CACHE: [CgaSlot; CGA_CACHE_CAP] = [const { CgaSlot::new() }; CGA_CACHE_CAP];

#[derive(Clone, Copy)]
struct ClusterEntry {
    node: u64,
    graph: u32,
    dims: Dimensions,
}

impl ClusterEntry {
    const fn empty() -> Self {
        Self {
            node: 0,
            graph: 0,
            dims: Dimensions { x: 0, y: 0, z: 0 },
        }
    }
}

struct SyncGraphClusters(UnsafeCell<[ClusterEntry; GRAPH_CLUSTER_CAP]>);
unsafe impl Sync for SyncGraphClusters {}

static GRAPH_CLUSTERS: SyncGraphClusters =
    SyncGraphClusters(UnsafeCell::new([ClusterEntry::empty(); GRAPH_CLUSTER_CAP]));
static GRAPH_CLUSTERS_LOCK: AtomicBool = AtomicBool::new(false);

static SYM_CTX_GET_LIMIT: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_DEV_GET_ATTR: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_CTX_CACHE: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_CTX_SHMEM: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_RT_FUNC_BY_SYM: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_FUNC_ATTR: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_KERNEL_ATTR: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_RT_FUNC_NAME: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_DRV_FUNC_NAME: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_DRV_KERNEL_NAME: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_CGA_POT: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_CGA_ACT: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_GRAPH_KNODE_ATTR: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct LaunchAttribute {
    pub(crate) id: u32,
    pub(crate) pad: u32,
    pub(crate) value: [u64; 8],
}

fn lock_symbols() -> bool {
    state::acquire(&SYMBOL_LOCK)
}

fn unlock_symbols() {
    SYMBOL_LOCK.store(false, Ordering::Release);
}

fn lock_graph_clusters() -> bool {
    state::acquire(&GRAPH_CLUSTERS_LOCK)
}

fn unlock_graph_clusters() {
    GRAPH_CLUSTERS_LOCK.store(false, Ordering::Release);
}

fn query_stack_limit(slot: &DevPropsSlot) -> u64 {
    let mut cur = slot.stack_limit.load(Ordering::Relaxed);
    if cur != 0 || state::in_fork_child() || etbl::etbl_in_hw_cb() {
        return cur;
    }
    type GetLimitFn = unsafe extern "C" fn(*mut usize, c_int) -> c_int;
    let Some(get_lim) = (unsafe {
        crate::fn_from_ptr::<GetLimitFn>(loader::load_driver_sym(
            &SYM_CTX_GET_LIMIT,
            c"cuCtxGetLimit",
        ))
    }) else {
        return 0;
    };
    let guard = etbl::InAllocGuard::enter();
    let mut slim: usize = 0;
    if unsafe { get_lim(&mut slim, 0) } == 0 && slim > 0 {
        cur = slim as u64;
        slot.stack_limit.store(cur, Ordering::Relaxed);
    }
    guard.leave();
    cur
}

pub(crate) fn get_dev_props(dev: u32) -> Option<&'static DevPropsSlot> {
    let slot = DEV_PROPS.get(dev as usize)?;
    if slot.state.load(Ordering::Acquire) == 2 {
        if slot.stack_limit.load(Ordering::Relaxed) == 0 {
            let _ = query_stack_limit(slot);
        }
        return Some(slot);
    }
    if state::in_fork_child() || etbl::etbl_in_hw_cb() {
        return None;
    }
    if slot
        .state
        .compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire)
        .is_err()
    {
        return if slot.state.load(Ordering::Acquire) == 2 {
            Some(slot)
        } else {
            None
        };
    }
    let fptr = loader::load_driver_sym(&SYM_DEV_GET_ATTR, c"cuDeviceGetAttribute");
    let guard = etbl::InAllocGuard::enter();
    let mut d = DevPropsData::empty();
    type GetAttrFn = unsafe extern "C" fn(*mut c_int, c_int, c_int) -> c_int;
    if let Some(get_attr) = unsafe { crate::fn_from_ptr::<GetAttrFn>(fptr) } {
        let q = |attr: c_int, allow_zero: bool| -> u32 {
            let mut v: c_int = 0;
            if unsafe { get_attr(&mut v, attr, dev as c_int) } == 0
                && (v > 0 || (allow_zero && v >= 0))
            {
                v as u32
            } else {
                0
            }
        };
        d.cc_major = q(75, false);
        d.cc_minor = q(76, true);
        d.mp_count = q(16, false);
        d.max_threads_per_mp = q(39, false);
        d.max_smem_optin = q(97, false);
        d.max_smem_per_block = q(8, false);
    }
    unsafe { *slot.data.get() = d };
    guard.leave();
    let _ = query_stack_limit(slot);
    slot.state.store(2, Ordering::Release);
    Some(slot)
}

fn resources_eq(a: &KernelResources, b: &KernelResources) -> bool {
    a.registers_per_thread == b.registers_per_thread
        && a.shared_memory_config == b.shared_memory_config
        && a.cache_config == b.cache_config
        && a.static_shared_memory == b.static_shared_memory
        && a.local_memory_per_thread == b.local_memory_per_thread
        && a.shared_memory_executed == b.shared_memory_executed
        && a.cluster == b.cluster
        && a.padding == b.padding
}

fn extra_eq(a: &SymbolExtra, b: &SymbolExtra) -> bool {
    a.cu_func == b.cu_func
        && a.dev == b.dev
        && a.max_dyn_smem == b.max_dyn_smem
        && a.carveout_req == b.carveout_req
        && a.is_carveout_req == b.is_carveout_req
        && a.has_attrs == b.has_attrs
}

unsafe fn kernel_snapshot_locked(
    name: *const c_char,
    resources: KernelResources,
    extra: SymbolExtra,
) -> *mut Symbol {
    let raw = if name.is_null() {
        c"<unknown>".as_ptr()
    } else {
        name
    };
    let mut len = 0usize;
    while len < 1023 && unsafe { *raw.add(len) } != 0 {
        len += 1;
    }
    let slice = unsafe { core::slice::from_raw_parts(raw.cast::<u8>(), len) };
    let hash = cupti_ops::fnv1a_bytes(slice) as usize;
    let index = unsafe { &mut *SNAPSHOT_INDEX.0.get() };
    let snaps_base = SNAPSHOTS.0.get().cast::<Symbol>();
    for i in 0..SNAPSHOT_CAP {
        let pos = (hash.wrapping_add(i)) % SNAPSHOT_CAP;
        let Some(slot_ref) = index.get_mut(pos) else {
            break;
        };
        let idx_val = *slot_ref;
        if idx_val == 0 {
            let count = SNAPSHOT_COUNT.load(Ordering::Relaxed) as usize;
            if count >= SNAPSHOT_CAP {
                return null_mut();
            }
            let sym_ptr = unsafe { snaps_base.add(count) };
            unsafe {
                let name_ptr = core::ptr::addr_of_mut!((*sym_ptr).name).cast::<u8>();
                if len > 0 {
                    core::ptr::copy_nonoverlapping(slice.as_ptr(), name_ptr, len);
                }
                *name_ptr.add(len) = 0;
                core::ptr::addr_of_mut!((*sym_ptr).resources).write(resources);
                core::ptr::addr_of_mut!((*sym_ptr).extra).write(extra);
                (*sym_ptr).static_bytes_plus_one.store(
                    resources.static_shared_memory.wrapping_add(1),
                    Ordering::Relaxed,
                );
            }
            let new_count = (count + 1) as u32;
            SNAPSHOT_COUNT.store(new_count, Ordering::Release);
            *slot_ref = new_count;
            return sym_ptr;
        }
        let idx = (idx_val - 1) as usize;
        if idx >= SNAPSHOT_CAP {
            return null_mut();
        }
        let sym_ptr = unsafe { snaps_base.add(idx) };
        let sym = unsafe { &*sym_ptr };
        let same_name = sym.name.get(..len) == Some(slice) && sym.name.get(len) == Some(&0);
        if resources_eq(&sym.resources, &resources) && extra_eq(&sym.extra, &extra) && same_name {
            return sym_ptr;
        }
    }
    null_mut()
}

pub(crate) fn refresh_ctx_cache_cfg() -> c_int {
    let cache_p = loader::load_driver_sym(&SYM_CTX_CACHE, c"cuCtxGetCacheConfig");
    let shmem_p = loader::load_driver_sym(&SYM_CTX_SHMEM, c"cuCtxGetSharedMemConfig");
    type GetIntFn = unsafe extern "C" fn(*mut c_int) -> c_int;
    let guard = etbl::InAllocGuard::enter();
    if let Some(get_shmem) = unsafe { crate::fn_from_ptr::<GetIntFn>(shmem_p) } {
        let mut sc: c_int = -1;
        if unsafe { get_shmem(&mut sc) } == 0 {
            let sanitized = activity::sanitize_shared_memory_config(sc as u32) as c_int;
            CTX_SHMEM_CFG.store(sanitized, Ordering::Relaxed);
        }
    }
    let mut out: c_int = -1;
    if let Some(get_cache) = unsafe { crate::fn_from_ptr::<GetIntFn>(cache_p) } {
        let mut cc: c_int = -1;
        if unsafe { get_cache(&mut cc) } == 0 && (0..=15).contains(&cc) {
            CTX_CACHE_CFG.store(cc, Ordering::Relaxed);
            out = cc;
        }
    }
    guard.leave();
    out
}

const FUNC_ATTR_IDS: [c_int; 6] = [1, 3, 4, 7, 8, 9];

fn query_attrs_by_func(func_p: *mut c_void, fn_ptr: *mut c_void, values: &mut [c_int; 6]) -> u32 {
    type FuncAttrFn = unsafe extern "C" fn(*mut c_int, c_int, *mut c_void) -> c_int;
    let Some(f) = (unsafe { crate::fn_from_ptr::<FuncAttrFn>(func_p) }) else {
        return 0;
    };
    let mut got = 0u32;
    for i in 0..6usize {
        let mut v: c_int = 0;
        if unsafe { f(&mut v, FUNC_ATTR_IDS[i], fn_ptr) } == 0 {
            got += 1;
            if v >= 0 {
                values[i] = v;
            }
        }
    }
    got
}

fn query_attrs_by_kern(
    kern_p: *mut c_void,
    fn_ptr: *mut c_void,
    dev: u32,
    values: &mut [c_int; 6],
) -> u32 {
    type KernAttrFn = unsafe extern "C" fn(*mut c_int, c_int, *mut c_void, c_int) -> c_int;
    let Some(k) = (unsafe { crate::fn_from_ptr::<KernAttrFn>(kern_p) }) else {
        return 0;
    };
    let mut got = 0u32;
    for i in 0..6usize {
        let mut v: c_int = 0;
        if unsafe { k(&mut v, FUNC_ATTR_IDS[i], fn_ptr, dev as c_int) } == 0 {
            got += 1;
            if v >= 0 {
                values[i] = v;
            }
        }
    }
    got
}

fn query_func_attrs(fn_ptr: *mut c_void, library: bool, dev: u32) -> ([c_int; 6], u32) {
    let mut values = [0, 0, 0, 0, 0, -1];
    let func_p = if library {
        null_mut()
    } else {
        loader::load_driver_sym(&SYM_FUNC_ATTR, c"cuFuncGetAttribute")
    };
    let got = if !func_p.is_null() {
        query_attrs_by_func(func_p, fn_ptr, &mut values)
    } else {
        let kern_p = loader::load_driver_sym(&SYM_KERNEL_ATTR, c"cuKernelGetAttribute");
        query_attrs_by_kern(kern_p, fn_ptr, dev, &mut values)
    };
    (values, got)
}

fn query_resources(
    mut fn_ptr: *mut c_void,
    library: bool,
    domain: u32,
    dev: u32,
) -> (KernelResources, SymbolExtra) {
    let mut r = Symbol::empty().resources;
    let mut ex = SymbolExtra {
        dev,
        ..SymbolExtra::empty()
    };
    if state::in_fork_child() {
        return (r, ex);
    }
    if domain == 2 {
        type GetBySymFn = unsafe extern "C" fn(*mut *mut c_void, *mut c_void) -> c_int;
        let Some(get) = (unsafe {
            crate::fn_from_ptr::<GetBySymFn>(loader::load_runtime_sym(
                &SYM_RT_FUNC_BY_SYM,
                c"cudaGetFuncBySymbol",
            ))
        }) else {
            return (r, ex);
        };
        let mut resolved: *mut c_void = null_mut();
        if unsafe { get(&mut resolved, fn_ptr) } != 0 || resolved.is_null() {
            return (r, ex);
        }
        fn_ptr = resolved;
    }
    ex.cu_func = if library { null_mut() } else { fn_ptr };
    let (values, got) = query_func_attrs(fn_ptr, library, dev);
    ex.has_attrs = u8::from(got > 0);
    let mut cc = CTX_CACHE_CFG.load(Ordering::Relaxed);
    if !etbl::etbl_in_internal_cb() && !etbl::etbl_in_hw_cb() {
        let live = refresh_ctx_cache_cfg();
        if live >= 0 {
            cc = live;
        }
    }
    if (0..=15).contains(&cc) {
        r.cache_config = (((cc as u32) << 4) | (cc as u32)) as u8;
    } else if values[3] > 0 && values[3] <= 15 {
        r.cache_config = (((values[3] as u32) << 4) | (values[3] as u32)) as u8;
    }
    r.static_shared_memory = values[0] as u32;
    r.local_memory_per_thread = values[1] as u32;
    if values[2] <= u16::MAX as c_int {
        r.registers_per_thread = values[2] as u16;
    }
    r.shared_memory_config =
        activity::sanitize_shared_memory_config(CTX_SHMEM_CFG.load(Ordering::Relaxed) as u32);
    ex.max_dyn_smem = values[4] as u32;
    if (0..=100).contains(&values[5]) {
        ex.is_carveout_req = 1;
        ex.carveout_req = values[5] as u8;
    }
    let dp = if ex.has_attrs != 0 {
        get_dev_props(dev)
    } else {
        None
    };
    if let Some(slot) = dp {
        let d = unsafe { *slot.data.get() };
        if d.cc_major > 0 {
            let carve = if ex.is_carveout_req != 0 {
                ex.carveout_req as u32
            } else {
                0
            };
            r.shared_memory_executed = activity::sm_shared_memory_executed(
                d.cc_major,
                d.cc_minor,
                d.max_smem_optin,
                r.static_shared_memory,
                0,
                carve,
            );
            return (r, ex);
        }
    }
    r.shared_memory_executed = values[4] as u32;
    (r, ex)
}

fn lookup_name(fn_ptr: *mut c_void, domain: u32, library: &mut bool) -> *const c_char {
    type GetNameFn = unsafe extern "C" fn(*mut *const c_char, *mut c_void) -> c_int;
    let fptr = if domain == 2 {
        loader::load_runtime_sym(&SYM_RT_FUNC_NAME, c"cudaFuncGetName")
    } else {
        loader::load_driver_sym(&SYM_DRV_FUNC_NAME, c"cuFuncGetName")
    };
    let mut name: *const c_char = null();
    if let Some(get) = unsafe { crate::fn_from_ptr::<GetNameFn>(fptr) } {
        if unsafe { get(&mut name, fn_ptr) } == 0 && !name.is_null() {
            return name;
        }
    }
    if domain == 1 {
        let kptr = loader::load_driver_sym(&SYM_DRV_KERNEL_NAME, c"cuKernelGetName");
        if let Some(get) = unsafe { crate::fn_from_ptr::<GetNameFn>(kptr) } {
            if unsafe { get(&mut name, fn_ptr) } == 0 && !name.is_null() {
                *library = true;
                return name;
            }
        }
    }
    null()
}

fn find_binding(key: usize, domain: u32, dev: u32, insert: bool) -> Option<usize> {
    let hash = (registries::handle_hash(key) ^ domain ^ (dev << 3)) as usize;
    let mut empty: Option<usize> = None;
    for i in 0..NAME_CAP {
        let pos = (hash.wrapping_add(i)) % NAME_CAP;
        let Some(b) = NAMES.get(pos) else {
            break;
        };
        let old = b.key.load(Ordering::Acquire);
        if old == key
            && b.domain.load(Ordering::Acquire) == domain
            && b.ordinal.load(Ordering::Acquire) == dev
        {
            return Some(pos);
        }
        if old == 0 || old == usize::MAX {
            if empty.is_none() {
                empty = Some(pos);
            }
            if old == 0 {
                break;
            }
        }
    }
    let pos = if insert { empty? } else { return None };
    let b = NAMES.get(pos)?;
    b.domain.store(domain, Ordering::Release);
    b.ordinal.store(dev, Ordering::Release);
    b.key.store(key, Ordering::Release);
    Some(pos)
}

#[no_mangle]
pub(crate) extern "C" fn bind_symbol(
    function: *mut c_void,
    owner: *mut c_void,
    library: bool,
    given: *const c_char,
) {
    if state::in_fork_child() || function.is_null() || given.is_null() {
        return;
    }
    let dev = unsafe { (*state::tls_core()).device };
    if !lock_symbols() {
        return;
    }
    if let Some(pos) = find_binding(function as usize, 1, dev, true) {
        if let Some(b) = NAMES.get(pos) {
            let meta = unsafe { &mut *b.meta.get() };
            meta.owner = owner;
            meta.library = library;
            let text = unsafe {
                kernel_snapshot_locked(given, Symbol::empty().resources, SymbolExtra::empty())
            };
            meta.given = if text.is_null() {
                null()
            } else {
                unsafe { (*text).name.as_ptr().cast() }
            };
        }
    }
    unlock_symbols();
}

#[no_mangle]
pub(crate) extern "C" fn invalidate_symbols(owner: *mut c_void) {
    if state::in_fork_child() {
        return;
    }
    if !lock_symbols() {
        return;
    }
    for b in &NAMES {
        let k = b.key.load(Ordering::Relaxed);
        let meta = unsafe { &mut *b.meta.get() };
        if k == 0
            || k == usize::MAX
            || (!owner.is_null() && !meta.owner.is_null() && meta.owner != owner)
        {
            continue;
        }
        b.key.store(
            if owner.is_null() { 0 } else { usize::MAX },
            Ordering::Release,
        );
        meta.pending = 0;
        b.symbol.store(null_mut(), Ordering::Release);
        meta.owner = null_mut();
        meta.given = null();
        meta.library = false;
    }
    SYMBOL_EPOCH.fetch_add(1, Ordering::SeqCst);
    unlock_symbols();
}

pub(crate) fn reset_snapshots_if_no_live_graphs() {
    if !graphs::graph_has_live() {
        if !lock_symbols() {
            return;
        }
        unsafe {
            core::ptr::write_bytes(SNAPSHOT_INDEX.0.get().cast::<u8>(), 0, SNAPSHOT_CAP * 4);
        }
        SNAPSHOT_COUNT.store(0, Ordering::Release);
        unlock_symbols();
    }
}

fn commit_kernel_snapshot(
    pos: usize,
    ticket: u64,
    given: *const c_char,
    resources: KernelResources,
    extra: SymbolExtra,
) -> *mut Symbol {
    if !lock_symbols() {
        return null_mut();
    }
    let mut out = null_mut();
    if let Some(b) = NAMES.get(pos) {
        let meta = unsafe { &mut *b.meta.get() };
        if meta.pending == ticket {
            meta.pending = 0;
            out = unsafe { kernel_snapshot_locked(given, resources, extra) };
            b.symbol.store(out, Ordering::Release);
        }
    }
    unlock_symbols();
    out
}

pub(crate) fn kernel_symbol(
    function: *mut c_void,
    domain: u32,
    mut given: *const c_char,
) -> *mut Symbol {
    let key = function as usize;
    if key == 0 || key == usize::MAX || state::in_fork_child() {
        return null_mut();
    }
    let dev = unsafe { (*state::tls_core()).device };
    if let Some(pos) = find_binding(key, domain, dev, false) {
        if let Some(b) = NAMES.get(pos) {
            let s = b.symbol.load(Ordering::Acquire);
            if !s.is_null()
                && b.key.load(Ordering::Acquire) == key
                && b.domain.load(Ordering::Acquire) == domain
                && b.ordinal.load(Ordering::Acquire) == dev
            {
                return s;
            }
        }
    }
    if !lock_symbols() {
        return null_mut();
    }
    let Some(pos) = find_binding(key, domain, dev, true) else {
        unlock_symbols();
        return null_mut();
    };
    let Some(b) = NAMES.get(pos) else {
        unlock_symbols();
        return null_mut();
    };
    let meta = unsafe { &mut *b.meta.get() };
    let existing = b.symbol.load(Ordering::Acquire);
    if !existing.is_null() || meta.pending != 0 {
        let s = if existing.is_null() && !meta.given.is_null() {
            unsafe {
                kernel_snapshot_locked(meta.given, Symbol::empty().resources, SymbolExtra::empty())
            }
        } else {
            existing
        };
        unlock_symbols();
        return s;
    }
    let raw_ticket = BINDING_SERIAL
        .fetch_add(1, Ordering::Relaxed)
        .wrapping_add(1);
    let ticket = if raw_ticket == 0 { 1 } else { raw_ticket };
    meta.pending = ticket;
    let mut library = meta.library;
    if given.is_null() {
        given = meta.given;
    }
    unlock_symbols();

    if given.is_null() {
        given = lookup_name(function, domain, &mut library);
    }
    let (resources, extra) = query_resources(function, library, domain, dev);
    commit_kernel_snapshot(pos, ticket, given, resources, extra)
}

pub(crate) fn kernel_name(
    function: *mut c_void,
    domain: u32,
    given: *const c_char,
) -> *const c_char {
    let sym = kernel_symbol(function, domain, given);
    if sym.is_null() {
        c"<unknown>".as_ptr()
    } else {
        unsafe { (*sym).name.as_ptr().cast() }
    }
}

pub(crate) fn qmd_kernel_info(function: *mut c_void, out_shared: &mut u32) -> *const c_char {
    let sym = kernel_symbol(function, 1, null());
    if sym.is_null() {
        *out_shared = 0;
        c"<unknown>".as_ptr()
    } else {
        *out_shared = unsafe { (*sym).resources.static_shared_memory };
        unsafe { (*sym).name.as_ptr().cast() }
    }
}

pub(crate) fn launch_attributes(
    attrs: *const LaunchAttribute,
    count: u32,
) -> (Dimensions, u32, u32) {
    let mut cluster = Dimensions::default();
    if !crate::api::LAUNCH_ATTRIBUTES.load(Ordering::Relaxed)
        || count > 65536
        || !common::valid(attrs, count as usize)
    {
        return (cluster, 0, 0);
    }
    let mut priority = None;
    let (mut cooperative, mut policy) = (0, 0);
    // Only the active member of the 64-byte CUDA union is initialized.
    for i in 0..count as usize {
        let a = unsafe { attrs.add(i) };
        let value = unsafe { core::ptr::addr_of!((*a).value) };
        match unsafe { (*a).id } {
            2 => cooperative = unsafe { value.cast::<u32>().read() },
            4 => cluster = unsafe { value.cast::<Dimensions>().read() },
            5 => policy = unsafe { value.cast::<u32>().read() },
            8 => priority = Some(unsafe { value.cast::<u32>().read() }),
            _ => {}
        }
    }
    let flags = activity::launch_flags(cooperative, policy) | (u32::from(priority.is_some()) << 16);
    (cluster, flags, priority.unwrap_or(0))
}

#[inline]
pub(crate) fn set_cluster(w: &mut Work, d: Dimensions) {
    w.sequence = (d.x as u64) | ((d.y as u64) << 32);
    w.runtime = d.z;
}

fn symbol_from_name(name_addr: usize) -> Option<&'static Symbol> {
    let base = SNAPSHOTS.0.get().cast::<Symbol>();
    let base_sym = base as usize;
    let first_name = base_sym + offset_of!(Symbol, name);
    let offset = name_addr.wrapping_sub(first_name);
    let published = (SNAPSHOT_COUNT.load(Ordering::Acquire) as usize).min(SNAPSHOT_CAP);
    let total = published * size_of::<Symbol>();
    if offset < total && offset.is_multiple_of(size_of::<Symbol>()) {
        let idx = offset / size_of::<Symbol>();
        Some(unsafe { &*base.add(idx) })
    } else {
        None
    }
}

pub(crate) fn kernel_resources_rs(w: &Work, out: &mut KernelResources) {
    if let Some(sym) = symbol_from_name(w.name) {
        *out = sym.resources;
    }
    out.cluster = [w.sequence as u32, (w.sequence >> 32) as u32, w.runtime];
}

#[inline]
fn write_cga_out(packed: u64, pot_out: Option<&mut u32>, act_out: Option<&mut u32>) {
    if let Some(p) = pot_out {
        *p = packed as u32;
    }
    if let Some(a) = act_out {
        *a = (packed >> 32) as u32;
    }
}

fn probe_cga_driver(
    grid: Dimensions,
    block: Dimensions,
    dyn_smem: u32,
    cu_func: *mut c_void,
    cl: Dimensions,
) -> Option<u64> {
    type OccFn = unsafe extern "C" fn(*mut c_int, *mut c_void, *const DriverLaunchConfig) -> c_int;
    let pot_fn = unsafe {
        crate::fn_from_ptr::<OccFn>(loader::load_driver_sym(
            &SYM_CGA_POT,
            c"cuOccupancyMaxPotentialClusterSize",
        ))
    };
    let act_fn = unsafe {
        crate::fn_from_ptr::<OccFn>(loader::load_driver_sym(
            &SYM_CGA_ACT,
            c"cuOccupancyMaxActiveClusters",
        ))
    };
    if pot_fn.is_none() && act_fn.is_none() {
        return None;
    }
    let mut attr = LaunchAttribute {
        id: 4,
        pad: 0,
        value: [0u64; 8],
    };
    unsafe {
        core::ptr::copy_nonoverlapping(
            core::ptr::addr_of!(cl).cast::<u8>(),
            attr.value.as_mut_ptr().cast::<u8>(),
            size_of::<Dimensions>(),
        );
    }
    let cfg = DriverLaunchConfig {
        grid,
        block,
        shared_bytes: dyn_smem,
        stream: null_mut(),
        attributes: core::ptr::addr_of_mut!(attr).cast(),
        count: 1,
    };
    let (mut pot, mut act, mut rc_pot, mut rc_act) = (0, 0, 1, 1);
    let guard = etbl::InAllocGuard::enter();
    if let Some(f) = pot_fn {
        rc_pot = unsafe { f(&mut pot, cu_func, &cfg) };
    }
    if let Some(f) = act_fn {
        rc_act = unsafe { f(&mut act, cu_func, &cfg) };
    }
    guard.leave();
    if rc_pot != 0 && rc_act != 0 {
        return None;
    }
    let upot = if rc_pot == 0 && pot > 0 {
        pot as u32
    } else {
        0
    };
    let uact = if rc_act == 0 && act > 0 {
        act as u32
    } else {
        0
    };
    Some((upot as u64) | ((uact as u64) << 32))
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn query_cga_occupancy(
    dev: u32,
    grid: Dimensions,
    block: Dimensions,
    dyn_smem: u32,
    cu_func: *mut c_void,
    cl: Dimensions,
    pot_out: Option<&mut u32>,
    act_out: Option<&mut u32>,
) {
    let csz = (cl.x as u64)
        .wrapping_mul(cl.y as u64)
        .wrapping_mul(cl.z as u64);
    if cu_func.is_null() || csz <= 1 || state::in_fork_child() {
        return;
    }
    let bsz = (block.x as u64)
        .wrapping_mul(block.y as u64)
        .wrapping_mul(block.z as u64);
    let key = cupti_ops::cga_cache_key(cu_func as usize as u64, dev, bsz, dyn_smem, csz);
    let idx = (registries::handle_hash(key as usize) as usize) & (CGA_CACHE_CAP - 1);
    let Some(slot) = CGA_CACHE.get(idx) else {
        return;
    };
    if !state::acquire(&slot.busy) {
        return;
    }
    let snap = unsafe { *slot.data.get() };
    slot.busy.store(false, Ordering::Release);
    if snap.key == key {
        write_cga_out(snap.packed, pot_out, act_out);
        return;
    }
    if etbl::etbl_in_hw_cb() {
        return;
    }
    let Some(packed) = probe_cga_driver(grid, block, dyn_smem, cu_func, cl) else {
        return;
    };
    if !state::acquire(&slot.busy) {
        return;
    }
    unsafe { *slot.data.get() = CgaData { key, packed } };
    slot.busy.store(false, Ordering::Release);
    write_cga_out(packed, pot_out, act_out);
}

pub(crate) fn kernel_extra_rs(w: &Work, k: &mut KernelResources, ext: &mut KernelExtra) {
    let sym = symbol_from_name(w.name);
    k.shared_memory_config = activity::sanitize_shared_memory_config(k.shared_memory_config as u32);
    ext.channel_id = w.stream & 0x3f;
    ext.channel_type = 1;
    let mut prio: c_int = 0;
    if registries::lookup_stream_prio(w.stream, &mut prio) {
        ext.priority = prio;
    }
    let dp = get_dev_props(w.device);
    let max_dyn = sym.map_or(0, |s| {
        if s.extra.has_attrs != 0 {
            s.extra.max_dyn_smem
        } else {
            0
        }
    });
    let def_smem = dp.map_or(0, |s| unsafe { (*s.data.get()).max_smem_per_block });
    ext.shmem_limit_config =
        activity::kernel_shmem_limit_config(k.static_shared_memory, w.dynamic, max_dyn, def_smem);
    let Some(s) = sym else {
        return;
    };
    if s.extra.has_attrs == 0 {
        return;
    }
    ext.is_carveout_requested = s.extra.is_carveout_req;
    ext.carveout_requested = s.extra.carveout_req;
    if let Some(slot) = dp {
        let d = unsafe { *slot.data.get() };
        if d.cc_major > 0 {
            let carve = if s.extra.is_carveout_req != 0 {
                s.extra.carveout_req as u32
            } else {
                0
            };
            k.shared_memory_executed = activity::sm_shared_memory_executed(
                d.cc_major,
                d.cc_minor,
                d.max_smem_optin,
                k.static_shared_memory,
                w.dynamic,
                carve,
            );
            let slim = slot.stack_limit.load(Ordering::Relaxed);
            if d.mp_count > 0 && d.max_threads_per_mp > 0 && slim > 0 {
                let max_threads = (d.mp_count as u64).wrapping_mul(d.max_threads_per_mp as u64);
                ext.local_memory_total = activity::kernel_local_memory_total(
                    k.local_memory_per_thread,
                    w.grid,
                    w.block,
                    slim,
                    max_threads,
                );
            }
        }
    }
    let grid = Dimensions {
        x: w.grid[0],
        y: w.grid[1],
        z: w.grid[2],
    };
    let block = Dimensions {
        x: w.block[0],
        y: w.block[1],
        z: w.block[2],
    };
    let cl = Dimensions {
        x: k.cluster[0],
        y: k.cluster[1],
        z: k.cluster[2],
    };
    query_cga_occupancy(
        w.device,
        grid,
        block,
        w.dynamic,
        s.extra.cu_func,
        cl,
        Some(&mut ext.max_potential_cluster_size),
        Some(&mut ext.max_active_clusters),
    );
}

pub(crate) fn graph_cluster_rs(w: &mut Work) {
    if (w.kind != 3 && w.kind != 10) || w.node == 0 || state::in_fork_child() {
        return;
    }
    let idx = (registries::handle_hash((w.node ^ ((w.graph as u64) << 32)) as usize) as usize)
        % GRAPH_CLUSTER_CAP;
    if !lock_graph_clusters() {
        return;
    }
    let cached = unsafe { *GRAPH_CLUSTERS.0.get().cast::<ClusterEntry>().add(idx) };
    unlock_graph_clusters();
    if cached.node == w.node && cached.graph == w.graph {
        set_cluster(w, cached.dims);
        return;
    }
    let mut dims = Dimensions::default();
    let fptr = loader::load_driver_sym(&SYM_GRAPH_KNODE_ATTR, c"cuGraphKernelNodeGetAttribute");
    let mut value = [0u64; 8];
    type GetAttrFn = unsafe extern "C" fn(*mut c_void, c_int, *mut c_void) -> c_int;
    if let Some(get) = unsafe { crate::fn_from_ptr::<GetAttrFn>(fptr) } {
        if unsafe { get(w.node as usize as *mut c_void, 4, value.as_mut_ptr().cast()) } == 0 {
            unsafe {
                core::ptr::copy_nonoverlapping(
                    value.as_ptr().cast::<u8>(),
                    core::ptr::addr_of_mut!(dims).cast::<u8>(),
                    size_of::<Dimensions>(),
                );
            }
        }
    }
    if !lock_graph_clusters() {
        return;
    }
    unsafe {
        GRAPH_CLUSTERS
            .0
            .get()
            .cast::<ClusterEntry>()
            .add(idx)
            .write(ClusterEntry {
                node: w.node,
                graph: w.graph,
                dims,
            });
    }
    unlock_graph_clusters();
    set_cluster(w, dims);
}
