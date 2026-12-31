//! Dynamic 256-bank HBM shadow-marker PTX backend for general CUDA Graphs (1..=16384 nodes,
//! covering kernel, memcpy, memset, and child-graph nodes).
//!
//! Coalesced fan-out and fan-in markers stay strictly off the critical path; topology
//! readiness, bridge ordering, and bank/slot bounds are verified in `src/core/graph.rs` and
//! `src/core/hw_stamp.rs`.

use core::cell::UnsafeCell;
use core::ffi::{c_char, c_int, c_uint, c_void, CStr};
use core::mem::{offset_of, size_of};
use core::ptr::{null, null_mut};
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicU64, Ordering};

use rupti::activity::{self, Work};
use rupti::graph::{
    self, StampRing, GRAPH_CAP, GRAPH_CHUNK, GRAPH_CHUNKS, MAX_GRAPH_NODES, STAMP_REPLAY_CAP,
};
use rupti::hw_stamp;

use crate::{emit_work_rs, ffi, fn_from_ptr, graph_work_rs, timing};

const DYN_MAX_NODES: usize = MAX_GRAPH_NODES;
const DYN_MAX_INJECTED: usize = 2 * DYN_MAX_NODES + 2;
const DYN_BANKS: usize = STAMP_REPLAY_CAP;
const DYN_MAX_FANIN: usize = 4;
const DYN_MODULE_CAP: usize = hw_stamp::HW_MAX_CTXS;
const DYN_STAMP_CAP: usize = GRAPH_CAP;

const DYN_STAMP_PTX: &CStr = c".version 6.0\n.target sm_60\n.address_size 64\n\
.visible .entry rupti_dyn_probe(.param .u64 dst) {\n\
.reg .b64 i,t; mov.u64 t,%globaltimer; ld.param.u64 i,[dst];\n\
st.global.u64 [i],t; ret; }\n\
.visible .entry rupti_dyn_begin(.param .u64 base, .param .u32 rs, .param .u32 slot) {\n\
.reg .b64 b,q,o,a,t; .reg .b32 r,s;\n\
mov.u64 t,%globaltimer;\n\
ld.param.u64 b,[base]; ld.param.u32 r,[rs]; ld.param.u32 s,[slot];\n\
atom.global.add.u64 q,[b],1; and.b64 q,q,255;\n\
cvt.u64.u32 o,r; mul.lo.u64 o,q,o; cvt.u64.u32 a,s; add.u64 o,o,a;\n\
mul.lo.u64 o,o,8; add.u64 a,b,8; add.u64 a,a,o;\n\
st.global.u64 [a],t; ret; }\n\
.visible .entry rupti_dyn_mark(.param .u64 base, .param .u32 rs, .param .u32 slot) {\n\
.reg .b64 b,q,o,a,t; .reg .b32 r,s;\n\
mov.u64 t,%globaltimer;\n\
ld.param.u64 b,[base]; ld.param.u32 r,[rs]; ld.param.u32 s,[slot];\n\
ld.global.u64 q,[b]; sub.u64 q,q,1; and.b64 q,q,255;\n\
cvt.u64.u32 o,r; mul.lo.u64 o,q,o; cvt.u64.u32 a,s; add.u64 o,o,a;\n\
mul.lo.u64 o,o,8; add.u64 a,b,8; add.u64 a,a,o;\n\
st.global.u64 [a],t; ret; }\n\
.visible .entry rupti_dyn_end(.param .u64 base, .param .u32 rs, .param .u32 slot, \
.param .u64 completed) {\n\
.reg .b64 b,q,k,o,a,t,d; .reg .b32 r,s; .reg .pred skip;\n\
mov.u64 t,%globaltimer;\n\
ld.param.u64 b,[base]; ld.param.u32 r,[rs]; ld.param.u32 s,[slot]; \
ld.param.u64 d,[completed];\n\
ld.global.u64 q,[b]; sub.u64 q,q,1; and.b64 k,q,255;\n\
setp.ge.u32 skip,s,r; @skip bra pub;\n\
cvt.u64.u32 o,r; mul.lo.u64 o,k,o; cvt.u64.u32 a,s; add.u64 o,o,a;\n\
mul.lo.u64 o,o,8; add.u64 a,b,8; add.u64 a,a,o;\n\
st.global.u64 [a],t;\n\
pub: mul.lo.u64 o,k,8; add.u64 d,d,o;\n\
add.u64 q,q,1; membar.sys; st.global.u64 [d],q; ret; }\n";

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct KernelParams {
    pub(crate) function: *mut c_void,
    pub(crate) grid: [u32; 3],
    pub(crate) block: [u32; 3],
    pub(crate) shared: u32,
    pub(crate) args: *mut *mut c_void,
    pub(crate) extra: *mut *mut c_void,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct DynMemsetParams {
    pub(crate) dst: u64,
    pub(crate) pitch: usize,
    pub(crate) value: c_uint,
    pub(crate) element_size: c_uint,
    pub(crate) width: usize,
    pub(crate) height: usize,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct DynMemcpy3D {
    src_x: usize,
    src_y: usize,
    src_z: usize,
    src_lod: usize,
    pub(crate) src_type: c_uint,
    src_host: *const c_void,
    src_dev: u64,
    src_arr: *mut c_void,
    res0: *mut c_void,
    src_pitch: usize,
    src_height: usize,
    dst_x: usize,
    dst_y: usize,
    dst_z: usize,
    dst_lod: usize,
    pub(crate) dst_type: c_uint,
    dst_host: *mut c_void,
    dst_dev: u64,
    dst_arr: *mut c_void,
    res1: *mut c_void,
    dst_pitch: usize,
    dst_height: usize,
    pub(crate) width_in_bytes: usize,
    pub(crate) height: usize,
    pub(crate) depth: usize,
}

const _: () = assert!(
    size_of::<KernelParams>() == 56 && offset_of!(KernelParams, shared) == 32,
    "CUDA_KERNEL_NODE_PARAMS layout"
);
const _: () = assert!(
    size_of::<DynMemsetParams>() == 40 && offset_of!(DynMemsetParams, width) == 24,
    "CUDA_MEMSET_NODE_PARAMS layout"
);
const _: () = assert!(
    size_of::<DynMemcpy3D>() == 200 && offset_of!(DynMemcpy3D, width_in_bytes) == 176,
    "CUDA_MEMCPY3D layout"
);

pub(crate) type FreeHostFn = unsafe extern "C" fn(*mut c_void) -> c_int;
pub(crate) type AllocDevFn = unsafe extern "C" fn(*mut u64, usize) -> c_int;
pub(crate) type FreeDevFn = unsafe extern "C" fn(u64) -> c_int;
pub(crate) type CopyDtoHFn = unsafe extern "C" fn(*mut c_void, u64, usize) -> c_int;
pub(crate) type ZeroDevFn = unsafe extern "C" fn(u64, u8, usize) -> c_int;
pub(crate) type UnloadModFn = unsafe extern "C" fn(*mut c_void) -> c_int;
pub(crate) type SyncCtxFn = unsafe extern "C" fn() -> c_int;
pub(crate) type PushCtxFn = unsafe extern "C" fn(*mut c_void) -> c_int;
pub(crate) type PopCtxFn = unsafe extern "C" fn(*mut *mut c_void) -> c_int;
pub(crate) type ModLoadFn = unsafe extern "C" fn(*mut *mut c_void, *const c_void) -> c_int;
pub(crate) type ModGetFn =
    unsafe extern "C" fn(*mut *mut c_void, *mut c_void, *const c_char) -> c_int;
pub(crate) type LaunchFn = unsafe extern "C" fn(
    *mut c_void,
    c_uint,
    c_uint,
    c_uint,
    c_uint,
    c_uint,
    c_uint,
    c_uint,
    *mut c_void,
    *mut *mut c_void,
    *mut *mut c_void,
) -> c_int;
pub(crate) type StreamSyncFn = unsafe extern "C" fn(*mut c_void) -> c_int;
pub(crate) type AddKernelNodeFn = unsafe extern "C" fn(
    *mut *mut c_void,
    *mut c_void,
    *const *mut c_void,
    usize,
    *const KernelParams,
) -> c_int;
pub(crate) type DestroyNodeFn = unsafe extern "C" fn(*mut c_void) -> c_int;
pub(crate) type PinHostFn = unsafe extern "C" fn(*mut *mut c_void, usize, c_uint) -> c_int;
pub(crate) type HostDevPtrFn = unsafe extern "C" fn(*mut u64, *mut c_void, c_uint) -> c_int;
pub(crate) type GetKernelParamsFn = unsafe extern "C" fn(*mut c_void, *mut KernelParams) -> c_int;
type GetMemcpyParamsFn = unsafe extern "C" fn(*mut c_void, *mut DynMemcpy3D) -> c_int;
type GetMemsetParamsFn = unsafe extern "C" fn(*mut c_void, *mut DynMemsetParams) -> c_int;

#[derive(Clone, Copy)]
pub(crate) struct PtxBaseFns {
    pub(crate) free_host: FreeHostFn,
    pub(crate) unload_module: UnloadModFn,
    pub(crate) sync_context: SyncCtxFn,
    pub(crate) push_context: Option<PushCtxFn>,
    pub(crate) pop_context: Option<PopCtxFn>,
}

#[derive(Clone, Copy)]
pub(crate) struct DeviceMemFns {
    pub(crate) alloc_device: AllocDevFn,
    pub(crate) free_device: FreeDevFn,
    pub(crate) copy_stamps: CopyDtoHFn,
    pub(crate) zero_device: ZeroDevFn,
}

#[derive(Clone, Copy)]
struct DynDriverFns {
    free_host: FreeHostFn,
    unload_module: UnloadModFn,
    sync_context: SyncCtxFn,
    push_context: Option<PushCtxFn>,
    pop_context: Option<PopCtxFn>,
    alloc_device: AllocDevFn,
    free_device: FreeDevFn,
    copy_stamps: CopyDtoHFn,
    zero_device: ZeroDevFn,
}

#[derive(Clone, Copy)]
struct DynSpliceFns {
    pin: PinHostFn,
    gpu_ptr: HostDevPtrFn,
    get_kp: GetKernelParamsFn,
    get_mc: Option<GetMemcpyParamsFn>,
    get_ms: Option<GetMemsetParamsFn>,
}

const ZERO_WORK: Work = Work {
    kind: 0,
    id: 0,
    device: 0,
    context: 0,
    stream: 0,
    detail: 0,
    bytes: 0,
    name: 0,
    grid: [0; 3],
    block: [0; 3],
    dynamic: 0,
    graph: 0,
    node: 0,
    event: 0,
    runtime: 0,
    sequence: 0,
};

#[derive(Clone, Copy)]
struct DynKernel {
    work: Work,
    source: u64,
    start_slots: [u16; DYN_MAX_FANIN],
    end_slot: u16,
    n_start: u8,
}

#[derive(Clone, Copy)]
struct DynModuleData {
    ctx: *mut c_void,
    module: *mut c_void,
    begin: *mut c_void,
    mark: *mut c_void,
    end: *mut c_void,
    offset: i64,
    clock: *const c_void,
}

impl DynModuleData {
    const fn empty() -> Self {
        Self {
            ctx: null_mut(),
            module: null_mut(),
            begin: null_mut(),
            mark: null_mut(),
            end: null_mut(),
            offset: 0,
            clock: null(),
        }
    }
}

struct DynModuleSlot {
    data: UnsafeCell<DynModuleData>,
    refs: AtomicU32,
    retired: AtomicBool,
}

// Safety: `data` is only written under `DYN_MOD_LOCK` before publication (while `ctx` is null
// and the slot is reserved with `refs == 1`) or on unload (when `refs == 0 && retired`), and
// read-only once `ctx` is non-null while `refs > 0`.
unsafe impl Sync for DynModuleSlot {}

impl DynModuleSlot {
    const fn new() -> Self {
        Self {
            data: UnsafeCell::new(DynModuleData::empty()),
            refs: AtomicU32::new(0),
            retired: AtomicBool::new(false),
        }
    }
}

#[repr(C)]
pub struct DynStamps {
    module: *const DynModuleSlot,
    done: *mut AtomicU64,
    gpu: u64,
    gpu_done: u64,
    row_slots: u32,
    kcount: u32,
    kernels: *mut DynKernel,
    raw: *mut u64,
    cached: [u64; DYN_BANKS / 64],
    ring: StampRing,
    work: [Work; DYN_BANKS],
    history: [*mut Work; DYN_BANKS],
    launch_mask: [u64; DYN_BANKS],
    hw_ring_idx: c_int,
}

impl DynStamps {
    const fn empty() -> Self {
        Self {
            module: null(),
            done: null_mut(),
            gpu: 0,
            gpu_done: 0,
            row_slots: 0,
            kcount: 0,
            kernels: null_mut(),
            raw: null_mut(),
            cached: [0; DYN_BANKS / 64],
            ring: StampRing {
                head: 0,
                pending: 0,
                submitted: 0,
                drained: 0,
                lost: 0,
            },
            work: [ZERO_WORK; DYN_BANKS],
            history: [null_mut(); DYN_BANKS],
            launch_mask: [0; DYN_BANKS],
            hw_ring_idx: 0,
        }
    }

    #[inline]
    fn bank_is_cached(cached: &[u64; DYN_BANKS / 64], bank: usize) -> bool {
        let b = bank & (DYN_BANKS - 1);
        cached
            .get(b >> 6)
            .is_some_and(|w| (*w & (1u64 << (b & 63))) != 0)
    }

    #[inline]
    fn bank_set_cached(cached: &mut [u64; DYN_BANKS / 64], bank: usize) {
        let b = bank & (DYN_BANKS - 1);
        if let Some(w) = cached.get_mut(b >> 6) {
            *w |= 1u64 << (b & 63);
        }
    }

    #[inline]
    fn bank_clear_cached(cached: &mut [u64; DYN_BANKS / 64], bank: usize) {
        let b = bank & (DYN_BANKS - 1);
        if let Some(w) = cached.get_mut(b >> 6) {
            *w &= !(1u64 << (b & 63));
        }
    }
}

struct SyncStampsSlot {
    in_use: AtomicBool,
    inner: UnsafeCell<DynStamps>,
}

// Safety: each active `DynStamps` slot is exclusively owned by a single `Graph` slot
// (serialized by `graph_locks[slot]` and `graph_busy`), and claimed/released via `in_use`.
unsafe impl Sync for SyncStampsSlot {}

// Static scratch arrays serialized by `graph_busy` (keeps stack frames < 1536 bytes).
struct DynScratch {
    nodes: [u64; DYN_MAX_NODES],
    children: [[u64; DYN_MAX_NODES / 64]; DYN_MAX_NODES],
    pending: [u32; DYN_MAX_NODES],
    order: [u16; DYN_MAX_NODES],
    rank: [u16; DYN_MAX_NODES],
    index: [u16; 2 * DYN_MAX_NODES],
    node_kind: [u8; DYN_MAX_NODES],
    in_deg: [u16; DYN_MAX_NODES],
    par_idx: [[u16; DYN_MAX_FANIN]; DYN_MAX_NODES],
    par_cnt: [u8; DYN_MAX_NODES],
    all_work_par: [u8; DYN_MAX_NODES],
    start_s: [[u16; DYN_MAX_FANIN]; DYN_MAX_NODES],
    start_n: [u8; DYN_MAX_NODES],
    end_s: [u16; DYN_MAX_NODES],
    end_node: [u64; DYN_MAX_NODES],
    injected: [u64; DYN_MAX_INJECTED],
    n_injected: u32,
    dep_buf: [u64; DYN_MAX_NODES],
    sink_buf: [u64; DYN_MAX_NODES],
    has_end_child: [u8; DYN_MAX_NODES],
}

struct SyncScratch(UnsafeCell<DynScratch>);
// Safety: accessed only while the C graph layer holds `graph_busy`.
unsafe impl Sync for SyncScratch {}

static DYN_MOD_LOCK: AtomicBool = AtomicBool::new(false);
static DYN_MODULES: [DynModuleSlot; DYN_MODULE_CAP] =
    [const { DynModuleSlot::new() }; DYN_MODULE_CAP];
static DYN_STAMP_CHUNKS: [AtomicPtr<SyncStampsSlot>; GRAPH_CHUNKS] =
    [const { AtomicPtr::new(null_mut()) }; GRAPH_CHUNKS];

fn dyn_stamps_chunk_get(chunk: usize) -> *mut SyncStampsSlot {
    DYN_STAMP_CHUNKS
        .get(chunk)
        .map_or(null_mut(), |p| p.load(Ordering::Acquire))
}

fn dyn_stamps_chunk_ensure(chunk: usize) -> *mut SyncStampsSlot {
    let Some(slot) = DYN_STAMP_CHUNKS.get(chunk) else {
        return null_mut();
    };
    let cur = slot.load(Ordering::Acquire);
    if !cur.is_null() {
        return cur;
    }
    let bytes = GRAPH_CHUNK * size_of::<SyncStampsSlot>();
    let mem = ffi::mmap_anon(bytes).cast::<SyncStampsSlot>();
    if mem.is_null() {
        return null_mut();
    }
    match slot.compare_exchange(null_mut(), mem, Ordering::AcqRel, Ordering::Acquire) {
        Ok(_) => mem,
        Err(existing) => {
            unsafe { ffi::munmap_anon(mem.cast(), bytes) };
            existing
        }
    }
}

static DYN_SCRATCH: SyncScratch = SyncScratch(UnsafeCell::new(DynScratch {
    nodes: [0; DYN_MAX_NODES],
    children: [[0; DYN_MAX_NODES / 64]; DYN_MAX_NODES],
    pending: [0; DYN_MAX_NODES],
    order: [0; DYN_MAX_NODES],
    rank: [0; DYN_MAX_NODES],
    index: [0; 2 * DYN_MAX_NODES],
    node_kind: [0; DYN_MAX_NODES],
    in_deg: [0; DYN_MAX_NODES],
    par_idx: [[0; DYN_MAX_FANIN]; DYN_MAX_NODES],
    par_cnt: [0; DYN_MAX_NODES],
    all_work_par: [0; DYN_MAX_NODES],
    start_s: [[0; DYN_MAX_FANIN]; DYN_MAX_NODES],
    start_n: [0; DYN_MAX_NODES],
    end_s: [0; DYN_MAX_NODES],
    end_node: [0; DYN_MAX_NODES],
    injected: [0; DYN_MAX_INJECTED],
    n_injected: 0,
    dep_buf: [0; DYN_MAX_NODES],
    sink_buf: [0; DYN_MAX_NODES],
    has_end_child: [0; DYN_MAX_NODES],
}));

static SYM_FREE_HOST: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_UNLOAD_MOD: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_SYNC_CTX: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_PUSH_CTX: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_POP_CTX: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_ALLOC_DEV: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_FREE_DEV: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_COPY_DTOH: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_ZERO_DEV: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
pub(crate) static SYM_MOD_LOAD: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
pub(crate) static SYM_MOD_GET: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
pub(crate) static SYM_LAUNCH: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
pub(crate) static SYM_STREAM_SYNC: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
pub(crate) static SYM_ADD_KNODE: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
pub(crate) static SYM_DESTROY_NODE: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
pub(crate) static SYM_PIN_HOST: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
pub(crate) static SYM_HOST_DEV_PTR: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
pub(crate) static SYM_GET_KP: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_GET_MC: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_GET_MS: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

fn lock_modules() {
    while DYN_MOD_LOCK.swap(true, Ordering::Acquire) {
        ffi::yield_now();
    }
}

fn unlock_modules() {
    DYN_MOD_LOCK.store(false, Ordering::Release);
}

pub(crate) unsafe fn load_fn<F: Copy>(
    cache: &'static AtomicPtr<c_void>,
    name: &'static CStr,
) -> Option<F> {
    unsafe { fn_from_ptr::<F>(ffi::load_driver_sym(cache, name)) }
}

pub(crate) unsafe fn load_base_fns() -> Option<PtxBaseFns> {
    unsafe {
        Some(PtxBaseFns {
            free_host: load_fn(&SYM_FREE_HOST, c"cuMemFreeHost")?,
            unload_module: load_fn(&SYM_UNLOAD_MOD, c"cuModuleUnload")?,
            sync_context: load_fn(&SYM_SYNC_CTX, c"cuCtxSynchronize")?,
            push_context: load_fn(&SYM_PUSH_CTX, c"cuCtxPushCurrent_v2"),
            pop_context: load_fn(&SYM_POP_CTX, c"cuCtxPopCurrent_v2"),
        })
    }
}

pub(crate) unsafe fn load_dev_mem_fns() -> Option<DeviceMemFns> {
    unsafe {
        Some(DeviceMemFns {
            alloc_device: load_fn(&SYM_ALLOC_DEV, c"cuMemAlloc_v2")?,
            free_device: load_fn(&SYM_FREE_DEV, c"cuMemFree_v2")?,
            copy_stamps: load_fn(&SYM_COPY_DTOH, c"cuMemcpyDtoH_v2")?,
            zero_device: load_fn(&SYM_ZERO_DEV, c"cuMemsetD8_v2")?,
        })
    }
}

unsafe fn load_driver_fns() -> Option<DynDriverFns> {
    unsafe {
        let base = load_base_fns()?;
        let dev = load_dev_mem_fns()?;
        Some(DynDriverFns {
            free_host: base.free_host,
            unload_module: base.unload_module,
            sync_context: base.sync_context,
            push_context: base.push_context,
            pop_context: base.pop_context,
            alloc_device: dev.alloc_device,
            free_device: dev.free_device,
            copy_stamps: dev.copy_stamps,
            zero_device: dev.zero_device,
        })
    }
}

unsafe fn load_splice_fns() -> Option<DynSpliceFns> {
    unsafe {
        let _destroy: DestroyNodeFn = load_fn(&SYM_DESTROY_NODE, c"cuGraphDestroyNode")?;
        Some(DynSpliceFns {
            pin: load_fn(&SYM_PIN_HOST, c"cuMemHostAlloc")?,
            gpu_ptr: load_fn(&SYM_HOST_DEV_PTR, c"cuMemHostGetDevicePointer_v2")?,
            get_kp: load_fn(&SYM_GET_KP, c"cuGraphKernelNodeGetParams")?,
            get_mc: load_fn(&SYM_GET_MC, c"cuGraphMemcpyNodeGetParams"),
            get_ms: load_fn(&SYM_GET_MS, c"cuGraphMemsetNodeGetParams"),
        })
    }
}

fn bucket_index(sc: &DynScratch, handle: u64) -> usize {
    let mask = 2 * DYN_MAX_NODES - 1;
    let mut i = graph::dyn_bucket_start(handle) & mask;
    let mut steps = 0usize;
    while steps < 2 * DYN_MAX_NODES {
        let idx = sc.index[i];
        if idx == 0 {
            return i;
        }
        let pos = (idx - 1) as usize;
        if pos >= DYN_MAX_NODES || sc.nodes[pos] == handle {
            return i;
        }
        i = (i + 1) & mask;
        steps += 1;
    }
    i
}

unsafe fn collect_edges(sc: &mut DynScratch, graph_h: *mut c_void, n: usize) -> bool {
    let mut e: usize = 0;
    if unsafe { ffi::dyn_edges(graph_h as usize as u64, null_mut(), null_mut(), &mut e) } != 0
        || e > n.saturating_mul(n)
    {
        return false;
    }
    if e == 0 {
        return true;
    }
    let Some(bytes) = e.checked_mul(2 * size_of::<u64>()) else {
        return false;
    };
    let from = ffi::mmap_anon(bytes).cast::<u64>();
    if from.is_null() {
        return false;
    }
    let to = unsafe { from.add(e) };
    let mut actual = e;
    let mut ok = unsafe { ffi::dyn_edges(graph_h as usize as u64, from, to, &mut actual) } == 0
        && actual == e;
    let mut j = 0usize;
    let mask = 2 * DYN_MAX_NODES - 1;
    while ok && j < e {
        let u_val = sc.index[bucket_index(sc, unsafe { *from.add(j) }) & mask];
        let v_val = sc.index[bucket_index(sc, unsafe { *to.add(j) }) & mask];
        if u_val == 0 || v_val == 0 || u_val == v_val {
            ok = false;
            break;
        }
        let u = (u_val - 1) as usize;
        let v = (v_val - 1) as usize;
        if u >= n || v >= n || u >= DYN_MAX_NODES || v >= DYN_MAX_NODES {
            ok = false;
            break;
        }
        let bit = 1u64 << (v & 63);
        let word = &mut sc.children[u][v >> 6];
        if (*word & bit) == 0 {
            *word |= bit;
            sc.in_deg[v] = sc.in_deg[v].wrapping_add(1);
            let pc = sc.par_cnt[v] as usize;
            if sc.node_kind[u] == 0 || pc >= DYN_MAX_FANIN {
                sc.all_work_par[v] = 0;
            } else {
                sc.par_idx[v][pc] = u as u16;
                sc.par_cnt[v] = (pc + 1) as u8;
            }
        }
        j += 1;
    }
    unsafe { ffi::munmap_anon(from.cast(), bytes) };
    ok
}

fn topo_sort(sc: &mut DynScratch, n: usize, budget: usize) -> bool {
    if n > DYN_MAX_NODES || !graph::scale::per_node(n, budget) {
        return false;
    }
    let mut i = 0usize;
    while i < n {
        sc.pending[i] = sc.in_deg[i] as u32;
        i += 1;
    }
    let words = n.div_ceil(64).min(DYN_MAX_NODES / 64);
    let mut rank = 0usize;
    while rank < n {
        if graph::scale::bracket(rank, n, rank, budget).is_none() {
            return false;
        }
        let Some(next) = graph::ready_words(&sc.pending[..n]) else {
            return false;
        };
        if next >= n {
            return false;
        }
        sc.order[rank] = next as u16;
        sc.rank[next] = rank as u16;
        sc.pending[next] = u32::MAX;
        let mut w = 0usize;
        while w < words {
            let mut bits = sc.children[next][w];
            while bits != 0 {
                let idx = 64 * w + bits.trailing_zeros() as usize;
                if idx < n {
                    sc.pending[idx] = sc.pending[idx].wrapping_sub(1);
                }
                bits &= bits - 1;
            }
            w += 1;
        }
        rank += 1;
    }
    true
}

unsafe fn collect_topology(
    sc: &mut DynScratch,
    target_graph: *mut c_void,
    budget: usize,
    has_mc: bool,
    has_ms: bool,
) -> Option<(usize, u32)> {
    let mut n_raw: usize = 0;
    if unsafe { ffi::nodes(target_graph as usize as u64, null_mut(), &mut n_raw) } != 0
        || n_raw == 0
        || n_raw > budget
        || n_raw > DYN_MAX_NODES
    {
        return None;
    }
    let mut actual = n_raw;
    if unsafe {
        ffi::nodes(
            target_graph as usize as u64,
            sc.nodes.as_mut_ptr(),
            &mut actual,
        )
    } != 0
        || actual != n_raw
        || actual > DYN_MAX_NODES
    {
        return None;
    }
    let n = actual;
    sc.index.fill(0);
    let words = n.div_ceil(64).min(DYN_MAX_NODES / 64);
    let mut wcount: u32 = 0;
    let mut i = 0usize;
    while i < n {
        let handle = sc.nodes[i];
        let b = bucket_index(sc, handle) & (2 * DYN_MAX_NODES - 1);
        if handle == 0 || sc.index[b] != 0 {
            return None;
        }
        sc.index[b] = (i + 1) as u16;
        sc.children[i][..words].fill(0);
        let mut ty: c_int = -1;
        if unsafe { ffi::node_type(handle, &mut ty) } != 0 {
            return None;
        }
        let kind = graph::dyn_node_kind(ty, has_mc, has_ms);
        sc.node_kind[i] = kind;
        sc.in_deg[i] = 0;
        sc.par_cnt[i] = 0;
        sc.all_work_par[i] = 1;
        sc.end_node[i] = 0;
        if kind != 0 {
            wcount += 1;
        }
        i += 1;
    }
    if !(unsafe { collect_edges(sc, target_graph, n) }) || !topo_sort(sc, n, budget) {
        return None;
    }
    let mut i = 0usize;
    while i < n {
        if sc.node_kind[i] == 0 || sc.in_deg[i] == 0 || (sc.in_deg[i] as usize) > DYN_MAX_FANIN {
            sc.all_work_par[i] = 0;
        }
        i += 1;
    }
    Some((n, wcount))
}

fn assign_slots(sc: &mut DynScratch, n: usize) -> Option<(u32, u32)> {
    if n > DYN_MAX_NODES {
        return None;
    }
    let mut next_slot: u32 = 1;
    let mut i = 0usize;
    while i < n {
        if sc.node_kind[i] != 0 {
            sc.end_s[i] = next_slot as u16;
            next_slot = next_slot.wrapping_add(1);
        }
        i += 1;
    }
    let first_fresh = next_slot;
    let mut i = 0usize;
    while i < n {
        if sc.node_kind[i] != 0 {
            if sc.in_deg[i] == 0 {
                sc.start_n[i] = 1;
                sc.start_s[i][0] = 0;
            } else if sc.all_work_par[i] != 0 {
                let pc = (sc.par_cnt[i] as usize).min(DYN_MAX_FANIN);
                sc.start_n[i] = pc as u8;
                let mut k = 0usize;
                while k < pc {
                    let pidx = sc.par_idx[i][k] as usize;
                    if pidx >= DYN_MAX_NODES {
                        return None;
                    }
                    sc.start_s[i][k] = sc.end_s[pidx];
                    k += 1;
                }
            } else {
                sc.start_n[i] = 1;
                sc.start_s[i][0] = next_slot as u16;
                next_slot = next_slot.wrapping_add(1);
            }
        }
        i += 1;
    }
    if !graph::dyn_row_slots_valid(next_slot) {
        return None;
    }
    Some((first_fresh, next_slot))
}

pub(crate) unsafe fn enter_ctx_raw(
    ctx: *mut c_void,
    push: Option<PushCtxFn>,
    pop: Option<PopCtxFn>,
    pushed: &mut bool,
) -> bool {
    if ffi::dyn_current_context() == ctx {
        return true;
    }
    let ok = match (push, pop) {
        (Some(p), Some(_)) => unsafe { p(ctx) == 0 },
        _ => false,
    };
    *pushed = ok;
    ok
}

pub(crate) unsafe fn leave_ctx_raw(pop: Option<PopCtxFn>, pushed: bool) {
    if pushed {
        if let Some(p) = pop {
            let mut old: *mut c_void = null_mut();
            let _ = unsafe { p(&mut old) };
        }
    }
}

unsafe fn enter_ctx(fns: &DynDriverFns, ctx: *mut c_void, pushed: &mut bool) -> bool {
    unsafe { enter_ctx_raw(ctx, fns.push_context, fns.pop_context, pushed) }
}

unsafe fn leave_ctx(fns: &DynDriverFns, pushed: bool) {
    unsafe { leave_ctx_raw(fns.pop_context, pushed) }
}

unsafe fn probe_module(
    ds: &DynStamps,
    run: LaunchFn,
    wait: StreamSyncFn,
    probe: *mut c_void,
) -> Option<i64> {
    let mut probe_gpu = ds.gpu_done;
    let mut args: [*mut c_void; 1] = [(&raw mut probe_gpu).cast()];
    let t0 = ffi::timestamp();
    if unsafe {
        run(
            probe,
            1,
            1,
            1,
            1,
            1,
            1,
            0,
            null_mut(),
            args.as_mut_ptr(),
            null_mut(),
        )
    } != 0
        || unsafe { wait(null_mut()) } != 0
    {
        return None;
    }
    let t1 = ffi::timestamp();
    let gpu = unsafe { (*ds.done).load(Ordering::Acquire) };
    unsafe { (*ds.done).store(0, Ordering::Relaxed) };
    graph::dyn_probe_offset(t0, t1, gpu)
}

unsafe fn get_or_load_module(
    ds: &DynStamps,
    ctx: *mut c_void,
    fns: &DynDriverFns,
) -> Option<*const DynModuleSlot> {
    let clk = ffi::dyn_clock_fn();
    lock_modules();
    let mut free_slot: Option<&'static DynModuleSlot> = None;
    for slot in &DYN_MODULES {
        let d = unsafe { *slot.data.get() };
        if d.ctx == ctx && d.clock == clk && !slot.retired.load(Ordering::Acquire) {
            slot.refs.fetch_add(1, Ordering::AcqRel);
            unlock_modules();
            return Some(slot as *const DynModuleSlot);
        }
        if d.ctx.is_null() && slot.refs.load(Ordering::Acquire) == 0 {
            free_slot = Some(slot);
        }
    }
    let Some(slot) = free_slot else {
        unlock_modules();
        return None;
    };
    // Reserve the empty slot (`refs = 1`, `ctx = null`) while releasing `DYN_MOD_LOCK` across
    // CUDA driver calls so no concurrent caller reuses it; reset on failure.
    slot.refs.store(1, Ordering::Release);
    slot.retired.store(false, Ordering::Release);
    unlock_modules();

    let loaded = if ffi::dyn_capturing(null_mut()) {
        None
    } else {
        unsafe { load_dyn_module_inner(ds, ctx, clk, fns) }
    };
    lock_modules();
    match loaded {
        Some(data) => {
            unsafe { *slot.data.get() = data };
            unlock_modules();
            Some(slot as *const DynModuleSlot)
        }
        None => {
            unsafe { *slot.data.get() = DynModuleData::empty() };
            slot.refs.store(0, Ordering::Release);
            unlock_modules();
            None
        }
    }
}

unsafe fn load_dyn_module_inner(
    ds: &DynStamps,
    ctx: *mut c_void,
    clk: *const c_void,
    fns: &DynDriverFns,
) -> Option<DynModuleData> {
    let load: ModLoadFn = unsafe { load_fn(&SYM_MOD_LOAD, c"cuModuleLoadData")? };
    let get: ModGetFn = unsafe { load_fn(&SYM_MOD_GET, c"cuModuleGetFunction")? };
    let run: LaunchFn = unsafe { load_fn(&SYM_LAUNCH, c"cuLaunchKernel")? };
    let wait: StreamSyncFn = unsafe { load_fn(&SYM_STREAM_SYNC, c"cuStreamSynchronize")? };

    let mut module: *mut c_void = null_mut();
    if unsafe { load(&mut module, DYN_STAMP_PTX.as_ptr().cast()) } != 0 {
        return None;
    }
    let mut begin: *mut c_void = null_mut();
    let mut mark: *mut c_void = null_mut();
    let mut end: *mut c_void = null_mut();
    let mut probe: *mut c_void = null_mut();
    if unsafe {
        get(&mut begin, module, c"rupti_dyn_begin".as_ptr()) != 0
            || get(&mut mark, module, c"rupti_dyn_mark".as_ptr()) != 0
            || get(&mut end, module, c"rupti_dyn_end".as_ptr()) != 0
            || get(&mut probe, module, c"rupti_dyn_probe".as_ptr()) != 0
    } {
        let _ = unsafe { (fns.unload_module)(module) };
        return None;
    }
    let offset = if ds.hw_ring_idx < 0 {
        let Some(cal) = (unsafe { probe_module(ds, run, wait, probe) }) else {
            let _ = unsafe { (fns.unload_module)(module) };
            return None;
        };
        cal
    } else {
        0
    };
    Some(DynModuleData {
        ctx,
        module,
        begin,
        mark,
        end,
        offset,
        clock: clk,
    })
}

unsafe fn add_marker_node(
    sc: &mut DynScratch,
    graph_h: *mut c_void,
    ds: &DynStamps,
    fn_ptr: *mut c_void,
    mut slot: u32,
    deps: *const u64,
    n_deps: usize,
) -> Option<u64> {
    let inj_idx = sc.n_injected as usize;
    if inj_idx >= DYN_MAX_INJECTED {
        return None;
    }
    let add: AddKernelNodeFn = unsafe { load_fn(&SYM_ADD_KNODE, c"cuGraphAddKernelNode")? };
    let mut gpu = ds.gpu;
    let mut rs = ds.row_slots;
    let mut gpu_done = ds.gpu_done;
    let mut args: [*mut c_void; 4] = [
        (&raw mut gpu).cast(),
        (&raw mut rs).cast(),
        (&raw mut slot).cast(),
        (&raw mut gpu_done).cast(),
    ];
    let kp = KernelParams {
        function: fn_ptr,
        grid: [1, 1, 1],
        block: [1, 1, 1],
        shared: 0,
        args: args.as_mut_ptr(),
        extra: null_mut(),
    };
    let mut out_ptr: *mut c_void = null_mut();
    if unsafe {
        add(
            &mut out_ptr,
            graph_h,
            deps.cast::<*mut c_void>(),
            n_deps,
            &kp,
        )
    } != 0
    {
        return None;
    }
    let handle = out_ptr as usize as u64;
    sc.injected[inj_idx] = handle;
    sc.n_injected = (inj_idx + 1) as u32;
    Some(handle)
}

unsafe fn child_work(mut child: *mut c_void, parent: u64) -> Work {
    let mut w = Work {
        kind: 10,
        name: c"<child graph>".as_ptr() as usize,
        node: parent,
        graph: ffi::uid(child),
        ..ZERO_WORK
    };
    let mut depth = 0u32;
    while !child.is_null() && depth < 64 {
        let mut leaf: u64 = 0;
        let mut ty: c_int = 0;
        let mut n: usize = 0;
        if unsafe {
            ffi::nodes(child as usize as u64, null_mut(), &mut n) != 0
                || n != 1
                || ffi::nodes(child as usize as u64, &mut leaf, &mut n) != 0
                || n != 1
                || ffi::node_type(leaf, &mut ty) != 0
        } {
            break;
        }
        if ty == 4 {
            child = ffi::dyn_graph_child(leaf);
            depth += 1;
            continue;
        }
        let get: Option<GetKernelParamsFn> =
            unsafe { load_fn(&SYM_GET_KP, c"cuGraphKernelNodeGetParams") };
        let mut kp = KernelParams {
            function: null_mut(),
            grid: [0; 3],
            block: [0; 3],
            shared: 0,
            args: null_mut(),
            extra: null_mut(),
        };
        if ty == 0 {
            if let Some(get_fn) = get {
                if unsafe { get_fn(leaf as usize as *mut c_void, &mut kp) } == 0 {
                    w = Work {
                        kind: 10,
                        grid: kp.grid,
                        block: kp.block,
                        dynamic: kp.shared,
                        name: ffi::dyn_kernel_name(kp.function) as usize,
                        node: leaf,
                        graph: ffi::uid(child),
                        stream: ffi::dyn_capture_stream(child, leaf),
                        ..ZERO_WORK
                    };
                }
            }
        }
        break;
    }
    w
}

unsafe fn fill_work(sc: &DynScratch, i: usize, sfns: &DynSpliceFns) -> Option<Work> {
    if i >= DYN_MAX_NODES {
        return None;
    }
    let handle = sc.nodes[i];
    match sc.node_kind[i] {
        4 => Some(unsafe { child_work(ffi::dyn_graph_child(handle), handle) }),
        1 => {
            let mut kp = KernelParams {
                function: null_mut(),
                grid: [0; 3],
                block: [0; 3],
                shared: 0,
                args: null_mut(),
                extra: null_mut(),
            };
            if unsafe { (sfns.get_kp)(handle as usize as *mut c_void, &mut kp) } != 0 {
                return None;
            }
            Some(Work {
                kind: 10,
                grid: kp.grid,
                block: kp.block,
                dynamic: kp.shared,
                node: handle,
                name: ffi::dyn_kernel_name(kp.function) as usize,
                ..ZERO_WORK
            })
        }
        2 => {
            let get_mc = sfns.get_mc?;
            let mut mc: DynMemcpy3D = unsafe { core::mem::zeroed() };
            if unsafe { get_mc(handle as usize as *mut c_void, &mut mc) } != 0 {
                return None;
            }
            Some(Work {
                kind: 1,
                node: handle,
                detail: activity::copy_detail(graph::dyn_memcpy_dir(mc.src_type, mc.dst_type)),
                bytes: graph::dyn_memcpy_bytes(
                    mc.width_in_bytes as u64,
                    mc.height as u64,
                    mc.depth as u64,
                ),
                ..ZERO_WORK
            })
        }
        _ => {
            let get_ms = sfns.get_ms?;
            let mut ms: DynMemsetParams = unsafe { core::mem::zeroed() };
            if unsafe { get_ms(handle as usize as *mut c_void, &mut ms) } != 0 {
                return None;
            }
            Some(Work {
                kind: 2,
                node: handle,
                detail: ms.value,
                bytes: graph::dyn_memset_bytes(ms.element_size, ms.width as u64, ms.height as u64),
                ..ZERO_WORK
            })
        }
    }
}

fn find_stamps_slot(ds: *mut DynStamps) -> Option<&'static SyncStampsSlot> {
    let mut c = 0usize;
    while c < GRAPH_CHUNKS {
        let base = dyn_stamps_chunk_get(c);
        if !base.is_null() {
            let mut o = 0usize;
            while o < GRAPH_CHUNK {
                let slot = unsafe { &*base.add(o) };
                if core::ptr::eq(slot.inner.get(), ds) {
                    return Some(slot);
                }
                o += 1;
            }
        }
        c += 1;
    }
    None
}

unsafe fn release_module_ref(m_ptr: *const DynModuleSlot, fns: &DynDriverFns, can_unload: bool) {
    if m_ptr.is_null() {
        return;
    }
    lock_modules();
    let m = unsafe { &*m_ptr };
    if m.refs.load(Ordering::Acquire) == 0 {
        unlock_modules();
        return;
    }
    let prev = m.refs.fetch_sub(1, Ordering::AcqRel);
    let mod_h = if can_unload && prev == 1 && m.retired.load(Ordering::Acquire) {
        let h = unsafe { (*m.data.get()).module };
        unsafe { *m.data.get() = DynModuleData::empty() };
        m.retired.store(false, Ordering::Release);
        h
    } else {
        null_mut()
    };
    unlock_modules();
    if !mod_h.is_null() {
        let _ = unsafe { (fns.unload_module)(mod_h) };
    }
}

// Each ready bank can outlive a scoped drain. Keep its copied timestamps and
// one delivery bit per node together in the anonymous mapping.
fn row_words(slots: u32, nodes: u32) -> usize {
    slots as usize + (nodes as usize).div_ceil(64)
}

unsafe fn release_stamps_slot(ds_ptr: *mut DynStamps) {
    let d = unsafe { &mut *ds_ptr };
    if !d.kernels.is_null() {
        let bytes = (d.kcount as usize) * size_of::<DynKernel>()
            + DYN_BANKS * row_words(d.row_slots, d.kcount) * size_of::<u64>();
        unsafe { ffi::munmap_anon(d.kernels.cast(), bytes) };
    }
    *d = DynStamps::empty();
    if let Some(slot) = find_stamps_slot(ds_ptr) {
        slot.in_use.store(false, Ordering::Release);
    }
}

unsafe fn free_partial(ds: *mut DynStamps, fns: &DynDriverFns) {
    let (gpu, done, m_ptr) = {
        let d = unsafe { &*ds };
        (d.gpu, d.done, d.module)
    };
    if gpu != 0 {
        let _ = unsafe { (fns.free_device)(gpu) };
    }
    if !done.is_null() {
        let _ = unsafe { (fns.free_host)(done.cast()) };
    }
    unsafe { release_module_ref(m_ptr, fns, true) };
    unsafe { release_stamps_slot(ds) };
}

fn claim_stamps_slot() -> Option<*mut DynStamps> {
    let mut i = 0usize;
    while i < DYN_STAMP_CAP {
        let (chunk, off) = graph::graph_chunk_coords(i)?;
        let base = dyn_stamps_chunk_ensure(chunk);
        if base.is_null() {
            return None;
        }
        let slot = unsafe { &*base.add(off) };
        if !slot.in_use.swap(true, Ordering::AcqRel) {
            return Some(slot.inner.get());
        }
        i += 1;
    }
    None
}

struct DynAllocSpec {
    graph_h: *mut c_void,
    ctx: *mut c_void,
    hw_ring_idx: c_int,
    n: usize,
    wcount: u32,
    row_slots: u32,
}

unsafe fn alloc_stamps(
    sc: &DynScratch,
    spec: &DynAllocSpec,
    fns: &DynDriverFns,
    sfns: &DynSpliceFns,
) -> Option<*mut DynStamps> {
    let ds_ptr = claim_stamps_slot()?;
    let ds = unsafe { &mut *ds_ptr };
    *ds = DynStamps::empty();
    ds.row_slots = spec.row_slots;
    ds.kcount = spec.wcount;
    ds.hw_ring_idx = spec.hw_ring_idx;

    let km_bytes = (spec.wcount as usize) * size_of::<DynKernel>()
        + DYN_BANKS * row_words(spec.row_slots, spec.wcount) * size_of::<u64>();
    let km = ffi::mmap_anon(km_bytes);
    if km.is_null() {
        unsafe { free_partial(ds_ptr, fns) };
        return None;
    }
    ds.kernels = km.cast::<DynKernel>();
    ds.raw = unsafe { ds.kernels.add(spec.wcount as usize).cast::<u64>() };

    if spec.n > DYN_MAX_NODES {
        unsafe { free_partial(ds_ptr, fns) };
        return None;
    }
    let mut ki = 0usize;
    let mut rank = 0usize;
    while rank < spec.n {
        let i = sc.order[rank] as usize;
        if i >= DYN_MAX_NODES {
            unsafe { free_partial(ds_ptr, fns) };
            return None;
        }
        if sc.node_kind[i] != 0 {
            let Some(mut w) = (unsafe { fill_work(sc, i, sfns) }) else {
                unsafe { free_partial(ds_ptr, fns) };
                return None;
            };
            if w.stream == 0 {
                w.stream = ffi::dyn_capture_stream(spec.graph_h, sc.nodes[i]);
            }
            if w.graph == 0 {
                w.graph = ffi::uid(spec.graph_h);
            }
            let n_start = (sc.start_n[i] as usize).min(DYN_MAX_FANIN);
            let mut dk = DynKernel {
                work: w,
                source: sc.nodes[i],
                start_slots: [0; DYN_MAX_FANIN],
                end_slot: sc.end_s[i],
                n_start: n_start as u8,
            };
            let mut m = 0usize;
            while m < n_start {
                dk.start_slots[m] = sc.start_s[i][m];
                m += 1;
            }
            if ki >= spec.wcount as usize {
                unsafe { free_partial(ds_ptr, fns) };
                return None;
            }
            unsafe { *ds.kernels.add(ki) = dk };
            ki += 1;
        }
        rank += 1;
    }

    let mut done_raw: *mut c_void = null_mut();
    if unsafe { (sfns.pin)(&mut done_raw, DYN_BANKS * size_of::<u64>(), 2) } != 0
        || done_raw.is_null()
    {
        unsafe { free_partial(ds_ptr, fns) };
        return None;
    }
    ds.done = done_raw.cast::<AtomicU64>();
    unsafe { core::ptr::write_bytes(done_raw.cast::<u8>(), 0, DYN_BANKS * size_of::<u64>()) };

    let dev_bytes = size_of::<u64>() + DYN_BANKS * (ds.row_slots as usize) * size_of::<u64>();
    if unsafe {
        (sfns.gpu_ptr)(&mut ds.gpu_done, done_raw, 0) != 0
            || (fns.alloc_device)(&mut ds.gpu, dev_bytes) != 0
            || (fns.zero_device)(ds.gpu, 0, dev_bytes) != 0
    } {
        unsafe { free_partial(ds_ptr, fns) };
        return None;
    }
    let Some(mod_slot) = (unsafe { get_or_load_module(ds, spec.ctx, fns) }) else {
        unsafe { free_partial(ds_ptr, fns) };
        return None;
    };
    ds.module = mod_slot;
    Some(ds_ptr)
}

unsafe fn wire_start_markers(
    sc: &mut DynScratch,
    target_graph: *mut c_void,
    ds: &DynStamps,
    mdata: &DynModuleData,
    n: usize,
    first_fresh_start: u32,
) -> bool {
    if n > DYN_MAX_NODES {
        return false;
    }
    let Some(begin_node) =
        (unsafe { add_marker_node(sc, target_graph, ds, mdata.begin, 0, null(), 0) })
    else {
        return false;
    };
    let mut i = 0usize;
    while i < n {
        if sc.in_deg[i] == 0 {
            let dst = sc.nodes[i];
            if unsafe { ffi::dyn_link_nodes(target_graph as usize as u64, &begin_node, &dst, 1) }
                != 0
            {
                return false;
            }
        }
        i += 1;
    }
    let mut i = 0usize;
    while i < n {
        if sc.node_kind[i] != 0
            && sc.start_n[i] == 1
            && (sc.start_s[i][0] as u32) >= first_fresh_start
        {
            let mut nd = 0usize;
            let mut j = 0usize;
            while j < n {
                if (sc.children[j][i >> 6] & (1u64 << (i & 63))) != 0 && nd < DYN_MAX_NODES {
                    sc.dep_buf[nd] = sc.nodes[j];
                    nd += 1;
                }
                j += 1;
            }
            let dep_ptr = sc.dep_buf.as_ptr();
            let slot_id = sc.start_s[i][0] as u32;
            let Some(mnode) = (unsafe {
                add_marker_node(sc, target_graph, ds, mdata.mark, slot_id, dep_ptr, nd)
            }) else {
                return false;
            };
            let dst = sc.nodes[i];
            if unsafe { ffi::dyn_link_nodes(target_graph as usize as u64, &mnode, &dst, 1) } != 0 {
                return false;
            }
        }
        i += 1;
    }
    true
}

unsafe fn add_end_markers(
    sc: &mut DynScratch,
    target_graph: *mut c_void,
    ds: &DynStamps,
    mdata: &DynModuleData,
    n: usize,
) -> Option<(bool, usize)> {
    if n > DYN_MAX_NODES {
        return None;
    }
    sc.has_end_child[..n].fill(0);
    let mut i = 0usize;
    while i < n {
        if sc.all_work_par[i] != 0 {
            let pc = (sc.par_cnt[i] as usize).min(DYN_MAX_FANIN);
            let mut k = 0usize;
            while k < pc {
                let pidx = sc.par_idx[i][k] as usize;
                if pidx < DYN_MAX_NODES {
                    sc.has_end_child[pidx] = 1;
                }
                k += 1;
            }
        }
        i += 1;
    }
    let mut total_leaves = 0usize;
    let mut i = 0usize;
    while i < n {
        if sc.node_kind[i] != 0 && sc.has_end_child[i] == 0 {
            total_leaves += 1;
        }
        i += 1;
    }
    let fused_end = total_leaves == 1;
    let mut n_sinks = 0usize;
    let mut i = 0usize;
    while i < n {
        if sc.node_kind[i] != 0 {
            let kdep = sc.nodes[i];
            let fn_ptr = if fused_end && sc.has_end_child[i] == 0 {
                mdata.end
            } else {
                mdata.mark
            };
            let slot_id = sc.end_s[i] as u32;
            let enode =
                unsafe { add_marker_node(sc, target_graph, ds, fn_ptr, slot_id, &kdep, 1) }?;
            sc.end_node[i] = enode;
            if !fused_end && sc.has_end_child[i] == 0 && n_sinks < DYN_MAX_NODES {
                sc.sink_buf[n_sinks] = enode;
                n_sinks += 1;
            }
        }
        i += 1;
    }
    Some((fused_end, n_sinks))
}

unsafe fn link_end_bridges(sc: &DynScratch, target_graph: *mut c_void, n: usize) -> bool {
    if n > DYN_MAX_NODES {
        return false;
    }
    let mut i = 0usize;
    while i < n {
        if sc.all_work_par[i] != 0 && sc.end_node[i] != 0 {
            let pc = (sc.par_cnt[i] as usize).min(DYN_MAX_FANIN);
            let mut k = 0usize;
            while k < pc {
                let pidx = sc.par_idx[i][k] as usize;
                if pidx >= n {
                    return false;
                }
                let p_end = sc.end_node[pidx];
                if p_end == 0
                    || graph::bridge(sc.rank[pidx] as usize, sc.rank[i] as usize, n, true, true)
                        .is_none()
                {
                    return false;
                }
                let target = if sc.node_kind[pidx] >= 2 && sc.node_kind[i] == 1 {
                    sc.nodes[i]
                } else {
                    sc.end_node[i]
                };
                if unsafe { ffi::dyn_link_nodes(target_graph as usize as u64, &p_end, &target, 1) }
                    != 0
                {
                    return false;
                }
                k += 1;
            }
        }
        i += 1;
    }
    true
}

unsafe fn wire_end_markers(
    sc: &mut DynScratch,
    target_graph: *mut c_void,
    ds: &DynStamps,
    mdata: &DynModuleData,
    n: usize,
) -> bool {
    let Some((fused_end, n_sinks)) = (unsafe { add_end_markers(sc, target_graph, ds, mdata, n) })
    else {
        return false;
    };
    if !(unsafe { link_end_bridges(sc, target_graph, n) }) {
        return false;
    }
    if !fused_end {
        let sink_ptr = sc.sink_buf.as_ptr();
        if unsafe {
            add_marker_node(
                sc,
                target_graph,
                ds,
                mdata.end,
                ds.row_slots,
                sink_ptr,
                n_sinks,
            )
        }
        .is_none()
        {
            return false;
        }
    }
    true
}

unsafe fn forget_bank(ds: &mut DynStamps, bank: usize) {
    let bank = bank & (DYN_BANKS - 1);
    DynStamps::bank_clear_cached(&mut ds.cached, bank);
    let h = ds.history[bank];
    if !h.is_null() {
        unsafe { ffi::munmap_anon(h.cast(), (ds.kcount as usize) * size_of::<Work>()) };
        ds.history[bank] = null_mut();
    }
}

unsafe fn copy_bank(ds: &DynStamps, bank: usize, raw: *mut u64, copy: CopyDtoHFn) -> bool {
    let Some(off) = hw_stamp::graph_stamp_offset(bank, 0, ds.row_slots as usize) else {
        return false;
    };
    let src = ds.gpu + ((1 + off) * size_of::<u64>()) as u64;
    let bytes = ds.row_slots as usize * size_of::<u64>();
    (unsafe { copy(raw.cast(), src, bytes) }) == 0
}

// Return true once the bank can retire. Resolve the same snapshot, context
// and stream for selection and emission, including the launch-stream fallback.
unsafe fn emit_bank_records(
    ds: &mut DynStamps,
    bank: usize,
    mod_offset: i64,
    filter: (u32, u32),
    copy: Option<CopyDtoHFn>,
) -> bool {
    let bank = bank & (DYN_BANKS - 1);
    let launch = &ds.work[bank];
    let lmask = ds.launch_mask[bank];
    if lmask == 0 {
        return true;
    }
    let hist = ds.history[bank];
    let raw = unsafe { ds.raw.add(bank * row_words(ds.row_slots, ds.kcount)) };
    let delivered = unsafe { raw.add(ds.row_slots as usize) };
    let mut retained = false;
    for k in 0..ds.kcount as usize {
        let word = unsafe { delivered.add(k / 64) };
        let bit = 1u64 << (k % 64);
        if DynStamps::bank_is_cached(&ds.cached, bank) && unsafe { *word } & bit != 0 {
            continue;
        }
        let dk = unsafe { &*ds.kernels.add(k) };
        let mut w = if hist.is_null() {
            dk.work
        } else {
            unsafe { *hist.add(k) }
        };
        let orig_kind = w.kind;
        if !graph::dyn_kind_enabled(orig_kind, launch.kind, lmask) {
            continue;
        }
        let strm = if w.stream != 0 {
            w.stream
        } else {
            launch.stream
        };
        if !crate::buffers::selected(filter, (launch.context, strm)) {
            retained = true;
            continue;
        }
        if !DynStamps::bank_is_cached(&ds.cached, bank) {
            if !copy.is_some_and(|f| unsafe { copy_bank(ds, bank, raw, f) }) {
                // A scoped request cannot retire a shared row on copy failure.
                if filter != (0, 0) {
                    return false;
                }
                ffi::dyn_lost_graph();
                return true;
            }
            unsafe { delivered.write_bytes(0, (ds.kcount as usize).div_ceil(64)) };
            DynStamps::bank_set_cached(&mut ds.cached, bank);
        }
        unsafe { *word |= bit };
        let mut s_raw: u64 = 0;
        let n_start = (dk.n_start as usize).min(DYN_MAX_FANIN);
        let mut m = 0usize;
        while m < n_start {
            let v = unsafe { *raw.add(dk.start_slots[m] as usize) };
            if v > s_raw {
                s_raw = v;
            }
            m += 1;
        }
        let e_raw = unsafe { *raw.add(dk.end_slot as usize) };
        let saved_graph = w.graph;
        graph_work_rs(&mut w, launch, launch.id, strm);
        if saved_graph != 0 {
            w.graph = saved_graph;
        }
        if orig_kind == 1 || orig_kind == 2 {
            w.kind = orig_kind;
        }
        if ds.hw_ring_idx >= 0 {
            if !(unsafe { timing::hw_emit_raw_rs(ds.hw_ring_idx as usize, s_raw, e_raw, &w) }) {
                ffi::dyn_lost_graph();
            }
        } else if let Some((sa, ea)) = graph::dyn_resolve_timestamps(s_raw, e_raw, mod_offset) {
            emit_work_rs(&w, sa, ea, 0);
        }
    }
    !retained
}

unsafe fn strip_injected_sc(sc: &mut DynScratch) {
    if let Some(destroy_n) =
        unsafe { load_fn::<DestroyNodeFn>(&SYM_DESTROY_NODE, c"cuGraphDestroyNode") }
    {
        let mut i = (sc.n_injected as usize).min(DYN_MAX_INJECTED);
        while i > 0 {
            i -= 1;
            let _ = unsafe { destroy_n(sc.injected[i] as usize as *mut c_void) };
        }
    }
    sc.n_injected = 0;
}

pub(crate) unsafe fn dyn_strip_injected() {
    let sc = unsafe { &mut *DYN_SCRATCH.0.get() };
    unsafe { strip_injected_sc(sc) };
}

pub(crate) unsafe fn dyn_order_nodes(graph_h: *mut c_void, list: *mut u64, n: usize) -> bool {
    if graph_h.is_null() || list.is_null() {
        return false;
    }
    let sc = unsafe { &mut *DYN_SCRATCH.0.get() };
    let Some((count, _)) = (unsafe { collect_topology(sc, graph_h, n, true, true) }) else {
        return false;
    };
    if count != n || n > DYN_MAX_NODES {
        return false;
    }
    let mut i = 0usize;
    while i < n {
        let idx = sc.order[i] as usize;
        if idx >= DYN_MAX_NODES {
            return false;
        }
        unsafe { *list.add(i) = sc.nodes[idx] };
        i += 1;
    }
    true
}

pub(crate) unsafe fn dyn_splice_graph(
    target_graph: *mut c_void,
    ctx: *mut c_void,
    hw_ring_idx: c_int,
    budget: usize,
) -> *mut DynStamps {
    let sc = unsafe { &mut *DYN_SCRATCH.0.get() };
    sc.n_injected = 0;
    if target_graph.is_null() || ctx.is_null() || budget == 0 {
        return null_mut();
    }
    let Some(fns) = (unsafe { load_driver_fns() }) else {
        return null_mut();
    };
    let Some(sfns) = (unsafe { load_splice_fns() }) else {
        return null_mut();
    };
    let Some((n, wcount)) = (unsafe {
        collect_topology(
            sc,
            target_graph,
            budget,
            sfns.get_mc.is_some(),
            sfns.get_ms.is_some(),
        )
    }) else {
        return null_mut();
    };
    if wcount == 0 {
        return null_mut();
    }
    let Some((first_fresh, row_slots)) = assign_slots(sc, n) else {
        return null_mut();
    };
    let spec = DynAllocSpec {
        graph_h: target_graph,
        ctx,
        hw_ring_idx,
        n,
        wcount,
        row_slots,
    };
    let Some(ds_ptr) = (unsafe { alloc_stamps(sc, &spec, &fns, &sfns) }) else {
        return null_mut();
    };
    let ds = unsafe { &*ds_ptr };
    let mdata = unsafe { *(*ds.module).data.get() };
    let wired = unsafe {
        wire_start_markers(sc, target_graph, ds, &mdata, n, first_fresh)
            && wire_end_markers(sc, target_graph, ds, &mdata, n)
    };
    if !wired {
        unsafe { strip_injected_sc(sc) };
        unsafe { free_partial(ds_ptr, &fns) };
        return null_mut();
    }
    ds_ptr
}

pub(crate) unsafe fn dyn_drain(ds_ptr: *mut DynStamps) {
    unsafe { drain_selected(ds_ptr, (0, 0)) };
}

unsafe fn drain_selected(ds_ptr: *mut DynStamps, filter: (u32, u32)) {
    if ds_ptr.is_null() {
        return;
    }
    let ds = unsafe { &mut *ds_ptr };
    let expected = ds
        .ring
        .submitted
        .wrapping_sub(ds.ring.pending)
        .wrapping_add(1);
    let mut count = 0u64;
    while count < ds.ring.pending {
        let bank = (ds.ring.head.wrapping_add(count) as usize) & (DYN_BANKS - 1);
        let done_val = unsafe { (*ds.done.add(bank)).load(Ordering::Acquire) };
        if done_val != expected.wrapping_add(count) {
            break;
        }
        count += 1;
    }
    if count == 0 {
        return;
    }
    let Some(fns) = (unsafe { load_driver_fns() }) else {
        return;
    };
    let mdata = unsafe { *(*ds.module).data.get() };
    let mut pushed = false;
    let entered = unsafe { enter_ctx(&fns, mdata.ctx, &mut pushed) };
    let head = ds.ring.head;
    for j in 0..count {
        let bank = (head.wrapping_add(j) as usize) & (DYN_BANKS - 1);
        if !unsafe {
            emit_bank_records(
                ds,
                bank,
                mdata.offset,
                filter,
                entered.then_some(fns.copy_stamps),
            )
        } {
            continue;
        }
        unsafe { forget_bank(ds, bank) };
        ds.launch_mask[bank] = 0;
        // The head and bank are both physical indices, including 255 -> 0.
        if ds.ring.head as usize == bank {
            timing::stamp_shift_rs(&mut ds.ring, false);
        }
    }
    if entered {
        unsafe { leave_ctx(&fns, pushed) };
    }
}

pub(crate) unsafe fn dyn_begin_launch(ds_ptr: *mut DynStamps, wrap_in_alloc: bool) {
    if ds_ptr.is_null() {
        return;
    }
    let ds = unsafe { &*ds_ptr };
    if ds.ring.pending == DYN_BANKS as u64 {
        if wrap_in_alloc {
            let prev = ffi::etbl_set_in_alloc(true);
            unsafe { dyn_drain(ds_ptr) };
            let _ = ffi::etbl_set_in_alloc(prev);
        } else {
            unsafe { dyn_drain(ds_ptr) };
        }
    }
}

pub(crate) unsafe fn dyn_end_launch(
    ds_ptr: *mut DynStamps,
    launch_work: *const Work,
    mask: u64,
) -> u32 {
    if ds_ptr.is_null() || launch_work.is_null() {
        return 0;
    }
    let ds = unsafe { &mut *ds_ptr };
    let mut drops: u32 = 0;
    if ds.ring.pending == DYN_BANKS as u64 {
        drops += 1;
    }
    let bidx = (ds.ring.submitted as usize) & (DYN_BANKS - 1);
    unsafe { forget_bank(ds, bidx) };
    ds.work[bidx] = unsafe { *launch_work };
    ds.launch_mask[bidx] = mask;
    let mclock = unsafe { (*(*ds.module).data.get()).clock };
    if mclock != ffi::dyn_clock_fn() {
        ds.work[bidx].kind = 0;
        ds.launch_mask[bidx] = 0;
        drops += 1;
    }
    timing::stamp_shift_rs(&mut ds.ring, true);
    drops
}

pub(crate) unsafe fn dyn_poll(ds_ptr: *mut DynStamps, release: bool, filter: (u32, u32)) {
    if ds_ptr.is_null() {
        return;
    }
    unsafe { drain_selected(ds_ptr, filter) };
    if release {
        let ds = unsafe { &mut *ds_ptr };
        ffi::dyn_count_drops(ds.launch_mask.iter().filter(|&&mask| mask != 0).count());
        while ds.ring.pending != 0 {
            let bank = (ds.ring.head as usize) & (DYN_BANKS - 1);
            unsafe { forget_bank(ds, bank) };
            ds.launch_mask[bank] = 0;
            timing::stamp_shift_rs(&mut ds.ring, false);
        }
    }
}

pub(crate) unsafe fn dyn_hw_ring_idx(ds_ptr: *const DynStamps) -> c_int {
    if ds_ptr.is_null() {
        -1
    } else {
        unsafe { (*ds_ptr).hw_ring_idx }
    }
}

unsafe fn clear_stamps_banks(ds_ptr: *mut DynStamps) -> (u64, *mut AtomicU64) {
    let ds = unsafe { &mut *ds_ptr };
    ffi::dyn_count_drops(ds.launch_mask.iter().filter(|&&mask| mask != 0).count());
    let mut i = 0usize;
    while i < DYN_BANKS {
        unsafe { forget_bank(ds, i) };
        i += 1;
    }
    (ds.gpu, ds.done)
}

pub(crate) unsafe fn dyn_release(ds_ptr: *mut DynStamps, dead: bool) {
    if ds_ptr.is_null() {
        return;
    }
    let (m_ptr, has_pending) = {
        let ds = unsafe { &*ds_ptr };
        (ds.module, ds.ring.pending != 0)
    };
    let fns = unsafe { load_driver_fns() };
    let mdata = if m_ptr.is_null() {
        DynModuleData::empty()
    } else {
        unsafe { *(*m_ptr).data.get() }
    };
    if let Some(ref f) = fns {
        let mut pushed = false;
        if !dead && !mdata.ctx.is_null() && unsafe { enter_ctx(f, mdata.ctx, &mut pushed) } {
            if has_pending {
                let _ = unsafe { (f.sync_context)() };
                unsafe { dyn_drain(ds_ptr) };
            }
            let (gpu, done) = unsafe { clear_stamps_banks(ds_ptr) };
            if gpu != 0 {
                let _ = unsafe { (f.free_device)(gpu) };
            }
            if !done.is_null() {
                let _ = unsafe { (f.free_host)(done.cast()) };
            }
            unsafe { release_module_ref(m_ptr, f, true) };
            unsafe { leave_ctx(f, pushed) };
        } else {
            let (_gpu, done) = unsafe { clear_stamps_banks(ds_ptr) };
            if !done.is_null() {
                let _ = unsafe { (f.free_host)(done.cast()) };
            }
            unsafe { release_module_ref(m_ptr, f, false) };
        }
    } else {
        let _ = unsafe { clear_stamps_banks(ds_ptr) };
    }
    unsafe { release_stamps_slot(ds_ptr) };
}

pub(crate) unsafe fn dyn_retire_modules() {
    let Some(fns) = (unsafe { load_driver_fns() }) else {
        return;
    };
    let mut i = 0usize;
    while i < DYN_MODULE_CAP {
        lock_modules();
        let slot = &DYN_MODULES[i];
        let d = unsafe { *slot.data.get() };
        if d.ctx.is_null() {
            unlock_modules();
            i += 1;
            continue;
        }
        slot.retired.store(true, Ordering::Release);
        let can_unload = slot.refs.load(Ordering::Acquire) == 0;
        let mod_h = if can_unload {
            unsafe { *slot.data.get() = DynModuleData::empty() };
            slot.retired.store(false, Ordering::Release);
            d.module
        } else {
            null_mut()
        };
        unlock_modules();
        if !mod_h.is_null() {
            let mut pushed = false;
            if unsafe { enter_ctx(&fns, d.ctx, &mut pushed) } {
                let _ = unsafe { (fns.unload_module)(mod_h) };
                unsafe { leave_ctx(&fns, pushed) };
            }
        }
        i += 1;
    }
}

pub(crate) unsafe fn dyn_update_node(
    ds_ptr: *mut DynStamps,
    cbid: u32,
    node: u64,
    params: *const c_void,
) {
    if ds_ptr.is_null() || params.is_null() {
        return;
    }
    let ds = unsafe { &mut *ds_ptr };
    let mut i = 0u64;
    while i < ds.ring.pending {
        let b = ((ds.ring.head.wrapping_add(i)) as usize) & (DYN_BANKS - 1);
        if ds.history[b].is_null() && ds.launch_mask[b] != 0 {
            let old = ffi::mmap_anon((ds.kcount as usize) * size_of::<Work>()).cast::<Work>();
            if old.is_null() {
                ds.launch_mask[b] = 0;
                ffi::dyn_lost_graph();
            } else {
                let mut k = 0usize;
                while k < ds.kcount as usize {
                    unsafe { *old.add(k) = (*ds.kernels.add(k)).work };
                    k += 1;
                }
                ds.history[b] = old;
            }
        }
        i += 1;
    }
    let mut k = 0usize;
    while k < ds.kcount as usize {
        let dk = unsafe { &mut *ds.kernels.add(k) };
        if dk.work.node == node || dk.source == node {
            match cbid {
                586 => dk.work = unsafe { child_work(params.cast_mut(), node) },
                538 | 692 => {
                    let kp = unsafe { &*params.cast::<KernelParams>() };
                    dk.work.grid = kp.grid;
                    dk.work.block = kp.block;
                    dk.work.dynamic = kp.shared;
                    dk.work.name = ffi::dyn_kernel_name(kp.function) as usize;
                }
                562 => {
                    let mc = unsafe { &*params.cast::<DynMemcpy3D>() };
                    dk.work.detail =
                        activity::copy_detail(graph::dyn_memcpy_dir(mc.src_type, mc.dst_type));
                    dk.work.bytes = graph::dyn_memcpy_bytes(
                        mc.width_in_bytes as u64,
                        mc.height as u64,
                        mc.depth as u64,
                    );
                }
                563 => {
                    let ms = unsafe { &*params.cast::<DynMemsetParams>() };
                    dk.work.detail = ms.value;
                    dk.work.bytes =
                        graph::dyn_memset_bytes(ms.element_size, ms.width as u64, ms.height as u64);
                }
                _ => {}
            }
            break;
        }
        k += 1;
    }
}
