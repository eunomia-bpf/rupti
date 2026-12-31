//! Fixed 64-slot PTX shadow-marker backend for compact CUDA Graphs (<= 32 nodes).
//!
//! GPU stamps stay in device memory when `cuMemAlloc_v2` / `cuMemcpyDtoH_v2` are
//! available, or fall back to pinned zero-copy host memory on minimal drivers;
//! only completion generations cross PCIe during polling.

use core::cell::UnsafeCell;
use core::ffi::{c_char, c_int, c_void, CStr};
use core::mem::{offset_of, size_of};
use core::ptr::{null, null_mut};
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicU64, Ordering};

use rupti::activity::Work;
use rupti::graph::{self, StampRing, GRAPH_CHUNK, GRAPH_CHUNKS, STAMP_REPLAY_CAP};

use crate::common::SavedErrno;
use crate::dyn_graph::{
    enter_ctx_raw as enter_ctx, leave_ctx_raw as leave_ctx, load_base_fns, load_dev_mem_fns,
    load_fn, AddKernelNodeFn, DeviceMemFns, HostDevPtrFn, KernelParams, LaunchFn, ModGetFn,
    ModLoadFn, PinHostFn, PtxBaseFns, StreamSyncFn, SYM_ADD_KNODE, SYM_HOST_DEV_PTR, SYM_LAUNCH,
    SYM_MOD_GET, SYM_MOD_LOAD, SYM_PIN_HOST, SYM_STREAM_SYNC,
};
use crate::graph_ffi::core_plan_stamps;
use crate::graphs::{
    call_build_inst, graph_budget_val, graph_free_storage, graph_unlock_idx, link_nodes_raw,
    prepare_clone, GraphEntry, EVENT_NODES, GRAPH_API, ZERO_WORK,
};
use crate::{ffi, graph_work_rs, timing};

const STAMP_MODULE_CAP: usize = rupti::hw_stamp::HW_MAX_CTXS;
const STAMP_ROW_SLOTS: usize = 64;
const STAMP_REPLAYS: usize = STAMP_REPLAY_CAP;
const NO_MODULE: u8 = 0;

const STAMP_PTX: &CStr = c".version 6.0\n.target sm_60\n.address_size 64\n\
.visible .entry rupti_ts_probe(.param .u64 dst) {\n\
.reg .b64 i,t; ld.param.u64 i,[dst];\n\
mov.u64 t,%globaltimer; st.global.u64 [i],t;\n\
ret; }\n\
.visible .entry rupti_ts_begin(.param .u64 base, .param .u32 slot) {\n\
.reg .b64 b,q,row,t,i; .reg .b32 s;\n\
ld.param.u64 b,[base]; ld.param.u32 s,[slot];\n\
atom.global.add.u64 q,[b],1;\n\
and.b64 row,q,255; mul.lo.u64 row,row,520; add.u64 row,row,b;\n\
add.u64 row,row,8; mul.wide.u32 i,s,8; add.u64 i,i,row;\n\
mov.u64 t,%globaltimer; st.global.u64 [i],t;\n\
ret; }\n\
.visible .entry rupti_ts_mark(.param .u64 base, .param .u32 slot) {\n\
.reg .b64 b,q,row,t,i; .reg .b32 s;\n\
ld.param.u64 b,[base]; ld.param.u32 s,[slot];\n\
ld.global.u64 q,[b]; sub.u64 q,q,1;\n\
and.b64 row,q,255; mul.lo.u64 row,row,520; add.u64 row,row,b;\n\
add.u64 row,row,8; mul.wide.u32 i,s,8; add.u64 i,i,row;\n\
mov.u64 t,%globaltimer; st.global.u64 [i],t;\n\
ret; }\n\
.visible .entry rupti_ts_end(.param .u64 base, .param .u32 slot) {\n\
.reg .b64 b,q,row,t,i; .reg .b32 s;\n\
ld.param.u64 b,[base]; ld.param.u32 s,[slot];\n\
ld.global.u64 q,[b]; sub.u64 q,q,1;\n\
and.b64 row,q,255; mul.lo.u64 row,row,520; add.u64 row,row,b;\n\
add.u64 row,row,8; mul.wide.u32 i,s,8; add.u64 i,i,row;\n\
.reg .pred join; setp.eq.u32 join,s,64; @join bra publish;\n\
mov.u64 t,%globaltimer; st.global.u64 [i],t;\n\
publish: add.u64 q,q,1; membar.sys; st.global.u64 [row+512],q; ret; }\n";

const DEVICE_STAMP_PTX: &CStr = c".version 6.0\n.target sm_60\n.address_size 64\n\
.visible .entry rupti_ts_probe(.param .u64 dst) {\n\
.reg .b64 i,t; ld.param.u64 i,[dst];\n\
mov.u64 t,%globaltimer; st.global.u64 [i],t;\n\
ret; }\n\
.visible .entry rupti_ts_begin(.param .u64 base, .param .u32 slot) {\n\
.reg .b64 b,q,row,t,i; .reg .b32 s;\n\
ld.param.u64 b,[base]; ld.param.u32 s,[slot];\n\
atom.global.add.u64 q,[b],1;\n\
and.b64 row,q,255; mul.lo.u64 row,row,512; add.u64 row,row,b;\n\
add.u64 row,row,8; mul.wide.u32 i,s,8; add.u64 i,i,row;\n\
mov.u64 t,%globaltimer; st.global.u64 [i],t;\n\
ret; }\n\
.visible .entry rupti_ts_mark(.param .u64 base, .param .u32 slot) {\n\
.reg .b64 b,q,row,t,i; .reg .b32 s;\n\
ld.param.u64 b,[base]; ld.param.u32 s,[slot];\n\
ld.global.u64 q,[b]; sub.u64 q,q,1;\n\
and.b64 row,q,255; mul.lo.u64 row,row,512; add.u64 row,row,b;\n\
add.u64 row,row,8; mul.wide.u32 i,s,8; add.u64 i,i,row;\n\
mov.u64 t,%globaltimer; st.global.u64 [i],t;\n\
ret; }\n\
.visible .entry rupti_ts_end(.param .u64 base, .param .u32 slot, .param .u64 completed) {\n\
.reg .b64 b,q,row,t,i,d; .reg .b32 s;\n\
ld.param.u64 b,[base]; ld.param.u32 s,[slot];\n\
ld.global.u64 q,[b]; sub.u64 q,q,1;\n\
and.b64 row,q,255; mul.lo.u64 row,row,512; add.u64 row,row,b;\n\
add.u64 row,row,8; mul.wide.u32 i,s,8; add.u64 i,i,row;\n\
.reg .pred join; setp.eq.u32 join,s,64; @join bra publish;\n\
mov.u64 t,%globaltimer; st.global.u64 [i],t;\n\
publish: ld.param.u64 d,[completed]; and.b64 i,q,255; mul.lo.u64 i,i,8; add.u64 d,d,i; \
add.u64 q,q,1; membar.sys; st.global.u64 [d],q; ret; }\n";

const _: () = assert!(
    STAMP_PTX.to_bytes_with_nul().len() == 1367
        && DEVICE_STAMP_PTX.to_bytes_with_nul().len() == 1464,
    "exact stamp PTX length"
);

#[repr(C)]
struct StampRow {
    raw: [u64; STAMP_ROW_SLOTS],
    done: AtomicU64,
}

#[repr(C)]
struct StampBuffer {
    sequence: AtomicU64,
    rows: [StampRow; STAMP_REPLAYS],
}

#[repr(C)]
struct DeviceStampBuffer {
    sequence: u64,
    raw: [[u64; STAMP_ROW_SLOTS]; STAMP_REPLAYS],
}

const _: () = assert!(
    size_of::<StampRow>() == 520 && offset_of!(StampBuffer, rows) == 8,
    "stamp PTX"
);
const _: () = assert!(
    size_of::<DeviceStampBuffer>() == 131080 && offset_of!(DeviceStampBuffer, raw) == 8,
    "device stamp PTX"
);

#[derive(Clone, Copy)]
struct StampModuleData {
    ctx: *mut c_void,
    module: *mut c_void,
    begin: *mut c_void,
    mark: *mut c_void,
    end: *mut c_void,
    offset: i64,
    anchor: u64,
    rate: f64,
    clock: *const c_void,
    ordinal: i32,
    device: bool,
}

impl StampModuleData {
    const fn empty() -> Self {
        Self {
            ctx: null_mut(),
            module: null_mut(),
            begin: null_mut(),
            mark: null_mut(),
            end: null_mut(),
            offset: 0,
            anchor: 0,
            rate: 0.0,
            clock: null(),
            ordinal: 0,
            device: false,
        }
    }
}

struct StampModuleSlot {
    data: UnsafeCell<StampModuleData>,
    refs: AtomicU32,
    retired: AtomicBool,
}
unsafe impl Sync for StampModuleSlot {}

impl StampModuleSlot {
    const fn new() -> Self {
        Self {
            data: UnsafeCell::new(StampModuleData::empty()),
            refs: AtomicU32::new(0),
            retired: AtomicBool::new(false),
        }
    }
}

pub(crate) struct Stamps {
    module_idx: u8,
    host: *mut c_void,
    gpu: u64,
    gpu_done: u64,
    device: bool,
    ring: StampRing,
    work: [Work; STAMP_REPLAYS],
    raw: *mut [[u64; STAMP_ROW_SLOTS]; STAMP_REPLAYS],
}

impl Stamps {
    const fn empty() -> Self {
        Self {
            module_idx: NO_MODULE,
            host: null_mut(),
            gpu: 0,
            gpu_done: 0,
            device: false,
            ring: StampRing {
                head: 0,
                pending: 0,
                submitted: 0,
                drained: 0,
                lost: 0,
            },
            work: [ZERO_WORK; STAMP_REPLAYS],
            raw: null_mut(),
        }
    }

    fn clear(&mut self) {
        *self = Self::empty();
    }
}

#[repr(transparent)]
struct SyncStamps(UnsafeCell<Stamps>);
unsafe impl Sync for SyncStamps {}

static STAMP_MODULES: [StampModuleSlot; STAMP_MODULE_CAP] =
    [const { StampModuleSlot::new() }; STAMP_MODULE_CAP];

#[inline]
fn stamp_module_slot(encoded: u8) -> Option<&'static StampModuleSlot> {
    let idx = encoded.checked_sub(1)?;
    STAMP_MODULES.get(idx as usize)
}
static STAMP_MOD_LOCK: AtomicBool = AtomicBool::new(false);
static STAMP_CHUNKS: [AtomicPtr<SyncStamps>; GRAPH_CHUNKS] =
    [const { AtomicPtr::new(null_mut()) }; GRAPH_CHUNKS];

const RAW_MAP_BYTES: usize = size_of::<[[u64; STAMP_ROW_SLOTS]; STAMP_REPLAYS]>();

fn stamps_cell_get(idx: usize) -> Option<&'static SyncStamps> {
    let (chunk, off) = graph::graph_chunk_coords(idx)?;
    let base = STAMP_CHUNKS.get(chunk)?.load(Ordering::Acquire);
    if base.is_null() {
        return None;
    }
    Some(unsafe { &*base.add(off) })
}

fn stamps_cell_ensure(idx: usize) -> Option<&'static SyncStamps> {
    let (chunk, off) = graph::graph_chunk_coords(idx)?;
    let slot = STAMP_CHUNKS.get(chunk)?;
    let mut base = slot.load(Ordering::Acquire);
    if base.is_null() {
        let bytes = GRAPH_CHUNK * size_of::<SyncStamps>();
        let mem = ffi::mmap_anon(bytes).cast::<SyncStamps>();
        if mem.is_null() {
            return None;
        }
        base = match slot.compare_exchange(null_mut(), mem, Ordering::AcqRel, Ordering::Acquire) {
            Ok(_) => mem,
            Err(existing) => {
                unsafe { ffi::munmap_anon(mem.cast(), bytes) };
                existing
            }
        };
    }
    Some(unsafe { &*base.add(off) })
}

fn lock_stamp_modules() {
    while STAMP_MOD_LOCK.swap(true, Ordering::Acquire) {
        ffi::yield_now();
    }
}

fn unlock_stamp_modules() {
    STAMP_MOD_LOCK.store(false, Ordering::Release);
}

#[derive(Clone, Copy)]
struct ModEntryFns {
    load: ModLoadFn,
    get: ModGetFn,
    run: LaunchFn,
    wait: StreamSyncFn,
}

unsafe fn load_mod_entry_fns() -> Option<ModEntryFns> {
    unsafe {
        Some(ModEntryFns {
            load: load_fn(&SYM_MOD_LOAD, c"cuModuleLoadData")?,
            get: load_fn(&SYM_MOD_GET, c"cuModuleGetFunction")?,
            run: load_fn(&SYM_LAUNCH, c"cuLaunchKernel")?,
            wait: load_fn(&SYM_STREAM_SYNC, c"cuStreamSynchronize")?,
        })
    }
}

unsafe fn probe_stamp_module(
    s: &Stamps,
    ctx: *mut c_void,
    base: &PtxBaseFns,
) -> Option<StampModuleData> {
    let fns = unsafe { load_mod_entry_fns()? };
    let ptx = if s.device {
        DEVICE_STAMP_PTX.as_ptr()
    } else {
        STAMP_PTX.as_ptr()
    };
    let mut module = null_mut();
    if unsafe { (fns.load)(&mut module, ptx.cast()) } != 0 || module.is_null() {
        return None;
    }
    let mut begin = null_mut();
    let mut mark = null_mut();
    let mut end = null_mut();
    let mut probe = null_mut();
    if unsafe {
        (fns.get)(&mut begin, module, c"rupti_ts_begin".as_ptr()) != 0
            || (fns.get)(&mut mark, module, c"rupti_ts_mark".as_ptr()) != 0
            || (fns.get)(&mut end, module, c"rupti_ts_end".as_ptr()) != 0
            || (fns.get)(&mut probe, module, c"rupti_ts_probe".as_ptr()) != 0
    } {
        let _ = unsafe { (base.unload_module)(module) };
        return None;
    }
    let mut probe_gpu = if s.device { s.gpu_done } else { s.gpu };
    let mut args: [*mut c_void; 1] = [(&raw mut probe_gpu).cast()];
    let t0 = ffi::timestamp();
    if unsafe {
        (fns.run)(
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
        || unsafe { (fns.wait)(null_mut()) } != 0
    {
        let _ = unsafe { (base.unload_module)(module) };
        return None;
    }
    let t1 = ffi::timestamp();
    let gpu = if s.device {
        unsafe { (*s.host.cast::<AtomicU64>()).load(Ordering::Acquire) }
    } else {
        unsafe {
            (*s.host.cast::<StampBuffer>())
                .sequence
                .load(Ordering::Acquire)
        }
    };
    let Some(offset) = graph::dyn_probe_offset(t0, t1, gpu) else {
        let _ = unsafe { (base.unload_module)(module) };
        return None;
    };
    Some(StampModuleData {
        ctx,
        module,
        begin,
        mark,
        end,
        offset,
        anchor: t0 + (t1 - t0) / 2,
        rate: ffi::ticks_per_ns(),
        clock: ffi::dyn_clock_fn(),
        ordinal: ffi::tls_device(),
        device: s.device,
    })
}

unsafe fn acquire_stamp_module(
    s: &Stamps,
    ctx: *mut c_void,
    base: &PtxBaseFns,
) -> Option<(u8, StampModuleData)> {
    let clk = ffi::dyn_clock_fn();
    lock_stamp_modules();
    let mut free_idx: Option<usize> = None;
    for (i, slot) in STAMP_MODULES.iter().enumerate() {
        let md = unsafe { *slot.data.get() };
        if md.ctx == ctx
            && md.clock == clk
            && md.device == s.device
            && !slot.retired.load(Ordering::Acquire)
        {
            slot.refs.fetch_add(1, Ordering::AcqRel);
            unlock_stamp_modules();
            return Some(((i + 1) as u8, md));
        }
        if md.ctx.is_null() {
            free_idx = Some(i);
        }
    }
    unlock_stamp_modules();
    free_idx?;
    if ffi::dyn_capturing(null_mut()) {
        return None;
    }
    let loaded = unsafe { probe_stamp_module(s, ctx, base)? };
    lock_stamp_modules();
    let mut chosen: Option<usize> = None;
    for (i, slot) in STAMP_MODULES.iter().enumerate() {
        let md = unsafe { *slot.data.get() };
        if md.ctx == ctx
            && md.clock == clk
            && md.device == s.device
            && !slot.retired.load(Ordering::Acquire)
        {
            slot.refs.fetch_add(1, Ordering::AcqRel);
            unlock_stamp_modules();
            let _ = unsafe { (base.unload_module)(loaded.module) };
            return Some(((i + 1) as u8, md));
        }
        if md.ctx.is_null() {
            chosen = Some(i);
        }
    }
    if let Some(i) = chosen {
        if let Some(slot) = STAMP_MODULES.get(i) {
            unsafe { *slot.data.get() = loaded };
            slot.retired.store(false, Ordering::Release);
            slot.refs.store(1, Ordering::Release);
            unlock_stamp_modules();
            return Some(((i + 1) as u8, loaded));
        }
    }
    unlock_stamp_modules();
    let _ = unsafe { (base.unload_module)(loaded.module) };
    None
}

unsafe fn release_stamp_module_ref(mod_idx: u8, base: &PtxBaseFns, current: bool) {
    let Some(slot) = stamp_module_slot(mod_idx) else {
        return;
    };
    lock_stamp_modules();
    let prev = slot.refs.load(Ordering::Acquire);
    let remaining = prev.saturating_sub(1);
    slot.refs.store(remaining, Ordering::Release);
    let unload = if current && remaining == 0 && slot.retired.load(Ordering::Acquire) {
        let md = unsafe { *slot.data.get() };
        unsafe { *slot.data.get() = StampModuleData::empty() };
        slot.retired.store(false, Ordering::Release);
        md.module
    } else {
        null_mut()
    };
    unlock_stamp_modules();
    if !unload.is_null() {
        let _ = unsafe { (base.unload_module)(unload) };
    }
}

unsafe fn add_stamp(
    clone: *mut c_void,
    ts: &mut Stamps,
    out: &mut u64,
    func: *mut c_void,
    mut index: u32,
    deps: *const u64,
    n: usize,
) -> bool {
    let Some(add): Option<AddKernelNodeFn> =
        (unsafe { load_fn(&SYM_ADD_KNODE, c"cuGraphAddKernelNode") })
    else {
        return false;
    };
    let mut args: [*mut c_void; 3] = [
        (&raw mut ts.gpu).cast(),
        (&raw mut index).cast(),
        (&raw mut ts.gpu_done).cast(),
    ];
    let k = KernelParams {
        function: func,
        grid: [1, 1, 1],
        block: [1, 1, 1],
        shared: 0,
        args: args.as_mut_ptr(),
        extra: null_mut(),
    };
    let mut node = null_mut();
    if unsafe { add(&mut node, clone, deps.cast(), n, &k) } != 0 {
        return false;
    }
    *out = node as usize as u64;
    true
}

unsafe fn splice_stamps(g: &mut GraphEntry, ts: &mut Stamps, m: &StampModuleData) -> bool {
    let mut markers = [0u64; STAMP_ROW_SLOTS];
    let mut ends = [0u64; EVENT_NODES];
    let mut deps = [0u64; EVENT_NODES];
    let Some(first_marker) = markers.get_mut(0) else {
        return false;
    };
    if !unsafe { add_stamp(g.clone, ts, first_marker, m.begin, 0, null(), 0) } {
        return false;
    }
    let count = (g.count as usize).min(EVENT_NODES);
    let mut linear = true;
    for i in 0..count {
        let Some(k) = g.core.slots.get(i) else {
            return false;
        };
        let k_start = k.start as usize;
        let k_end = k.end as usize;
        if k_start >= STAMP_ROW_SLOTS || k_end == 0 || k_end >= STAMP_ROW_SLOTS {
            return false;
        }
        let mask = g.core.plan.get(k_end - 1).copied().unwrap_or(0) as u32;
        if mask != 0 {
            let mut n = 0usize;
            for j in 0..EVENT_NODES {
                if (mask & (1u32 << j)) != 0 {
                    if let (Some(dst), Some(src)) = (deps.get_mut(n), g.core.nodes.get(j)) {
                        *dst = *src;
                        n += 1;
                    }
                }
            }
            let Some(m_slot) = markers.get_mut(k_start) else {
                return false;
            };
            if !unsafe {
                add_stamp(
                    g.clone,
                    ts,
                    m_slot,
                    m.mark,
                    k.start as u32,
                    deps.as_ptr(),
                    n,
                )
            } {
                return false;
            }
        }
        let Some(start_marker) = markers.get(k_start).copied() else {
            return false;
        };
        if (k.start == 0 || mask != 0)
            && unsafe { link_nodes_raw(g.clone as usize as u64, &start_marker, &k.node, 1) } != 0
        {
            return false;
        }
        linear = graph::ptx_is_linear_step(linear, k.start, k.end, i as u32);
        let is_final = linear && i + 1 == count;
        deps[0] = k.node;
        deps[1] = start_marker;
        let Some(end_marker) = markers.get_mut(k_end) else {
            return false;
        };
        let end_fn = if is_final { m.end } else { m.mark };
        if !unsafe {
            add_stamp(
                g.clone,
                ts,
                end_marker,
                end_fn,
                k.end as u32,
                deps.as_ptr(),
                2,
            )
        } {
            return false;
        }
        if let Some(es) = ends.get_mut(i) {
            *es = *end_marker;
        }
    }
    let mut join = 0u64;
    linear || unsafe { add_stamp(g.clone, ts, &mut join, m.end, 64, ends.as_ptr(), count) }
}

unsafe fn alloc_stamp_buffers(
    ts: &mut Stamps,
    pin: PinHostFn,
    gpu_ptr: HostDevPtrFn,
    dev_mem: Option<DeviceMemFns>,
) -> bool {
    let host_bytes = if ts.device {
        STAMP_REPLAYS * size_of::<u64>()
    } else {
        size_of::<StampBuffer>()
    };
    if ts.device {
        ts.raw = ffi::mmap_anon(RAW_MAP_BYTES).cast();
        if ts.raw.is_null() {
            return false;
        }
    }
    if unsafe { pin(&mut ts.host, host_bytes, 2) } != 0 || ts.host.is_null() {
        return false;
    }
    unsafe { core::ptr::write_bytes(ts.host.cast::<u8>(), 0, host_bytes) };
    if let Some(dm) = dev_mem {
        unsafe {
            gpu_ptr(&mut ts.gpu_done, ts.host, 0) == 0
                && (dm.alloc_device)(&mut ts.gpu, size_of::<DeviceStampBuffer>()) == 0
                && (dm.zero_device)(ts.gpu, 0, size_of::<DeviceStampBuffer>()) == 0
        }
    } else {
        unsafe { gpu_ptr(&mut ts.gpu, ts.host, 0) == 0 }
    }
}

unsafe fn cleanup_failed_stamps(
    g: &mut GraphEntry,
    ts: &mut Stamps,
    base: &PtxBaseFns,
    dev_mem: Option<DeviceMemFns>,
) {
    if ts.module_idx != NO_MODULE {
        unsafe { release_stamp_module_ref(ts.module_idx, base, true) };
    }
    if ts.device && ts.gpu != 0 {
        if let Some(dm) = dev_mem {
            let _ = unsafe { (dm.free_device)(ts.gpu) };
        }
    }
    if !ts.host.is_null() {
        let _ = unsafe { (base.free_host)(ts.host) };
    }
    if !ts.raw.is_null() {
        unsafe { ffi::munmap_anon(ts.raw.cast(), RAW_MAP_BYTES) };
    }
    ts.clear();
    g.has_ts = false;
    g.count = 0;
    g.core.slots = [graph::Slot::default(); EVENT_NODES];
    g.core.plan = [0; 96];
}

#[allow(clippy::too_many_arguments)]
pub(crate) unsafe fn try_stamps(
    slot_idx: usize,
    g: *mut GraphEntry,
    source: *mut c_void,
    out: *mut *mut c_void,
    err: *mut *mut c_void,
    log: *mut c_char,
    len: usize,
    ineligible: &mut bool,
) -> bool {
    *ineligible = false;
    let budget = graph_budget_val() as usize;
    if budget == 0 || ffi::env_eq(c"RUPTI_GRAPH_TIMING", b"events") || !crate::common::valid(out, 1)
    {
        return false;
    }
    let Some(pin): Option<PinHostFn> = (unsafe { load_fn(&SYM_PIN_HOST, c"cuMemHostAlloc") })
    else {
        return false;
    };
    let Some(gpu_ptr): Option<HostDevPtrFn> =
        (unsafe { load_fn(&SYM_HOST_DEV_PTR, c"cuMemHostGetDevicePointer_v2") })
    else {
        return false;
    };
    let Some(base) = (unsafe { load_base_fns() }) else {
        return false;
    };
    let dev_mem = unsafe { load_dev_mem_fns() };
    let ctx = ffi::dyn_current_context();
    if ctx.is_null() {
        return false;
    }
    unsafe { prepare_clone(g, source, false) };
    let clone = unsafe { (*g).clone };
    if clone.is_null() {
        *ineligible = true;
        return false;
    }
    let Some(ts_cell) = stamps_cell_ensure(slot_idx) else {
        if let Some(free) = unsafe { (*g).free_clone } {
            let _ = unsafe { free(clone) };
        }
        unsafe { (*g).clone = null_mut() };
        return false;
    };
    let ts = unsafe { &mut *ts_cell.0.get() };
    ts.clear();
    ts.device = dev_mem.is_some();
    unsafe { (*g).has_ts = true };

    let planned = {
        let core_ref = unsafe { &mut *core::ptr::addr_of_mut!((*g).core) };
        core_plan_stamps(GRAPH_API, core_ref, clone as usize as u64, budget).unwrap_or(0) != 0
    };
    if !planned {
        *ineligible = true;
    }
    let mut ok = false;
    if planned && unsafe { alloc_stamp_buffers(ts, pin, gpu_ptr, dev_mem) } {
        if let Some((mod_idx, md)) = unsafe { acquire_stamp_module(ts, ctx, &base) } {
            ts.module_idx = mod_idx;
            if ts.device {
                unsafe { (*ts.host.cast::<AtomicU64>()).store(0, Ordering::Relaxed) };
            } else {
                unsafe {
                    (*ts.host.cast::<StampBuffer>())
                        .sequence
                        .store(0, Ordering::Relaxed)
                };
            }
            ok = unsafe { splice_stamps(&mut *g, ts, &md) }
                && unsafe { call_build_inst(out, clone, err, log, len) } == 0
                && !unsafe { *out }.is_null();
        } else {
            ok = false;
        }
    }
    if let Some(free) = unsafe { (*g).free_clone } {
        let _ = unsafe { free(clone) };
    }
    unsafe { (*g).clone = null_mut() };
    if ok {
        return true;
    }
    unsafe { cleanup_failed_stamps(&mut *g, ts, &base, dev_mem) };
    false
}

unsafe fn count_completed(ts: &Stamps) -> usize {
    let q = &ts.ring;
    let expected = q.submitted.wrapping_sub(q.pending).wrapping_add(1);
    let mut count = 0usize;
    let pending = q.pending as usize;
    while count < pending && count < STAMP_REPLAYS {
        let slot = ((q.head as usize).wrapping_add(count)) & (STAMP_REPLAYS - 1);
        let done = if ts.device {
            unsafe { (*ts.host.cast::<AtomicU64>().add(slot)).load(Ordering::Acquire) }
        } else {
            unsafe {
                (*ts.host.cast::<StampBuffer>()).rows[slot]
                    .done
                    .load(Ordering::Acquire)
            }
        };
        if done != expected.wrapping_add(count as u64) {
            break;
        }
        count += 1;
    }
    count
}

unsafe fn copy_device_rows(ts: &Stamps, m_ctx: *mut c_void, head: usize, count: usize) -> bool {
    let Some((first, second)) = graph::ptx_drain_split(head, count) else {
        return false;
    };
    let Some(base) = (unsafe { load_base_fns() }) else {
        return false;
    };
    let Some(dm) = (unsafe { load_dev_mem_fns() }) else {
        return false;
    };
    if ts.raw.is_null() {
        return false;
    }
    let row_bytes = size_of::<[u64; STAMP_ROW_SLOTS]>();
    let base_gpu = ts.gpu + offset_of!(DeviceStampBuffer, raw) as u64;
    let mut pushed = false;
    if !unsafe { enter_ctx(m_ctx, base.push_context, base.pop_context, &mut pushed) } {
        return false;
    }
    let mut rc = unsafe {
        (dm.copy_stamps)(
            ts.raw.cast(),
            base_gpu + (head * row_bytes) as u64,
            first * row_bytes,
        )
    };
    if rc == 0 && second > 0 {
        rc = unsafe {
            (dm.copy_stamps)(
                ts.raw.cast::<[u64; STAMP_ROW_SLOTS]>().add(first).cast(),
                base_gpu,
                second * row_bytes,
            )
        };
    }
    unsafe { leave_ctx(base.pop_context, pushed) };
    rc == 0
}

// Scoped delivery clears kind even when an earlier row still pins the head.
fn undelivered(ts: &Stamps, count: usize) -> usize {
    let head = ts.ring.head as usize;
    (0..count)
        .filter(|&j| ts.work[(head + j) & (STAMP_REPLAYS - 1)].kind != 0)
        .count()
}

unsafe fn drain_stamps_inner(ts: &mut Stamps, g: &GraphEntry, filter: (u32, u32)) {
    let Some(mslot) = stamp_module_slot(ts.module_idx) else {
        return;
    };
    let md = unsafe { *mslot.data.get() };
    let count = unsafe { count_completed(ts) };
    if count == 0 {
        return;
    }
    if ts.device && !unsafe { copy_device_rows(ts, md.ctx, (ts.ring.head as usize) & 63, count) } {
        if filter != (0, 0) {
            return;
        }
        ffi::dyn_count_drops(undelivered(ts, count));
        for _ in 0..count {
            timing::stamp_shift_rs(&mut ts.ring, false);
        }
        return;
    }
    let node_count = (g.count as usize).min(EVENT_NODES).min(g.capacity);
    let head = ts.ring.head as usize;
    for j in 0..count {
        let head_idx = (head + j) & (STAMP_REPLAYS - 1);
        let launch = ts.work[head_idx];
        if launch.kind != 0 && !crate::buffers::selected(filter, (launch.context, launch.stream)) {
            continue;
        }
        let row: &[u64; STAMP_ROW_SLOTS] = if ts.device {
            unsafe { &*ts.raw.cast::<[u64; STAMP_ROW_SLOTS]>().add(j) }
        } else {
            unsafe { &(*ts.host.cast::<StampBuffer>()).rows[head_idx].raw }
        };
        if launch.kind != 0 && !g.nodes.is_null() {
            for i in 0..node_count {
                let mut w = unsafe { *g.nodes.add(i) };
                graph_work_rs(&mut w, &launch, launch.id, launch.stream);
                if let Some(slot) = g.core.slots.get(i) {
                    let rate = if md.rate > 0.0 { md.rate } else { 1.0 };
                    timing::stamp_decode_rs(row, slot, md.offset, md.anchor, rate, &w);
                }
            }
        }
        ts.work[head_idx].kind = 0;
        if (ts.ring.head as usize) & (STAMP_REPLAYS - 1) == head_idx {
            timing::stamp_shift_rs(&mut ts.ring, false);
        }
    }
}

pub(crate) unsafe fn drain_stamps(slot_idx: usize, g: &GraphEntry) {
    let Some(ts_cell) = stamps_cell_get(slot_idx) else {
        return;
    };
    let ts = unsafe { &mut *ts_cell.0.get() };
    unsafe { drain_stamps_inner(ts, g, (0, 0)) };
}

pub(crate) unsafe fn poll_stamps(
    slot_idx: usize,
    g: &GraphEntry,
    release: bool,
    filter: (u32, u32),
) {
    let Some(ts_cell) = stamps_cell_get(slot_idx) else {
        return;
    };
    let ts = unsafe { &mut *ts_cell.0.get() };
    unsafe { drain_stamps_inner(ts, g, filter) };
    if release {
        let pending = ts.ring.pending as usize;
        ffi::dyn_count_drops(undelivered(ts, pending));
        for _ in 0..pending {
            timing::stamp_shift_rs(&mut ts.ring, false);
        }
    }
}

pub(crate) unsafe fn launch_stamps(
    slot_idx: usize,
    g: &GraphEntry,
    work: &Work,
    real: unsafe extern "C" fn(*mut c_void, *mut c_void) -> c_int,
    stream: *mut c_void,
) -> c_int {
    let Some(ts_cell) = stamps_cell_get(slot_idx) else {
        return unsafe { real(g.exec, stream) };
    };
    {
        let _saved = SavedErrno::new();
        let pending = unsafe { (*ts_cell.0.get()).ring.pending };
        if pending == STAMP_REPLAYS as u64 {
            unsafe { drain_stamps(slot_idx, g) };
        }
    }
    let rc = unsafe { real(g.exec, stream) };
    if rc == 0 {
        let ts = unsafe { &mut *ts_cell.0.get() };
        if ts.ring.pending == STAMP_REPLAYS as u64 {
            ffi::dyn_lost_graph();
        }
        let slot_pos = (ts.ring.submitted as usize) & (STAMP_REPLAYS - 1);
        ts.work[slot_pos] = *work;
        let mod_clock =
            stamp_module_slot(ts.module_idx).map_or(null(), |ms| unsafe { (*ms.data.get()).clock });
        if mod_clock != ffi::dyn_clock_fn() {
            ts.work[slot_pos].kind = 0;
            ffi::dyn_lost_graph();
        }
        timing::stamp_shift_rs(&mut ts.ring, true);
    }
    rc
}

pub(crate) unsafe fn release_stamps(slot_idx: usize, g: &mut GraphEntry, dead: bool) {
    let Some(ts_cell) = stamps_cell_get(slot_idx) else {
        g.has_ts = false;
        return;
    };
    let ts = unsafe { &mut *ts_cell.0.get() };
    let mod_idx = ts.module_idx;
    let m_ctx = stamp_module_slot(mod_idx).map_or(null_mut(), |ms| unsafe { (*ms.data.get()).ctx });
    let base = unsafe { load_base_fns() };
    let dev_mem = unsafe { load_dev_mem_fns() };
    let mut pushed = false;
    if !dead && !m_ctx.is_null() {
        if let Some(ref b) = base {
            if unsafe { enter_ctx(m_ctx, b.push_context, b.pop_context, &mut pushed) } {
                if ts.ring.pending != 0 {
                    let _ = unsafe { (b.sync_context)() };
                    unsafe { drain_stamps_inner(ts, g, (0, 0)) };
                }
                ffi::dyn_count_drops(undelivered(ts, ts.ring.pending as usize));
                if ts.device && ts.gpu != 0 {
                    if let Some(dm) = dev_mem {
                        let _ = unsafe { (dm.free_device)(ts.gpu) };
                    }
                }
                if !ts.host.is_null() {
                    let _ = unsafe { (b.free_host)(ts.host) };
                }
                unsafe { release_stamp_module_ref(mod_idx, b, true) };
                unsafe { leave_ctx(b.pop_context, pushed) };
                if !ts.raw.is_null() {
                    unsafe { ffi::munmap_anon(ts.raw.cast(), RAW_MAP_BYTES) };
                }
                ts.clear();
                g.has_ts = false;
                return;
            }
        }
    }
    ffi::dyn_count_drops(undelivered(ts, ts.ring.pending as usize));
    if let Some(ref b) = base {
        if !ts.host.is_null() {
            let _ = unsafe { (b.free_host)(ts.host) };
        }
        unsafe { release_stamp_module_ref(mod_idx, b, false) };
    }
    if !ts.raw.is_null() {
        unsafe { ffi::munmap_anon(ts.raw.cast(), RAW_MAP_BYTES) };
    }
    ts.clear();
    g.has_ts = false;
}

pub(crate) unsafe fn retire_stamp_modules() {
    let base = unsafe { load_base_fns() };
    for slot in &STAMP_MODULES {
        lock_stamp_modules();
        let md = unsafe { *slot.data.get() };
        if md.ctx.is_null() {
            unlock_stamp_modules();
            continue;
        }
        slot.retired.store(true, Ordering::Release);
        let unload = if slot.refs.load(Ordering::Acquire) == 0 {
            unsafe { *slot.data.get() = StampModuleData::empty() };
            slot.retired.store(false, Ordering::Release);
            Some((md.ctx, md.module))
        } else {
            None
        };
        unlock_stamp_modules();
        if let (Some((ctx, module)), Some(ref b)) = (unload, &base) {
            let mut pushed = false;
            if unsafe { enter_ctx(ctx, b.push_context, b.pop_context, &mut pushed) } {
                let _ = unsafe { (b.unload_module)(module) };
                unsafe { leave_ctx(b.pop_context, pushed) };
            }
        }
    }
}

pub(crate) unsafe fn context_gone_stamps(
    context: *mut c_void,
    ordinal: i32,
    limit: usize,
    mut lock_graph: impl FnMut(usize) -> Option<&'static mut GraphEntry>,
) {
    let base = unsafe { load_base_fns() };
    for (mod_idx, mslot) in STAMP_MODULES.iter().enumerate() {
        lock_stamp_modules();
        let md = unsafe { *mslot.data.get() };
        let matches = !md.ctx.is_null()
            && if !context.is_null() {
                md.ctx == context
            } else {
                md.ordinal == ordinal
            };
        unlock_stamp_modules();
        if !matches {
            continue;
        }
        // A primary reset leaves non-primary contexts on the same device alive.
        if context.is_null() {
            if let Some(ref b) = base {
                if let (Some(push), Some(pop)) = (b.push_context, b.pop_context) {
                    if unsafe { push(md.ctx) } == 0 {
                        unsafe { leave_ctx(Some(pop), true) };
                        lock_stamp_modules();
                        if unsafe { (*mslot.data.get()).ctx } == md.ctx {
                            mslot.retired.store(true, Ordering::Release);
                        }
                        unlock_stamp_modules();
                        continue;
                    }
                }
            }
        }
        for gi in 0..limit {
            if let Some(g) = lock_graph(gi) {
                let has_match = g.has_ts
                    && stamps_cell_get(gi).is_some_and(
                        |cell| unsafe { (*cell.0.get()).module_idx } == (mod_idx + 1) as u8,
                    );
                if has_match {
                    unsafe { release_stamps(gi, g, true) };
                    unsafe { graph_free_storage(gi, g) };
                }
                graph_unlock_idx(gi);
            }
        }
        lock_stamp_modules();
        unsafe { *mslot.data.get() = StampModuleData::empty() };
        mslot.refs.store(0, Ordering::Release);
        mslot.retired.store(false, Ordering::Release);
        unlock_stamp_modules();
    }
}
