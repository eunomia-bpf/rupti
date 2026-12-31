//! CUDA Graph registry, multi-bank event rotation, capture-stream attribution,
//! whole-graph fallback labeling, and opaque `etbl` graph lifecycle entry points.
//!
//! All per-instantiate state lives under `GRAPH_BUSY` rather than thread-local
//! storage, eliminating 40 bytes of static `PT_TLS`.

use core::cell::UnsafeCell;
use core::ffi::{c_char, c_int, c_void};
use core::mem::size_of;
use core::ptr::{null, null_mut};
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicUsize, Ordering};

use rupti::activity::{self, Work};
use rupti::graph::{
    self, GraphCore, Replay, Slot, CAPTURE_CAP, GRAPH_CHUNK, GRAPH_CHUNKS, MAX_GRAPH_NODES,
};

use crate::common::{__errno_location, SavedErrno};
use crate::dyn_graph::{
    dyn_begin_launch, dyn_drain, dyn_end_launch, dyn_hw_ring_idx, dyn_order_nodes, dyn_poll,
    dyn_release, dyn_retire_modules, dyn_splice_graph, dyn_strip_injected, dyn_update_node,
    load_fn, DestroyNodeFn, DynMemcpy3D, DynMemsetParams, DynStamps, GetKernelParamsFn,
    KernelParams, SYM_DESTROY_NODE, SYM_GET_KP,
};
use crate::graph_ffi::{
    core_destroy, core_instantiate, core_launch, core_poll, core_release, GraphApi, H,
};
use crate::ptx_graph;
use crate::qmd::{qmd_bump_cache_gen, QmdNodeMatch};
use crate::{emit_work_rs, empty_work, ffi, graph_work_rs, timing, NODES};

pub(crate) const GRAPH_CAP: usize = graph::GRAPH_CAP;
pub(crate) const EVENT_NODES: usize = 32;
const LABEL_CAP: usize = 128;

const ACTIVITY_BIT_1: u64 = 1u64 << 1;
const ACTIVITY_BIT_2: u64 = 1u64 << 2;
const ACTIVITY_BIT_3: u64 = 1u64 << 3;
const ACTIVITY_BIT_10: u64 = 1u64 << 10;
const ACTIVITY_BIT_22: u64 = 1u64 << 22;

type NodesFn = unsafe extern "C" fn(*mut c_void, *mut *mut c_void, *mut usize) -> c_int;
type NodeTypeFn = unsafe extern "C" fn(*mut c_void, *mut c_int) -> c_int;
type EdgesFn =
    unsafe extern "C" fn(*mut c_void, *mut *mut c_void, *mut *mut c_void, *mut usize) -> c_int;
type AddEventFn = unsafe extern "C" fn(
    *mut *mut c_void,
    *mut c_void,
    *const *mut c_void,
    usize,
    *mut c_void,
) -> c_int;
type LinkNodesFn =
    unsafe extern "C" fn(*mut c_void, *const *mut c_void, *const *mut c_void, usize) -> c_int;
type ChildGraphFn = unsafe extern "C" fn(*mut c_void, *mut *mut c_void) -> c_int;
type CloneGraphFn = unsafe extern "C" fn(*mut *mut c_void, *mut c_void) -> c_int;
type FindInCloneFn = unsafe extern "C" fn(*mut *mut c_void, *mut c_void, *mut c_void) -> c_int;
pub(crate) type DestroyGraphFn = unsafe extern "C" fn(*mut c_void) -> c_int;
type RetargetEventFn = unsafe extern "C" fn(*mut c_void, *mut c_void, *mut c_void) -> c_int;
pub(crate) type InstStdFn = unsafe extern "C" fn(
    *mut *mut c_void,
    *mut c_void,
    *mut *mut c_void,
    *mut c_char,
    usize,
) -> c_int;
pub(crate) type InstFlagsFn = unsafe extern "C" fn(*mut *mut c_void, *mut c_void, u64) -> c_int;
pub(crate) type InstParamsFn =
    unsafe extern "C" fn(*mut *mut c_void, *mut c_void, *mut c_void) -> c_int;
pub(crate) type LaunchExecFn = unsafe extern "C" fn(*mut c_void, *mut c_void) -> c_int;
pub(crate) type DestroyExecFn = unsafe extern "C" fn(*mut c_void) -> c_int;
pub(crate) type UpdateExecFn =
    unsafe extern "C" fn(*mut c_void, *mut c_void, *mut *mut c_void, *mut c_int) -> c_int;
pub(crate) type UpdateExecV2Fn =
    unsafe extern "C" fn(*mut c_void, *mut c_void, *mut c_void) -> c_int;
pub(crate) type UpdateNodeFn =
    unsafe extern "C" fn(*mut c_void, *mut c_void, *const c_void) -> c_int;
pub(crate) type UpdateNode4Fn =
    unsafe extern "C" fn(*mut c_void, *mut c_void, *const c_void, *mut c_void) -> c_int;

static SYM_NODES: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_NODE_TYPE: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_EDGES: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_ADD_EVENT: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_LINK_NODES: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_CHILD_GRAPH: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_CLONE_GRAPH: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_FIND_CLONE: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_DESTROY_GRAPH: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_RETARGET_EVENT: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

pub(crate) const ZERO_WORK: Work = Work {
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

const ZERO_SLOT: Slot = Slot {
    node: 0,
    function: 0,
    start: 0,
    end: 0,
};

const ZERO_GRAPH_CORE: GraphCore = GraphCore {
    state: Replay {
        owner: 0,
        exec: 0,
        pending: 0,
        lost: 0,
    },
    completion: 0,
    stream: 0,
    id: 0,
    epoch: 0,
    ptimer: 0,
    pending_time: 0,
    reference: 0,
    slots: [ZERO_SLOT; EVENT_NODES],
    nodes: [0; EVENT_NODES],
    from: [0; 128],
    to: [0; 128],
    plan: [0; 96],
    incoming: [0; EVENT_NODES],
};

fn copy_graph_core(src: &GraphCore) -> GraphCore {
    GraphCore {
        state: Replay {
            owner: src.state.owner,
            exec: src.state.exec,
            pending: src.state.pending,
            lost: src.state.lost,
        },
        completion: src.completion,
        stream: src.stream,
        id: src.id,
        epoch: src.epoch,
        ptimer: src.ptimer,
        pending_time: src.pending_time,
        reference: src.reference,
        slots: src.slots,
        nodes: src.nodes,
        from: src.from,
        to: src.to,
        plan: src.plan,
        incoming: src.incoming,
    }
}

pub struct GraphEntry {
    pub(crate) exec: *mut c_void,
    pub(crate) source: *mut c_void,
    pub(crate) context: *mut c_void,
    pub(crate) hardware: bool,
    pub(crate) whole: bool,
    pub(crate) has_ts: bool,
    pub(crate) dyn_stamps: *mut DynStamps,
    pub(crate) sources: usize,
    pub(crate) kernels: usize,
    pub(crate) capacity: usize,
    pub(crate) label: *const c_char,
    pub(crate) core: GraphCore,
    pub(crate) nodes: *mut Work,
    pub(crate) launch: [Work; 8],
    pub(crate) count: u32,
    pub(crate) active: usize,
    pub(crate) banks: usize,
    pub(crate) markers: usize,
    pub(crate) clone: *mut c_void,
    pub(crate) free_clone: Option<DestroyGraphFn>,
    pub(crate) retarget: Option<RetargetEventFn>,
    pub(crate) retained: bool,
    pub(crate) invalid: bool,
    pub(crate) event_nodes: [u64; 64],
    pub(crate) events: [[u64; 64]; 8],
    pub(crate) originals: *mut u64,
    pub(crate) copies: *mut u64,
    pub(crate) extra: [GraphCore; 7],
}

impl GraphEntry {
    fn reset_header(&mut self) {
        self.exec = null_mut();
        self.source = null_mut();
        self.context = null_mut();
        self.hardware = false;
        self.whole = false;
        self.has_ts = false;
        self.dyn_stamps = null_mut();
        self.sources = 0;
        self.kernels = 0;
        self.capacity = 0;
        self.label = null();
        self.core = ZERO_GRAPH_CORE;
        self.nodes = null_mut();
        self.launch = [ZERO_WORK; 8];
        self.count = 0;
        self.active = 0;
        self.banks = 0;
        self.markers = 0;
        self.clone = null_mut();
        self.free_clone = None;
        self.retarget = None;
        self.retained = false;
        self.invalid = false;
        self.event_nodes = [0; 64];
        self.events = [[0; 64]; 8];
        self.originals = null_mut();
        self.copies = null_mut();
    }
}

#[repr(transparent)]
struct SyncGraph(UnsafeCell<GraphEntry>);
unsafe impl Sync for SyncGraph {}

#[derive(Clone, Copy)]
enum InstKind {
    Standard(InstStdFn),
    Flags(InstFlagsFn, u64),
    Params(InstParamsFn, *mut c_void),
}

struct BuildCtx {
    slot_idx: Option<usize>,
    inst: Option<InstKind>,
}

struct SyncBuildCtx(UnsafeCell<BuildCtx>);
unsafe impl Sync for SyncBuildCtx {}

#[derive(Clone, Copy)]
struct CaptureNode {
    graph: *mut c_void,
    node: u64,
    stream: u32,
}

struct SyncCaptureTable(UnsafeCell<[CaptureNode; CAPTURE_CAP]>);
unsafe impl Sync for SyncCaptureTable {}

#[derive(Clone, Copy)]
struct LabelEntry {
    sources: usize,
    kernels: usize,
    text: [u8; 80],
}

#[repr(transparent)]
struct SyncLabel(UnsafeCell<LabelEntry>);
unsafe impl Sync for SyncLabel {}

struct SyncDescribeBuf(UnsafeCell<[u64; MAX_GRAPH_NODES]>);
unsafe impl Sync for SyncDescribeBuf {}

static GRAPH_CHUNKS_TBL: [AtomicPtr<SyncGraph>; GRAPH_CHUNKS] =
    [const { AtomicPtr::new(null_mut()) }; GRAPH_CHUNKS];

fn graph_cell_get(idx: usize) -> Option<&'static SyncGraph> {
    let (chunk, off) = graph::graph_chunk_coords(idx)?;
    let base = GRAPH_CHUNKS_TBL.get(chunk)?.load(Ordering::Acquire);
    if base.is_null() {
        return None;
    }
    Some(unsafe { &*base.add(off) })
}

fn graph_cell_ensure(idx: usize) -> Option<&'static SyncGraph> {
    let (chunk, off) = graph::graph_chunk_coords(idx)?;
    let slot = GRAPH_CHUNKS_TBL.get(chunk)?;
    let mut base = slot.load(Ordering::Acquire);
    if base.is_null() {
        let bytes = GRAPH_CHUNK * size_of::<SyncGraph>();
        let mem = ffi::mmap_anon(bytes).cast::<SyncGraph>();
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
static GRAPH_LOCKS: [AtomicBool; GRAPH_CAP] = [const { AtomicBool::new(false) }; GRAPH_CAP];
static GRAPH_KEYS: [AtomicPtr<c_void>; GRAPH_CAP] =
    [const { AtomicPtr::new(null_mut()) }; GRAPH_CAP];
static GRAPH_HIGH: AtomicUsize = AtomicUsize::new(0);
static GRAPH_BUSY: AtomicBool = AtomicBool::new(false);
static EVENT_FIFO: AtomicBool = AtomicBool::new(false);
static LIVE_GRAPHS: AtomicBool = AtomicBool::new(false);
static GRAPH_LIMIT: AtomicUsize = AtomicUsize::new(GRAPH_CAP);
static GRAPH_BANKS: AtomicUsize = AtomicUsize::new(1);
static GRAPH_BUDGET: AtomicU32 = AtomicU32::new(0);

static BUILD_CTX: SyncBuildCtx = SyncBuildCtx(UnsafeCell::new(BuildCtx {
    slot_idx: None,
    inst: None,
}));

static CAPTURE_NODES: SyncCaptureTable = SyncCaptureTable(UnsafeCell::new(
    [CaptureNode {
        graph: null_mut(),
        node: 0,
        stream: 0,
    }; CAPTURE_CAP],
));
static CAPTURE_BUSY: AtomicBool = AtomicBool::new(false);

static LABELS: [SyncLabel; LABEL_CAP] = [const {
    SyncLabel(UnsafeCell::new(LabelEntry {
        sources: 0,
        kernels: 0,
        text: [0; 80],
    }))
}; LABEL_CAP];
static DESCRIBE_BUF: SyncDescribeBuf = SyncDescribeBuf(UnsafeCell::new([0; MAX_GRAPH_NODES]));

pub(crate) const GRAPH_API: GraphApi = GraphApi::new(
    timestamp_cb,
    make_event_cb,
    drop_event_cb,
    put_event_cb,
    ready_event_cb,
    elapsed_cb,
    nodes_cb,
    node_type_cb,
    params_cb,
    edges_cb,
    add_event_cb,
    link_nodes_cb,
    remove_node_cb,
);

extern "C" fn timestamp_cb() -> u64 {
    unsafe { timing::timestamp() }
}
extern "C" fn make_event_cb(out: *mut u64) -> c_int {
    if out.is_null() {
        return 1;
    }
    unsafe { timing::make_event(&mut *out) }
}
extern "C" fn drop_event_cb(handle: u64) -> c_int {
    unsafe { timing::drop_event(handle) }
}
extern "C" fn put_event_cb(handle: u64, stream: u64) -> c_int {
    unsafe { timing::put_event(handle, stream) }
}
extern "C" fn ready_event_cb(handle: u64) -> c_int {
    unsafe { timing::ready_event(handle) }
}
extern "C" fn elapsed_cb(ms: *mut f32, a: u64, b: u64) -> c_int {
    if ms.is_null() {
        return 1;
    }
    unsafe { timing::elapsed(&mut *ms, a, b) }
}

#[inline]
fn errno_get() -> c_int {
    unsafe { *__errno_location() }
}

#[inline]
fn errno_set(v: c_int) {
    unsafe { *__errno_location() = v }
}

#[inline]
fn graph_limit_val() -> usize {
    GRAPH_LIMIT.load(Ordering::Relaxed).min(GRAPH_CAP)
}

#[inline]
fn graph_banks_val() -> usize {
    let b = GRAPH_BANKS.load(Ordering::Relaxed);
    if b == 0 || b > 8 {
        1
    } else {
        b
    }
}

#[inline]
pub(crate) fn graph_budget_val() -> u32 {
    GRAPH_BUDGET.load(Ordering::Relaxed)
}

fn lock_graph_busy() {
    while GRAPH_BUSY.swap(true, Ordering::Acquire) {
        ffi::yield_now();
    }
}

fn unlock_graph_busy() {
    GRAPH_BUSY.store(false, Ordering::Release);
}

fn event_enter() {
    while EVENT_FIFO.swap(true, Ordering::Acquire) {
        ffi::yield_now();
    }
}

fn event_leave() {
    EVENT_FIFO.store(false, Ordering::Release);
}

fn lock_capture() {
    while CAPTURE_BUSY.swap(true, Ordering::Acquire) {
        ffi::yield_now();
    }
}

fn unlock_capture() {
    CAPTURE_BUSY.store(false, Ordering::Release);
}

fn slot_index(ptr: *const GraphEntry) -> Option<usize> {
    if ptr.is_null() {
        return None;
    }
    let addr = ptr as usize;
    let stride = size_of::<SyncGraph>();
    let span = GRAPH_CHUNK.checked_mul(stride)?;
    for (c, slot) in GRAPH_CHUNKS_TBL.iter().enumerate() {
        let base = slot.load(Ordering::Acquire) as usize;
        if base == 0 || addr < base {
            continue;
        }
        let diff = addr - base;
        if diff < span && diff.checked_rem(stride) == Some(0) {
            let idx = c * GRAPH_CHUNK + diff / stride;
            return (idx < GRAPH_CAP).then_some(idx);
        }
    }
    None
}

pub(crate) fn graph_unlock_idx(idx: usize) {
    if let Some(lock) = GRAPH_LOCKS.get(idx) {
        lock.store(false, Ordering::Release);
    }
}

fn graph_publish(idx: usize, slot: &mut GraphEntry, exec: *mut c_void) {
    slot.exec = exec;
    if let Some(key) = GRAPH_KEYS.get(idx) {
        key.store(exec, Ordering::Release);
    }
    let high = GRAPH_HIGH.load(Ordering::Relaxed);
    if idx >= high {
        GRAPH_HIGH.store(idx + 1, Ordering::Release);
    }
}

fn shrink_graph_high() {
    let mut high = GRAPH_HIGH.load(Ordering::Acquire).min(GRAPH_CAP);
    while high > 0 {
        let Some(key) = GRAPH_KEYS.get(high - 1) else {
            break;
        };
        if !key.load(Ordering::Acquire).is_null() {
            break;
        }
        high -= 1;
    }
    GRAPH_HIGH.store(high, Ordering::Release);
}

fn graph_registered(exec: *mut c_void) -> bool {
    if exec.is_null() {
        return false;
    }
    let high = GRAPH_HIGH.load(Ordering::Acquire).min(GRAPH_CAP);
    for key in GRAPH_KEYS.iter().take(high) {
        if key.load(Ordering::Acquire) == exec {
            return true;
        }
    }
    false
}

fn graph_lock(exec: *mut c_void) -> Option<(usize, &'static mut GraphEntry)> {
    if exec.is_null() || !LIVE_GRAPHS.load(Ordering::Relaxed) {
        return None;
    }
    let high = GRAPH_HIGH.load(Ordering::Acquire).min(GRAPH_CAP);
    for i in 0..high {
        let Some(key) = GRAPH_KEYS.get(i) else {
            break;
        };
        if key.load(Ordering::Acquire) != exec {
            continue;
        }
        let Some(lock) = GRAPH_LOCKS.get(i) else {
            break;
        };
        while lock.swap(true, Ordering::Acquire) {
            ffi::yield_now();
        }
        if key.load(Ordering::Acquire) == exec {
            if let Some(cell) = graph_cell_get(i) {
                return Some((i, unsafe { &mut *cell.0.get() }));
            }
        }
        lock.store(false, Ordering::Release);
    }
    None
}

pub(crate) unsafe fn graph_free_storage(idx: usize, g: &mut GraphEntry) {
    if let Some(key) = GRAPH_KEYS.get(idx) {
        key.store(null_mut(), Ordering::Release);
    }
    if !g.nodes.is_null() {
        if let Some(bytes) = graph::graph_storage_bytes(g.capacity, size_of::<Work>()) {
            unsafe { ffi::munmap_anon(g.nodes.cast(), bytes) };
        }
    }
    g.nodes = null_mut();
    g.originals = null_mut();
    g.copies = null_mut();
    g.capacity = 0;
    g.exec = null_mut();
}

unsafe fn graph_storage(g: &mut GraphEntry, count: usize) -> bool {
    let Some(bytes) = graph::graph_storage_bytes(count, size_of::<Work>()) else {
        return false;
    };
    let mem = ffi::mmap_anon(bytes);
    if mem.is_null() {
        return false;
    }
    g.nodes = mem.cast::<Work>();
    g.capacity = count;
    g.originals = unsafe { g.nodes.add(count).cast::<u64>() };
    g.copies = unsafe { g.originals.add(count) };
    true
}

// ---------------------------------------------------------------------------
// Driver graph symbol wrappers (shared by graph.rs, ptx_graph.rs, dyn_graph.rs, activities.rs)
// ---------------------------------------------------------------------------
pub(crate) unsafe fn nodes_raw(graph_h: u64, out: *mut u64, count: *mut usize) -> c_int {
    let Some(driver): Option<NodesFn> = (unsafe { load_fn(&SYM_NODES, c"cuGraphGetNodes") }) else {
        return 3;
    };
    unsafe { driver(graph_h as usize as *mut c_void, out.cast(), count) }
}

pub(crate) unsafe fn node_type_raw(node: u64, out: *mut c_int) -> c_int {
    let Some(driver): Option<NodeTypeFn> =
        (unsafe { load_fn(&SYM_NODE_TYPE, c"cuGraphNodeGetType") })
    else {
        return 3;
    };
    unsafe { driver(node as usize as *mut c_void, out) }
}

pub(crate) unsafe fn edges_raw(graph_h: u64, a: *mut u64, b: *mut u64, n: *mut usize) -> c_int {
    let Some(driver): Option<EdgesFn> = (unsafe { load_fn(&SYM_EDGES, c"cuGraphGetEdges") }) else {
        return 3;
    };
    unsafe { driver(graph_h as usize as *mut c_void, a.cast(), b.cast(), n) }
}

pub(crate) unsafe fn link_nodes_raw(graph_h: u64, a: *const u64, b: *const u64, n: usize) -> c_int {
    let Some(driver): Option<LinkNodesFn> =
        (unsafe { load_fn(&SYM_LINK_NODES, c"cuGraphAddDependencies") })
    else {
        return 3;
    };
    unsafe { driver(graph_h as usize as *mut c_void, a.cast(), b.cast(), n) }
}

pub(crate) fn graph_child(node: u64) -> *mut c_void {
    let Some(child): Option<ChildGraphFn> =
        (unsafe { load_fn(&SYM_CHILD_GRAPH, c"cuGraphChildGraphNodeGetGraph") })
    else {
        return null_mut();
    };
    let mut sub = null_mut();
    if unsafe { child(node as usize as *mut c_void, &mut sub) } == 0 {
        sub
    } else {
        null_mut()
    }
}

extern "C" fn nodes_cb(graph_h: u64, out: *mut u64, count: *mut usize) -> c_int {
    let rc = unsafe { nodes_raw(graph_h, out, count) };
    if rc == 0 && out.is_null() && !count.is_null() {
        let bidx = unsafe { (*BUILD_CTX.0.get()).slot_idx };
        if let Some(i) = bidx {
            if let Some(cell) = graph_cell_get(i) {
                unsafe { (*cell.0.get()).sources = *count };
            }
        }
    }
    rc
}

extern "C" fn node_type_cb(node: u64, out: *mut c_int) -> c_int {
    unsafe { node_type_raw(node, out) }
}

extern "C" fn params_cb(node: u64, function: *mut u64) -> c_int {
    let Some(driver): Option<GetKernelParamsFn> =
        (unsafe { load_fn(&SYM_GET_KP, c"cuGraphKernelNodeGetParams") })
    else {
        return 1;
    };
    let mut kp = KernelParams {
        function: null_mut(),
        grid: [0; 3],
        block: [0; 3],
        shared: 0,
        args: null_mut(),
        extra: null_mut(),
    };
    let bidx = unsafe { (*BUILD_CTX.0.get()).slot_idx };
    let Some(i) = bidx else { return 1 };
    let Some(cell) = graph_cell_get(i) else {
        return 1;
    };
    let p = cell.0.get();
    let idx = unsafe { (*p).count as usize };
    let cap = unsafe { (*p).capacity };
    let nodes = unsafe { (*p).nodes };
    if idx >= EVENT_NODES
        || idx >= cap
        || nodes.is_null()
        || unsafe { driver(node as usize as *mut c_void, &mut kp) } != 0
    {
        return 1;
    }
    if !function.is_null() {
        unsafe { *function = kp.function as usize as u64 };
    }
    unsafe { (*p).count = (idx + 1) as u32 };
    let mut w = empty_work();
    w.kind = 10;
    w.grid = kp.grid;
    w.block = kp.block;
    w.dynamic = kp.shared;
    w.node = node;
    let clone = unsafe { (*p).clone };
    let copies = unsafe { (*p).copies };
    let originals = unsafe { (*p).originals };
    if !clone.is_null() && !copies.is_null() && !originals.is_null() {
        let lim = unsafe { (*p).sources }.min(cap);
        for j in 0..lim {
            if unsafe { *copies.add(j) } == node {
                w.node = unsafe { *originals.add(j) };
            }
        }
    }
    w.name = ffi::dyn_kernel_name(kp.function) as usize;
    unsafe { *nodes.add(idx) = w };
    0
}

extern "C" fn edges_cb(graph_h: u64, a: *mut u64, b: *mut u64, n: *mut usize) -> c_int {
    unsafe { edges_raw(graph_h, a, b, n) }
}

extern "C" fn add_event_cb(
    node: *mut u64,
    graph_h: u64,
    deps: *const u64,
    n: usize,
    event: u64,
) -> c_int {
    let Some(driver): Option<AddEventFn> =
        (unsafe { load_fn(&SYM_ADD_EVENT, c"cuGraphAddEventRecordNode") })
    else {
        return 3;
    };
    let rc = unsafe {
        driver(
            node.cast(),
            graph_h as usize as *mut c_void,
            deps.cast(),
            n,
            event as usize as *mut c_void,
        )
    };
    if rc == 0 && !node.is_null() {
        let bidx = unsafe { (*BUILD_CTX.0.get()).slot_idx };
        if let Some(bi) = bidx {
            if let Some(cell) = graph_cell_get(bi) {
                let p = cell.0.get();
                let m = unsafe { (*p).markers };
                if !unsafe { (*p).clone }.is_null() && m < 64 {
                    unsafe {
                        (*p).markers = m + 1;
                        let en = core::ptr::addr_of_mut!((*p).event_nodes).cast::<u64>();
                        *en.add(m) = *node;
                        let ev = core::ptr::addr_of_mut!((*p).events).cast::<u64>();
                        *ev.add(m) = event;
                    }
                }
            }
        }
    }
    rc
}

extern "C" fn link_nodes_cb(graph_h: u64, a: *const u64, b: *const u64, n: usize) -> c_int {
    unsafe { link_nodes_raw(graph_h, a, b, n) }
}

extern "C" fn remove_node_cb(node: u64) -> c_int {
    let bidx = unsafe { (*BUILD_CTX.0.get()).slot_idx };
    if let Some(bi) = bidx {
        if let Some(cell) = graph_cell_get(bi) {
            if unsafe { (*cell.0.get()).retained } {
                return 0;
            }
        }
    }
    let Some(driver): Option<DestroyNodeFn> =
        (unsafe { load_fn(&SYM_DESTROY_NODE, c"cuGraphDestroyNode") })
    else {
        return 3;
    };
    unsafe { driver(node as usize as *mut c_void) }
}

// ---------------------------------------------------------------------------
// Bank helpers (formerly cupti/src/banks.h)
// ---------------------------------------------------------------------------
fn bank_mut(slot: &mut GraphEntry, index: usize) -> Option<&mut GraphCore> {
    if index == 0 {
        Some(&mut slot.core)
    } else {
        slot.extra.get_mut(index - 1)
    }
}

pub(crate) unsafe fn prepare_clone(slot: *mut GraphEntry, source: *mut c_void, events: bool) {
    let Some(clone): Option<CloneGraphFn> = (unsafe { load_fn(&SYM_CLONE_GRAPH, c"cuGraphClone") })
    else {
        return;
    };
    let Some(find): Option<FindInCloneFn> =
        (unsafe { load_fn(&SYM_FIND_CLONE, c"cuGraphNodeFindInClone") })
    else {
        return;
    };
    let free_opt: Option<DestroyGraphFn> =
        unsafe { load_fn(&SYM_DESTROY_GRAPH, c"cuGraphDestroy") };
    unsafe { (*slot).free_clone = free_opt };
    if events {
        unsafe {
            (*slot).retarget = load_fn(&SYM_RETARGET_EVENT, c"cuGraphExecEventRecordNodeSetEvent");
        }
    }
    let Some(free_clone) = free_opt else {
        return;
    };
    if events && unsafe { (*slot).retarget }.is_none() {
        return;
    }
    let mut n = 0usize;
    let cap = unsafe { (*slot).capacity };
    let originals = unsafe { (*slot).originals };
    let copies = unsafe { (*slot).copies };
    if unsafe { nodes_raw(source as usize as u64, null_mut(), &mut n) } != 0 {
        return;
    }
    unsafe { (*slot).sources = n };
    if n == 0
        || n > EVENT_NODES
        || n > cap
        || originals.is_null()
        || copies.is_null()
        || unsafe { nodes_raw(source as usize as u64, originals, &mut n) } != 0
        || n > EVENT_NODES
        || n > cap
    {
        return;
    }
    let mut copy = null_mut();
    if unsafe { clone(&mut copy, source) } != 0 || copy.is_null() {
        return;
    }
    for i in 0..n {
        let mut node = null_mut();
        let orig = unsafe { *originals.add(i) } as usize as *mut c_void;
        if unsafe { find(&mut node, orig, copy) } != 0 {
            let _ = unsafe { free_clone(copy) };
            return;
        }
        unsafe { *copies.add(i) = node as usize as u64 };
    }
    unsafe { (*slot).clone = copy };
}

pub(crate) unsafe fn call_build_inst(
    out: *mut *mut c_void,
    source: *mut c_void,
    err: *mut *mut c_void,
    log: *mut c_char,
    len: usize,
) -> c_int {
    let inst = unsafe { (*BUILD_CTX.0.get()).inst };
    match inst {
        Some(InstKind::Standard(f)) => unsafe { f(out, source, err, log, len) },
        Some(InstKind::Flags(f, flags)) => unsafe { f(out, source, flags) },
        Some(InstKind::Params(f, params)) => unsafe { f(out, source, params) },
        None => 1,
    }
}

unsafe extern "C" fn via_source_cb(
    out: *mut H,
    source: H,
    err: *mut H,
    log: H,
    len: usize,
) -> c_int {
    let rc = unsafe { call_build_inst(out.cast(), source.cast(), err.cast(), log.cast(), len) };
    let bidx = unsafe { (*BUILD_CTX.0.get()).slot_idx };
    if let Some(i) = bidx {
        if let Some(cell) = graph_cell_get(i) {
            let p = cell.0.get();
            unsafe { (*p).retained = rc == 0 && !(*p).clone.is_null() };
        }
    }
    rc
}

fn replacement_event(slot: &GraphEntry, index: usize, event: u64) -> u64 {
    let lim = slot.markers.min(64);
    let Some(bank_events) = slot.events.get(index) else {
        return 0;
    };
    for (i, &ev) in bank_events.iter().enumerate().take(lim) {
        if slot.events[0][i] == event {
            return ev;
        }
    }
    0
}

unsafe fn prepare_banks(slot: &mut GraphEntry) {
    let sources = slot.sources.min(slot.capacity);
    if !slot.copies.is_null() && !slot.originals.is_null() {
        for kernel in &mut slot.core.slots {
            for j in 0..sources {
                if kernel.node == unsafe { *slot.copies.add(j) } {
                    kernel.node = unsafe { *slot.originals.add(j) };
                }
            }
        }
    }
    let banks_limit = graph_banks_val().min(8);
    let markers = slot.markers.min(64);
    for index in 1..banks_limit {
        let mut completion = 0u64;
        let mut count = 0usize;
        while count < markers {
            let mut ev = 0u64;
            if unsafe { timing::make_event(&mut ev) } != 0 {
                break;
            }
            if let Some(ev_slot) = slot.events.get_mut(index).and_then(|r| r.get_mut(count)) {
                *ev_slot = ev;
            }
            count += 1;
        }
        let need_comp = slot.core.completion != 0;
        if count != markers || (need_comp && unsafe { timing::make_event(&mut completion) } != 0) {
            while count > 0 {
                count -= 1;
                if let Some(ev_slot) = slot.events.get_mut(index).and_then(|r| r.get_mut(count)) {
                    let _ = unsafe { timing::drop_event(*ev_slot) };
                    *ev_slot = 0;
                }
            }
            break;
        }
        let mut cloned = copy_graph_core(&slot.core);
        cloned.completion = completion;
        for kernel in &mut cloned.slots {
            if kernel.start == 0 {
                continue;
            }
            kernel.start = replacement_event(slot, index, kernel.start);
            kernel.end = replacement_event(slot, index, kernel.end);
        }
        if let Some(state) = bank_mut(slot, index) {
            *state = cloned;
            slot.banks += 1;
        }
    }
}

unsafe fn rotate_bank(slot: &mut GraphEntry) -> bool {
    if slot.banks <= 1 {
        return true;
    }
    let active = slot.active;
    let pending = bank_mut(slot, active).is_some_and(|b| b.state.pending != 0);
    if !pending {
        return true;
    }
    let Some(next) = graph::bank_next(active, slot.banks) else {
        return false;
    };
    let Some(retarget) = slot.retarget else {
        return false;
    };
    let markers = slot.markers.min(64);
    for i in 0..markers {
        let Some(&en_raw) = slot.event_nodes.get(i) else {
            break;
        };
        let Some(&next_raw) = slot.events.get(next).and_then(|r| r.get(i)) else {
            return false;
        };
        if unsafe {
            retarget(
                slot.exec,
                en_raw as usize as *mut c_void,
                next_raw as usize as *mut c_void,
            )
        } != 0
        {
            let mut k = i;
            while k > 0 {
                k -= 1;
                if let (Some(&rk), Some(&orig)) = (
                    slot.event_nodes.get(k),
                    slot.events.get(active).and_then(|r| r.get(k)),
                ) {
                    if unsafe {
                        retarget(
                            slot.exec,
                            rk as usize as *mut c_void,
                            orig as usize as *mut c_void,
                        )
                    } != 0
                    {
                        slot.invalid = true;
                    }
                }
            }
            return !slot.invalid;
        }
    }
    slot.active = next;
    true
}

// ---------------------------------------------------------------------------
// Capture stream table & node description
// ---------------------------------------------------------------------------
pub(crate) fn capture_stream_lookup(graph_h: *mut c_void, node: u64) -> u32 {
    capture_stream_inner(graph_h, node, null_mut())
}

fn capture_stream_inner(graph_h: *mut c_void, node: u64, stream: *mut c_void) -> u32 {
    let mut i = graph::capture_bucket_start(node);
    let mut result = 0u32;
    lock_capture();
    let table = unsafe { &mut *CAPTURE_NODES.0.get() };
    for _ in 0..CAPTURE_CAP {
        if let Some(c) = table.get_mut(i) {
            if c.node == 0
                || (c.node == node && c.graph == graph_h)
                || (c.graph.is_null() && !stream.is_null())
            {
                if !stream.is_null() {
                    *c = CaptureNode {
                        graph: graph_h,
                        node,
                        stream: ffi::uid(stream),
                    };
                }
                result = c.stream;
                break;
            }
        }
        i = (i + 1) & (CAPTURE_CAP - 1);
    }
    unlock_capture();
    result
}

unsafe fn graph_order_nodes(graph_h: *mut c_void, list: *mut u64, n: usize) -> bool {
    if n == 1 {
        let mut actual = 1usize;
        return unsafe { nodes_raw(graph_h as usize as u64, list, &mut actual) } == 0
            && actual == 1;
    }
    unsafe { dyn_order_nodes(graph_h, list, n) }
}

unsafe fn graph_describe_nodes(
    g: &mut GraphEntry,
    graph_h: *mut c_void,
    remaining: &mut usize,
    depth: u32,
    container: u64,
) -> bool {
    let mut n = 0usize;
    if depth > 64 || unsafe { nodes_raw(graph_h as usize as u64, null_mut(), &mut n) } != 0 {
        return false;
    }
    if n > *remaining {
        g.whole = true;
        return false;
    }
    if n == 0 {
        return true;
    }
    *remaining -= n;
    let Some(bytes) = n.checked_mul(size_of::<u64>()) else {
        return false;
    };
    let list = ffi::mmap_anon(bytes).cast::<u64>();
    if list.is_null() {
        return false;
    }
    let mut ok = unsafe { graph_order_nodes(graph_h, list, n) };
    for i in 0..n {
        if !ok {
            break;
        }
        let node_h = unsafe { *list.add(i) };
        let mut ty: c_int = -1;
        if unsafe { node_type_raw(node_h, &mut ty) } != 0 {
            ok = false;
            break;
        }
        if ty == 4 {
            let sub = graph_child(node_h);
            let next_cont = if container != 0 { container } else { node_h };
            ok = !sub.is_null()
                && unsafe { graph_describe_nodes(g, sub, remaining, depth + 1, next_cont) };
            continue;
        }
        let kind = graph::graph_describe_kind(ty);
        if kind == 0 {
            continue;
        }
        let idx = g.count as usize;
        if idx >= g.capacity || g.nodes.is_null() || g.originals.is_null() || g.copies.is_null() {
            ok = false;
            break;
        }
        unsafe { *g.originals.add(idx) = container };
        let mut w = empty_work();
        w.kind = kind;
        w.node = node_h;
        w.graph = ffi::uid(graph_h);
        w.stream = capture_stream_lookup(graph_h, node_h);
        if ty == 0 {
            let Some(get_kp): Option<GetKernelParamsFn> =
                (unsafe { load_fn(&SYM_GET_KP, c"cuGraphKernelNodeGetParams") })
            else {
                ok = false;
                break;
            };
            let mut kp = KernelParams {
                function: null_mut(),
                grid: [0; 3],
                block: [0; 3],
                shared: 0,
                args: null_mut(),
                extra: null_mut(),
            };
            if unsafe { get_kp(node_h as usize as *mut c_void, &mut kp) } != 0 {
                ok = false;
                break;
            }
            unsafe { *g.copies.add(idx) = kp.function as usize as u64 };
            w.block = kp.block;
            w.grid = kp.grid;
            w.dynamic = kp.shared;
        }
        unsafe { *g.nodes.add(idx) = w };
        g.count += 1;
    }
    unsafe { ffi::munmap_anon(list.cast(), bytes) };
    ok
}

unsafe fn graph_metadata(g: &mut GraphEntry, source: *mut c_void) {
    let mut budget = graph_node_budget() as usize;
    g.count = 0;
    g.whole = false;
    g.source = source;
    if !g.nodes.is_null() && g.capacity < budget {
        if let Some(bytes) = graph::graph_storage_bytes(g.capacity, size_of::<Work>()) {
            unsafe { ffi::munmap_anon(g.nodes.cast(), bytes) };
        }
        g.nodes = null_mut();
        g.originals = null_mut();
        g.copies = null_mut();
        g.capacity = 0;
    }
    if g.nodes.is_null() && !unsafe { graph_storage(g, budget) } {
        return;
    }
    if budget > g.capacity {
        budget = g.capacity;
    }
    if !unsafe { graph_describe_nodes(g, source, &mut budget, 0, 0) } {
        g.count = 0;
    }
}

unsafe fn graph_update_child(g: &mut GraphEntry, container: u64, child: *mut c_void) {
    let count = (g.count as usize).min(g.capacity);
    if g.originals.is_null() || count == 0 {
        return;
    }
    let orig_slice = unsafe { core::slice::from_raw_parts(g.originals, count) };
    let Some((first, end)) = graph::graph_child_range(orig_slice, count, container) else {
        return;
    };
    let mut remaining = g.capacity;
    g.count = first as u32;
    let ok =
        !child.is_null() && unsafe { graph_describe_nodes(g, child, &mut remaining, 1, container) };
    g.count = if ok && (g.count as usize) == end {
        count as u32
    } else {
        0
    };
}

// ---------------------------------------------------------------------------
// Drain & whole-graph label formatting
// ---------------------------------------------------------------------------
fn drain_event_bank(slot: &mut GraphEntry, index: usize) {
    let count = (slot.count as usize).min(slot.capacity);
    let Some(launch) = slot.launch.get(index).copied() else {
        return;
    };
    while let Some(record) = NODES.pop() {
        if record.kind != 9 || slot.nodes.is_null() {
            continue;
        }
        for i in 0..count {
            let mut work = unsafe { *slot.nodes.add(i) };
            if work.node != record.object {
                continue;
            }
            graph_work_rs(&mut work, &launch, record.b as u32, launch.stream);
            emit_work_rs(&work, record.time, record.time.wrapping_add(record.a), 0);
            break;
        }
    }
    if let Some(state) = bank_mut(slot, index) {
        ffi::dyn_count_drops(state.state.lost as usize);
        state.state.lost = 0;
    }
}

unsafe fn describe_graph(slot: &mut GraphEntry, graph_h: *mut c_void) {
    if slot.sources == 0
        && unsafe { nodes_raw(graph_h as usize as u64, null_mut(), &mut slot.sources) } != 0
    {
        return;
    }
    let mut n = slot.sources;
    if n == 0 || n > MAX_GRAPH_NODES {
        return;
    }
    let list = unsafe { &mut *DESCRIBE_BUF.0.get() };
    let mut known = unsafe { nodes_raw(graph_h as usize as u64, list.as_mut_ptr(), &mut n) } == 0
        && n == slot.sources;
    let lim = n.min(MAX_GRAPH_NODES);
    for &handle in list.iter().take(lim) {
        if !known {
            break;
        }
        let mut ty: c_int = -1;
        known = unsafe { node_type_raw(handle, &mut ty) } == 0;
        if known && ty == 0 {
            slot.kernels += 1;
        }
    }
    if !known {
        return;
    }
    for cell in &LABELS {
        let p = cell.0.get();
        if unsafe { (*p).sources } == 0 {
            let entry = unsafe { &mut *p };
            entry.sources = n;
            entry.kernels = slot.kernels;
            let _ = graph::format_graph_label(n, slot.kernels, &mut entry.text);
        }
        if unsafe { (*p).sources == n && (*p).kernels == slot.kernels } {
            slot.label = unsafe { core::ptr::addr_of!((*p).text) }.cast::<c_char>();
            break;
        }
    }
}

// ---------------------------------------------------------------------------
// Core instantiate / replay / destroy paths (called from shim.c wrappers)
// ---------------------------------------------------------------------------
fn call_direct_inst(
    kind: InstKind,
    out: *mut *mut c_void,
    graph_h: *mut c_void,
    err: *mut *mut c_void,
    log: *mut c_char,
    n: usize,
) -> c_int {
    match kind {
        InstKind::Standard(f) => unsafe { f(out, graph_h, err, log, n) },
        InstKind::Flags(f, flags) => unsafe { f(out, graph_h, flags) },
        InstKind::Params(f, params) => unsafe { f(out, graph_h, params) },
    }
}

fn find_free_graph_slot(check_dyn: bool) -> Option<(usize, *mut GraphEntry)> {
    let limit = graph_limit_val();
    for i in 0..limit {
        let Some(key) = GRAPH_KEYS.get(i) else {
            break;
        };
        if !key.load(Ordering::Acquire).is_null() {
            continue;
        }
        let Some(cell) = graph_cell_ensure(i) else {
            break;
        };
        let p = cell.0.get();
        if unsafe {
            (*p).exec.is_null()
                && (*p).core.state.owner == 0
                && (!check_dyn || (*p).dyn_stamps.is_null())
        } {
            return Some((i, p));
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
unsafe fn instantiate_fallback(
    slot: *mut GraphEntry,
    graph_h: *mut c_void,
    out: *mut *mut c_void,
    err: *mut *mut c_void,
    log: *mut c_char,
    n: usize,
    budget: usize,
    legacy: bool,
    ts_ineligible: bool,
) -> c_int {
    let has_destroy =
        unsafe { load_fn::<DestroyNodeFn>(&SYM_DESTROY_NODE, c"cuGraphDestroyNode") }.is_some();
    if ts_ineligible
        && budget != 0
        && !ffi::env_eq(c"RUPTI_GRAPH_TIMING", b"events")
        && crate::common::valid(out, 1)
        && has_destroy
    {
        let ds = unsafe { dyn_splice_graph(graph_h, ffi::dyn_current_context(), -1, budget) };
        if !ds.is_null() {
            let rc = unsafe { call_build_inst(out, graph_h, err, log, n) };
            unsafe { dyn_strip_injected() };
            if rc == 0 && !unsafe { *out }.is_null() {
                unsafe { (*slot).dyn_stamps = ds };
                return 0;
            }
            unsafe { dyn_release(ds, false) };
            if rc == 0 {
                return 0;
            }
        }
    }
    if legacy && graph_banks_val() > 1 {
        unsafe { prepare_clone(slot, graph_h, true) };
    }
    let clone = unsafe { (*slot).clone };
    let source = if !clone.is_null() { clone } else { graph_h };
    if legacy && has_destroy {
        let core_ref = unsafe { &mut *core::ptr::addr_of_mut!((*slot).core) };
        core_instantiate(
            GRAPH_API,
            core_ref,
            graph_budget_val() as usize,
            via_source_cb,
            out.cast(),
            source.cast(),
            err.cast(),
            log.cast(),
            n,
        )
    } else {
        unsafe { call_build_inst(out, graph_h, err, log, n) }
    }
}

unsafe fn instantiate_inner(
    mask: u64,
    kind: InstKind,
    out: *mut *mut c_void,
    graph_h: *mut c_void,
    err: *mut *mut c_void,
    log: *mut c_char,
    n: usize,
) -> c_int {
    if (mask & (ACTIVITY_BIT_10 | ACTIVITY_BIT_3)) == 0 || GRAPH_BUSY.swap(true, Ordering::Acquire)
    {
        return call_direct_inst(kind, out, graph_h, err, log, n);
    }
    let Some((idx, slot_ptr)) = find_free_graph_slot(false) else {
        ffi::dyn_lost_graph();
        unlock_graph_busy();
        return call_direct_inst(kind, out, graph_h, err, log, n);
    };
    unsafe {
        (*slot_ptr).reset_header();
        (*slot_ptr).banks = 1;
        let bctx = &mut *BUILD_CTX.0.get();
        bctx.slot_idx = Some(idx);
        bctx.inst = Some(kind);
    }
    let budget = graph_node_budget() as usize;
    let legacy = budget != 0
        && graph_budget_val() != 0
        && unsafe { graph_storage(&mut *slot_ptr, EVENT_NODES) };
    let mut ts_ineligible = !legacy;
    let mut rc = 0;
    if !legacy
        || !unsafe {
            ptx_graph::try_stamps(idx, slot_ptr, graph_h, out, err, log, n, &mut ts_ineligible)
        }
    {
        rc = unsafe {
            instantiate_fallback(
                slot_ptr,
                graph_h,
                out,
                err,
                log,
                n,
                budget,
                legacy,
                ts_ineligible,
            )
        };
    }
    unsafe {
        let bctx = &mut *BUILD_CTX.0.get();
        bctx.slot_idx = None;
        bctx.inst = None;
    }
    let slot = unsafe { &mut *slot_ptr };
    if !slot.clone.is_null() && slot.core.state.exec == 0 {
        if let Some(free) = slot.free_clone {
            let _ = unsafe { free(slot.clone) };
        }
        slot.clone = null_mut();
    }
    if !slot.clone.is_null() {
        unsafe { prepare_banks(slot) };
    }
    if rc == 0 && !out.is_null() && !unsafe { *out }.is_null() {
        let _saved = SavedErrno::new();
        if !slot.has_ts && slot.dyn_stamps.is_null() && slot.core.state.exec == 0 {
            unsafe { describe_graph(slot, graph_h) };
        }
        graph_publish(idx, slot, unsafe { *out });
        if !LIVE_GRAPHS.swap(true, Ordering::AcqRel) {
            ffi::refresh();
        }
    } else {
        if slot.has_ts {
            unsafe { ptx_graph::release_stamps(idx, slot, false) };
        }
        unsafe { graph_free_storage(idx, slot) };
    }
    unlock_graph_busy();
    rc
}

#[allow(clippy::too_many_arguments)]
unsafe fn replay_event_bank(
    idx: usize,
    slot: &mut GraphEntry,
    ctx: *mut c_void,
    queue: *mut c_void,
    api_id: u32,
    work: &Work,
    real: LaunchExecFn,
    exec: *mut c_void,
    stream: *mut c_void,
    saved: c_int,
) -> c_int {
    let bank_idx = slot.active;
    let Some(state) = bank_mut(slot, bank_idx) else {
        graph_unlock_idx(idx);
        errno_set(saved);
        return unsafe { real(exec, stream) };
    };
    let pending = state.state.pending != 0;
    let mut anchor = 0u64;
    let mut base = 0u64;
    let _ =
        unsafe { timing::gpu_anchor(ctx as usize, queue as usize as u64, &mut anchor, &mut base) };
    if !pending {
        state.epoch = anchor;
        state.ptimer = base;
    }
    errno_set(saved);
    event_enter();
    let rc = core_launch(
        GRAPH_API,
        state,
        api_id as u64,
        real_as_launch(real),
        exec.cast(),
        stream.cast(),
    );
    let post = errno_get();
    if pending || state.state.lost != 0 {
        drain_event_bank(slot, bank_idx);
    }
    if let Some(lslot) = slot.launch.get_mut(bank_idx) {
        *lslot = *work;
    }
    event_leave();
    graph_unlock_idx(idx);
    errno_set(post);
    rc
}

#[inline]
fn real_as_launch(f: LaunchExecFn) -> crate::graph_ffi::Launch {
    unsafe { core::ptr::read((&raw const f).cast()) }
}

#[inline]
fn real_as_destroy(f: DestroyExecFn) -> crate::graph_ffi::Destroy {
    unsafe { core::ptr::read((&raw const f).cast()) }
}

unsafe fn destroy_slot_event_graph(
    slot: &mut GraphEntry,
    real: DestroyExecFn,
    exec: *mut c_void,
    saved: c_int,
) -> c_int {
    event_enter();
    let banks = slot.banks.min(8);
    for bi in 1..banks {
        let needs_poll = bank_mut(slot, bi).is_some_and(|st| st.state.pending != 0);
        if needs_poll {
            if let Some(st) = bank_mut(slot, bi) {
                let _ = core_poll(GRAPH_API, st);
            }
            drain_event_bank(slot, bi);
        }
    }
    errno_set(saved);
    let rc = core_destroy(
        GRAPH_API,
        &mut slot.core,
        real_as_destroy(real),
        exec.cast(),
    );
    let post = errno_get();
    drain_event_bank(slot, 0);
    if rc == 0 {
        if !slot.clone.is_null() {
            if let Some(free) = slot.free_clone {
                let _ = unsafe { free(slot.clone) };
            }
            slot.clone = null_mut();
        }
        for bi in 1..banks {
            if let Some(st) = bank_mut(slot, bi) {
                if st.state.pending != 0 {
                    ffi::dyn_lost_graph();
                }
                st.state.pending = 0;
                st.state.exec = 0;
                let _ = core_release(GRAPH_API, st);
            }
        }
        slot.banks = 0;
    }
    event_leave();
    errno_set(post);
    rc
}

fn refresh_live_graphs() {
    let limit = graph_limit_val();
    let any = GRAPH_KEYS
        .iter()
        .take(limit)
        .any(|k| !k.load(Ordering::Acquire).is_null());
    if any {
        LIVE_GRAPHS.store(true, Ordering::Release);
    } else if LIVE_GRAPHS.swap(false, Ordering::AcqRel) {
        ffi::refresh();
    }
}

// ---------------------------------------------------------------------------
// Public C entry points called by shim.c & etbl.h
// ---------------------------------------------------------------------------
pub(crate) fn graph_configure(limit: usize, banks: usize, budget: u32) {
    GRAPH_LIMIT.store(limit.min(GRAPH_CAP), Ordering::Relaxed);
    GRAPH_BANKS.store(
        if banks == 0 || banks > 8 { 1 } else { banks },
        Ordering::Relaxed,
    );
    GRAPH_BUDGET.store(budget, Ordering::Relaxed);
}

pub(crate) fn graph_set_budget(budget: u32) {
    GRAPH_BUDGET.store(budget, Ordering::Relaxed);
}

pub(crate) fn graph_has_live() -> bool {
    LIVE_GRAPHS.load(Ordering::Relaxed)
}

pub(crate) fn graph_node_budget() -> u32 {
    if ffi::env_eq(c"RUPTI_GRAPH_TIMING", b"whole") {
        return 0;
    }
    let ptr = ffi::getenv_raw(c"RUPTI_GRAPH_NODE_BUDGET");
    if ptr.is_null() {
        return MAX_GRAPH_NODES as u32;
    }
    let mut n = 0u32;
    let mut i = 0usize;
    loop {
        let byte = unsafe { *ptr.add(i) as u8 };
        if byte == 0 {
            return n;
        }
        let Some(next) = graph::parse_budget_step(n, byte) else {
            return 0;
        };
        n = next;
        i += 1;
    }
}

pub(crate) fn capture_stream(graph_h: *mut c_void, node: u64, stream: *mut c_void) -> u32 {
    capture_stream_inner(graph_h, node, stream)
}

pub(crate) fn capture_forget(graph_h: *mut c_void) {
    lock_capture();
    let table = unsafe { &mut *CAPTURE_NODES.0.get() };
    for entry in table.iter_mut() {
        if entry.graph == graph_h {
            entry.graph = null_mut();
        }
    }
    unlock_capture();
}

fn poll_event_bank(slot: &mut GraphEntry, bi: usize, filter: (u32, u32), force: bool) {
    let Some(&launch) = slot.launch.get(bi) else {
        return;
    };
    if !crate::buffers::selected(filter, (launch.context, launch.stream)) {
        return;
    }
    let Some(st) = bank_mut(slot, bi) else { return };
    if st.state.pending == 0 {
        return;
    }
    let _ = core_poll(GRAPH_API, st);
    if force && st.state.pending != 0 {
        st.state.pending = 0;
        for i in 0..(slot.count as usize).min(slot.capacity) {
            let mut work = unsafe { *slot.nodes.add(i) };
            graph_work_rs(&mut work, &launch, launch.id, launch.stream);
            emit_work_rs(&work, 0, 0, 0);
        }
    }
    drain_event_bank(slot, bi);
}

pub(crate) unsafe fn poll_graphs(release: bool, filter: (u32, u32), force: bool) {
    if !LIVE_GRAPHS.load(Ordering::Relaxed) || GRAPH_BUSY.swap(true, Ordering::Acquire) {
        return;
    }
    let limit = graph_limit_val();
    for i in 0..limit {
        let Some(key) = GRAPH_KEYS.get(i) else { break };
        if key.load(Ordering::Acquire).is_null() {
            continue;
        }
        let Some(lock) = GRAPH_LOCKS.get(i) else {
            break;
        };
        if lock.swap(true, Ordering::Acquire) {
            continue;
        }
        if key.load(Ordering::Acquire).is_null() {
            lock.store(false, Ordering::Release);
            continue;
        }
        let Some(cell) = graph_cell_get(i) else {
            lock.store(false, Ordering::Release);
            break;
        };
        let slot = unsafe { &mut *cell.0.get() };
        if slot.has_ts {
            unsafe { ptx_graph::poll_stamps(i, slot, release, filter) };
        } else if !slot.dyn_stamps.is_null() {
            unsafe { dyn_poll(slot.dyn_stamps, release, filter) };
        } else {
            event_enter();
            let banks = slot.banks.min(8);
            for bi in 0..banks {
                poll_event_bank(slot, bi, filter, force);
                if release {
                    if let Some(st) = bank_mut(slot, bi) {
                        if st.state.pending != 0 {
                            ffi::dyn_lost_graph();
                        }
                        st.state.pending = 0;
                        st.epoch = 0;
                        st.ptimer = 0;
                    }
                }
            }
            event_leave();
        }
        lock.store(false, Ordering::Release);
    }
    unlock_graph_busy();
}

pub(crate) unsafe fn retire_modules() {
    unsafe {
        ptx_graph::retire_stamp_modules();
        dyn_retire_modules();
    }
}

#[no_mangle]
unsafe extern "C" fn context_gone(context: *mut c_void, ordinal: c_int) {
    if graph_budget_val() == 0 || GRAPH_BUSY.swap(true, Ordering::Acquire) {
        return;
    }
    let limit = graph_limit_val();
    unsafe {
        ptx_graph::context_gone_stamps(context, ordinal, limit, |gi| {
            let key = GRAPH_KEYS.get(gi)?;
            if key.load(Ordering::Acquire).is_null() {
                return None;
            }
            let lock = GRAPH_LOCKS.get(gi)?;
            while lock.swap(true, Ordering::Acquire) {
                ffi::yield_now();
            }
            if key.load(Ordering::Acquire).is_null() {
                lock.store(false, Ordering::Release);
                return None;
            }
            let cell = graph_cell_get(gi)?;
            Some(&mut *cell.0.get())
        });
    }
    shrink_graph_high();
    refresh_live_graphs();
    unlock_graph_busy();
}

pub(crate) unsafe fn graph_instantiate(
    mask: u64,
    real: InstStdFn,
    out: *mut *mut c_void,
    graph_h: *mut c_void,
    err: *mut *mut c_void,
    log: *mut c_char,
    n: usize,
) -> c_int {
    unsafe { instantiate_inner(mask, InstKind::Standard(real), out, graph_h, err, log, n) }
}

pub(crate) unsafe fn graph_instantiate_flags(
    mask: u64,
    real: InstFlagsFn,
    out: *mut *mut c_void,
    graph_h: *mut c_void,
    flags: u64,
) -> c_int {
    unsafe {
        instantiate_inner(
            mask,
            InstKind::Flags(real, flags),
            out,
            graph_h,
            null_mut(),
            null_mut(),
            0,
        )
    }
}

pub(crate) unsafe fn graph_instantiate_params(
    mask: u64,
    real: InstParamsFn,
    out: *mut *mut c_void,
    graph_h: *mut c_void,
    params: *mut c_void,
) -> c_int {
    unsafe {
        instantiate_inner(
            mask,
            InstKind::Params(real, params),
            out,
            graph_h,
            null_mut(),
            null_mut(),
            0,
        )
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) unsafe fn graph_replay(
    ctx: *mut c_void,
    site_name: *const c_char,
    ptsz: bool,
    api_id: u32,
    mask: u64,
    work: *mut Work,
    ticket: *mut usize,
    lane: *mut usize,
    real: LaunchExecFn,
    exec: *mut c_void,
    stream: *mut c_void,
) -> c_int {
    let queue = if stream.is_null() && ptsz {
        2usize as *mut c_void
    } else {
        stream
    };
    let locked = graph_lock(exec);
    let saved = errno_get();
    if let Some((idx, slot)) = locked {
        if slot.has_ts {
            let w = unsafe { &*work };
            let rc = unsafe { ptx_graph::launch_stamps(idx, slot, w, real, stream) };
            graph_unlock_idx(idx);
            return rc;
        }
        if !slot.dyn_stamps.is_null() {
            let ds = slot.dyn_stamps;
            unsafe { dyn_begin_launch(ds, false) };
            errno_set(saved);
            let rc = unsafe { real(slot.exec, stream) };
            if rc == 0 {
                let drops = unsafe { dyn_end_launch(ds, work, mask) };
                for _ in 0..drops {
                    ffi::dyn_lost_graph();
                }
            }
            graph_unlock_idx(idx);
            return rc;
        }
        let pid = current_pid();
        let w_ref = unsafe { &mut *work };
        let mode = graph::route(
            exec as usize as u64,
            slot.core.state.owner,
            pid as u64,
            slot.core.state.exec,
            w_ref.kind != 0,
            ffi::dyn_capturing(queue),
        );
        if mode == 1 && !slot.invalid && unsafe { rotate_bank(slot) } {
            return unsafe {
                replay_event_bank(
                    idx, slot, ctx, queue, api_id, w_ref, real, exec, stream, saved,
                )
            };
        }
        w_ref.name = if !slot.label.is_null() {
            slot.label as usize
        } else {
            site_name as usize
        };
        graph_unlock_idx(idx);
        return unsafe {
            replay_whole_fallback(
                mode, ctx, queue, w_ref, ticket, lane, real, exec, stream, saved,
            )
        };
    }
    let pid = current_pid();
    let w_ref = unsafe { &mut *work };
    let mode = graph::route(
        exec as usize as u64,
        0,
        pid as u64,
        0,
        w_ref.kind != 0,
        ffi::dyn_capturing(queue),
    );
    w_ref.name = site_name as usize;
    unsafe {
        replay_whole_fallback(
            mode, ctx, queue, w_ref, ticket, lane, real, exec, stream, saved,
        )
    }
}

fn current_pid() -> u32 {
    let pid = ffi::tls_pid();
    if pid != 0 {
        pid
    } else {
        ffi::owner_pid()
    }
}

#[allow(clippy::too_many_arguments)]
unsafe fn replay_whole_fallback(
    mode: u32,
    ctx: *mut c_void,
    queue: *mut c_void,
    work: &Work,
    ticket: *mut usize,
    lane: *mut usize,
    real: LaunchExecFn,
    exec: *mut c_void,
    stream: *mut c_void,
    saved: c_int,
) -> c_int {
    if mode == 0 {
        errno_set(saved);
        return unsafe { real(exec, stream) };
    }
    if !ticket.is_null() && !lane.is_null() {
        let t = unsafe { timing::gpu_begin(ctx as usize, queue as usize as u64, work, &mut *lane) };
        unsafe { *ticket = t };
        if t == 0 {
            ffi::dyn_lost_graph();
        }
    }
    errno_set(saved);
    unsafe { real(exec, stream) }
}

pub(crate) unsafe fn graph_destroy_exec(real: DestroyExecFn, exec: *mut c_void) -> c_int {
    crate::activities::exec_destroy_notice(exec);
    if !LIVE_GRAPHS.load(Ordering::Relaxed) || !graph_registered(exec) {
        return unsafe { real(exec) };
    }
    lock_graph_busy();
    let limit = graph_limit_val();
    for i in 0..limit {
        let Some(key) = GRAPH_KEYS.get(i) else { break };
        if exec.is_null() || key.load(Ordering::Acquire) != exec {
            continue;
        }
        let Some(lock) = GRAPH_LOCKS.get(i) else {
            break;
        };
        while lock.swap(true, Ordering::Acquire) {
            ffi::yield_now();
        }
        if key.load(Ordering::Acquire) != exec {
            lock.store(false, Ordering::Release);
            continue;
        }
        let Some(cell) = graph_cell_get(i) else {
            lock.store(false, Ordering::Release);
            break;
        };
        let slot = unsafe { &mut *cell.0.get() };
        let saved = errno_get();
        let rc = if slot.has_ts {
            unsafe { ptx_graph::drain_stamps(i, slot) };
            errno_set(saved);
            let r = unsafe { real(exec) };
            let post = errno_get();
            if r == 0 {
                unsafe { ptx_graph::release_stamps(i, slot, false) };
            }
            errno_set(post);
            r
        } else if !slot.dyn_stamps.is_null() {
            unsafe { dyn_drain(slot.dyn_stamps) };
            errno_set(saved);
            let r = unsafe { real(exec) };
            let post = errno_get();
            if r == 0 {
                unsafe { dyn_release(slot.dyn_stamps, false) };
                slot.dyn_stamps = null_mut();
            }
            errno_set(post);
            r
        } else if slot.core.state.exec != 0 {
            unsafe { destroy_slot_event_graph(slot, real, exec, saved) }
        } else {
            unsafe { real(exec) }
        };
        if rc == 0 {
            unsafe { graph_free_storage(i, slot) };
            shrink_graph_high();
        }
        refresh_live_graphs();
        graph_unlock_idx(i);
        unlock_graph_busy();
        return rc;
    }
    unlock_graph_busy();
    unsafe { real(exec) }
}

// ---------------------------------------------------------------------------
// Opaque `etbl.h` graph entry points
// ---------------------------------------------------------------------------
#[repr(C)]
pub struct EtblGraphLaunchInfo {
    pub whole: bool,
    pub hardware: bool,
    pub has_dyn: bool,
    pub count: u32,
}

impl EtblGraphLaunchInfo {
    pub(crate) const fn zeroed() -> Self {
        Self {
            whole: false,
            hardware: false,
            has_dyn: false,
            count: 0,
        }
    }
}

pub(crate) unsafe fn etbl_graph_inst_begin(
    ctx: *mut c_void,
    h_graph: *mut c_void,
    mask: u64,
    ridx: c_int,
    has_tramp: bool,
    out_dyn: *mut *mut DynStamps,
) -> *mut GraphEntry {
    if !out_dyn.is_null() {
        unsafe { *out_dyn = null_mut() };
    }
    let budget = graph_budget_val() as usize;
    if ctx.is_null()
        || h_graph.is_null()
        || (mask
            & (ACTIVITY_BIT_1
                | ACTIVITY_BIT_2
                | ACTIVITY_BIT_3
                | ACTIVITY_BIT_10
                | ACTIVITY_BIT_22))
            == 0
        || budget == 0
        || GRAPH_BUSY.swap(true, Ordering::Acquire)
    {
        return null_mut();
    }
    let Some((_, slot_ptr)) = find_free_graph_slot(true) else {
        unlock_graph_busy();
        return null_mut();
    };
    let slot = unsafe { &mut *slot_ptr };
    slot.reset_header();
    slot.context = ctx;
    slot.source = h_graph;
    slot.hardware = ridx >= 0 && has_tramp;
    let prev = ffi::etbl_set_in_alloc(true);
    let ds = if slot.hardware {
        unsafe { graph_metadata(slot, h_graph) };
        null_mut()
    } else {
        unsafe { dyn_splice_graph(h_graph, ctx, ridx, budget) }
    };
    let _ = ffi::etbl_set_in_alloc(prev);
    if ds.is_null() && !slot.hardware {
        slot.whole = true;
    }
    if !out_dyn.is_null() {
        unsafe { *out_dyn = ds };
    }
    slot as *mut GraphEntry
}

pub(crate) unsafe fn etbl_graph_inst_end(
    slot_ptr: *mut GraphEntry,
    ph_exec: *mut *mut c_void,
    ds: *mut DynStamps,
    rc: c_int,
) {
    let Some(idx) = slot_index(slot_ptr) else {
        return;
    };
    let slot = unsafe { &mut *slot_ptr };
    let prev = ffi::etbl_set_in_alloc(true);
    if !ds.is_null() {
        unsafe { dyn_strip_injected() };
    }
    if rc == 0 && !ph_exec.is_null() && !unsafe { *ph_exec }.is_null() {
        slot.dyn_stamps = ds;
        graph_publish(idx, slot, unsafe { *ph_exec });
        LIVE_GRAPHS.store(true, Ordering::Release);
    } else {
        unsafe { dyn_release(ds, false) };
        unsafe { graph_free_storage(idx, slot) };
    }
    let _ = ffi::etbl_set_in_alloc(prev);
    unlock_graph_busy();
}

pub(crate) unsafe fn etbl_graph_launch_lock(
    exec: *mut c_void,
    out_info: *mut EtblGraphLaunchInfo,
) -> *mut GraphEntry {
    let Some((_, slot)) = graph_lock(exec) else {
        return null_mut();
    };
    if !out_info.is_null() {
        unsafe {
            *out_info = EtblGraphLaunchInfo {
                whole: slot.whole,
                hardware: slot.hardware,
                has_dyn: !slot.dyn_stamps.is_null(),
                count: slot.count,
            };
        }
    }
    slot as *mut GraphEntry
}

pub(crate) unsafe fn etbl_graph_launch_begin_dyn(slot_ptr: *mut GraphEntry) {
    if slot_index(slot_ptr).is_none() {
        return;
    }
    let ds = unsafe { (*slot_ptr).dyn_stamps };
    if !ds.is_null() {
        unsafe { dyn_begin_launch(ds, true) };
    }
}

pub(crate) unsafe fn etbl_graph_launch_end(
    slot_ptr: *mut GraphEntry,
    work: *const Work,
    mask: u64,
    rc: c_int,
) {
    let Some(idx) = slot_index(slot_ptr) else {
        return;
    };
    let ds = unsafe { (*slot_ptr).dyn_stamps };
    if rc == 0 && !ds.is_null() {
        let drops = unsafe { dyn_end_launch(ds, work, mask) };
        for _ in 0..drops {
            ffi::lost_etbl();
        }
    }
    graph_unlock_idx(idx);
}

pub(crate) unsafe fn etbl_graph_unlock(slot_ptr: *mut GraphEntry) {
    if let Some(idx) = slot_index(slot_ptr) {
        graph_unlock_idx(idx);
    }
}

pub(crate) unsafe fn etbl_graph_destroy_exec(exec: *mut c_void) {
    if exec.is_null() || !LIVE_GRAPHS.load(Ordering::Relaxed) || !graph_registered(exec) {
        return;
    }
    lock_graph_busy();
    if let Some((idx, slot)) = graph_lock(exec) {
        let prev = ffi::etbl_set_in_alloc(true);
        unsafe { dyn_release(slot.dyn_stamps, false) };
        slot.dyn_stamps = null_mut();
        unsafe { graph_free_storage(idx, slot) };
        graph_unlock_idx(idx);
        shrink_graph_high();
        LIVE_GRAPHS.store(GRAPH_HIGH.load(Ordering::Acquire) != 0, Ordering::Release);
        let _ = ffi::etbl_set_in_alloc(prev);
    }
    unlock_graph_busy();
}

unsafe fn match_hardware_node(
    slot: &GraphEntry,
    matched: *mut u64,
    seq: u32,
    work: &Work,
    fn_va: u64,
) -> Option<(usize, Work)> {
    let count = (slot.count as usize)
        .min(slot.capacity)
        .min(MAX_GRAPH_NODES);
    if !slot.hardware || count == 0 || slot.nodes.is_null() || matched.is_null() {
        return None;
    }
    let mut i = (seq.wrapping_sub(1)) as usize;
    for _ in 0..count {
        if i >= count {
            i = 0;
        }
        let word_idx = i >> 6;
        let bit = 1u64 << (i & 63);
        let word = unsafe { *matched.add(word_idx) };
        let node = unsafe { *slot.nodes.add(i) };
        let kind_ok = if fn_va != 0 {
            node.kind == 10
        } else {
            node.kind == work.kind
        };
        let fn_ok = fn_va == 0
            || (!slot.copies.is_null()
                && unsafe { *slot.copies.add(i) } == fn_va
                && node.grid == work.grid
                && node.block == work.block);
        if (word & bit) == 0 && kind_ok && fn_ok {
            unsafe { *matched.add(word_idx) = word | bit };
            return Some((i, node));
        }
        i += 1;
    }
    None
}

pub(crate) unsafe fn etbl_graph_attribute_node(
    slot_ptr: *mut GraphEntry,
    matched: *mut u64,
    seq: u32,
    work: *mut Work,
    fn_va: u64,
) {
    if slot_index(slot_ptr).is_none() || work.is_null() {
        return;
    }
    let slot = unsafe { &*slot_ptr };
    let w = unsafe { &mut *work };
    if let Some((_, node)) = unsafe { match_hardware_node(slot, matched, seq, w, fn_va) } {
        w.node = node.node;
        if node.stream != 0 {
            w.stream = node.stream;
        }
        if node.graph != 0 {
            w.graph = node.graph;
        }
        w.dynamic = node.dynamic;
    }
}

pub(crate) unsafe fn etbl_graph_qmd_match(
    slot_ptr: *mut GraphEntry,
    matched: *mut u64,
    seq: u32,
    tpl: *mut Work,
    fn_va: u64,
    ordinal: u32,
    m: *mut QmdNodeMatch,
) -> bool {
    if tpl.is_null() || m.is_null() {
        return false;
    }
    let m_ref = unsafe { &mut *m };
    let tpl_ref = unsafe { &mut *tpl };
    if slot_index(slot_ptr).is_some() {
        let g = unsafe { &*slot_ptr };
        let count = (g.count as usize).min(g.capacity).min(MAX_GRAPH_NODES);
        if count != 0 && !matched.is_null() {
            let i = m_ref.index as usize;
            if m_ref.owner == slot_ptr.cast() && m_ref.ordinal == ordinal && i < count {
                let word = unsafe { *matched.add(i >> 6) };
                let bit = 1u64 << (i & 63);
                if (word & bit) == 0 {
                    unsafe { *matched.add(i >> 6) = word | bit };
                    return true;
                }
            }
            if let Some((idx, node)) =
                unsafe { match_hardware_node(g, matched, seq, tpl_ref, fn_va) }
            {
                m_ref.owner = slot_ptr.cast();
                m_ref.ordinal = ordinal;
                m_ref.index = idx as u32;
                tpl_ref.dynamic = node.dynamic;
                tpl_ref.stream = node.stream;
                tpl_ref.graph = node.graph;
                tpl_ref.node = node.node;
                return true;
            }
            m_ref.owner = null();
            m_ref.ordinal = ordinal;
            m_ref.index = 0;
            tpl_ref.dynamic = 0;
            tpl_ref.stream = 0;
            tpl_ref.graph = 0;
            tpl_ref.node = 0;
            return false;
        }
    }
    if !m_ref.owner.is_null() {
        m_ref.owner = null();
        tpl_ref.dynamic = 0;
        tpl_ref.stream = 0;
        tpl_ref.graph = 0;
        tpl_ref.node = 0;
    }
    false
}

pub(crate) unsafe fn etbl_graph_update_begin(
    exec: *mut c_void,
    new_graph: *mut c_void,
    out_slot: *mut *mut GraphEntry,
) -> *mut DynStamps {
    if out_slot.is_null() {
        return null_mut();
    }
    unsafe { *out_slot = null_mut() };
    if exec.is_null() || !LIVE_GRAPHS.load(Ordering::Relaxed) {
        return null_mut();
    }
    lock_graph_busy();
    let Some((idx, g)) = graph_lock(exec) else {
        unlock_graph_busy();
        return null_mut();
    };
    if g.dyn_stamps.is_null() {
        graph_unlock_idx(idx);
        unlock_graph_busy();
        return null_mut();
    }
    let prev = ffi::etbl_set_in_alloc(true);
    if !out_slot.is_null() {
        unsafe { *out_slot = g as *mut GraphEntry };
    }
    let ridx = unsafe { dyn_hw_ring_idx(g.dyn_stamps) };
    let replacement =
        unsafe { dyn_splice_graph(new_graph, g.context, ridx, graph_budget_val() as usize) };
    let _ = ffi::etbl_set_in_alloc(prev);
    replacement
}

pub(crate) unsafe fn etbl_graph_update_commit(
    slot_ptr: *mut GraphEntry,
    new_graph: *mut c_void,
    candidate: *mut DynStamps,
    rc: c_int,
) {
    let Some(idx) = slot_index(slot_ptr) else {
        return;
    };
    let g = unsafe { &mut *slot_ptr };
    let prev = ffi::etbl_set_in_alloc(true);
    if !candidate.is_null() {
        unsafe { dyn_strip_injected() };
    }
    if rc == 0 {
        let old = g.dyn_stamps;
        g.dyn_stamps = candidate;
        g.whole = candidate.is_null();
        g.source = new_graph;
        unsafe { dyn_release(old, false) };
        qmd_bump_cache_gen();
    } else {
        unsafe { dyn_release(candidate, false) };
    }
    let _ = ffi::etbl_set_in_alloc(prev);
    graph_unlock_idx(idx);
    unlock_graph_busy();
}

#[inline]
fn is_kernel_update_target(g: &GraphEntry, id: u32, value: *const c_void) -> bool {
    !value.is_null()
        && (id == 538 || id == 692)
        && (g.hardware || g.has_ts || g.core.state.exec != 0)
}

unsafe fn update_other_graph_node(
    g: &mut GraphEntry,
    target: u64,
    node_or_graph: *mut c_void,
    value: *const c_void,
    id: u32,
    full: bool,
) {
    if g.hardware && !value.is_null() {
        if id == 562 {
            unsafe { update_hw_memcpy_node(g, target, value) };
        } else if id == 563 {
            unsafe { update_hw_memset_node(g, target, value) };
        }
    } else if full && !g.hardware && g.dyn_stamps.is_null() {
        if g.has_ts || g.core.state.exec != 0 {
            unsafe { update_stamp_graph_full(g, node_or_graph) };
        } else {
            g.invalid = true;
        }
    }
}

pub(crate) unsafe fn etbl_graph_update_node(
    exec: *mut c_void,
    node_or_graph: *mut c_void,
    value: *const c_void,
    id: u32,
    full: bool,
) {
    let plan = full || id == 586;
    let prev = ffi::etbl_set_in_alloc(true);
    if plan {
        lock_graph_busy();
    }
    if let Some((idx, g)) = graph_lock(exec) {
        let target = node_or_graph as usize as u64;
        if full && g.hardware {
            unsafe { graph_metadata(g, node_or_graph) };
        } else if !g.dyn_stamps.is_null() && !full && id != 714 {
            unsafe { dyn_update_node(g.dyn_stamps, id, target, value) };
        } else if is_kernel_update_target(g, id, value) {
            unsafe { update_hw_kernel_node(g, target, value) };
        } else if g.hardware && id == 586 {
            unsafe { graph_update_child(g, target, value.cast_mut()) };
        } else {
            unsafe { update_other_graph_node(g, target, node_or_graph, value, id, full) };
        }
        qmd_bump_cache_gen();
        graph_unlock_idx(idx);
    } else {
        qmd_bump_cache_gen();
    }
    if plan {
        unlock_graph_busy();
    }
    let _ = ffi::etbl_set_in_alloc(prev);
}

unsafe fn update_hw_kernel_node(g: &mut GraphEntry, target: u64, value: *const c_void) {
    let kp = unsafe { core::ptr::read_unaligned(value.cast::<KernelParams>()) };
    let count = (g.count as usize).min(g.capacity);
    if g.nodes.is_null() {
        return;
    }
    for i in 0..count {
        let w = unsafe { &mut *g.nodes.add(i) };
        if w.node != target {
            continue;
        }
        if !g.copies.is_null() {
            unsafe { *g.copies.add(i) = kp.function as usize as u64 };
        }
        if let Some(slot) = g.core.slots.get_mut(i) {
            if slot.node == target {
                slot.function = kp.function as usize as u64;
            }
        }
        w.grid = kp.grid;
        w.block = kp.block;
        w.dynamic = kp.shared;
        w.name = ffi::dyn_kernel_name(kp.function) as usize;
        break;
    }
}

unsafe fn update_hw_memcpy_node(g: &mut GraphEntry, target: u64, value: *const c_void) {
    let mc = unsafe { core::ptr::read_unaligned(value.cast::<DynMemcpy3D>()) };
    let count = (g.count as usize).min(g.capacity);
    if g.nodes.is_null() {
        return;
    }
    for i in 0..count {
        let w = unsafe { &mut *g.nodes.add(i) };
        if w.node != target {
            continue;
        }
        w.detail = activity::copy_detail(graph::dyn_memcpy_dir(mc.src_type, mc.dst_type));
        w.bytes =
            graph::dyn_memcpy_bytes(mc.width_in_bytes as u64, mc.height as u64, mc.depth as u64);
        break;
    }
}

unsafe fn update_hw_memset_node(g: &mut GraphEntry, target: u64, value: *const c_void) {
    let ms = unsafe { core::ptr::read_unaligned(value.cast::<DynMemsetParams>()) };
    let count = (g.count as usize).min(g.capacity);
    if g.nodes.is_null() {
        return;
    }
    for i in 0..count {
        let w = unsafe { &mut *g.nodes.add(i) };
        if w.node != target {
            continue;
        }
        w.detail = ms.value;
        w.bytes = graph::dyn_memset_bytes(ms.element_size, ms.width as u64, ms.height as u64);
        break;
    }
}

unsafe fn update_stamp_graph_full(g: &mut GraphEntry, new_graph: *mut c_void) {
    let count = (g.count as usize).min(g.capacity);
    if new_graph.is_null() || g.nodes.is_null() || count == 0 {
        return;
    }
    let Some(get_kp): Option<GetKernelParamsFn> =
        (unsafe { load_fn(&SYM_GET_KP, c"cuGraphKernelNodeGetParams") })
    else {
        return;
    };
    let mut n = 0usize;
    if unsafe { nodes_raw(new_graph as usize as u64, null_mut(), &mut n) } != 0
        || n == 0
        || n > MAX_GRAPH_NODES
    {
        return;
    }
    let Some(bytes) = n.checked_mul(size_of::<u64>()) else {
        return;
    };
    let list = ffi::mmap_anon(bytes).cast::<u64>();
    if list.is_null() {
        return;
    }
    if unsafe { graph_order_nodes(new_graph, list, n) } {
        let mut wi = 0usize;
        for i in 0..n {
            if wi >= count {
                break;
            }
            let node_h = unsafe { *list.add(i) };
            let mut ty: c_int = -1;
            if unsafe { node_type_raw(node_h, &mut ty) } != 0 || ty != 0 {
                continue;
            }
            let mut kp = KernelParams {
                function: null_mut(),
                grid: [0; 3],
                block: [0; 3],
                shared: 0,
                args: null_mut(),
                extra: null_mut(),
            };
            if unsafe { get_kp(node_h as usize as *mut c_void, &mut kp) } == 0 {
                let w = unsafe { &mut *g.nodes.add(wi) };
                w.grid = kp.grid;
                w.block = kp.block;
                w.dynamic = kp.shared;
                w.name = ffi::dyn_kernel_name(kp.function) as usize;
                if let Some(slot) = g.core.slots.get_mut(wi) {
                    slot.function = kp.function as usize as u64;
                }
            }
            wi += 1;
        }
    }
    unsafe { ffi::munmap_anon(list.cast(), bytes) };
}

pub(crate) unsafe fn graph_exec_update(
    real: UpdateExecFn,
    exec: *mut c_void,
    graph_h: *mut c_void,
    err_node: *mut *mut c_void,
    result_out: *mut c_int,
) -> c_int {
    let mut slot: *mut GraphEntry = null_mut();
    let cand = unsafe { etbl_graph_update_begin(exec, graph_h, &mut slot) };
    let rc = unsafe { real(exec, graph_h, err_node, result_out) };
    let mut eff = rc;
    if eff == 0 && !result_out.is_null() {
        eff = unsafe { *result_out };
    }
    if !slot.is_null() {
        unsafe { etbl_graph_update_commit(slot, graph_h, cand, eff) };
    } else if eff == 0 {
        unsafe { etbl_graph_update_node(exec, graph_h, null(), 561, true) };
    }
    rc
}

pub(crate) unsafe fn graph_exec_update_v2(
    real: UpdateExecV2Fn,
    exec: *mut c_void,
    graph_h: *mut c_void,
    info: *mut c_void,
) -> c_int {
    let mut slot: *mut GraphEntry = null_mut();
    let cand = unsafe { etbl_graph_update_begin(exec, graph_h, &mut slot) };
    let rc = unsafe { real(exec, graph_h, info) };
    let mut eff = rc;
    if eff == 0 && !info.is_null() {
        eff = unsafe { *info.cast::<c_int>() };
    }
    if !slot.is_null() {
        unsafe { etbl_graph_update_commit(slot, graph_h, cand, eff) };
    } else if eff == 0 {
        unsafe { etbl_graph_update_node(exec, graph_h, null(), 696, true) };
    }
    rc
}

pub(crate) unsafe fn graph_exec_update_node(
    id: u32,
    real: UpdateNodeFn,
    exec: *mut c_void,
    node: *mut c_void,
    params: *const c_void,
) -> c_int {
    let rc = unsafe { real(exec, node, params) };
    if rc == 0 {
        let mut eff_id = id;
        let mut val = params;
        if eff_id == 714 && !val.is_null() {
            let node_type = unsafe { val.cast::<c_int>().read_unaligned() };
            if let Some((mapped_id, byte_off, deref)) =
                rupti::hw_stamp::etbl_update_v2_dispatch(node_type)
            {
                eff_id = mapped_id;
                val = unsafe { val.cast::<u8>().add(byte_off).cast() };
                if deref {
                    val = unsafe { val.cast::<*const c_void>().read_unaligned() };
                }
            } else {
                val = unsafe { val.cast::<u8>().add(16).cast() };
            }
        }
        unsafe { etbl_graph_update_node(exec, node, val, eff_id, false) };
    }
    rc
}

pub(crate) unsafe fn graph_exec_update_node4(
    id: u32,
    real: UpdateNode4Fn,
    exec: *mut c_void,
    node: *mut c_void,
    params: *const c_void,
    ctx: *mut c_void,
) -> c_int {
    let rc = unsafe { real(exec, node, params, ctx) };
    if rc == 0 {
        unsafe { etbl_graph_update_node(exec, node, params, id, false) };
    }
    rc
}
