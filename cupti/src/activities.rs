//! Resource/graph callback helpers, stream/overhead events, and memory allocation tracking.

use crate::scopes::{domain_bits, emit_callback};
use crate::{ffi, fn_from_ptr};
use core::cell::UnsafeCell;
use core::ffi::{c_int, c_void};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicPtr, Ordering};
use rupti::activity::Work;
use rupti::cupti_ops::{
    alloc_match_entry, alloc_probe_slot, peer_copy_detail, should_emit_memory_record,
    stream_work_detail, ALLOC_CAP,
};

#[repr(C)]
#[derive(Clone, Copy)]
struct ResourceInfo {
    context: *mut c_void,
    stream: *mut c_void,
    descriptor: *mut c_void,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct GraphInfo {
    pub graph: *mut c_void,
    pub original: *mut c_void,
    pub node: *mut c_void,
    pub source: *mut c_void,
    pub kind: c_int,
    pub dependency: *mut c_void,
    pub exec: *mut c_void,
}

impl GraphInfo {
    const fn zero() -> Self {
        Self {
            graph: null_mut(),
            original: null_mut(),
            node: null_mut(),
            source: null_mut(),
            kind: 0,
            dependency: null_mut(),
            exec: null_mut(),
        }
    }
}

#[derive(Clone, Copy)]
struct AllocData {
    address: u64,
    bytes: u64,
    start: u64,
    kind: u32,
    context: u32,
}

struct AllocSlot {
    busy: AtomicBool,
    data: UnsafeCell<AllocData>,
}

unsafe impl Sync for AllocSlot {}

impl AllocSlot {
    const fn empty() -> Self {
        Self {
            busy: AtomicBool::new(false),
            data: UnsafeCell::new(AllocData {
                address: 0,
                bytes: 0,
                start: 0,
                kind: 0,
                context: 0,
            }),
        }
    }
}

static ALLOCATIONS: [AllocSlot; ALLOC_CAP] = [const { AllocSlot::empty() }; ALLOC_CAP];
static CLONE_FIND_FN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static STREAM_PRIO_FN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

type CloneFindFn = unsafe extern "C" fn(*mut *mut c_void, *mut c_void, *mut c_void) -> c_int;
type StreamPrioFn = unsafe extern "C" fn(*mut c_void, *mut c_int) -> c_int;

#[no_mangle]
extern "C" fn resource(id: u32, ctx: *mut c_void, stream: *mut c_void) {
    let info = ResourceInfo {
        context: ctx,
        stream,
        descriptor: null_mut(),
    };
    unsafe { emit_callback(3, id, (&raw const info).cast()) };
}

#[no_mangle]
extern "C" fn graph_notice(id: u32, info: GraphInfo) {
    unsafe { emit_callback(3, id, (&raw const info).cast()) };
}

#[no_mangle]
extern "C" fn exec_destroy_notice(exec: *mut c_void) {
    let mut info = GraphInfo::zero();
    info.exec = exec;
    graph_notice(19, info);
}

#[no_mangle]
unsafe extern "C" fn dependencies(
    graph: *mut c_void,
    from: *const *mut c_void,
    to: *const *mut c_void,
    n: usize,
) {
    if domain_bits(3) == 0 || from.is_null() || to.is_null() {
        return;
    }
    for i in 0..n {
        let mut info = GraphInfo::zero();
        info.graph = graph;
        unsafe {
            info.node = *to.add(i);
            info.dependency = *from.add(i);
        }
        graph_notice(15, info);
    }
}

#[no_mangle]
unsafe extern "C" fn created_node(
    graph: *mut c_void,
    node: *mut c_void,
    deps: *const *mut c_void,
    count: usize,
) {
    if domain_bits(3) == 0 {
        return;
    }
    let mut info = GraphInfo::zero();
    info.graph = graph;
    info.node = node;
    info.kind = -1;
    let _ = unsafe { ffi::node_type(node as usize as u64, &mut info.kind) };
    graph_notice(13, info);
    if !deps.is_null() {
        for i in 0..count {
            info.dependency = unsafe { *deps.add(i) };
            graph_notice(15, info);
        }
    }
}

#[no_mangle]
extern "C" fn cloned(graph: *mut c_void, original: *mut c_void) {
    if domain_bits(3) == 0 {
        return;
    }
    let mut info = GraphInfo::zero();
    info.graph = graph;
    info.original = original;
    graph_notice(11, info);
    let find: Option<CloneFindFn> = unsafe {
        fn_from_ptr(ffi::load_driver_sym(
            &CLONE_FIND_FN,
            c"cuGraphNodeFindInClone",
        ))
    };
    let mut n = 0usize;
    let orig_u64 = original as usize as u64;
    let Some(find) = find else {
        ffi::lost_pool();
        return;
    };
    if unsafe { ffi::nodes(orig_u64, null_mut(), &mut n) } != 0 || n > 65536 {
        ffi::lost_pool();
        return;
    }
    if n == 0 {
        return;
    }
    let (cap, bytes) = (n, n.wrapping_mul(core::mem::size_of::<u64>()));
    let mem = ffi::mmap_anon(bytes);
    if mem.is_null() {
        ffi::lost_pool();
        return;
    }
    let src = mem.cast::<u64>();
    if unsafe { ffi::nodes(orig_u64, src, &mut n) } != 0 || n > cap {
        unsafe { ffi::munmap_anon(mem, bytes) };
        ffi::lost_pool();
        return;
    }
    for i in 0..n {
        let snode = unsafe { *src.add(i) };
        info.source = snode as usize as *mut c_void;
        if unsafe { find(&mut info.node, info.source, graph) } != 0 {
            ffi::lost_pool();
            continue;
        }
        info.kind = -1;
        let _ = unsafe { ffi::node_type(snode, &mut info.kind) };
        graph_notice(20, info);
    }
    unsafe { ffi::munmap_anon(mem, bytes) };
}

fn query_stream_priority(stream: *mut c_void, priority: c_int) -> c_int {
    if priority == 0 || ffi::in_fork_child() {
        return priority;
    }
    let get_prio: Option<StreamPrioFn> = unsafe {
        fn_from_ptr(ffi::load_driver_sym(
            &STREAM_PRIO_FN,
            c"cuStreamGetPriority",
        ))
    };
    let Some(get_prio) = get_prio else {
        return priority;
    };
    let mut clamped: c_int = 0;
    let prev = ffi::etbl_set_in_alloc(true);
    let eff = if unsafe { get_prio(stream, &mut clamped) } == 0 {
        clamped
    } else {
        priority
    };
    ffi::etbl_set_in_alloc(prev);
    eff
}

#[allow(clippy::too_many_arguments)]
#[no_mangle]
extern "C" fn stream_event_rs(
    mask: u64,
    api_id: u32,
    work_ctx: u32,
    ctx_ptr: *mut c_void,
    stream: *mut c_void,
    flags: u32,
    priority: c_int,
    create: bool,
) {
    if create {
        if (stream as usize) > 2 {
            let eff = query_stream_priority(stream, priority);
            ffi::remember_stream_prio(ffi::uid(stream), eff);
        }
        resource(3, ctx_ptr, stream);
    }
    if (mask & (1u64 << 37)) == 0 {
        return;
    }
    let work = Work {
        kind: 37,
        id: api_id,
        context: work_ctx,
        stream: ffi::uid(stream),
        dynamic: priority as u32,
        detail: stream_work_detail(flags, create),
        ..crate::empty_work()
    };
    crate::emit_work_rs(&work, 0, 0, 0);
}

#[no_mangle]
extern "C" fn flush_overhead(start: u64) {
    let work = Work {
        kind: 17,
        dynamic: ffi::owner_pid(),
        stream: ffi::gettid(),
        ..crate::empty_work()
    };
    crate::emit_work_rs(&work, start, ffi::timestamp(), 0);
}

#[no_mangle]
extern "C" fn reset_allocations() {
    for slot in &ALLOCATIONS {
        while slot.busy.swap(true, Ordering::Acquire) {
            ffi::yield_now();
        }
        unsafe {
            let d = &mut *slot.data.get();
            d.address = 0;
            d.kind = 0;
        }
        slot.busy.store(false, Ordering::Release);
    }
}

fn probe_allocation(
    alloc: bool,
    address: u64,
    context: u32,
    stamp: u64,
    bytes: &mut usize,
    kind: &mut u32,
    start: &mut u64,
) -> bool {
    let hash = ffi::handle_hash(address as usize) as usize;
    for step in 0..ALLOC_CAP {
        let Some(slot) = ALLOCATIONS.get(alloc_probe_slot(hash, step)) else {
            break;
        };
        while slot.busy.swap(true, Ordering::Acquire) {
            ffi::yield_now();
        }
        let d = unsafe { &mut *slot.data.get() };
        let action =
            alloc_match_entry(alloc, d.address, d.kind, d.context, address, *kind, context);
        if action == 1 {
            *d = AllocData {
                address,
                bytes: *bytes as u64,
                start: stamp,
                kind: *kind,
                context,
            };
        } else if action == 2 {
            *bytes = d.bytes as usize;
            *kind = d.kind;
            *start = d.start;
            d.address = 0;
        }
        slot.busy.store(false, Ordering::Release);
        if action != 0 {
            return action != 3;
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
#[no_mangle]
extern "C" fn allocation_event_rs(
    mask: u64,
    api_id: u32,
    context: u32,
    device: u32,
    address: u64,
    mut bytes: usize,
    mut kind: u32,
    alloc: bool,
    async_op: bool,
    stream: *mut c_void,
) {
    if address == 0 || (mask & ((1u64 << 45) | (1u64 << 49))) == 0 {
        return;
    }
    let stamp = ffi::timestamp();
    let mut start = 0u64;
    let tracked = probe_allocation(
        alloc, address, context, stamp, &mut bytes, &mut kind, &mut start,
    );
    if !tracked && alloc {
        ffi::lost_pool();
    }
    let mut work = Work {
        kind: 49,
        event: if alloc { 1 } else { 2 },
        id: api_id,
        context,
        device,
        dynamic: ffi::tls_pid(),
        detail: kind,
        node: address,
        bytes: bytes as u64,
        stream: if async_op { ffi::uid(stream) } else { u32::MAX },
        sequence: u64::from(async_op),
        ..crate::empty_work()
    };
    let (emit_v2, emit_v1) = should_emit_memory_record(mask, tracked, alloc);
    if emit_v2 {
        crate::emit_work_rs(&work, stamp, stamp, 0);
    }
    if emit_v1 {
        work.kind = 45;
        let (a, b) = if alloc { (stamp, 0) } else { (start, stamp) };
        crate::emit_work_rs(&work, a, b, 0);
    }
}

#[no_mangle]
unsafe extern "C" fn peer_copy_fill(
    w: *mut Work,
    src: u32,
    dst: u32,
    source: *mut c_void,
    target: *mut c_void,
    async_op: bool,
) {
    let w = unsafe { &mut *w };
    w.kind = 22;
    w.detail = peer_copy_detail(w.detail, async_op);
    w.grid[0] = src;
    w.grid[1] = ffi::uid(source);
    w.block[0] = dst;
    w.block[1] = ffi::uid(target);
}
