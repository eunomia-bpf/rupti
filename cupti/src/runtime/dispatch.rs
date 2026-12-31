use core::ffi::{c_char, c_int, c_void};
use core::mem::size_of;
use core::ptr::{null, null_mut};
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, Ordering};

use rupti::activity::{self, Work};
use rupti::{cupti_ops, hw_stamp};

use crate::state::{
    self, ApiCallback, ApiRecord, Call, CallbackInfo, Dimensions, DriverLaunchConfig, Operation,
    RuntimeLaunchConfig, Site, ACTIVITY_BIT_CALLBACK, ACTIVITY_BIT_EXTRA, SUBSCRIBER,
    TLS_OFF_DISPATCH, TLS_PAGE_BYTES, USER_DATA,
};
use crate::{activities, buffers, etbl, graphs, loader, registries, scopes, symbols, timing};

const BATCH_STRIDE: usize = 112;
const EXTENT_OFFSET: usize = 80;

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct DispatchState {
    cluster: Dimensions,
    launch_flags: u32,
    launch_priority: u32,
    launch_grid: Dimensions,
    launch_block: Dimensions,
    epoch: u32,
    symbols: u32,
    shared: u32,
    transfer: Work,
    start: u64,
    stamped: bool,
    launch_dims_valid: bool,
}

const _: () = assert!(size_of::<DispatchState>() <= TLS_PAGE_BYTES - TLS_OFF_DISPATCH);

impl DispatchState {
    fn zeroed(epoch: u32) -> Self {
        Self {
            cluster: Dimensions::default(),
            launch_flags: 0,
            launch_priority: 0,
            launch_grid: Dimensions::default(),
            launch_block: Dimensions::default(),
            epoch,
            symbols: 0,
            shared: 0,
            transfer: crate::empty_work(),
            start: 0,
            stamped: false,
            launch_dims_valid: false,
        }
    }
}

static DISPATCH_EPOCH: AtomicU32 = AtomicU32::new(0);
static DISPATCH_READERS: AtomicU32 = AtomicU32::new(0);
static DETACHING: AtomicBool = AtomicBool::new(false);
static CAPTURE_DEPTH: AtomicU32 = AtomicU32::new(0);
static SYM_IS_CAPTURING: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_PTR_GET_ATTR: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

#[inline]
fn empty_op() -> Operation {
    Operation {
        work: crate::empty_work(),
        stream: null_mut(),
        function: null_mut(),
        cluster: Dimensions::default(),
    }
}

#[inline]
fn dispatch_state_ptr() -> Option<*mut DispatchState> {
    Some(unsafe { state::tls_page()?.add(TLS_OFF_DISPATCH).cast() })
}

pub(crate) fn capture_depth() -> u32 {
    CAPTURE_DEPTH.load(Ordering::Relaxed)
}

#[no_mangle]
pub(crate) extern "C" fn capture_change(rc: c_int, begin: bool) {
    // Recompute on contention so a successful begin/end is never discarded.
    let _ = CAPTURE_DEPTH.try_update(Ordering::AcqRel, Ordering::Relaxed, |depth| {
        let next = activity::capture(depth, rc, begin);
        (next != depth).then_some(next)
    });
}

pub(crate) fn capturing(stream: *mut c_void) -> bool {
    if CAPTURE_DEPTH.load(Ordering::Relaxed) == 0 {
        return false;
    }
    type CapFn = unsafe extern "C" fn(*mut c_void, *mut c_int) -> c_int;
    let Some(check) = (unsafe {
        crate::fn_from_ptr::<CapFn>(loader::load_driver_sym(
            &SYM_IS_CAPTURING,
            c"cuStreamIsCapturing",
        ))
    }) else {
        return true;
    };
    let mut st: c_int = 0;
    unsafe { check(stream, &mut st) != 0 || st != 0 }
}

#[no_mangle]
pub(crate) extern "C" fn kernel(
    function: *mut c_void,
    grid: Dimensions,
    block: Dimensions,
    bytes: u64,
    stream: *mut c_void,
) -> Operation {
    let mut w = crate::empty_work();
    w.kind = 10;
    w.grid = [grid.x, grid.y, grid.z];
    w.block = [block.x, block.y, block.z];
    w.dynamic = bytes as u32;
    Operation {
        work: w,
        stream,
        function,
        cluster: Dimensions::default(),
    }
}

#[no_mangle]
pub(crate) unsafe extern "C" fn runtime_launch(
    config: *const RuntimeLaunchConfig,
    function: *mut c_void,
) -> Operation {
    if config.is_null() {
        return empty_op();
    }
    let cfg = unsafe { &*config };
    let mut op = kernel(
        function,
        cfg.grid,
        cfg.block,
        cfg.shared_bytes as u64,
        cfg.stream,
    );
    (op.cluster, op.work.event, op.work.detail) =
        symbols::launch_attributes(cfg.attributes.cast(), cfg.count);
    op
}

#[no_mangle]
pub(crate) unsafe extern "C" fn driver_launch(
    config: *const DriverLaunchConfig,
    function: *mut c_void,
) -> Operation {
    if config.is_null() {
        return empty_op();
    }
    let cfg = unsafe { &*config };
    let mut op = kernel(
        function,
        cfg.grid,
        cfg.block,
        cfg.shared_bytes as u64,
        cfg.stream,
    );
    (op.cluster, op.work.event, op.work.detail) =
        symbols::launch_attributes(cfg.attributes.cast(), cfg.count);
    op
}

#[no_mangle]
pub(crate) extern "C" fn copy_op(
    direction_code: u32,
    bytes: usize,
    stream: *mut c_void,
) -> Operation {
    let mut w = crate::empty_work();
    w.kind = 1;
    w.detail = activity::copy_detail(direction_code);
    w.bytes = bytes as u64;
    Operation {
        work: w,
        stream,
        function: null_mut(),
        cluster: Dimensions::default(),
    }
}

#[no_mangle]
pub(crate) unsafe extern "C" fn batch_copy(
    data: *const c_void,
    count: usize,
    volume: bool,
    stream: *mut c_void,
) -> Operation {
    if data.is_null()
        || count > 65536
        || (data as usize) > usize::MAX - count * BATCH_STRIDE
        || ((data as usize) & 7) != 0
    {
        return empty_op();
    }
    let mut bytes = 0usize;
    for i in 0..count {
        if !volume {
            let sz = unsafe { *data.cast::<usize>().add(i) };
            bytes = bytes.wrapping_add(sz);
        } else {
            let mut shape = [0usize; 3];
            unsafe {
                core::ptr::copy_nonoverlapping(
                    data.cast::<u8>().add(BATCH_STRIDE * i + EXTENT_OFFSET),
                    shape.as_mut_ptr().cast::<u8>(),
                    size_of::<[usize; 3]>(),
                );
            }
            bytes = bytes.wrapping_add(shape[0].wrapping_mul(shape[1]).wrapping_mul(shape[2]));
        }
    }
    let mut op = copy_op(0, bytes, stream);
    op.work.sequence = count as u64;
    op
}

#[no_mangle]
pub(crate) unsafe extern "C" fn rectangular_copy(
    desc: *const c_void,
    stream: *mut c_void,
    dimensions: u32,
) -> Operation {
    let mut sz = [0usize, 0usize, 1usize];
    if !desc.is_null() && (dimensions == 2 || dimensions == 3) {
        let off = if dimensions == 2 { 112 } else { 176 };
        unsafe {
            core::ptr::copy_nonoverlapping(
                desc.cast::<u8>().add(off),
                sz.as_mut_ptr().cast::<u8>(),
                (dimensions as usize) * size_of::<usize>(),
            );
        }
    }
    copy_op(0, sz[0].wrapping_mul(sz[1]).wrapping_mul(sz[2]), stream)
}

type PtrAttrFn = unsafe extern "C" fn(*mut c_void, c_int, u64) -> c_int;

fn query_ptr_managed_and_type(get_attr: PtrAttrFn, ptr: u64) -> (c_int, u32, c_int, u32) {
    let (mut is_managed, mut mtype) = (0u32, 0u32);
    let rc_m = unsafe { get_attr(core::ptr::addr_of_mut!(is_managed).cast(), 8, ptr) };
    let rc_t = unsafe { get_attr(core::ptr::addr_of_mut!(mtype).cast(), 2, ptr) };
    (rc_m, is_managed, rc_t, mtype)
}

fn etbl_ptr_mem_kind(ptr: *const c_void) -> u32 {
    if ptr.is_null() || state::in_fork_child() {
        return 0;
    }
    let Some(get_attr) = (unsafe {
        crate::fn_from_ptr::<PtrAttrFn>(loader::load_driver_sym(
            &SYM_PTR_GET_ATTR,
            c"cuPointerGetAttribute",
        ))
    }) else {
        return 0;
    };
    let guard = etbl::InAllocGuard::enter();
    let (rc_m, is_managed, rc_t, mtype) = query_ptr_managed_and_type(get_attr, ptr as usize as u64);
    guard.leave();
    cupti_ops::ptr_mem_kind(rc_m, is_managed, rc_t, mtype)
}

pub(crate) fn resolve_rt_memcpy_detail(
    dst: *const c_void,
    src: *const c_void,
    rt_kind: u32,
) -> u32 {
    let src_mem = if rt_kind == 0 || rt_kind == 1 || rt_kind == 4 {
        etbl_ptr_mem_kind(src)
    } else {
        0
    };
    let dst_mem = if rt_kind == 0 || rt_kind == 2 || rt_kind == 4 {
        etbl_ptr_mem_kind(dst)
    } else {
        0
    };
    let dir = activity::runtime_memcpy_dir(rt_kind, src_mem, dst_mem);
    activity::copy_detail_mem(dir, src_mem, dst_mem)
}

#[no_mangle]
pub(crate) extern "C" fn direction(kind: u32) -> u32 {
    activity::runtime_memcpy_dir(kind, 0, 0)
}

#[no_mangle]
pub(crate) extern "C" fn fill_op(value: u32, bytes: u64, stream: *mut c_void) -> Operation {
    let mut w = crate::empty_work();
    w.kind = 2;
    w.detail = value;
    w.bytes = bytes;
    Operation {
        work: w,
        stream,
        function: null_mut(),
        cluster: Dimensions::default(),
    }
}

#[no_mangle]
pub(crate) extern "C" fn sync_transfer(mut op: Operation) -> Operation {
    if op.work.kind == 1 {
        op.work.detail &= 0x00ff_ffff;
    } else {
        op.work.event = 1;
    }
    op
}

#[no_mangle]
pub(crate) extern "C" fn sync_op(
    kind_type: u32,
    stream: *mut c_void,
    event: *mut c_void,
) -> Operation {
    let id = if !event.is_null() {
        registries::uid(event)
    } else {
        u32::MAX
    };
    let seq = if !event.is_null() {
        registries::event_seq_load(id)
    } else {
        0
    };
    let mut w = crate::empty_work();
    w.kind = if kind_type != 0 { 38 } else { 36 };
    w.detail = kind_type;
    w.event = id;
    w.sequence = seq;
    Operation {
        work: w,
        stream,
        function: null_mut(),
        cluster: Dimensions::default(),
    }
}

#[no_mangle]
pub(crate) extern "C" fn graph_op(exec: *mut c_void, stream: *mut c_void) -> Operation {
    let mut op = kernel(
        null_mut(),
        Dimensions { x: 1, y: 1, z: 1 },
        Dimensions { x: 1, y: 1, z: 1 },
        0,
        stream,
    );
    op.work.graph = registries::uid(exec).max(1);
    op
}

#[no_mangle]
pub(crate) extern "C" fn peer_copy(
    bytes: usize,
    stream: *mut c_void,
    src: u32,
    dst: u32,
    source: *mut c_void,
    target: *mut c_void,
    async_op: bool,
) -> Operation {
    let mut op = copy_op(10, bytes, stream);
    unsafe { activities::peer_copy_fill(&mut op.work, src, dst, source, target, async_op) };
    op
}

#[no_mangle]
pub(crate) unsafe extern "C" fn stream_event(
    call: *const Call,
    stream: *mut c_void,
    flags: u32,
    priority: c_int,
    create: bool,
) {
    if call.is_null() {
        return;
    }
    let c = unsafe { &*call };
    activities::stream_event_rs(
        c.mask,
        c.api.id,
        c.work.context,
        c.context,
        stream,
        flags,
        priority,
        create,
    );
}

#[no_mangle]
pub(crate) unsafe extern "C" fn memory_event(
    call: *const Call,
    address: u64,
    bytes: usize,
    kind: u32,
    alloc: bool,
) {
    if call.is_null() {
        return;
    }
    let c = unsafe { &*call };
    activities::allocation_event_rs(
        c.mask,
        c.api.id,
        c.work.context,
        c.work.device,
        address,
        bytes,
        kind,
        alloc,
        false,
        null_mut(),
    );
}

#[no_mangle]
pub(crate) unsafe extern "C" fn async_memory(
    call: *const Call,
    address: u64,
    bytes: usize,
    alloc: bool,
    mut stream: *mut c_void,
) {
    if call.is_null() {
        return;
    }
    let c = unsafe { &*call };
    if stream.is_null() && !c.site.is_null() && unsafe { (*c.site).ptsz } {
        stream = 2usize as *mut c_void;
    }
    activities::allocation_event_rs(
        c.mask,
        c.api.id,
        c.work.context,
        c.work.device,
        address,
        bytes,
        3,
        alloc,
        true,
        stream,
    );
}

#[no_mangle]
pub(crate) unsafe extern "C" fn instantiate(
    call: *const Call,
    real: graphs::InstStdFn,
    out: *mut *mut c_void,
    graph_handle: *mut c_void,
    error: *mut *mut c_void,
    log: *mut c_char,
    n: usize,
) -> c_int {
    let mask = if call.is_null() {
        0
    } else {
        unsafe { (*call).mask }
    };
    unsafe { graphs::graph_instantiate(mask, real, out, graph_handle, error, log, n) }
}

#[no_mangle]
pub(crate) unsafe extern "C" fn with_flags(
    call: *const Call,
    real: graphs::InstFlagsFn,
    out: *mut *mut c_void,
    graph_handle: *mut c_void,
    flags: u64,
) -> c_int {
    let mask = if call.is_null() {
        0
    } else {
        unsafe { (*call).mask }
    };
    unsafe { graphs::graph_instantiate_flags(mask, real, out, graph_handle, flags) }
}

#[no_mangle]
pub(crate) unsafe extern "C" fn with_params(
    call: *const Call,
    real: graphs::InstParamsFn,
    out: *mut *mut c_void,
    graph_handle: *mut c_void,
    params: *mut c_void,
) -> c_int {
    let mask = if call.is_null() {
        0
    } else {
        unsafe { (*call).mask }
    };
    unsafe { graphs::graph_instantiate_params(mask, real, out, graph_handle, params) }
}

#[no_mangle]
pub(crate) unsafe extern "C" fn replay(
    call: *mut Call,
    real: graphs::LaunchExecFn,
    exec: *mut c_void,
    stream: *mut c_void,
) -> c_int {
    if call.is_null() {
        return unsafe { real(exec, stream) };
    }
    let c = unsafe { &mut *call };
    let (sname, ptsz) = if c.site.is_null() {
        (null(), false)
    } else {
        unsafe { ((*c.site).name, (*c.site).ptsz) }
    };
    unsafe {
        graphs::graph_replay(
            c.context,
            sname,
            ptsz,
            c.api.id,
            c.mask,
            &mut c.work,
            &mut c.ticket,
            &mut *state::lane_ptr(),
            real,
            exec,
            stream,
        )
    }
}

#[no_mangle]
pub(crate) unsafe extern "C" fn destroy_exec(
    real: graphs::DestroyExecFn,
    exec: *mut c_void,
) -> c_int {
    unsafe { graphs::graph_destroy_exec(real, exec) }
}

#[no_mangle]
pub(crate) unsafe extern "C" fn update_exec(
    real: graphs::UpdateExecFn,
    exec: *mut c_void,
    graph_h: *mut c_void,
    err_node: *mut *mut c_void,
    result_out: *mut c_int,
) -> c_int {
    unsafe { graphs::graph_exec_update(real, exec, graph_h, err_node, result_out) }
}

#[no_mangle]
pub(crate) unsafe extern "C" fn update_exec_v2(
    real: graphs::UpdateExecV2Fn,
    exec: *mut c_void,
    graph_h: *mut c_void,
    info: *mut c_void,
) -> c_int {
    unsafe { graphs::graph_exec_update_v2(real, exec, graph_h, info) }
}

#[no_mangle]
pub(crate) unsafe extern "C" fn update_node(
    id: u32,
    real: graphs::UpdateNodeFn,
    exec: *mut c_void,
    node: *mut c_void,
    params: *const c_void,
) -> c_int {
    unsafe { graphs::graph_exec_update_node(id, real, exec, node, params) }
}

#[no_mangle]
pub(crate) unsafe extern "C" fn update_node4(
    id: u32,
    real: graphs::UpdateNode4Fn,
    exec: *mut c_void,
    node: *mut c_void,
    params: *const c_void,
    ctx: *mut c_void,
) -> c_int {
    unsafe { graphs::graph_exec_update_node4(id, real, exec, node, params, ctx) }
}

fn load_subscriber_cb() -> Option<ApiCallback> {
    unsafe { crate::fn_from_ptr::<ApiCallback>(SUBSCRIBER.load(Ordering::Acquire)) }
}

fn populate_enter_work(
    c: &mut Call,
    s: &Site,
    op: &Operation,
    mask: u64,
    context: &mut *mut c_void,
) -> u32 {
    let need_ctx = c.work.kind != 0
        || (mask & ((1 << 4) | (1 << 5) | (1 << 38))) != 0
        || c.callback.is_some()
        || (mask & ((1u64 << 45) | (1u64 << 49) | (1u64 << 37))) != 0;
    if context.is_null() && need_ctx {
        *context = loader::current_context();
    }
    c.context = *context;
    if op.stream as usize <= 1 && c.work.stream != u32::MAX {
        c.work.stream = registries::ctx_default_stream_id(*context);
    }
    if op.work.kind == 38 && (1..=4).contains(&op.work.detail) {
        timing::gpu_break_chain(*context as usize);
    }
    let dev = unsafe { (*state::tls_core()).device };
    c.work.context = if !context.is_null() {
        registries::context_id(*context)
    } else {
        1
    };
    c.work.device = dev;
    if op.work.kind == 10 {
        symbols::set_cluster(&mut c.work, op.cluster);
    }
    if !op.function.is_null() && (c.work.kind != 0 || c.callback.is_some()) {
        c.work.name = symbols::kernel_name(op.function, s.domain, null()) as usize;
    }
    dev
}

fn invoke_enter_callback(
    c: &mut Call,
    s: &Site,
    norm_id: u32,
    params: *const c_void,
    context: *mut c_void,
    id: u32,
    dev: u32,
) {
    if let Some(cb) = c.callback {
        if state::can_call() {
            c.data = USER_DATA.load(Ordering::Acquire);
            c.info = CallbackInfo {
                site: 0,
                name: s.name,
                params,
                result: null_mut(),
                kernel_name: c.work.name as *const c_char,
                context,
                uid: c.work.context,
                data: core::ptr::addr_of_mut!(c.correlation),
                id,
            };
            unsafe {
                cb(
                    c.data,
                    s.domain,
                    norm_id,
                    core::ptr::addr_of!(c.info).cast(),
                )
            };
        }
    }
    if c.work.kind == 22 && s.domain == 1 {
        if c.work.grid[1] == c.work.context {
            c.work.grid[0] = dev;
        }
        if c.work.block[1] == c.work.context {
            c.work.block[0] = dev;
        }
    }
}

fn start_gpu_timing(c: &mut Call, context: *mut c_void, stream: *mut c_void, should_time: bool) {
    if should_time && !capturing(stream) {
        let lane = unsafe { &mut *state::lane_ptr() };
        c.ticket =
            unsafe { timing::gpu_begin(context as usize, stream as usize as u64, &c.work, lane) };
        if c.ticket == 0 {
            buffers::lost();
        }
    }
}

#[no_mangle]
pub(crate) unsafe extern "C" fn enter(
    call: *mut Call,
    site: *mut Site,
    mut mask: u64,
    mut op: Operation,
    params: *const c_void,
) {
    if call.is_null() || site.is_null() {
        return;
    }
    let (mut pid, mut tid) = (0u32, 0u32);
    state::ensure_tid_pid(&mut pid, &mut tid);
    let id = state::next_corr_id();
    let mut context = if (mask & ACTIVITY_BIT_EXTRA) != 0 {
        loader::current_context()
    } else {
        null_mut()
    };
    mask = scopes::scoped_mask(context, mask);
    let s = unsafe { &*site };
    let norm_id = if s.domain == 2 {
        hw_stamp::normalize_runtime_cbid(s.id)
    } else {
        s.id
    };
    let c = unsafe { &mut *call };
    c.mask = mask;
    c.site = site;
    c.api = ApiRecord {
        kind: s.domain + 3,
        cbid: norm_id,
        start: 0,
        end: 0,
        pid,
        tid: state::record_tid(tid),
        id,
        result: 0,
    };
    c.work = op.work;
    c.event_record = op.work.kind == 36;
    if s.ptsz && op.stream.is_null() {
        op.stream = 2usize as *mut c_void;
    }
    c.stream = op.stream;
    let stream_uid = if op.stream == 2usize as *mut c_void {
        tid
    } else {
        registries::uid(op.stream)
    };
    let should_time = activity::select(
        &mut c.work,
        mask,
        id,
        s.domain == 2,
        stream_uid,
        state::EVENT_TIME.load(Ordering::Relaxed),
    );
    c.callback = if (mask & ACTIVITY_BIT_CALLBACK) != 0 && state::callback_enter() {
        load_subscriber_cb()
    } else {
        None
    };
    let dev = populate_enter_work(c, s, &op, mask, &mut context);
    invoke_enter_callback(c, s, norm_id, params, context, id, dev);
    start_gpu_timing(c, context, op.stream, should_time);
    c.api.start = state::timestamp();
}

pub(crate) fn implicit(mask: u64, domain: u32, id: u32) -> bool {
    let enabled = crate::api::ALL_SYNC_RECORDS.load(Ordering::Relaxed);
    let transition = domain == 1 && matches!(id, 15 | 303 | 324 | 248 | 305 | 408);
    cupti_ops::implicit_sync(enabled, mask, domain, id)
        || (enabled && transition && mask & (1 << 38) != 0)
}

pub(crate) fn query_action(domain: u32, id: u32) -> u32 {
    match (domain, id) {
        (1, 120) | (2, 138) => 1,
        (1, 125 | 439) | (2, 132 | 240) => 3,
        _ => 0,
    }
}

pub(crate) fn report_sync(domain: u32, id: u32, rc: c_int) -> bool {
    rc == 0
        || (rc == 600
            && query_action(domain, id) != 0
            && crate::api::ALL_SYNC_RECORDS.load(Ordering::Acquire))
}

fn emit_implicit(c: &Call) {
    if c.api.result == 0 && implicit(c.mask, c.api.kind.wrapping_sub(3), c.api.cbid) {
        let w = Work {
            kind: 38,
            detail: 4,
            id: c.api.id,
            context: c.work.context,
            stream: u32::MAX,
            event: u32::MAX,
            ..crate::empty_work()
        };
        crate::emit_work_rs(&w, c.api.start, c.api.end, c.api.result);
    }
}

#[no_mangle]
pub(crate) unsafe extern "C" fn leave(call: *mut Call, mut rc: c_int) {
    if call.is_null() {
        return;
    }
    let c = unsafe { &mut *call };
    let end = state::timestamp();
    c.api.end = end.max(c.api.start);
    c.api.result = rc;
    if c.ticket != 0 {
        unsafe { timing::gpu_end_rs(c.ticket, rc == 0, c.api.start, c.api.end) };
    }
    if c.api.kind < 64 && (c.mask & (1u64 << c.api.kind)) != 0 {
        let stack_ptr = state::ext_stack_reset_and_get((c.mask & (1u64 << 39)) != 0);
        let api_words: [u64; 5] =
            unsafe { core::ptr::read(core::ptr::addr_of!(c.api).cast::<[u64; 5]>()) };
        unsafe {
            crate::emit_api_rs(
                &api_words,
                stack_ptr.as_ref(),
                (c.work.context, c.work.stream),
            )
        };
    }
    if rc == 0 && !c.site.is_null() {
        let ev = cupti_ops::sync_callback_event(c.work.detail, unsafe { (*c.site).id });
        if ev != 0 {
            let sync = [c.context, c.stream];
            unsafe { scopes::report_callback(4, ev, sync.as_ptr().cast()) };
        }
    }
    emit_implicit(c);
    if c.work.kind == 38 && report_sync(c.api.kind.wrapping_sub(3), c.api.cbid, rc) {
        crate::emit_work_rs(&c.work, c.api.start, c.api.end, rc);
    }
    if c.event_record && rc == 0 && (c.mask & ((1u64 << 36) | (1u64 << 38))) != 0 {
        registries::event_seq_store(c.work.event, c.work.sequence);
    }
    if c.work.kind == 36 && rc == 0 && c.ticket == 0 {
        crate::emit_work_rs(&c.work, 0, 0, 0);
    }
    if let Some(cb) = c.callback {
        let cur_sub = load_subscriber_cb();
        if cur_sub.is_some_and(|cur| cur as usize == cb as usize) && state::can_call() {
            c.info.site = 1;
            c.info.result = core::ptr::addr_of_mut!(rc);
            let dom = if c.site.is_null() {
                0
            } else {
                unsafe { (*c.site).domain }
            };
            unsafe { cb(c.data, dom, c.api.cbid, core::ptr::addr_of!(c.info).cast()) };
        }
        state::callback_leave();
    }
}

pub(crate) fn dispatch_shared_bytes() -> u32 {
    let Some(s) = dispatch_state_ptr() else {
        return 0;
    };
    unsafe { (*s).shared }
}

pub(crate) fn dispatch_transfer_detail() -> u32 {
    let Some(s) = dispatch_state_ptr() else {
        return 0;
    };
    unsafe {
        if (*s).transfer.kind == 1 {
            (*s).transfer.detail
        } else {
            0
        }
    }
}

pub(crate) fn dispatch_launch_dims(
    grid: &mut [u32; 3],
    block: &mut [u32; 3],
    shared: &mut u32,
) -> bool {
    let Some(s) = dispatch_state_ptr() else {
        return false;
    };
    unsafe {
        if !(*s).launch_dims_valid {
            return false;
        }
        *grid = [(*s).launch_grid.x, (*s).launch_grid.y, (*s).launch_grid.z];
        *block = [
            (*s).launch_block.x,
            (*s).launch_block.y,
            (*s).launch_block.z,
        ];
        *shared = (*s).shared;
    }
    true
}

fn collect_site_metadata_bits(
    want: &mut [[u64; 16]; 2],
    all: bool,
    mem_on: bool,
    strm_on: bool,
    k: u64,
) {
    let xfer_on = all || (k & (6 | (1 << 38))) != 0;
    let kern_on = all || (k & ((1u64 << 3) | (1u64 << 10))) != 0;
    let mut site = state::sites_ptr();
    while !site.is_null() && unsafe { !(*site).name.is_null() } {
        let (d, id) = unsafe { ((*site).domain, (*site).id) };
        if (mem_on
            && (cupti_ops::async_alloc_flags(d, id) != 0 || activity::sync_mem_op_kind(d, id) != 0))
            || (strm_on && cupti_ops::stream_lifecycle_kind(d, id) != 0)
            || (xfer_on && cupti_ops::sync_transfer_id(d, id))
            || (kern_on
                && ((d == 1 && (id == 22 || id == 680)) || (d == 2 && (id == 430 || id == 431))))
        {
            etbl::want_bit(want, d, id);
        }
        site = unsafe { site.add(1) };
    }
}

pub(crate) fn collect_metadata_bits(want: &mut [[u64; 16]; 2], k: u64) {
    let all = scopes::scope_is_scoped();
    let mem_on = all || (k & ((1u64 << 38) | (1u64 << 45) | (1u64 << 49))) != 0;
    let strm_on = all || (k & (1u64 << 37)) != 0 || scopes::domain_bits(3) != 0;
    collect_site_metadata_bits(want, all, mem_on, strm_on, k);
    if mem_on {
        etbl::want_bits_slice(want, 1, &[29, 31, 33, 244]);
        etbl::want_bits_slice(want, 2, &[21, 23, 24, 140]);
    }
    if strm_on {
        etbl::want_bit(want, 2, 130);
    }
    if all || (k & ((1u64 << 3) | (1u64 << 10))) != 0 {
        etbl::want_bits_slice(want, 1, &[307, 367, 442, 477, 478, 652, 653]);
        etbl::want_bits_slice(want, 2, &[202, 211, 214, 269, 270, 430, 431, 505, 506]);
    }
    if all || (k & ((1u64 << 1) | (1u64 << 22))) != 0 {
        etbl::want_bits_slice(want, 2, &[31, 41, 215, 225]);
    }
    if all || (k & (1u64 << 2)) != 0 {
        etbl::want_bits_slice(want, 2, &[49, 51, 233, 235]);
    }
    if k != 0 || all || state::SUBSCRIBED.load(Ordering::Acquire) {
        etbl::want_bits_slice(
            want,
            1,
            &[
                10, 11, 14, 15, 122, 127, 235, 303, 322, 323, 324, 325, 326, 386, 389, 517, 545,
                645, 757,
            ],
        );
    }
}

unsafe fn driver_metadata(id: u32, p: *const usize) {
    if p.is_null() {
        return;
    }
    match cupti_ops::driver_meta_action(id) {
        1 => registries::forget_context(unsafe { *p } as *mut c_void),
        2 => symbols::invalidate_symbols(unsafe { *p } as *mut c_void),
        3 => registries::forget_id(unsafe { *p } as *mut c_void),
        4 => {
            let dev = unsafe { *p.cast::<u32>() };
            registries::forget_primary(dev);
        }
        5 => {
            let out_ptr = unsafe { *p } as *const *mut c_void;
            if !out_ptr.is_null() {
                let ctx = unsafe { *out_ptr };
                let dev = (unsafe { *p.add(1) }) as u32;
                registries::remember_primary(ctx, dev);
            }
        }
        6 => {
            state::clear_cached_ctx();
            let _ = loader::current_context();
        }
        _ => {}
    }
}

unsafe fn transfer_enter(s: *mut DispatchState, domain: u32, id: u32, p: *const usize) {
    let ptds = if domain == 2 { id >= 215 } else { id >= 397 };
    let op = if domain == 2 {
        if id == 31 || id == 215 {
            let mut w = crate::empty_work();
            w.kind = 1;
            w.detail = resolve_rt_memcpy_detail(
                unsafe { *p } as *const c_void,
                unsafe { *p.add(1) } as *const c_void,
                unsafe { *p.add(3) } as u32,
            );
            w.bytes = unsafe { *p.add(2) } as u64;
            Operation {
                work: w,
                stream: null_mut(),
                function: null_mut(),
                cluster: Dimensions::default(),
            }
        } else {
            fill_op(
                unsafe { (*p.add(1) as u8) as u32 },
                unsafe { *p.add(2) } as u64,
                null_mut(),
            )
        }
    } else if id <= 251 || id >= 411 {
        let shift = if id >= 411 { id - 411 } else { id - 249 };
        let val_mask = u32::MAX >> (32u32.saturating_sub(8u32 << shift));
        let val = ((unsafe { *p.add(1) }) as u32) & val_mask;
        let bytes = (unsafe { *p.add(2) } as u64) << shift;
        fill_op(val, bytes, null_mut())
    } else {
        let dir = if id == 276 || id == 397 {
            1
        } else if id == 278 || id == 398 {
            2
        } else {
            8
        };
        copy_op(dir, unsafe { *p.add(2) }, null_mut())
    };
    let tid = unsafe { (*state::tls_core()).tid };
    let mut tr = sync_transfer(op).work;
    tr.stream = if ptds { tid } else { 0 };
    tr.runtime = u32::from(domain == 2);
    unsafe {
        (*s).transfer = tr;
        (*s).start = state::timestamp();
        (*s).stamped = false;
    }
}

unsafe fn read_u32_unaligned(p: *const u8) -> u32 {
    let mut v = 0u32;
    unsafe {
        core::ptr::copy_nonoverlapping(p, core::ptr::addr_of_mut!(v).cast::<u8>(), 4);
    }
    v
}

unsafe fn read_usize_unaligned(p: *const u8) -> usize {
    let mut v = 0usize;
    unsafe {
        core::ptr::copy_nonoverlapping(
            p,
            core::ptr::addr_of_mut!(v).cast::<u8>(),
            size_of::<usize>(),
        );
    }
    v
}

unsafe fn decode_sync_mem_extent(
    tag: u32,
    alloc: bool,
    raw: *const c_void,
) -> Option<(u64, usize)> {
    let p = raw.cast::<usize>();
    let b = raw.cast::<u8>();
    match tag {
        1 => {
            let mut addr = unsafe { *p };
            let mut bytes = 0usize;
            if alloc {
                if addr == 0 {
                    return None;
                }
                addr = unsafe { read_usize_unaligned(addr as *const u8) };
                bytes = unsafe { *p.add(1) };
            }
            Some((addr as u64, bytes))
        }
        2 => Some((unsafe { *p } as u64, unsafe { *p.add(1) })),
        3 => {
            if alloc {
                let p0 = unsafe { *p };
                if p0 == 0 {
                    return None;
                }
                let dev32 = unsafe { read_u32_unaligned(p0 as *const u8) };
                let sz32 = unsafe { read_u32_unaligned(b.add(8)) };
                Some((dev32 as u64, sz32 as usize))
            } else {
                Some((unsafe { read_u32_unaligned(b) } as u64, 0))
            }
        }
        4 => {
            let p0 = unsafe { *p };
            if p0 == 0 {
                return None;
            }
            let dev32 = unsafe { read_u32_unaligned(p0 as *const u8) };
            let p1 = unsafe { *p.add(1) };
            let pitch32 = if p1 != 0 {
                unsafe { read_u32_unaligned(p1 as *const u8) }
            } else {
                0
            };
            let w32 = unsafe { read_u32_unaligned(b.add(16)) };
            let h32 = unsafe { read_u32_unaligned(b.add(20)) };
            let row = if pitch32 != 0 { pitch32 } else { w32 };
            let bytes = activity::alloc_extent_bytes(row as u64, h32 as u64, 1, 1) as usize;
            Some((dev32 as u64, bytes))
        }
        5 => {
            let p0 = unsafe { *p };
            if p0 == 0 {
                return None;
            }
            let addr = unsafe { read_usize_unaligned(p0 as *const u8) };
            let p1 = unsafe { *p.add(1) };
            let pitch = if p1 != 0 {
                unsafe { read_usize_unaligned(p1 as *const u8) }
            } else {
                0
            };
            let row = if pitch != 0 {
                pitch
            } else {
                unsafe { *p.add(2) }
            };
            let bytes = activity::alloc_extent_bytes(row as u64, unsafe { *p.add(3) } as u64, 1, 1)
                as usize;
            Some((addr as u64, bytes))
        }
        6 => {
            let p0 = unsafe { *p };
            if p0 == 0 {
                return None;
            }
            let addr = unsafe { read_usize_unaligned(p0 as *const u8) };
            let p1 = unsafe { *p.add(1) };
            let elem = if p1 != 0 {
                let mut ch = [0i32; 4];
                unsafe {
                    core::ptr::copy_nonoverlapping(
                        p1 as *const u8,
                        ch.as_mut_ptr().cast::<u8>(),
                        16,
                    );
                }
                activity::channel_elem_bytes(ch[0], ch[1], ch[2], ch[3])
            } else {
                0
            };
            let h = unsafe { *p.add(3) };
            let bytes =
                activity::alloc_extent_bytes(unsafe { *p.add(2) } as u64, h.max(1) as u64, 1, elem)
                    as usize;
            Some((addr as u64, bytes))
        }
        7 => {
            let p0 = unsafe { *p };
            if p0 == 0 {
                return None;
            }
            let mut pp = [0usize; 2];
            unsafe {
                core::ptr::copy_nonoverlapping(
                    p0 as *const u8,
                    pp.as_mut_ptr().cast::<u8>(),
                    size_of::<[usize; 2]>(),
                );
            }
            let row = if pp[1] != 0 {
                pp[1]
            } else {
                unsafe { *p.add(1) }
            };
            let h = unsafe { *p.add(2) }.max(1);
            let dp = unsafe { *p.add(3) }.max(1);
            let bytes = activity::alloc_extent_bytes(row as u64, h as u64, dp as u64, 1) as usize;
            Some((pp[0] as u64, bytes))
        }
        _ => Some((0, 0)),
    }
}

unsafe fn dispatch_sync_memory(
    mask: u64,
    corr_id: u32,
    ctx_uid: u32,
    dev: u32,
    mop: u32,
    raw: *const c_void,
) {
    let tag = (mop >> 4) & 0xf;
    let mkind = mop & 7;
    let alloc = (mop & 8) != 0;
    let Some((addr, bytes)) = (unsafe { decode_sync_mem_extent(tag, alloc, raw) }) else {
        return;
    };
    activities::allocation_event_rs(
        mask,
        corr_id,
        ctx_uid,
        dev,
        addr,
        bytes,
        mkind,
        alloc,
        false,
        null_mut(),
    );
}

unsafe fn dispatch_exit_transfer(
    s: *mut DispatchState,
    cb: &etbl::EtblApiCbData,
    mask: u64,
    corr_id: u32,
    dev: u32,
    ok: bool,
) {
    let tr_kind = unsafe { (*s).transfer.kind };
    let tr_stamped = unsafe { (*s).stamped };
    if ok && tr_kind != 0 && !tr_stamped {
        let tr_stream = unsafe { (*s).transfer.stream };
        let cap_arg = if tr_stream != 0 {
            2usize as *mut c_void
        } else {
            null_mut()
        };
        if !etbl::etbl_stream_capturing(cap_arg) && tr_kind < 64 && (mask & (1u64 << tr_kind)) != 0
        {
            let mut tr = unsafe { (*s).transfer };
            tr.id = corr_id;
            tr.context = registries::context_id(cb.context);
            if tr.stream == 0 && !cb.context.is_null() {
                tr.stream = registries::ctx_default_stream_id(cb.context);
            }
            tr.device = dev;
            let start = unsafe { (*s).start };
            crate::emit_work_rs(&tr, start, state::timestamp(), 0);
        }
    }
    unsafe { (*s).transfer.kind = 0 };
}

unsafe fn dispatch_exit_async_alloc(
    mask: u64,
    corr_id: u32,
    ctx_uid: u32,
    dev: u32,
    aflags: u8,
    p: *const usize,
) {
    let alloc = (aflags & 2) != 0;
    let pool = (aflags & 4) != 0;
    let ptsz = (aflags & 8) != 0;
    let stream_idx = if alloc {
        if pool {
            3
        } else {
            2
        }
    } else {
        1
    };
    let mut strm = unsafe { *p.add(stream_idx) };
    if strm == 0 && ptsz {
        strm = 2;
    }
    let mut addr = unsafe { *p };
    if alloc && addr != 0 {
        addr = unsafe { read_usize_unaligned(addr as *const u8) };
    }
    let bytes = if alloc { unsafe { *p.add(1) } } else { 0 };
    activities::allocation_event_rs(
        mask,
        corr_id,
        ctx_uid,
        dev,
        addr as u64,
        bytes,
        3,
        alloc,
        true,
        strm as *mut c_void,
    );
}

#[allow(clippy::too_many_arguments)]
unsafe fn dispatch_exit_stream(
    mask: u64,
    corr_id: u32,
    ctx_uid: u32,
    ctx: *mut c_void,
    d: u32,
    id: u32,
    s_kind: u8,
    p: *const usize,
) {
    if s_kind == 1 {
        let out = unsafe { *p } as *const u8;
        if out.is_null() {
            return;
        }
        let strm = unsafe { read_usize_unaligned(out) } as *mut c_void;
        let flags = if d == 2 && id == 129 {
            0
        } else {
            (unsafe { *p.add(1) }) as u32
        };
        let prio = if (d == 1 && id == 367) || (d == 2 && id == 202) {
            (unsafe { *p.add(1) } >> 32) as u32 as c_int
        } else {
            0
        };
        activities::stream_event_rs(mask, corr_id, ctx_uid, ctx, strm, flags, prio, true);
    } else if s_kind == 2 {
        let strm = unsafe { *p } as *mut c_void;
        activities::stream_event_rs(mask, corr_id, ctx_uid, ctx, strm, 0, 0, false);
        if d == 2 {
            registries::forget_id(strm);
        }
    }
}

unsafe fn dispatch_exit(s: *mut DispatchState, cb: &etbl::EtblApiCbData, d: u32, id: u32) {
    let p = cb.function_params.cast::<usize>();
    let ok = cb.function_return_value.is_null()
        || unsafe { *cb.function_return_value.cast::<c_int>() } == 0;
    if cupti_ops::launch_dims_kind(d + 5, id) != 0 {
        unsafe {
            (*s).launch_dims_valid = false;
            (*s).shared = 0;
        }
    }
    if ok && d == 1 {
        unsafe { driver_metadata(id, p) };
    }
    if etbl::etbl_tls_depth() != 1 {
        return;
    }
    let mask = etbl::etbl_fast_mask(cb.context);
    let corr_id = etbl::etbl_tls_corr_id();
    let dev = unsafe { (*state::tls_core()).device };
    unsafe { dispatch_exit_transfer(s, cb, mask, corr_id, dev, ok) };
    if !ok || p.is_null() {
        return;
    }
    let ctx_uid = registries::context_id(cb.context);
    let aflags = cupti_ops::async_alloc_flags(d, id);
    if aflags != 0 {
        unsafe { dispatch_exit_async_alloc(mask, corr_id, ctx_uid, dev, aflags, p) };
        return;
    }
    let mop = activity::sync_mem_op_kind(d, id);
    if mop != 0 {
        unsafe { dispatch_sync_memory(mask, corr_id, ctx_uid, dev, mop, cb.function_params) };
        return;
    }
    let s_kind = cupti_ops::stream_lifecycle_kind(d, id);
    if s_kind != 0 {
        unsafe { dispatch_exit_stream(mask, corr_id, ctx_uid, cb.context, d, id, s_kind, p) };
    }
}

unsafe fn record_launch_dims_enter(s: *mut DispatchState, domain: u32, id: u32, p: *const usize) {
    if p.is_null() {
        return;
    }
    match cupti_ops::launch_dims_kind(domain, id) {
        1 => {
            let op = unsafe { driver_launch((*p) as *const DriverLaunchConfig, null_mut()) };
            let grid = Dimensions {
                x: op.work.grid[0],
                y: op.work.grid[1],
                z: op.work.grid[2],
            };
            let block = Dimensions {
                x: op.work.block[0],
                y: op.work.block[1],
                z: op.work.block[2],
            };
            unsafe {
                (*s).cluster = op.cluster;
                (*s).launch_flags = op.work.event;
                (*s).launch_priority = op.work.detail;
                (*s).launch_grid = grid;
                (*s).launch_block = block;
                (*s).shared = op.work.dynamic;
                (*s).launch_dims_valid = true;
            }
            let fn_ptr = unsafe { *p.add(1) } as *mut c_void;
            let csz = (op.cluster.x as u64)
                .wrapping_mul(op.cluster.y as u64)
                .wrapping_mul(op.cluster.z as u64);
            if !fn_ptr.is_null() && csz > 1 {
                let dev = unsafe { (*state::tls_core()).device };
                symbols::query_cga_occupancy(
                    dev,
                    grid,
                    block,
                    op.work.dynamic,
                    fn_ptr,
                    op.cluster,
                    None,
                    None,
                );
            }
        }
        2 => {
            let op = unsafe { runtime_launch((*p) as *const RuntimeLaunchConfig, null_mut()) };
            unsafe {
                (*s).cluster = op.cluster;
                (*s).launch_flags = op.work.event;
                (*s).launch_priority = op.work.detail;
                (*s).launch_grid = Dimensions {
                    x: op.work.grid[0],
                    y: op.work.grid[1],
                    z: op.work.grid[2],
                };
                (*s).launch_block = Dimensions {
                    x: op.work.block[0],
                    y: op.work.block[1],
                    z: op.work.block[2],
                };
                (*s).shared = op.work.dynamic;
                (*s).launch_dims_valid = true;
            }
        }
        3 | 4 => {
            let p1 = unsafe { *p.add(1) } as u64;
            let p2 = unsafe { *p.add(2) } as u64;
            let p3 = unsafe { *p.add(3) } as u64;
            let sh_idx = if domain == 6 { 4 } else { 5 };
            unsafe {
                (*s).launch_grid = Dimensions {
                    x: p1 as u32,
                    y: (p1 >> 32) as u32,
                    z: p2 as u32,
                };
                (*s).launch_block = Dimensions {
                    x: (p2 >> 32) as u32,
                    y: p3 as u32,
                    z: (p3 >> 32) as u32,
                };
                (*s).shared = *p.add(sh_idx) as u32;
                (*s).launch_dims_valid = true;
            }
        }
        _ => {}
    }
}

unsafe fn dispatch_metadata(domain: u32, id: u32, cb: &etbl::EtblApiCbData) {
    let Some(s) = dispatch_state_ptr() else {
        return;
    };
    let d = domain - 5;
    let p = cb.function_params.cast::<usize>();
    let core = state::tls_core();
    if !cb.context.is_null() && cb.context != unsafe { (*core).cached_ctx } {
        state::clear_cached_ctx();
        let mut dev = unsafe { (*core).device };
        if registries::context_device(cb.context, &mut dev, false) {
            unsafe { (*core).device = dev };
        } else {
            let _ = loader::current_context();
        }
    }
    if cb.callback_site != 0 {
        unsafe { dispatch_exit(s, cb, d, id) };
        return;
    }
    if etbl::etbl_tls_depth() == 0 {
        unsafe {
            (*s).cluster = Dimensions::default();
            (*s).launch_flags = 0;
            (*s).launch_priority = 0;
            (*s).launch_grid = Dimensions::default();
            (*s).launch_block = Dimensions::default();
            (*s).shared = 0;
            (*s).launch_dims_valid = false;
            (*s).transfer.kind = 0;
        }
        if !p.is_null() && cupti_ops::sync_transfer_id(d, id) {
            unsafe { transfer_enter(s, d, id, p) };
        }
        if !p.is_null() && cupti_ops::stream_lifecycle_kind(d, id) == 2 {
            activities::resource(4, cb.context, unsafe { *p } as *mut c_void);
        }
    }
    unsafe { record_launch_dims_enter(s, domain, id, p) };
}

unsafe extern "C" fn etbl_dispatch(ud: *mut c_void, domain: u32, id: u32, data: *const c_void) {
    if data.is_null() || state::in_fork_child() || !state::begin() {
        return;
    }
    let Some(st) = dispatch_state_ptr() else {
        state::finish();
        return;
    };
    DISPATCH_READERS.fetch_add(1, Ordering::SeqCst);
    if !DETACHING.load(Ordering::SeqCst) && etbl::etbl_active() && !etbl::etbl_in_internal_cb() {
        let cur_ep = DISPATCH_EPOCH.load(Ordering::Acquire);
        if unsafe { (*st).epoch } != cur_ep {
            etbl::etbl_tls_reset_epoch();
            unsafe { *st = DispatchState::zeroed(cur_ep) };
        }
        let cur_sym = symbols::SYMBOL_EPOCH.load(Ordering::Acquire);
        if unsafe { (*st).symbols } != cur_sym {
            etbl::etbl_tls_reset_qmd_cache();
            unsafe { (*st).symbols = cur_sym };
        }
        let (mut pid, mut tid) = (0u32, 0u32);
        state::ensure_tid_pid(&mut pid, &mut tid);
        if domain == 6 || domain == 7 {
            let cb = unsafe { &*data.cast::<etbl::EtblApiCbData>() };
            unsafe { dispatch_metadata(domain, id, cb) };
        }
        unsafe { etbl::etbl_on_callback(ud, domain, id, data) };
    }
    DISPATCH_READERS.fetch_sub(1, Ordering::SeqCst);
    state::finish();
}

pub(crate) fn etbl_dispatch_fn() -> *const c_void {
    etbl_dispatch as *const c_void
}

pub(crate) fn detach_driver() -> bool {
    DETACHING.store(true, Ordering::SeqCst);
    for _ in 0..1_000_000 {
        if DISPATCH_READERS.load(Ordering::SeqCst) == 0 {
            break;
        }
        crate::ffi::yield_now();
    }
    if DISPATCH_READERS.load(Ordering::SeqCst) != 0 {
        DETACHING.store(false, Ordering::SeqCst);
        return false;
    }
    DISPATCH_EPOCH.fetch_add(1, Ordering::SeqCst);
    let detached = etbl::etbl_unsubscribe_driver();
    DETACHING.store(false, Ordering::SeqCst);
    detached
}

pub(crate) fn stamp_metadata(w: &mut Work) {
    let Some(s) = dispatch_state_ptr() else {
        return;
    };
    if w.kind == 10 || w.kind == 3 {
        if etbl::etbl_tls_depth() != 0 {
            symbols::set_cluster(w, unsafe { (*s).cluster });
            w.event = unsafe { (*s).launch_flags };
            w.detail = unsafe { (*s).launch_priority };
        }
    } else if unsafe { (*s).transfer.kind } == w.kind {
        unsafe { (*s).stamped = true };
        if w.kind != 1 {
            w.event = unsafe { (*s).transfer.event };
        }
        w.runtime = unsafe { (*s).transfer.runtime };
        w.detail = unsafe { (*s).transfer.detail };
    }
}

#[no_mangle]
extern "C" fn rs_init_injection() -> c_int {
    c_int::from(!state::in_fork_child() && etbl::etbl_ensure_init())
}
export_cupti!(InitializeInjection => rs_init_injection);
