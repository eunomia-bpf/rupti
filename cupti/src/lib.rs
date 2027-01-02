#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]
#[cfg(not(test))]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    extern "C" {
        fn rupti_unreachable_panic() -> !;
    }
    unsafe { rupti_unreachable_panic() }
}
#[cfg(not(test))]
#[no_mangle]
extern "C" fn rust_eh_personality() {}
use rupti::activity::{self, Work};
use rupti::correlation::Stack;
use rupti::{counter_ops, cupti_ops, graph};
#[path = "../../src/ffi/gpu.rs"]
mod gpu;
use rupti::ring::{self, Record, Ring};
#[path = "../../src/ffi/common.rs"]
mod common;
#[path = "../../src/ffi/graph_ffi.rs"]
mod graph_ffi;
use common::SavedErrno;

macro_rules! export_cupti {
    ($pub_name:ident => $inner:ident) => {
        core::arch::global_asm!(concat!(
            ".hidden ",
            stringify!($inner),
            "\n",
            ".globl ",
            stringify!($pub_name),
            "\n",
            ".type ",
            stringify!($pub_name),
            ", %function\n",
            ".set ",
            stringify!($pub_name),
            ", ",
            stringify!($inner),
            "\n",
        ));
    };
}
#[path = "domains/activities.rs"]
mod activities;
#[path = "runtime/api.rs"]
mod api;
#[path = "runtime/buffers.rs"]
mod buffers;
#[path = "domains/cbid_names.rs"]
mod cbid_names;
#[path = "runtime/dispatch.rs"]
mod dispatch;
#[path = "graph/dyn_graph.rs"]
mod dyn_graph;
#[path = "runtime/etbl.rs"]
mod etbl;
#[path = "graph/graphs.rs"]
mod graphs;
#[path = "runtime/loader.rs"]
mod loader;
#[path = "domains/metadata.rs"]
mod metadata;
#[path = "domains/nvtx.rs"]
mod nvtx;
#[path = "domains/pc_sampling.rs"]
mod pc_sampling;
#[path = "runtime/periodic.rs"]
mod periodic;
#[path = "domains/profiler.rs"]
mod profiler;
#[path = "graph/ptx_graph.rs"]
mod ptx_graph;
#[path = "graph/qmd.rs"]
mod qmd;
#[path = "runtime/registries.rs"]
mod registries;
#[path = "domains/scopes.rs"]
mod scopes;
#[path = "runtime/state.rs"]
mod state;
#[path = "runtime/symbols.rs"]
mod symbols;
#[path = "runtime/timing.rs"]
mod timing;

pub(crate) mod ffi {
    use core::ffi::{c_char, c_int, c_void, CStr};
    use core::ptr::null_mut;
    use core::sync::atomic::AtomicPtr;
    use rupti::cupti_ops::NvtxFrame;

    const PROT_RW: c_int = 3;
    const MAP_PRIVATE_ANON: c_int = 0x22;

    #[repr(C)]
    #[derive(Clone, Copy)]
    pub(crate) struct Timespec {
        pub(crate) tv_sec: i64,
        pub(crate) tv_nsec: i64,
    }

    extern "C" {
        fn mmap(
            addr: *mut c_void,
            len: usize,
            prot: c_int,
            flags: c_int,
            fd: c_int,
            off: i64,
        ) -> *mut c_void;
        fn munmap(addr: *mut c_void, len: usize) -> c_int;
        fn sched_yield() -> c_int;
        fn clock_gettime(clk_id: c_int, tp: *mut Timespec) -> c_int;
        fn clock_nanosleep(
            clk_id: c_int,
            flags: c_int,
            req: *const Timespec,
            rem: *mut Timespec,
        ) -> c_int;
        fn dlclose(handle: *mut c_void) -> c_int;
        fn access(pathname: *const c_char, mode: c_int) -> c_int;
        fn getenv(name: *const c_char) -> *const c_char;
        fn pthread_create(
            thread: *mut usize,
            attr: *const c_void,
            start: unsafe extern "C" fn(*mut c_void) -> *mut c_void,
            arg: *mut c_void,
        ) -> c_int;
        fn pthread_join(thread: usize, retval: *mut *mut c_void) -> c_int;
        fn pthread_key_create(
            key: *mut u32,
            destructor: unsafe extern "C" fn(*mut c_void),
        ) -> c_int;
        fn pthread_once(once: *mut i32, init: unsafe extern "C" fn()) -> c_int;
        fn pthread_setspecific(key: u32, val: *const c_void) -> c_int;
    }

    #[inline]
    pub(crate) fn in_fork_child() -> bool {
        crate::state::in_fork_child()
    }
    #[inline]
    pub(crate) fn foreign_pid() -> bool {
        crate::state::foreign_pid()
    }
    #[inline]
    pub(crate) fn inside_or_resolve() -> bool {
        crate::state::inside_or_resolve()
    }
    #[inline]
    pub(crate) fn begin() -> bool {
        crate::state::begin()
    }
    #[inline]
    pub(crate) fn callback_enter() -> bool {
        crate::state::callback_enter()
    }
    #[inline]
    pub(crate) fn refresh() {
        crate::api::refresh()
    }
    #[inline]
    pub(crate) fn clear_cached_ctx() {
        crate::state::clear_cached_ctx()
    }
    #[inline]
    pub(crate) fn lost() {
        crate::buffers::lost()
    }
    #[inline]
    pub(crate) fn lost_pool() {
        crate::buffers::lost_pool()
    }
    #[inline]
    pub(crate) fn timestamp() -> u64 {
        crate::state::timestamp()
    }
    #[inline]
    pub(crate) fn current_mask() -> u64 {
        crate::loader::current_mask()
    }
    #[inline]
    pub(crate) fn gettid() -> u32 {
        crate::state::gettid_u32()
    }
    #[inline]
    pub(crate) fn owner_pid() -> u32 {
        crate::state::owner_pid()
    }
    #[inline]
    pub(crate) fn tls_pid() -> u32 {
        crate::state::tls_pid()
    }
    #[inline]
    pub(crate) fn generation() -> u32 {
        crate::state::generation()
    }
    #[inline]
    pub(crate) fn uid(object: *mut c_void) -> u32 {
        crate::registries::uid(object)
    }
    #[inline]
    pub(crate) fn handle_hash(key: usize) -> u32 {
        crate::registries::handle_hash(key)
    }
    #[inline]
    pub(crate) fn ctx_default_stream_id(ctx: *mut c_void) -> u32 {
        crate::registries::ctx_default_stream_id(ctx)
    }
    #[inline]
    pub(crate) fn remember_context(ctx: *mut c_void, ordinal: u32) {
        crate::registries::remember_context(ctx, ordinal)
    }
    #[inline]
    pub(crate) fn remember_stream_prio(sid: u32, prio: c_int) {
        crate::registries::remember_stream_prio(sid, prio)
    }
    #[inline]
    pub(crate) fn next_serial() -> usize {
        crate::state::next_serial()
    }
    #[inline]
    pub(crate) fn qmd_next_corr_id() -> u32 {
        crate::state::next_corr_id()
    }
    #[inline]
    pub(crate) fn etbl_tls_page() -> Option<*mut u8> {
        crate::state::tls_page()
    }
    #[inline]
    pub(crate) fn users_exiting() -> bool {
        crate::state::users_exiting()
    }
    #[inline]
    pub(crate) fn kinds() -> u64 {
        crate::state::kinds()
    }
    #[inline]
    pub(crate) fn capture_depth() -> u32 {
        crate::dispatch::capture_depth()
    }
    #[inline]
    pub(crate) fn capture_change(rc: c_int, begin: bool) {
        crate::dispatch::capture_change(rc, begin)
    }
    #[inline]
    pub(crate) fn subscriber_ptr() -> *const c_void {
        crate::state::subscriber_ptr()
    }
    #[inline]
    pub(crate) fn can_call() -> bool {
        crate::state::can_call()
    }
    #[inline]
    pub(crate) fn refresh_ctx_cache_cfg() {
        let _ = crate::symbols::refresh_ctx_cache_cfg();
    }
    #[inline]
    pub(crate) fn get_dev_props(dev: u32) {
        let _ = crate::symbols::get_dev_props(dev);
    }
    #[inline]
    pub(crate) fn lane_ptr() -> *mut usize {
        crate::state::lane_ptr()
    }
    #[inline]
    pub(crate) fn event_seq_store(ev_id: u32, val: u64) {
        crate::registries::event_seq_store(ev_id, val)
    }
    #[inline]
    pub(crate) fn event_seq_load(ev_id: u32) -> u64 {
        crate::registries::event_seq_load(ev_id)
    }
    #[inline]
    pub(crate) fn ext_stack_reset_and_get(want_stack: bool) -> *const crate::Stack {
        crate::state::ext_stack_reset_and_get(want_stack)
    }
    #[inline]
    pub(crate) fn dispatch_transfer_detail() -> u32 {
        crate::dispatch::dispatch_transfer_detail()
    }
    #[inline]
    pub(crate) fn dispatch_shared_bytes() -> u32 {
        crate::dispatch::dispatch_shared_bytes()
    }
    #[inline]
    pub(crate) fn etbl_dispatch_fn() -> *const c_void {
        crate::dispatch::etbl_dispatch_fn()
    }
    #[inline]
    pub(crate) fn detach_driver() -> bool {
        crate::dispatch::detach_driver()
    }
    #[inline]
    pub(crate) fn dyn_current_context() -> *mut c_void {
        crate::loader::current_context()
    }
    #[inline]
    pub(crate) fn dyn_capturing(stream: *mut c_void) -> bool {
        crate::dispatch::capturing(stream)
    }
    #[inline]
    pub(crate) fn dyn_clock_fn() -> *const c_void {
        crate::state::clock_fn_ptr()
    }
    #[inline]
    pub(crate) fn dyn_count_drops(n: usize) {
        crate::buffers::count_drops(n)
    }
    #[inline]
    pub(crate) fn dyn_lost_graph() {
        crate::buffers::lost_graph()
    }
    #[inline]
    pub(crate) fn dyn_kernel_name(func: *mut c_void) -> *const c_char {
        crate::symbols::kernel_name(func, 1, core::ptr::null())
    }
    #[inline]
    pub(crate) fn ticks_per_ns() -> f64 {
        crate::state::ticks_per_ns()
    }
    #[inline]
    pub(crate) fn tls_device() -> c_int {
        crate::state::tls_device()
    }
    #[inline]
    pub(crate) fn lost_etbl() {
        crate::buffers::lost_etbl()
    }

    #[inline]
    pub(crate) fn getenv_raw(name: &'static CStr) -> *const c_char {
        unsafe { getenv(name.as_ptr()) }
    }

    #[inline]
    pub(crate) fn env_eq(name: &'static CStr, expected: &[u8]) -> bool {
        let p = getenv_raw(name);
        if p.is_null() {
            return false;
        }
        for (i, &b) in expected.iter().enumerate() {
            if unsafe { *p.add(i) as u8 } != b {
                return false;
            }
        }
        unsafe { *p.add(expected.len()) == 0 }
    }

    #[inline]
    pub(crate) fn yield_now() {
        let _ = unsafe { sched_yield() };
    }

    #[inline]
    pub(crate) fn mmap_anon(bytes: usize) -> *mut c_void {
        let mem = unsafe { mmap(null_mut(), bytes, PROT_RW, MAP_PRIVATE_ANON, -1, 0) };
        if mem.is_null() || mem as isize == -1 {
            null_mut()
        } else {
            mem
        }
    }

    #[inline]
    pub(crate) unsafe fn munmap_anon(addr: *mut c_void, bytes: usize) {
        let _ = unsafe { munmap(addr, bytes) };
    }

    #[inline]
    pub(crate) fn load_driver_sym(
        cache: &'static AtomicPtr<c_void>,
        name: &'static CStr,
    ) -> *mut c_void {
        crate::loader::load_driver_sym(cache, name)
    }

    #[inline]
    pub(crate) fn resolve_nvtx(
        cache: &'static AtomicPtr<c_void>,
        name: &'static CStr,
    ) -> *mut c_void {
        crate::loader::resolve_nvtx(cache, name)
    }

    #[inline]
    pub(crate) fn load_rupti_sym(
        cache: &'static AtomicPtr<c_void>,
        name: &'static CStr,
    ) -> *mut c_void {
        crate::loader::load_rupti_sym(cache, name)
    }

    #[inline]
    pub(crate) fn clock_ns(clk_id: c_int) -> u64 {
        let mut ts = Timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        let _ = unsafe { clock_gettime(clk_id, &mut ts) };
        (ts.tv_sec as u64)
            .wrapping_mul(1_000_000_000)
            .wrapping_add(ts.tv_nsec as u64)
    }

    #[inline]
    pub(crate) fn sleep_abs(clk_id: c_int, flags: c_int, wake: &Timespec) -> c_int {
        unsafe { clock_nanosleep(clk_id, flags, wake, null_mut()) }
    }

    pub(crate) use crate::loader::pin_self_noload;

    #[inline]
    pub(crate) fn dlopen_local_nodelete(name: &'static CStr) -> *mut c_void {
        crate::loader::dlopen_local_nodelete(name)
    }

    #[inline]
    pub(crate) unsafe fn dlclose_handle(handle: *mut c_void) {
        let _ = unsafe { dlclose(handle) };
    }

    #[inline]
    pub(crate) fn access_rw(path: &'static CStr) -> c_int {
        unsafe { access(path.as_ptr(), 6) }
    }

    #[inline]
    pub(crate) unsafe fn thread_create(
        thread: *mut usize,
        start: unsafe extern "C" fn(*mut c_void) -> *mut c_void,
        arg: *mut c_void,
    ) -> c_int {
        unsafe { pthread_create(thread, null_mut(), start, arg) }
    }

    #[inline]
    pub(crate) unsafe fn thread_join(thread: usize) -> c_int {
        unsafe { pthread_join(thread, null_mut()) }
    }

    #[inline]
    pub(crate) unsafe fn finish() {
        crate::state::finish()
    }

    #[inline]
    pub(crate) unsafe fn callback_leave() {
        crate::state::callback_leave()
    }

    #[inline]
    pub(crate) unsafe fn dispatch_cb(domain: u32, id: u32, data: *const c_void) {
        unsafe { crate::state::dispatch_cb(domain, id, data) }
    }

    #[inline]
    pub(crate) unsafe fn context_device(ctx: *mut c_void, out: *mut u32) -> bool {
        crate::registries::context_device(ctx, unsafe { &mut *out }, false)
    }

    #[inline]
    pub(crate) unsafe fn query_current_device(ctx: *mut c_void, out: *mut u32) -> bool {
        crate::loader::query_current_device(ctx, unsafe { &mut *out })
    }

    #[inline]
    pub(crate) unsafe fn node_type(node: u64, out: *mut c_int) -> c_int {
        unsafe { crate::graphs::node_type_raw(node, out) }
    }

    #[inline]
    pub(crate) unsafe fn nodes(graph: u64, out: *mut u64, count: *mut usize) -> c_int {
        unsafe { crate::graphs::nodes_raw(graph, out, count) }
    }

    #[inline]
    pub(crate) fn dyn_graph_child(node: u64) -> *mut c_void {
        crate::graphs::graph_child(node)
    }

    #[inline]
    pub(crate) fn dyn_capture_stream(graph: *mut c_void, node: u64) -> u32 {
        crate::graphs::capture_stream_lookup(graph, node)
    }

    #[inline]
    pub(crate) unsafe fn nvtx_tls(
        depth: *mut *mut u32,
        rgen: *mut *mut u32,
        repoch: *mut *mut u32,
    ) -> *mut NvtxFrame {
        unsafe { crate::state::nvtx_tls(depth, rgen, repoch) }
    }

    #[inline]
    pub(crate) unsafe fn tls_key_create(
        key: *mut u32,
        destructor: unsafe extern "C" fn(*mut c_void),
    ) -> c_int {
        unsafe { pthread_key_create(key, destructor) }
    }

    #[inline]
    pub(crate) unsafe fn call_once(once: *mut i32, init: unsafe extern "C" fn()) {
        let _ = unsafe { pthread_once(once, init) };
    }

    #[inline]
    pub(crate) unsafe fn tls_set_specific(key: u32, val: *const c_void) -> c_int {
        unsafe { pthread_setspecific(key, val) }
    }

    #[inline]
    pub(crate) fn etbl_is_default_stream(ctx: *mut c_void, stream: *mut c_void) -> bool {
        crate::etbl::etbl_is_default_stream(ctx, stream)
    }

    #[inline]
    pub(crate) fn etbl_set_in_alloc(v: bool) -> bool {
        crate::etbl::etbl_set_in_alloc(v)
    }

    #[inline]
    pub(crate) fn qmd_acquire_ring(ctx: *mut c_void) -> c_int {
        crate::etbl::acquire_ring(ctx)
    }

    #[inline]
    pub(crate) fn qmd_release_ring(ridx: c_int) {
        crate::etbl::release_ring(ridx)
    }

    #[inline]
    pub(crate) fn qmd_stream_capturing(strm: *mut c_void) -> bool {
        crate::etbl::etbl_stream_capturing(strm)
    }

    #[inline]
    pub(crate) unsafe fn qmd_valid_pb(pb: *mut *mut c_void) -> bool {
        unsafe { crate::etbl::valid_pb(pb) }
    }

    #[inline]
    pub(crate) fn qmd_fast_mask(ctx: *mut c_void) -> u64 {
        crate::etbl::etbl_fast_mask(ctx)
    }

    #[inline]
    pub(crate) unsafe fn qmd_ring_info(
        ridx: c_int,
        out_gpu_va: *mut u64,
        out_dev: *mut c_int,
        out_ctx_uid: *mut u32,
    ) {
        if let Some((va, dev, cuid)) = crate::etbl::ring_info(ridx) {
            unsafe {
                *out_gpu_va = va;
                *out_dev = dev;
                *out_ctx_uid = cuid;
            }
        }
    }

    #[inline]
    pub(crate) unsafe fn qmd_reserve_slot(ridx: c_int, out_slot: *mut u32) -> c_int {
        crate::etbl::reserve_slot(ridx, unsafe { &mut *out_slot })
    }

    #[inline]
    pub(crate) unsafe fn qmd_commit_slot(
        ridx: c_int,
        slot: u32,
        work: *const crate::Work,
        state: u8,
    ) {
        unsafe { crate::etbl::commit_slot(ridx, slot, work, state) }
    }

    #[inline]
    pub(crate) unsafe fn qmd_kernel_info(func: *mut c_void, out_shared: *mut u32) -> *const c_char {
        crate::symbols::qmd_kernel_info(func, unsafe { &mut *out_shared })
    }

    #[inline]
    pub(crate) unsafe fn qmd_match_graph_node(
        tpl: *mut crate::Work,
        fn_va: u64,
        ordinal: u32,
        m: *mut crate::qmd::QmdNodeMatch,
    ) -> bool {
        unsafe { crate::etbl::match_graph_node(tpl, fn_va, ordinal, m) }
    }

    #[inline]
    pub(crate) unsafe fn invoke_subscriber(
        sub: *const c_void,
        domain: u32,
        id: u32,
        info: *const crate::state::CallbackInfo,
    ) {
        unsafe { crate::state::invoke_subscriber(sub, domain, id, info) }
    }

    #[inline]
    pub(crate) unsafe fn ensure_tid_pid(pid: *mut u32, tid: *mut u32) {
        crate::state::ensure_tid_pid(unsafe { &mut *pid }, unsafe { &mut *tid });
    }

    #[inline]
    pub(crate) unsafe fn lookup_stream_prio(sid: u32, out: *mut c_int) -> bool {
        crate::registries::lookup_stream_prio(sid, unsafe { &mut *out })
    }

    #[inline]
    pub(crate) unsafe fn dispatch_launch_dims(
        grid: *mut [u32; 3],
        block: *mut [u32; 3],
        shared: *mut u32,
    ) -> bool {
        crate::dispatch::dispatch_launch_dims(
            unsafe { &mut *grid },
            unsafe { &mut *block },
            unsafe { &mut *shared },
        )
    }

    #[inline]
    pub(crate) unsafe fn resolve_rt_memcpy_detail(
        dst: *const c_void,
        src: *const c_void,
        rt_kind: u32,
    ) -> u32 {
        crate::dispatch::resolve_rt_memcpy_detail(dst, src, rt_kind)
    }

    #[inline]
    pub(crate) unsafe fn stamp_metadata(w: *mut crate::Work) {
        crate::dispatch::stamp_metadata(unsafe { &mut *w })
    }

    #[inline]
    pub(crate) unsafe fn collect_metadata_bits(want: *mut [[u64; 16]; 2], k: u64) {
        crate::dispatch::collect_metadata_bits(unsafe { &mut *want }, k)
    }

    #[inline]
    pub(crate) unsafe fn dyn_edges(graph: u64, a: *mut u64, b: *mut u64, n: *mut usize) -> c_int {
        unsafe { crate::graphs::edges_raw(graph, a, b, n) }
    }

    #[inline]
    pub(crate) unsafe fn dyn_link_nodes(
        graph: u64,
        a: *const u64,
        b: *const u64,
        n: usize,
    ) -> c_int {
        unsafe { crate::graphs::link_nodes_raw(graph, a, b, n) }
    }
}
#[inline]
pub(crate) unsafe fn fn_from_ptr<F: Copy>(p: *mut core::ffi::c_void) -> Option<F> {
    const {
        assert!(
            core::mem::size_of::<F>() == core::mem::size_of::<*mut core::ffi::c_void>()
                && core::mem::align_of::<F>() <= core::mem::align_of::<*mut core::ffi::c_void>()
        );
    }
    if p.is_null() {
        None
    } else {
        Some(unsafe { core::ptr::read((&raw const p).cast::<F>()) })
    }
}
pub(crate) static NODES: Ring<64> = Ring::new();
fn rupti_observe(r: Record) {
    NODES.push(r);
}
pub(crate) const PROFILE: u32 = if cfg!(feature = "cuda12") {
    12
} else if cfg!(feature = "kernel10") {
    13
} else {
    14
};
const _: () = assert!(
    core::mem::size_of::<Stack>() == 600
        && core::mem::size_of::<Work>() == 96
        && core::mem::size_of::<activity::KernelExtra>() == 32
);
pub(crate) fn empty_work() -> Work {
    Work {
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
    }
}
pub(crate) fn emit_work_rs(w: &Work, start: u64, end: u64, result: i32) {
    let mut packet;
    let mut kext = activity::KernelExtra {
        channel_id: 0,
        channel_type: 0,
        max_potential_cluster_size: 0,
        max_active_clusters: 0,
        local_memory_total: 0,
        priority: 0,
        is_carveout_requested: 0,
        carveout_requested: 0,
        shmem_limit_config: 0,
        pad: 0,
    };
    let input = w;
    let w = if matches!(w.kind, 3 | 10) {
        let mut k = activity::KernelResources {
            registers_per_thread: 0,
            shared_memory_config: 0,
            cache_config: 0,
            static_shared_memory: if w.event & (1 << 16) == 0 {
                w.detail
            } else {
                0
            },
            local_memory_per_thread: 0,
            shared_memory_executed: 0,
            cluster: [0; 3],
            padding: 0,
        };
        symbols::kernel_resources_rs(w, &mut k);
        symbols::kernel_extra_rs(w, &mut k, &mut kext);
        kext.priority = activity::launch_priority(
            w.graph == 0 && w.event & (1 << 16) != 0,
            w.detail,
            kext.priority,
        );
        packet = *w;
        packet.set_kernel(&k);
        &packet
    } else {
        w
    };
    let mut words = activity::encode_work(w, start, end, result, &kext);
    if matches!(w.kind, 3 | 10) && input.graph == 0 {
        words = activity::kernel_fields(words, input.bytes, input.node, input.event & 0xffff);
    }
    unsafe {
        buffers::append_record_rs(
            words.as_ptr().cast::<u8>(),
            activity::size(w.kind, PROFILE),
            1,
            activity::buffer_is_ordered_kind(w.kind),
            if matches!(w.kind, 12 | 17) {
                (0, 0)
            } else {
                (w.context, w.stream)
            },
        )
    }
}
pub(crate) fn graph_work_rs(w: &mut Work, launch: &Work, id: u32, stream: u32) {
    activity::graph_work(w, launch, id, stream);
    symbols::graph_cluster_rs(w);
}
pub(crate) unsafe fn next_record(base: *mut u8, len: usize, out: *mut *mut u8) -> i32 {
    if !common::valid(out, 1) || !activity::region(base as usize, len) {
        return 1;
    }
    let cur = unsafe { *out };
    let skip = !cur.is_null();
    let pos = if skip {
        (cur as usize).wrapping_sub(base as usize)
    } else {
        0
    };
    let mut c = activity::Cursor { pos, len, skip };
    loop {
        let rc = c.check();
        if rc != 0 {
            return rc;
        }
        let kind = unsafe { base.add(c.pos).cast::<u32>().read() };
        let rc = c.consume(kind, PROFILE);
        if rc == 0 {
            unsafe { *out = base.add(c.pos) };
        }
        if rc >= 0 {
            return rc;
        }
    }
}
pub(crate) unsafe fn emit_api_rs(api: &[u64; 5], stack: Option<&Stack>, scope: (u32, u32)) {
    let Some(s) = stack else {
        unsafe { buffers::append_record_rs(api.as_ptr().cast::<u8>(), 40, 1, false, scope) };
        return;
    };
    let (buf, bytes, count) = activity::pack_api_records(api, s);
    unsafe { buffers::append_record_rs(buf.as_ptr().cast::<u8>(), bytes, count, false, scope) };
}
