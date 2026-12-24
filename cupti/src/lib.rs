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
use rupti::graph;
use rupti::ring::{self, Record, Ring};
#[path = "../../src/common.rs"]
mod common;
#[path = "../../src/graph_ffi.rs"]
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
mod activities;
mod cbid_names;
mod dyn_graph;
mod etbl;
mod graphs;
mod metadata;
mod nvtx;
mod profiler;
mod ptx_graph;
mod qmd;
mod scopes;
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
        fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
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

        fn shim_in_fork_child() -> bool;
        fn shim_foreign_pid() -> bool;
        fn shim_inside_or_resolve() -> bool;
        fn shim_begin() -> bool;
        fn shim_finish();
        fn shim_callback_enter() -> bool;
        fn shim_callback_leave();
        fn shim_refresh();
        fn shim_clear_cached_ctx();
        fn shim_lost();
        fn shim_lost_pool();
        fn shim_timestamp() -> u64;
        fn shim_current_mask() -> u64;
        fn shim_gettid() -> u32;
        fn shim_owner_pid() -> u32;
        fn shim_tls_pid() -> u32;
        fn shim_generation() -> u32;
        fn shim_uid(object: *mut c_void) -> u32;
        fn shim_handle_hash(key: usize) -> u32;
        fn shim_ctx_default_stream_id(ctx: *mut c_void) -> u32;
        fn shim_remember_context(ctx: *mut c_void, ordinal: u32);
        fn shim_remember_stream_prio(sid: u32, prio: c_int);
        fn shim_load_driver_sym(cache: *mut AtomicPtr<c_void>, name: *const c_char) -> *mut c_void;
        fn shim_load_rupti_sym(cache: *mut AtomicPtr<c_void>, name: *const c_char) -> *mut c_void;
        fn shim_resolve_nvtx(cache: *mut AtomicPtr<c_void>, name: *const c_char) -> *mut c_void;
        fn shim_next_serial() -> usize;

        fn shim_dispatch_cb(domain: u32, id: u32, data: *const c_void);
        fn shim_context_device(ctx: *mut c_void, out: *mut u32) -> bool;
        fn shim_query_current_device(ctx: *mut c_void, out: *mut u32) -> bool;
        fn shim_nvtx_tls(
            depth: *mut *mut u32,
            rgen: *mut *mut u32,
            repoch: *mut *mut u32,
        ) -> *mut NvtxFrame;
        fn shim_qmd_kernel_info(func: *mut c_void, out_shared: *mut u32) -> *const c_char;
        fn shim_qmd_next_corr_id() -> u32;
        fn shim_etbl_tls_page() -> *mut u8;
        fn shim_users_exiting() -> bool;
        fn shim_kinds() -> u64;
        fn shim_capture_depth() -> u32;
        fn shim_capture_change(rc: c_int, begin: bool);
        fn shim_subscriber_ptr() -> *const c_void;
        fn shim_invoke_subscriber(
            sub: *const c_void,
            domain: u32,
            id: u32,
            info: *const crate::etbl::CallbackInfo,
        );
        fn shim_can_call() -> bool;
        fn shim_ensure_tid_pid(pid: *mut u32, tid: *mut u32);
        fn shim_lookup_stream_prio(sid: u32, out: *mut c_int) -> bool;
        fn shim_refresh_ctx_cache_cfg();
        fn shim_get_dev_props(dev: u32);
        fn shim_lane_ptr() -> *mut usize;
        fn shim_event_seq_store(ev_id: u32, val: u64);
        fn shim_event_seq_load(ev_id: u32) -> u64;
        fn shim_ext_stack_reset_and_get(want_stack: bool) -> *const crate::Stack;
        fn shim_dispatch_transfer_detail() -> u32;
        fn shim_dispatch_shared_bytes() -> u32;
        fn shim_dispatch_launch_dims(
            grid: *mut [u32; 3],
            block: *mut [u32; 3],
            shared: *mut u32,
        ) -> bool;
        fn shim_resolve_rt_memcpy_detail(
            dst: *const c_void,
            src: *const c_void,
            rt_kind: u32,
        ) -> u32;
        fn shim_stamp_metadata(w: *mut crate::Work);
        fn shim_collect_metadata_bits(want: *mut [[u64; 16]; 2], k: u64);
        fn shim_etbl_dispatch_fn() -> *const c_void;
        fn shim_detach_driver();
        fn shim_debug_log_backend(backend: *const c_char);
        fn shim_dyn_current_context() -> *mut c_void;
        fn shim_dyn_capturing(stream: *mut c_void) -> bool;
        fn shim_dyn_clock_fn() -> *const c_void;
        fn shim_dyn_count_drops(n: usize);
        fn shim_dyn_lost_graph();
        fn shim_dyn_kernel_name(func: *mut c_void) -> *const c_char;
        fn shim_ticks_per_ns() -> f64;
        fn shim_tls_device() -> c_int;
        fn shim_lost_etbl();
    }

    macro_rules! safe_shims {
        ($(pub fn $name:ident($($arg:ident: $ty:ty),*) $(-> $ret:ty)? => $sym:ident;)*) => {
            $(#[inline] pub(crate) fn $name($($arg: $ty),*) $(-> $ret)? {
                unsafe { $sym($($arg),*) }
            })*
        };
    }

    safe_shims! {
        pub fn in_fork_child() -> bool => shim_in_fork_child;
        pub fn foreign_pid() -> bool => shim_foreign_pid;
        pub fn inside_or_resolve() -> bool => shim_inside_or_resolve;
        pub fn begin() -> bool => shim_begin;
        pub fn callback_enter() -> bool => shim_callback_enter;
        pub fn refresh() => shim_refresh;
        pub fn clear_cached_ctx() => shim_clear_cached_ctx;
        pub fn lost() => shim_lost;
        pub fn lost_pool() => shim_lost_pool;
        pub fn timestamp() -> u64 => shim_timestamp;
        pub fn current_mask() -> u64 => shim_current_mask;
        pub fn gettid() -> u32 => shim_gettid;
        pub fn owner_pid() -> u32 => shim_owner_pid;
        pub fn tls_pid() -> u32 => shim_tls_pid;
        pub fn generation() -> u32 => shim_generation;
        pub fn uid(object: *mut c_void) -> u32 => shim_uid;
        pub fn handle_hash(key: usize) -> u32 => shim_handle_hash;
        pub fn ctx_default_stream_id(ctx: *mut c_void) -> u32 => shim_ctx_default_stream_id;
        pub fn remember_context(ctx: *mut c_void, ordinal: u32) => shim_remember_context;
        pub fn remember_stream_prio(sid: u32, prio: c_int) => shim_remember_stream_prio;
        pub fn next_serial() -> usize => shim_next_serial;
        pub fn qmd_next_corr_id() -> u32 => shim_qmd_next_corr_id;
        pub fn etbl_tls_page() -> *mut u8 => shim_etbl_tls_page;
        pub fn users_exiting() -> bool => shim_users_exiting;
        pub fn kinds() -> u64 => shim_kinds;
        pub fn capture_depth() -> u32 => shim_capture_depth;
        pub fn capture_change(rc: c_int, begin: bool) => shim_capture_change;
        pub fn subscriber_ptr() -> *const c_void => shim_subscriber_ptr;
        pub fn can_call() -> bool => shim_can_call;
        pub fn refresh_ctx_cache_cfg() => shim_refresh_ctx_cache_cfg;
        pub fn get_dev_props(dev: u32) => shim_get_dev_props;
        pub fn lane_ptr() -> *mut usize => shim_lane_ptr;
        pub fn event_seq_store(ev_id: u32, val: u64) => shim_event_seq_store;
        pub fn event_seq_load(ev_id: u32) -> u64 => shim_event_seq_load;
        pub fn ext_stack_reset_and_get(want_stack: bool) -> *const crate::Stack => shim_ext_stack_reset_and_get;
        pub fn dispatch_transfer_detail() -> u32 => shim_dispatch_transfer_detail;
        pub fn dispatch_shared_bytes() -> u32 => shim_dispatch_shared_bytes;
        pub fn etbl_dispatch_fn() -> *const c_void => shim_etbl_dispatch_fn;
        pub fn detach_driver() => shim_detach_driver;
        pub fn dyn_current_context() -> *mut c_void => shim_dyn_current_context;
        pub fn dyn_capturing(stream: *mut c_void) -> bool => shim_dyn_capturing;
        pub fn dyn_clock_fn() -> *const c_void => shim_dyn_clock_fn;
        pub fn dyn_count_drops(n: usize) => shim_dyn_count_drops;
        pub fn dyn_lost_graph() => shim_dyn_lost_graph;
        pub fn dyn_kernel_name(func: *mut c_void) -> *const c_char => shim_dyn_kernel_name;
        pub fn ticks_per_ns() -> f64 => shim_ticks_per_ns;
        pub fn tls_device() -> c_int => shim_tls_device;
        pub fn lost_etbl() => shim_lost_etbl;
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
        unsafe {
            shim_load_driver_sym(
                (cache as *const AtomicPtr<c_void>).cast_mut(),
                name.as_ptr(),
            )
        }
    }

    #[inline]
    pub(crate) fn resolve_nvtx(
        cache: &'static AtomicPtr<c_void>,
        name: &'static CStr,
    ) -> *mut c_void {
        unsafe {
            shim_resolve_nvtx(
                (cache as *const AtomicPtr<c_void>).cast_mut(),
                name.as_ptr(),
            )
        }
    }

    #[inline]
    pub(crate) fn load_rupti_sym(
        cache: &'static AtomicPtr<c_void>,
        name: &'static CStr,
    ) -> *mut c_void {
        unsafe {
            shim_load_rupti_sym(
                (cache as *const AtomicPtr<c_void>).cast_mut(),
                name.as_ptr(),
            )
        }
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

    #[inline]
    pub(crate) fn dlopen_local_nodelete(name: &'static CStr) -> *mut c_void {
        unsafe { dlopen(name.as_ptr(), 0x1002) }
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
        unsafe { shim_finish() }
    }

    #[inline]
    pub(crate) unsafe fn callback_leave() {
        unsafe { shim_callback_leave() }
    }

    #[inline]
    pub(crate) unsafe fn dispatch_cb(domain: u32, id: u32, data: *const c_void) {
        unsafe { shim_dispatch_cb(domain, id, data) }
    }

    #[inline]
    pub(crate) unsafe fn context_device(ctx: *mut c_void, out: *mut u32) -> bool {
        unsafe { shim_context_device(ctx, out) }
    }

    #[inline]
    pub(crate) unsafe fn query_current_device(ctx: *mut c_void, out: *mut u32) -> bool {
        unsafe { shim_query_current_device(ctx, out) }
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
        unsafe { shim_nvtx_tls(depth, rgen, repoch) }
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
        unsafe { shim_qmd_kernel_info(func, out_shared) }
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
        info: *const crate::etbl::CallbackInfo,
    ) {
        unsafe { shim_invoke_subscriber(sub, domain, id, info) }
    }

    #[inline]
    pub(crate) unsafe fn ensure_tid_pid(pid: *mut u32, tid: *mut u32) {
        unsafe { shim_ensure_tid_pid(pid, tid) }
    }

    #[inline]
    pub(crate) unsafe fn lookup_stream_prio(sid: u32, out: *mut c_int) -> bool {
        unsafe { shim_lookup_stream_prio(sid, out) }
    }

    #[inline]
    pub(crate) unsafe fn dispatch_launch_dims(
        grid: *mut [u32; 3],
        block: *mut [u32; 3],
        shared: *mut u32,
    ) -> bool {
        unsafe { shim_dispatch_launch_dims(grid, block, shared) }
    }

    #[inline]
    pub(crate) unsafe fn resolve_rt_memcpy_detail(
        dst: *const c_void,
        src: *const c_void,
        rt_kind: u32,
    ) -> u32 {
        unsafe { shim_resolve_rt_memcpy_detail(dst, src, rt_kind) }
    }

    #[inline]
    pub(crate) unsafe fn stamp_metadata(w: *mut crate::Work) {
        unsafe { shim_stamp_metadata(w) }
    }

    #[inline]
    pub(crate) unsafe fn collect_metadata_bits(want: *mut [[u64; 16]; 2], k: u64) {
        unsafe { shim_collect_metadata_bits(want, k) }
    }

    #[inline]
    pub(crate) fn debug_log_backend(backend: &'static CStr) {
        unsafe { shim_debug_log_backend(backend.as_ptr()) }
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
const PROFILE: u32 = if cfg!(feature = "cuda12") {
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
extern "C" {
    fn graph_cluster(w: &mut Work);
    fn kernel_resources(w: &Work, out: &mut activity::KernelResources);
    fn kernel_extra(w: &Work, k: &mut activity::KernelResources, out: &mut activity::KernelExtra);
    fn append_record(data: *const u64, n: usize, count: usize, ordered: bool);
}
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
#[no_mangle]
extern "C" fn emit_work(w: &Work, start: u64, end: u64, result: i32) {
    emit_work_rs(w, start, end, result);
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
    let w = if matches!(w.kind, 3 | 10) {
        let mut k = activity::KernelResources {
            registers_per_thread: 0,
            shared_memory_config: 0,
            cache_config: 0,
            static_shared_memory: w.detail,
            local_memory_per_thread: 0,
            shared_memory_executed: 0,
            cluster: [0; 3],
            padding: 0,
        };
        unsafe {
            kernel_resources(w, &mut k);
            kernel_extra(w, &mut k, &mut kext);
        }
        packet = *w;
        packet.set_kernel(&k);
        &packet
    } else {
        w
    };
    let words = activity::encode_work(w, start, end, result, &kext);
    unsafe {
        append_record(
            words.as_ptr(),
            activity::size(w.kind, PROFILE),
            1,
            activity::buffer_is_ordered_kind(w.kind),
        )
    }
}
#[no_mangle]
unsafe extern "C" fn callback_open(u: u32, e: u32) -> bool {
    rupti::ring::callback_open(u, e)
}
#[no_mangle]
unsafe extern "C" fn gate_operand(op: u32) -> u32 {
    rupti::ring::gate_operand(op)
}
#[no_mangle]
unsafe extern "C" fn fork_event(e: u32, registered: bool, child: bool) -> u32 {
    rupti::ring::fork_event(e, registered, child)
}
#[no_mangle]
unsafe extern "C" fn user_gate(u: u32, close: bool, epoch: u32) -> u32 {
    rupti::ring::gate(u, close, epoch)
}
#[no_mangle]
unsafe extern "C" fn fork_gen(epoch: u32, child: bool) -> u32 {
    rupti::ring::fork_gen(epoch, child)
}
#[no_mangle]
unsafe extern "C" fn stack_reset(s: &mut Stack) {
    s.reset()
}
#[no_mangle]
unsafe extern "C" fn stack_push(s: &mut Stack, k: u32, id: u64) -> i32 {
    s.push(k as usize, id)
}
#[no_mangle]
unsafe extern "C" fn stack_pop(s: &mut Stack, k: u32, out: Option<&mut u64>) -> i32 {
    let (rc, id) = s.pop(k as usize);
    if let (0, Some(p)) = (rc, out) {
        *p = id
    }
    rc
}
#[no_mangle]
unsafe extern "C" fn record_size(k: u32) -> usize {
    activity::size(k, PROFILE)
}
#[no_mangle]
unsafe extern "C" fn reserve(b: &mut activity::Buffer, n: usize) -> bool {
    b.reserve(n)
}
#[no_mangle]
unsafe extern "C" fn copy_detail(dir: u32) -> u32 {
    activity::copy_detail(dir)
}
#[no_mangle]
extern "C" fn copy_detail_mem(dir: u32, src_mem: u32, dst_mem: u32) -> u32 {
    activity::copy_detail_mem(dir, src_mem, dst_mem)
}
#[no_mangle]
extern "C" fn runtime_memcpy_dir(rt_kind: u32, src_mem: u32, dst_mem: u32) -> u32 {
    activity::runtime_memcpy_dir(rt_kind, src_mem, dst_mem)
}
#[no_mangle]
extern "C" fn sm_shared_memory_executed(
    cc_major: u32,
    cc_minor: u32,
    max_optin: u32,
    static_smem: u32,
    dynamic_smem: u32,
    carveout_pct: u32,
) -> u32 {
    activity::sm_shared_memory_executed(
        cc_major,
        cc_minor,
        max_optin,
        static_smem,
        dynamic_smem,
        carveout_pct,
    )
}
#[no_mangle]
extern "C" fn sanitize_shared_memory_config(raw: i32) -> u8 {
    activity::sanitize_shared_memory_config(raw as u32)
}
#[no_mangle]
extern "C" fn kernel_shmem_limit_config(
    static_smem: u32,
    dynamic_smem: u32,
    max_dynamic_optin: u32,
    default_max_per_block: u32,
) -> u8 {
    activity::kernel_shmem_limit_config(
        static_smem,
        dynamic_smem,
        max_dynamic_optin,
        default_max_per_block,
    )
}
#[no_mangle]
extern "C" fn kernel_local_memory_total(
    lpt: u32,
    grid: &[u32; 3],
    block: &[u32; 3],
    stack_limit: u64,
    max_device_threads: u64,
) -> u64 {
    activity::kernel_local_memory_total(lpt, *grid, *block, stack_limit, max_device_threads)
}
#[no_mangle]
extern "C" fn next_handle(last: u32) -> u32 {
    activity::next_handle(last)
}
#[no_mangle]
extern "C" fn lookup_handle(key: u64, stored: u64, id: u32) -> u32 {
    activity::lookup_handle(key, stored, id)
}
#[no_mangle]
extern "C" fn buffer_bound(pool: bool, v: usize) -> usize {
    activity::buffer_bound(pool, v)
}
pub(crate) fn graph_work_rs(w: &mut Work, launch: &Work, id: u32, stream: u32) {
    activity::graph_work(w, launch, id, stream);
    unsafe { graph_cluster(w) }
}
#[no_mangle]
unsafe extern "C" fn next_record(base: *mut u8, len: usize, out: *mut *mut u8) -> i32 {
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
#[no_mangle]
unsafe extern "C" fn select_work(
    w: &mut Work,
    mask: u64,
    id: u32,
    runtime: bool,
    stream: u32,
    time: bool,
) -> bool {
    activity::select(w, mask, id, runtime, stream, time)
}
#[no_mangle]
unsafe extern "C" fn site_mask(m: u64, d: bool, api: bool, cb: bool, clean: bool) -> u64 {
    activity::site_mask(m, d, api, cb, clean)
}
#[no_mangle]
unsafe extern "C" fn depth_after(depth: u32, rc: i32, begin: bool) -> u32 {
    activity::capture(depth, rc, begin)
}

#[no_mangle]
extern "C" fn buffer_probe_count(pool: usize, ordered: bool, reserve_ordered: bool) -> usize {
    activity::buffer_probe_count(pool, ordered, reserve_ordered)
}
#[no_mangle]
extern "C" fn buffer_probe_slot(
    pool: usize,
    step: usize,
    tid: usize,
    per_thread: bool,
    ordered: bool,
    reserve_ordered: bool,
) -> usize {
    activity::buffer_probe_slot(pool, step, tid, per_thread, ordered, reserve_ordered)
}
#[no_mangle]
extern "C" fn sync_mem_op_kind(domain: u32, id: u32) -> u32 {
    activity::sync_mem_op_kind(domain, id)
}
#[no_mangle]
extern "C" fn alloc_extent_bytes(row: u64, h: u64, d: u64, elem: u64) -> u64 {
    activity::alloc_extent_bytes(row, h, d, elem)
}
#[no_mangle]
extern "C" fn channel_elem_bytes(x: i32, y: i32, z: i32, w: i32) -> u64 {
    activity::channel_elem_bytes(x, y, z, w)
}
pub(crate) unsafe fn emit_api_rs(api: &[u64; 5], stack: Option<&Stack>) {
    let Some(s) = stack else {
        unsafe { append_record(api.as_ptr(), 40, 1, false) };
        return;
    };
    let (buf, bytes, count) = activity::pack_api_records(api, s);
    unsafe { append_record(buf.as_ptr(), bytes, count, false) };
}
#[no_mangle]
unsafe extern "C" fn emit_api(api: &[u64; 5], stack: Option<&Stack>) {
    unsafe { emit_api_rs(api, stack) };
}
