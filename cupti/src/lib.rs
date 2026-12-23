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
use rupti_core::activity::{self, Work};
use rupti_core::correlation::Stack;
use rupti_core::ring::{Record, Ring};
#[path = "../../ffi/src/common.rs"]
mod common;
#[path = "../../ffi/src/graph.rs"]
mod graph;
use common::SavedErrno;
mod timing;
static NODES: Ring<64> = Ring::new();
fn rupti_observe(r: Record) {
    NODES.push(r);
}
const PROFILE: u32 = if cfg!(feature = "cuda12") {
    12
} else {
    13 + cfg!(feature = "kernel11") as u32
};
const _: () = assert!(core::mem::size_of::<Stack>() == 600 && core::mem::size_of::<Work>() == 96);
extern "C" {
    fn graph_cluster(w: &mut Work);
    fn kernel_resources(w: &Work, out: &mut activity::KernelResources);
    fn append_record(data: *const u64, n: usize, count: usize, ordered: bool);
}
#[no_mangle]
extern "C" fn emit_work(w: &Work, start: u64, end: u64, result: i32) {
    let mut packet;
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
        unsafe { kernel_resources(w, &mut k) }
        packet = *w;
        packet.set_kernel(&k);
        &packet
    } else {
        w
    };
    let words = activity::encode(w, start, end, result);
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
    rupti_core::ring::callback_open(u, e)
}
#[no_mangle]
unsafe extern "C" fn gate_operand(op: u32) -> u32 {
    rupti_core::ring::gate_operand(op)
}
#[no_mangle]
unsafe extern "C" fn fork_event(e: u32, registered: bool, child: bool) -> u32 {
    rupti_core::ring::fork_event(e, registered, child)
}
#[no_mangle]
unsafe extern "C" fn user_gate(u: u32, close: bool, epoch: u32) -> u32 {
    rupti_core::ring::gate(u, close, epoch)
}
#[no_mangle]
unsafe extern "C" fn fork_gen(epoch: u32, child: bool) -> u32 {
    rupti_core::ring::fork_gen(epoch, child)
}
#[no_mangle]
unsafe extern "C" fn rupti_ring_pop(out: &mut Record) -> i32 {
    let Some(r) = NODES.pop() else { return 0 };
    *out = r;
    1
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
#[no_mangle]
extern "C" fn intern_slot(hash: u32, step: u32) -> u32 {
    activity::intern_slot(hash, step)
}
#[no_mangle]
extern "C" fn intern_action(occupied: bool, same: bool, equal: bool) -> u32 {
    activity::intern_action(occupied, same, equal)
}
#[no_mangle]
extern "C" fn chip_id_from_rm(arch: u32, imp: u32) -> u32 {
    activity::chip_id_from_rm(arch, imp)
}
#[no_mangle]
extern "C" fn chip_id_from_cc(major: u32, minor: u32) -> u32 {
    activity::chip_id_from_cc(major, minor)
}
#[no_mangle]
unsafe extern "C" fn route(
    exec: u64,
    owner: u64,
    pid: u64,
    instrumented: u64,
    enabled: bool,
    capture: bool,
) -> u32 {
    rupti_core::graph::route(exec, owner, pid, instrumented, enabled, capture)
}
#[no_mangle]
unsafe extern "C" fn graph_work(w: &mut Work, launch: &Work, id: u32, stream: u32) {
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
extern "C" fn capture_should_remove_stream(rc: i32) -> bool {
    activity::capture_should_remove_stream(rc)
}

#[no_mangle]
extern "C" fn etbl_stream_arg_slot(domain: u32, id: u32) -> i32 {
    activity::etbl_stream_arg_slot(domain, id)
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
#[no_mangle]
extern "C" fn hw_retire_wait_action(active: u32, elapsed_ns: u64, limit_ns: u64) -> u32 {
    rupti_core::hw_stamp::retire_wait_action(active, elapsed_ns, limit_ns)
}
#[no_mangle]
extern "C" fn marker_detail(id: u32) -> u32 {
    activity::nvtx_marker_detail(id)
}
#[no_mangle]
extern "C" fn start_should_shift(pos: u32, cur: u32, home: u32, cap: u32) -> bool {
    activity::nvtx_should_shift(pos, cur, home, cap)
}
#[no_mangle]
extern "C" fn hw_qmd_disarm_can_clear(
    active: bool,
    seq_before: u32,
    seq_now: u32,
    err: i32,
) -> bool {
    rupti_core::hw_stamp::qmd_disarm_can_clear(active, seq_before, seq_now, err)
}
#[no_mangle]
unsafe extern "C" fn emit_api(api: &[u64; 5], stack: Option<&Stack>) {
    let Some(s) = stack else {
        unsafe { append_record(api.as_ptr(), 40, 1, false) };
        return;
    };
    let mut buf = [0u64; 20];
    let mut used = 0; // Five three-word IDs and one five-word API.
    for k in 1..=5 {
        if let Some(v) = s.peek(k) {
            let record = activity::external(k as u32, v, api[4] as u32);
            if let Some(dst) = buf.get_mut(used..used + 3) {
                for (d, &val) in dst.iter_mut().zip(&record) {
                    *d = val;
                }
                used += 3;
            }
        }
    }
    if let Some(dst) = buf.get_mut(used..used + 5) {
        for (d, &val) in dst.iter_mut().zip(api) {
            *d = val;
        }
    }
    unsafe { append_record(buf.as_ptr(), (used + 5) * 8, used / 3 + 1, false) };
}

#[no_mangle]
extern "C" fn counter_delta(before: &[u32; 5], after: &[u32; 5], out: &mut [u32; 5]) {
    let mut previous = [before[0], before[1], before[2], before[3]];
    if let Some(words) = rupti_core::pma::deltas(after, &mut previous, [0, 4, 8, 12]) {
        out[..4].copy_from_slice(&words);
        out[4] = after[4].wrapping_sub(before[4]);
    }
}

#[no_mangle]
extern "C" fn pm_metric(index: u32, delta: &[u32; 20], peak: u32) -> f64 {
    let (num, den) = rupti_core::pma::eval_metric(index, delta, peak);
    num as f64 / den as f64
}

#[no_mangle]
extern "C" fn pm_interval(ns: u64) -> bool {
    rupti_core::pma::pm_interval_valid(ns)
}

#[no_mangle]
extern "C" fn pm_index(sequence: u64, capacity: u64) -> u64 {
    rupti_core::pma::SampleRing::index(sequence, capacity)
}

#[no_mangle]
extern "C" fn pm_catch_up(read: &mut u64, published: u64, capacity: u64, overflow: bool) -> bool {
    let next = rupti_core::pma::SampleRing {
        read: *read,
        overflow,
    }
    .catch_up(published, capacity);
    *read = next.read;
    next.overflow
}
