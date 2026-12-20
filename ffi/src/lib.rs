#![no_std]
use core::{
    cell::UnsafeCell,
    sync::atomic::{AtomicBool, AtomicPtr, Ordering::*},
};
use rupti_core::{
    clock::Clock,
    ring::{Record, Ring},
};
#[rustfmt::skip] mod common;
#[rustfmt::skip] mod graph;
#[rustfmt::skip] mod profiler;
#[rustfmt::skip] mod rm;
use common::{__errno_location, SavedErrno};
static LOCAL: Ring<1024> = Ring::new();
static RING: AtomicPtr<Ring<1024>> = AtomicPtr::new(core::ptr::null_mut());
fn ring() -> &'static Ring<1024> {
    unsafe { RING.load(Acquire).as_ref().unwrap_or(&LOCAL) }
}
struct Shared(UnsafeCell<Clock>);
unsafe impl Sync for Shared {}
fn access(f: impl FnOnce(&mut Clock) -> bool) -> i32 {
    static CLOCK: Shared = Shared(UnsafeCell::new(Clock::new()));
    static BUSY: AtomicBool = AtomicBool::new(false);
    if BUSY.swap(true, Acquire) {
        return 0;
    }
    let ok = f(unsafe { &mut *CLOCK.0.get() });
    BUSY.store(false, Release);
    ok as i32
}
// Static compiler-builtins objects reference the personality even with abort.
core::arch::global_asm!(".hidden rust_eh_personality");
#[no_mangle]
extern "C" fn rust_eh_personality() {}
exports! {
rupti_ring_bytes() -> usize { core::mem::size_of::<Ring<1024>>() }
rupti_ring_attach(p: *mut u8, len: usize, initialize: i32) -> i32 {
    let r=p.cast::<Ring<1024>>();
    if r.is_null() || !r.is_aligned() || len<rupti_ring_bytes() {return -1}
    if initialize != 0 {r.write(Ring::new())}
    RING.store(r, Release);
    0
}
rupti_observe(r: Record) -> i32 { ring().push(r) as i32 }
rupti_ring_pop(out: Option<&mut Record>) -> i32 {
    let Some(out) = out else { return -1 };
    let Some(r) = ring().pop() else { return 0 };
    *out = r;
    1
}
rupti_calibrate(g0: u64, c0: u64, g1: u64, c1: u64) -> i32 { access(|c| c.calibrate(g0, c0, g1, c1)) }
rupti_gpu_to_cpu(g: u64, out: Option<&mut u64>) -> i32 {
    let Some(p) = out else { return 0 };
    access(|c| c.convert(g).is_some_and(|t| { *p=t; true }))
}
}
