#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]
#[cfg(feature = "std")]
extern crate std;
#[cfg(not(any(test, feature = "std")))]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    extern "C" {
        fn rupti_unreachable_panic() -> !;
    }
    unsafe { rupti_unreachable_panic() }
}
use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, AtomicPtr, Ordering::*};
pub use rupti_core;
use rupti_core::clock::Clock;
use rupti_core::ring::{Record, Ring};
mod common;
mod counters;
mod graph;
mod profiler;
mod rm;
use common::{__errno_location, valid, SavedErrno};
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
#[cfg(not(feature = "std"))]
core::arch::global_asm!(".hidden rust_eh_personality");
#[cfg(not(feature = "std"))]
#[no_mangle]
extern "C" fn rust_eh_personality() {}
#[no_mangle]
pub extern "C" fn rupti_ring_bytes() -> usize {
    core::mem::size_of::<Ring<1024>>()
}
#[no_mangle]
unsafe extern "C" fn rupti_ring_attach(p: *mut u8, len: usize, initialize: i32) -> i32 {
    let r = p.cast::<Ring<1024>>();
    if !valid(p, len) || !r.is_aligned() || len < rupti_ring_bytes() {
        return -1;
    }
    if initialize != 0 {
        unsafe { r.write(Ring::new()) };
    }
    RING.store(r, Release);
    0
}
#[no_mangle]
extern "C" fn rupti_observe(r: Record) -> i32 {
    ring().push(r) as i32
}
#[no_mangle]
unsafe extern "C" fn rupti_ring_pop(out: *mut Record) -> i32 {
    if !valid(out, 1) {
        return -1;
    }
    let Some(r) = ring().pop() else { return 0 };
    unsafe { out.write(r) };
    1
}
#[no_mangle]
unsafe extern "C" fn rupti_calibrate(g0: u64, c0: u64, g1: u64, c1: u64) -> i32 {
    access(|c| c.calibrate(g0, c0, g1, c1))
}
#[no_mangle]
unsafe extern "C" fn rupti_gpu_to_cpu(g: u64, out: *mut u64) -> i32 {
    if !valid(out, 1) {
        return 0;
    }
    access(|c| {
        c.convert(g).is_some_and(|t| {
            unsafe { out.write(t) };
            true
        })
    })
}
