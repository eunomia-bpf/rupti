#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]
#[cfg(all(feature = "std", not(charon)))]
extern crate std;

/// Keep the C layout checks next to the fields they constrain.
macro_rules! wire {
    ($(#[$attr:meta])* $name:ident $size:literal {$($f:ident:$ty:ty=$off:literal),+}) => {
        $(#[$attr])* #[repr(C)] pub struct $name { $(pub $f:$ty),+ }
        #[cfg(not(charon))] const _: () = {
            assert!(core::mem::size_of::<$name>() == $size);
            $(assert!(core::mem::offset_of!($name,$f) == $off);)+
        };
    };
}

#[path = "core/activity.rs"]
pub mod activity;
#[path = "core/clock.rs"]
pub mod clock;
#[path = "core/correlation.rs"]
pub mod correlation;
#[path = "core/counter_ops.rs"]
pub mod counter_ops;
#[path = "core/cupti_ops.rs"]
pub mod cupti_ops;
#[path = "core/event.rs"]
pub mod event;
#[path = "core/fecs.rs"]
pub mod fecs;
#[path = "core/graph.rs"]
pub mod graph;
#[path = "core/hw_stamp.rs"]
pub mod hw_stamp;
#[path = "core/pc.rs"]
pub mod pc;
#[path = "core/pc_stream.rs"]
pub mod pc_stream;
#[path = "core/pma.rs"]
pub mod pma;
#[path = "core/profiler_ops.rs"]
pub mod profiler_ops;
#[path = "core/report.rs"]
pub mod report;
#[path = "core/ring.rs"]
pub mod ring;
#[path = "core/rm_proto.rs"]
pub mod rm_proto;
#[path = "core/timeline.rs"]
pub mod timeline;

#[cfg(not(charon))]
#[path = "ffi/atomic.rs"]
mod atomic;

#[cfg(all(feature = "c-abi", not(charon)))]
#[path = "ffi/common.rs"]
mod common;
#[cfg(all(feature = "c-abi", not(charon)))]
#[path = "ffi/counters.rs"]
mod counters;
#[cfg(all(feature = "c-abi", not(charon)))]
#[path = "ffi/gpu.rs"]
mod gpu;
#[cfg(all(feature = "c-abi", not(charon)))]
#[path = "ffi/graph_ffi.rs"]
mod graph_ffi;
#[cfg(all(feature = "c-abi", not(charon)))]
#[path = "ffi/pc_stream.rs"]
mod pc_stream_ffi;
#[cfg(all(feature = "c-abi", not(charon)))]
#[path = "ffi/profiler.rs"]
mod profiler;
#[cfg(all(feature = "c-abi", not(charon)))]
#[path = "ffi/rm.rs"]
mod rm;

#[cfg(all(feature = "c-abi", not(charon)))]
use common::{__errno_location, valid, SavedErrno};
#[cfg(all(feature = "c-abi", not(charon)))]
use ring::Record;

#[cfg(all(feature = "c-abi", not(charon), not(any(test, feature = "std"))))]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    extern "C" {
        fn rupti_unreachable_panic() -> !;
    }
    unsafe { rupti_unreachable_panic() }
}

#[cfg(all(feature = "c-abi", not(charon)))]
// Keep the private ring in BSS. Shared mappings retain the original MAX sentinel.
static LOCAL: ring::Ring<1024> = ring::Ring::with_empty_sequence::<0>();
#[cfg(all(feature = "c-abi", not(charon)))]
static RING: core::sync::atomic::AtomicPtr<ring::Ring<1024>> =
    core::sync::atomic::AtomicPtr::new(core::ptr::null_mut());

#[cfg(all(feature = "c-abi", not(charon)))]
fn ring_ref() -> &'static ring::Ring<1024> {
    unsafe {
        RING.load(core::sync::atomic::Ordering::Acquire)
            .as_ref()
            .unwrap_or(&LOCAL)
    }
}

#[cfg(all(feature = "c-abi", not(charon)))]
struct Shared(core::cell::UnsafeCell<clock::Clock>);
#[cfg(all(feature = "c-abi", not(charon)))]
unsafe impl Sync for Shared {}

#[cfg(all(feature = "c-abi", not(charon)))]
static CLOCK: Shared = Shared(core::cell::UnsafeCell::new(clock::Clock::new()));
#[cfg(all(feature = "c-abi", not(charon)))]
static BUSY: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);

#[cfg(all(feature = "c-abi", not(charon)))]
struct AtomicClockLock;
#[cfg(all(feature = "c-abi", not(charon)))]
impl clock::ClockLockOs for AtomicClockLock {
    fn try_lock(&mut self) -> Option<clock::Clock> {
        if BUSY.swap(true, core::sync::atomic::Ordering::Acquire) {
            return None;
        }
        Some(unsafe { *CLOCK.0.get() })
    }
    fn unlock(&mut self, value: clock::Clock) {
        unsafe { *CLOCK.0.get() = value };
        BUSY.store(false, core::sync::atomic::Ordering::Release);
    }
}

#[cfg(all(feature = "c-abi", not(charon)))]
struct SysRingAttach(*mut ring::Ring<1024>);
#[cfg(all(feature = "c-abi", not(charon)))]
impl ring::RingAttachOs for SysRingAttach {
    fn init_ring(&mut self) {
        unsafe { self.0.write(ring::Ring::new()) };
    }
    fn publish_ring(&mut self) {
        RING.store(self.0, core::sync::atomic::Ordering::Release);
    }
}

// Static compiler-builtins objects reference the personality even with abort.
#[cfg(all(feature = "c-abi", not(charon), not(feature = "std")))]
core::arch::global_asm!(".hidden rust_eh_personality");
#[cfg(all(feature = "c-abi", not(charon), not(feature = "std")))]
#[no_mangle]
extern "C" fn rust_eh_personality() {}

#[cfg(all(feature = "c-abi", not(charon)))]
#[no_mangle]
pub extern "C" fn rupti_ring_bytes() -> usize {
    core::mem::size_of::<ring::Ring<1024>>()
}

#[cfg(all(feature = "c-abi", not(charon)))]
#[no_mangle]
unsafe extern "C" fn rupti_ring_attach(p: *mut u8, len: usize, initialize: i32) -> i32 {
    let r = p.cast::<ring::Ring<1024>>();
    let mut os = SysRingAttach(r);
    ring::ring_attach_ops(
        &mut os,
        p as usize,
        core::mem::align_of::<ring::Ring<1024>>(),
        len,
        rupti_ring_bytes(),
        initialize,
    )
}

#[cfg(all(feature = "c-abi", not(charon)))]
#[no_mangle]
extern "C" fn rupti_observe(r: ring::Record) -> i32 {
    ring_ref().push(r) as i32
}

#[cfg(all(feature = "c-abi", not(charon)))]
#[no_mangle]
unsafe extern "C" fn rupti_ring_pop(out: *mut ring::Record) -> i32 {
    if !valid(out, 1) {
        return -1;
    }
    let Some(r) = ring_ref().pop() else { return 0 };
    unsafe { out.write(r) };
    1
}

#[cfg(all(feature = "c-abi", not(charon)))]
/// # Safety
/// Must be called according to the `rupti.h` C ABI contract.
#[no_mangle]
pub unsafe extern "C" fn rupti_calibrate(g0: u64, c0: u64, g1: u64, c1: u64) -> i32 {
    let mut lock = AtomicClockLock;
    clock::clock_calibrate_ops(&mut lock, g0, c0, g1, c1)
}

#[cfg(all(feature = "c-abi", not(charon)))]
/// # Safety
/// `out` must be a valid, aligned, writable pointer to a `u64` when non-null.
#[no_mangle]
pub unsafe extern "C" fn rupti_gpu_to_cpu(g: u64, out: *mut u64) -> i32 {
    let mut lock = AtomicClockLock;
    match clock::clock_convert_ops(&mut lock, valid(out, 1), g) {
        Some(t) => {
            unsafe { out.write(t) };
            1
        }
        None => 0,
    }
}
