//! One joinable worker per profile. Only the controller touches the handle
//! and DSO pin. It never waits for a controller owned by a callback.
use crate::{ffi, state};
use core::ffi::{c_int, c_void};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicUsize, Ordering};
use rupti::cupti_ops;

static CONTROL: AtomicBool = AtomicBool::new(false);
static PERIOD: AtomicU32 = AtomicU32::new(0);
static THREAD: AtomicUsize = AtomicUsize::new(0);
static PIN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

extern "C" {
    fn pthread_self() -> usize;
    fn pthread_tryjoin_np(thread: usize, result: *mut *mut c_void) -> c_int;
}

fn sleep(ns: u64) {
    let ts = ffi::Timespec {
        tv_sec: 0,
        tv_nsec: ns.min(5_000_000) as i64,
    };
    let _ = ffi::sleep_abs(state::CLOCK_MONOTONIC, 0, &ts);
}

unsafe extern "C" fn run(arg: *mut c_void) -> *mut c_void {
    let generation = arg as usize as u32;
    let mut deadline = 0;
    let mut previous = 0;
    loop {
        let period = PERIOD.load(Ordering::Acquire);
        let current = state::generation();
        if period == 0 || current != generation || state::users_exiting() || state::in_fork_child()
        {
            break;
        }
        let now = ffi::clock_ns(state::CLOCK_MONOTONIC);
        let interval = u64::from(period) * 1_000_000;
        if previous != period {
            previous = period;
            deadline = now.saturating_add(interval);
        }
        if cupti_ops::flush_due(period, generation, current, now, deadline) {
            let _ = state::activity_flush_all_rs(0);
            deadline = ffi::clock_ns(state::CLOCK_MONOTONIC).saturating_add(interval);
        } else {
            sleep(deadline.saturating_sub(now));
        }
    }
    null_mut()
}

fn join() -> c_int {
    if state::in_fork_child() {
        return 12;
    }
    PERIOD.store(0, Ordering::Release);
    let thread = THREAD.load(Ordering::Relaxed);
    if thread == 0 {
        return 0;
    }
    if thread == unsafe { pthread_self() } {
        return 12;
    }
    // A subscriber may block indefinitely. Keep the handle and pin for
    // retry if that happens, never unload code beneath the worker.
    for _ in 0..200 {
        let rc = unsafe { pthread_tryjoin_np(thread, null_mut()) };
        if rc == 0 {
            THREAD.store(0, Ordering::Relaxed);
            unsafe { ffi::dlclose_handle(PIN.swap(null_mut(), Ordering::Relaxed)) };
            return 0;
        }
        if rc != 16 {
            return 12;
        } // Only EBUSY is retryable (including no retry for EDEADLK).
        sleep(1_000_000);
    }
    12
}

fn change(ms: u32) -> c_int {
    if ms == 0 {
        return join();
    }
    if PERIOD.load(Ordering::Acquire) == 0 {
        if join() != 0 {
            return 12;
        }
        let pin = ffi::pin_self_noload();
        if pin.is_null() {
            return 12;
        }
        let mut thread = 0;
        PERIOD.store(ms, Ordering::Release);
        let arg = state::generation() as usize as *mut c_void;
        if unsafe { ffi::thread_create(&mut thread, run, arg) } != 0 {
            PERIOD.store(0, Ordering::Release);
            unsafe { ffi::dlclose_handle(pin) };
            return 12;
        }
        PIN.store(pin, Ordering::Relaxed);
        THREAD.store(thread, Ordering::Relaxed);
    } else {
        PERIOD.store(ms, Ordering::Release);
    }
    0
}

pub(crate) fn configure(ms: u32) -> c_int {
    if !state::begin() {
        return 12;
    }
    let _errno = crate::SavedErrno::new();
    let result = if CONTROL.swap(true, Ordering::Acquire) {
        12
    } else {
        let rc = change(ms);
        CONTROL.store(false, Ordering::Release);
        rc
    };
    state::finish();
    result
}

// Finalization has exclusive ownership of the USERS gate.
pub(crate) fn stop() -> c_int {
    if state::in_fork_child() {
        return 12;
    }
    join()
}
