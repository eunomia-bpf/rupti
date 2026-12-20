#![no_std]
use core::{
    cell::UnsafeCell,
    sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, Ordering::*},
};
use rupti_core::{
    clock::Clock,
    event::{Pool, State},
    ring::{Record, Ring},
    stats::{Slow, Stats},
};
mod rm;
#[cfg(not(test))]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    extern "C" {
        fn rupti_unreachable_panic() -> !;
    }
    unsafe { rupti_unreachable_panic() }
}
const EVENTS: usize = 16;
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Callbacks {
    now: extern "C" fn() -> u64,
    create: extern "C" fn(*mut u64) -> i32,
    destroy: extern "C" fn(u64) -> i32,
    record: extern "C" fn(u64, u64) -> i32,
    query: extern "C" fn(u64) -> i32,
    elapsed: extern "C" fn(*mut f32, u64, u64) -> i32,
}
struct Data {
    stats: Stats<256>,
    pool: Pool<EVENTS>,
    cb: Option<Callbacks>,
    every: u64,
    open: bool,
    clock: Clock,
}
impl Data {
    const fn new() -> Self {
        Self {
            stats: Stats::new(),
            pool: Pool::new(),
            cb: None,
            every: 0,
            open: false,
            clock: Clock::new(),
        }
    }
}
struct Shared(UnsafeCell<Data>);
// Every reference to Data is confined to a successful single-attempt guard.
unsafe impl Sync for Shared {}
static DATA: Shared = Shared(UnsafeCell::new(Data::new()));
static BUSY: AtomicBool = AtomicBool::new(false);
static QUIET: AtomicBool = AtomicBool::new(false);
static FORK_REGISTERED: AtomicBool = AtomicBool::new(false);
static PID: AtomicU64 = AtomicU64::new(0);
static LOST: AtomicU64 = AtomicU64::new(0);
static DROPPED_EVENTS: AtomicU64 = AtomicU64::new(0);
// A child may inherit a partially updated Data. Only read atomic ticket floors.
static ISSUED: [AtomicU64; EVENTS] = [const { AtomicU64::new(0) }; EVENTS];
static ABANDON: [AtomicU64; EVENTS] = [const { AtomicU64::new(0) }; EVENTS];
struct LocalRing(UnsafeCell<Ring<1024>>);
unsafe impl Sync for LocalRing {}
static LOCAL: LocalRing = LocalRing(UnsafeCell::new(Ring::new()));
static RING: AtomicPtr<Ring<1024>> = AtomicPtr::new(core::ptr::null_mut());
fn ring() -> &'static Ring<1024> {
    let p = RING.load(Acquire);
    unsafe { &*if p.is_null() { LOCAL.0.get() } else { p } }
}
#[no_mangle]
pub extern "C" fn rupti_ring_bytes() -> usize {
    core::mem::size_of::<Ring<1024>>()
}
/// Cold only. Caller owns aligned mapping for process lifetime; initialize once
/// before sharing. Rust atomic layout requires the same library build in readers.
/// # Safety
/// The mapping must be writable, live and correctly initialized as described above.
#[no_mangle]
pub unsafe extern "C" fn rupti_ring_attach(p: *mut u8, len: usize, initialize: i32) -> i32 {
    if p.is_null()
        || !(p as usize).is_multiple_of(core::mem::align_of::<Ring<1024>>())
        || len < rupti_ring_bytes()
    {
        return -1;
    }
    let r = p.cast::<Ring<1024>>();
    if initialize != 0 {
        unsafe {
            r.write(Ring::new());
        }
    }
    RING.store(r, Release);
    0
}
struct SavedErrno(i32);
impl SavedErrno {
    fn new() -> Self {
        Self(unsafe { *__errno_location() })
    }
}
impl Drop for SavedErrno {
    fn drop(&mut self) {
        unsafe { *__errno_location() = self.0 }
    }
}
fn access<T>(f: impl FnOnce(&mut Data) -> T) -> Option<T> {
    if QUIET.load(Relaxed)
        || BUSY
            .compare_exchange(false, true, Acquire, Relaxed)
            .is_err()
    {
        LOST.fetch_add(1, Relaxed);
        return None;
    }
    let _saved = SavedErrno::new();
    let result = f(unsafe { &mut *DATA.0.get() });
    BUSY.store(false, Release);
    Some(result)
}
#[repr(C)]
pub struct Snapshot {
    live: u64,
    high: u64,
    lost: u64,
    dropped: u64,
    dropped_events: u64,
    pid: u64,
    histogram: [u64; 65],
    top: [Slow; 8],
}
extern "C" {
    fn __errno_location() -> *mut i32;
    fn rupti_clear_stamp();
    fn rupti_register_fork() -> i32;
    fn rupti_set_stamp(f: extern "C" fn() -> u64);
}
/// Cold setup only, before concurrent hooks. Callbacks must remain valid and
/// be nonblocking, allocation-free and errno-preserving on record/query/now.
/// # Safety
/// A non-null callback table must be readable and contain valid functions.
#[no_mangle]
pub unsafe extern "C" fn rupti_init(pid: u64, cb: *const Callbacks, every: u64) -> i32 {
    let _saved = SavedErrno::new();
    if pid == 0 || PID.load(Relaxed) != 0 {
        return -1;
    }
    if !cb.is_null() {
        unsafe {
            (*DATA.0.get()).cb = Some(cb.read());
            rupti_set_stamp((*cb).now);
        }
    }
    unsafe {
        (*DATA.0.get()).every = every;
        (*DATA.0.get()).open = true;
    }
    PID.store(pid, Release);
    if !FORK_REGISTERED.load(Relaxed) && unsafe { rupti_register_fork() } != 0 {
        QUIET.store(true, Release);
        return -1;
    }
    FORK_REGISTERED.store(true, Relaxed);
    0
}
/// Child-at-fork callback: inherited CUDA handles are invalidated, never destroyed.
/// # Safety
/// Call only in the child before tracing resumes.
#[no_mangle]
pub unsafe extern "C" fn rupti_after_fork(pid: u64) {
    unsafe { rupti_clear_stamp() };
    PID.store(pid, Release);
    QUIET.store(true, Release);
}
/// Cold child reinitialization after inherited callbacks have returned. No
/// inherited CUDA event handle is destroyed or used in the child.
/// # Safety
/// Requires exclusive access and the same callback contract as rupti_init.
#[no_mangle]
pub unsafe extern "C" fn rupti_child_init(pid: u64, cb: *const Callbacks, every: u64) -> i32 {
    if !QUIET.load(Acquire) || pid == 0 {
        return -1;
    }
    unsafe {
        rupti_clear_stamp();
        let mut fresh = Data::new();
        for (dst, src) in fresh.pool.slots.iter_mut().zip(&ISSUED) {
            dst.generation = src.load(Acquire);
        }
        DATA.0.get().write(fresh);
        (*LOCAL.0.get()).reset();
    }
    RING.store(core::ptr::null_mut(), Release);
    PID.store(0, Relaxed);
    for a in &ABANDON {
        a.store(0, Relaxed);
    }
    LOST.store(0, Relaxed);
    DROPPED_EVENTS.store(0, Relaxed);
    BUSY.store(false, Release);
    QUIET.store(false, Release);
    unsafe { rupti_init(pid, cb, every) }
}
#[no_mangle]
pub extern "C" fn rupti_quiesce() {
    QUIET.store(true, Release);
    unsafe { rupti_clear_stamp() };
}
#[no_mangle]
pub extern "C" fn rupti_window(open: i32) {
    access(|d| d.open = open != 0);
}
/// Cold setup: creates pairs only on free, unconfigured slots. Failures close.
#[no_mangle]
pub extern "C" fn rupti_prepare_events() -> u64 {
    access(|d| {
        let mut count = 0;
        if let Some(cb) = d.cb {
            for s in &mut d.pool.slots {
                if s.start != 0 || s.end != 0 {
                    continue;
                }
                let mut a = 0;
                let mut b = 0;
                if (cb.create)(&mut a) == 0 && a != 0 {
                    if (cb.create)(&mut b) == 0 && b != 0 && a != b {
                        s.start = a;
                        s.end = b;
                        count += 1;
                    } else {
                        if b != 0 && b != a && (cb.destroy)(b) != 0 {
                            s.end = b;
                        }
                        if (cb.destroy)(a) != 0 {
                            s.start = a;
                        }
                        if s.start != 0 || s.end != 0 {
                            s.state = State::Retired;
                        }
                    }
                }
            }
        }
        count
    })
    .unwrap_or(0)
}
/// Cold teardown after hooks stop; no host callback or destructor is registered.
#[no_mangle]
pub extern "C" fn rupti_release_events() -> i32 {
    access(|d| {
        let mut rc = 0;
        if let Some(cb) = d.cb {
            for s in &mut d.pool.slots {
                if s.start != 0 {
                    if (cb.destroy)(s.start) == 0 {
                        s.start = 0;
                    } else {
                        rc = -1;
                    }
                }
                if s.end != 0 {
                    if (cb.destroy)(s.end) == 0 {
                        s.end = 0;
                    } else {
                        rc = -1;
                    }
                }
                if s.start == 0 && s.end == 0 {
                    s.reset();
                } else {
                    s.state = State::Retired;
                }
            }
        }
        rc
    })
    .unwrap_or(-1)
}
fn harvest(d: &mut Data) {
    if d.every == 0 {
        return;
    }
    for (i, s) in d.pool.slots.iter_mut().enumerate() {
        if ABANDON.get(i).map_or(0, |a| a.swap(0, AcqRel)) == s.generation
            && s.generation != 0
            && s.state == State::Recording
        {
            s.state = State::Retired;
            d.pool.dropped = d.pool.dropped.saturating_add(1);
            DROPPED_EVENTS.fetch_add(1, Relaxed);
        }
    }
    if let Some(cb) = d.cb {
        for i in 0..EVENTS {
            let s = match d.pool.slots.get(i) {
                Some(s) if s.state == State::Pending => *s,
                _ => continue,
            };
            let q = (cb.query)(s.end);
            if q == 0 {
                let mut ms = 0.0;
                if (cb.elapsed)(&mut ms, s.start, s.end) == 0 && ms.is_finite() && ms >= 0.0 {
                    ring().push(Record {
                        kind: 8,
                        object: s.object,
                        time: s.time,
                        stream: s.stream,
                        a: (ms as f64 * 1_000_000.0) as u64,
                        ..Record::default()
                    });
                }
            }
            if q != 0 && q != 600 {
                DROPPED_EVENTS.fetch_add(1, Relaxed);
            }
            d.pool.query(i, q == 0, q != 0 && q != 600);
        }
    }
}
#[no_mangle]
pub extern "C" fn rupti_begin(stream: u64) -> u64 {
    rupti_begin_launch(stream, 0, 0)
}
#[no_mangle]
pub extern "C" fn rupti_begin_launch(stream: u64, object: u64, time: u64) -> u64 {
    access(|d| {
        if d.every == 0 {
            return 0;
        }
        harvest(d);
        if let Some(cb) = d.cb {
            let dropped = d.pool.dropped;
            let reservation = d.pool.reserve(stream, d.every, d.open);
            if d.pool.dropped != dropped {
                DROPPED_EVENTS.fetch_add(1, Relaxed);
            }
            if let Some(i) = reservation {
                if let Some(s) = d.pool.slots.get_mut(i) {
                    s.object = object;
                    s.time = time;
                    if (cb.record)(s.start, stream) == 0 {
                        if let Some(g) = ISSUED.get(i) {
                            g.store(s.generation, Release);
                        }
                        return (s.generation << 8) | (i as u64 + 1);
                    }
                }
                d.pool.recorded(i, false);
                DROPPED_EVENTS.fetch_add(1, Relaxed);
            }
        }
        0
    })
    .unwrap_or(0)
}
#[no_mangle]
pub extern "C" fn rupti_end(ticket: u64) {
    let index = ticket & 255;
    if index == 0 || index > EVENTS as u64 {
        return;
    }
    let i = (index - 1) as usize;
    if access(|d| {
        if let Some(cb) = d.cb {
            if let Some(s) = d.pool.slots.get(i) {
                if s.accepts(ticket >> 8) {
                    let ok = (cb.record)(s.end, s.stream) == 0;
                    d.pool.recorded(i, ok);
                    if !ok {
                        DROPPED_EVENTS.fetch_add(1, Relaxed);
                    }
                }
            }
        }
    })
    .is_none()
    {
        if let Some(a) = ABANDON.get(i) {
            a.fetch_max(ticket >> 8, Release);
        }
    }
}
/// Timestamp is supplied by the caller's monotonic userspace clock callback.
#[no_mangle]
pub extern "C" fn rupti_observe(r: Record) -> i32 {
    if QUIET.load(Relaxed) {
        return 0;
    }
    let pushed = ring().push(r);
    if !(3..=6).contains(&r.kind) {
        return pushed as i32;
    }
    access(|d| match r.kind {
        3 => {
            d.stats.alloc(r.object, r.a);
        }
        4 => {
            d.stats.free(r.object);
        }
        5 => {
            d.stats.latency(d.stats.hash(r.object), r.a);
            harvest(d);
        }
        6 => {
            d.stats.name(r.object, r.a);
        }
        _ => {}
    });
    pushed as i32
}
/// # Safety
/// A non-null output must be aligned, writable and exclusively owned.
#[no_mangle]
pub unsafe extern "C" fn rupti_ring_pop(out: *mut Record) -> i32 {
    if out.is_null() {
        return -1;
    }
    if QUIET.load(Relaxed) {
        return 0;
    }
    if let Some(r) = ring().pop() {
        unsafe {
            out.write(r);
        }
        1
    } else {
        0
    }
}
/// # Safety
/// A non-null output must be aligned, writable and exclusively owned.
#[no_mangle]
pub unsafe extern "C" fn rupti_snapshot_stats(out: *mut Snapshot) -> i32 {
    if out.is_null() {
        return -1;
    }
    access(|d| unsafe {
        out.write(Snapshot {
            live: d.stats.live,
            high: d.stats.high,
            lost: LOST.load(Relaxed).saturating_add(d.stats.lost),
            dropped: ring().dropped.load(Relaxed),
            dropped_events: DROPPED_EVENTS.load(Relaxed),
            pid: PID.load(Relaxed),
            histogram: d.stats.histogram,
            top: d.stats.top,
        });
        0
    })
    .unwrap_or(-1)
}
#[no_mangle]
pub extern "C" fn rupti_calibrate(g0: u64, c0: u64, g1: u64, c1: u64) -> i32 {
    access(|d| d.clock.calibrate(g0, c0, g1, c1) as i32).unwrap_or(0)
}
/// # Safety
/// A non-null output must be aligned, writable and exclusively owned.
#[no_mangle]
pub unsafe extern "C" fn rupti_gpu_to_cpu(g: u64, out: *mut u64) -> i32 {
    if out.is_null() {
        return 0;
    }
    access(|d| {
        if let Some(c) = d.clock.convert(g) {
            unsafe {
                out.write(c);
            }
            1
        } else {
            0
        }
    })
    .unwrap_or(0)
}
mod adapters;
