#![allow(dead_code)]
extern crate core;
extern crate self as rupti_core;
#[path = "../core/src/atomic.rs"]
mod atomic;
#[path = "../core/src/fecs.rs"]
mod fecs;
#[path = "../core/src/pc.rs"]
mod pc;
#[path = "../core/src/pma.rs"]
mod pma;
#[path = "../core/src/report.rs"]
mod report;
#[path = "../core/src/ring.rs"]
mod ring;
#[path = "../core/src/rm_proto.rs"]
mod rm_proto;
use ring::Record;
struct SavedErrno;
impl SavedErrno {
    fn new() -> Self {
        Self
    }
}
extern "C" {
    fn __errno_location() -> *mut i32;
}
mod rm {
    pub const IOCTL: usize = 16;
    pub unsafe fn syscall(_: usize, _: usize, _: usize, _: usize) -> isize {
        -9
    }
}
#[path = "../ffi/src/profiler.rs"]
mod profiler;
#[kani::proof]
fn dma_boundary() {
    let words: [[u64; 2]; 3] = kani::any();
    let (mut g, p, key, id): (u32, u32, u32, u64) = kani::any();
    let old = g;
    let mut r = Record::default();
    let rc = unsafe { profiler::rupti_report_pop(words.as_ptr(), 3, &mut g, p, key, id, &mut r) };
    if rc == 1 {
        assert!(g < 3 && old != g);
        assert!(r.b == id && r.time == words[old as usize][1] && r.kind == 11);
    } else {
        assert!(g == old);
    }
}
#[kani::proof]
fn failure_boundary() {
    let rm: profiler::Rm = unsafe { std::mem::zeroed() };
    assert_eq!(profiler::rupti_pm_open(&rm, kani::any(), kani::any(), kani::any()), -9);
    let h = fecs::Header { get: kani::any(), put: kani::any(), count: 0, dropped: 7, var_dropped: 2 };
    let mut snapshot = h;
    let mut r: fecs::Record = unsafe { std::mem::zeroed() };
    let slots = [r; 2];
    let mut ready = 1;
    let rc =
        unsafe { profiler::rupti_fecs_pop(&rm, &h, slots.as_ptr(), 2, &mut r, &mut ready, &mut snapshot) };
    assert!(ready == 0);
    if h.get < 2 && h.put < 2 && h.get != h.put {
        assert_eq!(rc, -9);
        assert_eq!(snapshot.dropped, 7);
    }
}
#[path = "../core/src/activity.rs"]
mod activity;
#[kani::proof]
fn cursor_boundary() {
    let (len, pos, skip, kind, p): (usize, usize, bool, u32, u32) = kani::any();
    let mut cursor = activity::Cursor { pos, len, skip };
    if cursor.check() == 0 {
        assert!(pos % 8 == 0 && pos + 4 <= len);
        let rc = cursor.consume(kind, p);
        if rc < 0 {
            assert!(skip && !cursor.skip && cursor.pos > pos && cursor.pos <= len);
            assert!(cursor.consume(kani::any(), p) >= 0);
        } else if rc == 0 {
            assert!(!skip && pos + activity::size(kind, p) <= len);
        }
    }
}
