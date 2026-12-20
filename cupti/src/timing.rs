use super::{emit_work, Work};
use core::{ cell::UnsafeCell, sync::atomic::{AtomicBool, Ordering::*} };
use rupti_core::timeline::{self, Fifo, N};
extern "C" { fn make_event(out: &mut u64) -> i32; fn drop_event(handle: u64) -> i32;
    fn put_event(handle: u64, stream: u64) -> i32; fn ready_event(handle: u64) -> i32;
    fn elapsed(ms: &mut f32, a: u64, b: u64) -> i32; fn timestamp() -> u64; fn lost(); }
use timeline::Slot;
struct Timeline { context: usize, anchor: u64, epoch: u64, slots: [Slot; N], q: Fifo }
fn interval(a: u64, b: u64) -> Option<u64> {
    if a == 0 || b == 0 { return None; }
    let mut ms = 0.;
    if unsafe { elapsed(&mut ms, a, b) } == 0 && ms.is_finite() && ms >= 0. { Some((ms as f64 * 1e6) as u64) } else { None }
}
impl Timeline {
    const fn new() -> Self { Self { context: 0, anchor: 0, epoch: 0, q: Fifo::empty(), slots: [const { Slot::empty() }; N] } }
    // Pressure polling stops on the first busy head. An explicit flush also
    // visits later streams, leaving completed holes until the head advances.
    unsafe fn poll(&mut self, flush: bool, release: bool) {
        let mut i = self.q.head; let mut left = self.q.scan(flush);
        while left != 0 {
            let prev = self.slots[timeline::previous(i) & 1023].end; let slot = &mut self.slots[i & 1023];
            let mut busy = false;
            if let Some(w) = &slot.work {
                let q = ready_event(slot.end);
                if q == 600 && !release { busy = true; } else {
                    let start = timeline::start(slot.chained, slot.start, prev);
                    if q != 0 { lost(); drop_event(slot.end); } else if let Some((offset, length)) = interval(self.anchor, start).zip(interval(start, slot.end))
                    {
                        let time = self.epoch.saturating_add(offset); emit_work(w, time, time.saturating_add(length), 0);
                    } else { lost(); }
                    slot.clear(q != 0);
                }
            }
            if slot.work.is_none() { self.q.retire(i) }
            left = timeline::poll(busy, flush, release, left); i = timeline::next(i);
        }
    }
    unsafe fn begin(&mut self, context: usize, stream: u64, w: Work) -> bool {
        if self.anchor == 0 {
            let mut event = 0;
            if make_event(&mut event) != 0 { return false; }
            let t = timestamp();
            if put_event(event, stream) != 0 { drop_event(event); return false; }
            self.epoch = t.saturating_add(timestamp().saturating_sub(t) / 2); self.anchor = event; self.context = context;
        }
        if self.q.len >= N - 4 { self.poll(false, false); }
        let last = &self.slots[timeline::previous(self.q.tail) & 1023].work;
        let Some(chained) = self.q.prepare(stream, &w, last) else { return false };
        let slot = &mut self.slots[self.q.tail & 1023];
        if slot.end == 0 && make_event(&mut slot.end) != 0 { return false; }
        if !chained {
            if slot.start == 0 && make_event(&mut slot.start) != 0 { return false; }
            if put_event(slot.start, stream) != 0 {
                drop_event(slot.start); slot.start = 0; return false;
            }
        }
        slot.stage(w, chained);
        true
    }
    unsafe fn finish(&mut self, success: bool) {
        let slot = &mut self.slots[self.q.tail & 1023];
        if !success { slot.work = None; return; }
        if put_event(slot.end, self.q.stream) != 0 {
            slot.work = None; drop_event(slot.end); slot.end = 0; lost();
            return;
        }
        self.q.finish();
    }
    unsafe fn release(&mut self) {
        if self.anchor == 0 { return; }
        drop_event(self.anchor);
        for slot in &self.slots {
            if slot.start != 0 { drop_event(slot.start); }
            if slot.end != 0 { drop_event(slot.end); }
        }
        *self = Self::new();
    }
}
// An in-flight call owns one timeline until its exit. Competing threads
// try another timeline. No waiting for either another caller or a GPU.
struct Lane(AtomicBool, UnsafeCell<Timeline>);
unsafe impl Sync for Lane {}
static LANES: [Lane; 16] = [const { Lane(AtomicBool::new(false), UnsafeCell::new(Timeline::new())) }; 16];
#[no_mangle] unsafe extern "C" fn gpu_begin(context: usize, stream: u64, w: &Work) -> usize {
    for (i, lane) in LANES.iter().enumerate() {
        if lane.0.compare_exchange(false, true, Acquire, Relaxed).is_err() { continue; }
        let t = &mut *lane.1.get();
        if t.anchor == 0 || t.context == context {
            if t.begin(context, stream, *w) { return i + 1; }
            lane.0.store(false, Release); return 0;
        }
        lane.0.store(false, Release);
    }
    0
}
#[no_mangle] unsafe extern "C" fn gpu_end(ticket: usize, success: bool) {
    if let Some(lane) = LANES.get(ticket.wrapping_sub(1)) { (*lane.1.get()).finish(success); lane.0.store(false, Release); }
}
#[no_mangle] unsafe extern "C" fn gpu_flush(release: bool) {
    for lane in &LANES {
        if lane.0.compare_exchange(false, true, Acquire, Relaxed).is_ok() {
            let t = &mut *lane.1.get(); t.poll(true, release);
            if release { t.release(); }
            lane.0.store(false, Release);
        }
    }
}
