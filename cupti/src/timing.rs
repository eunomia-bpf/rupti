use super::{emit_work, Work};
use core::{
    cell::UnsafeCell,
    sync::atomic::{AtomicBool, Ordering::*},
};

extern "C" {
    fn make_event(out: &mut u64) -> i32;
    fn drop_event(handle: u64) -> i32;
    fn put_event(handle: u64, stream: u64) -> i32;
    fn ready_event(handle: u64) -> i32;
    fn elapsed(ms: &mut f32, a: u64, b: u64) -> i32;
    fn timestamp() -> u64;
    fn lost();
}
const N: usize = 1024;
const MASK: usize = N - 1;
struct Slot {
    start: u64,
    end: u64,
    chained: bool,
    work: Option<Work>,
}
struct Timeline {
    context: usize,
    anchor: u64,
    epoch: u64,
    slots: [Slot; N],
    head: usize,
    tail: usize,
    len: usize,
    stream: u64,
    chain: bool,
}
fn interval(a: u64, b: u64) -> Option<u64> {
    let mut ms = 0.;
    if unsafe { elapsed(&mut ms, a, b) } == 0 && ms.is_finite() && ms >= 0. {
        Some((ms as f64 * 1e6) as u64)
    } else {
        None
    }
}
impl Timeline {
    const fn new() -> Self {
        Self {
            context: 0,
            anchor: 0,
            epoch: 0,
            slots: [const { Slot { start: 0, end: 0, chained: false, work: None } }; N],
            head: 0,
            tail: 0,
            len: 0,
            stream: 0,
            chain: false,
        }
    }
    // Pressure polling stops on the first busy head. An explicit flush also
    // visits later streams, leaving completed holes until the head advances.
    unsafe fn poll(&mut self, flush: bool, release: bool) {
        if flush {
            self.chain = false;
        }
        let mut i = self.head;
        for _ in 0..self.len {
            let prev = self.slots[i.wrapping_sub(1) & MASK].end;
            let slot = &mut self.slots[i & MASK];
            if let Some(w) = &slot.work {
                let q = ready_event(slot.end);
                if q == 600 && !release {
                    if !flush {
                        break;
                    }
                } else {
                    let start = if slot.chained { prev } else { slot.start };
                    if q != 0 {
                        lost();
                        drop_event(slot.end);
                        slot.end = 0;
                    } else if let Some((offset, length)) = (start != 0)
                        .then(|| interval(self.anchor, start).zip(interval(start, slot.end)))
                        .flatten()
                    {
                        let time = self.epoch.saturating_add(offset);
                        emit_work(w, time, time.saturating_add(length), 0);
                    } else {
                        lost();
                    }
                    slot.work = None;
                }
            }
            let next = (i + 1) & MASK;
            if i == self.head && slot.work.is_none() {
                self.head = next;
                self.len -= 1;
            }
            i = next;
        }
    }
    unsafe fn begin(&mut self, context: usize, stream: u64, w: Work) -> bool {
        if self.anchor == 0 {
            let mut event = 0;
            if make_event(&mut event) != 0 {
                return false;
            }
            let t = timestamp();
            if put_event(event, stream) != 0 {
                drop_event(event);
                return false;
            }
            self.epoch = t.saturating_add(timestamp().saturating_sub(t) / 2);
            self.anchor = event;
            self.context = context;
        }
        if self.len >= N - 4 {
            self.poll(false, false);
        }
        let chain = core::mem::take(&mut self.chain);
        // Leave one slot behind head untouched. Its end may still be the
        // head's start, even when the producer has wrapped around.
        if self.len >= N - 1 {
            return false;
        }
        let prev = &self.slots[self.tail.wrapping_sub(1) & MASK];
        let chained = chain
            && self.len != 0
            && self.stream == stream
            && matches!(w.kind, 3 | 10)
            && w.graph == 0
            && prev.work.as_ref().is_some_and(|last| {
                last.kind == w.kind
                    && last.graph == 0
                    && last.id.wrapping_add(1) == w.id
                    && last.stream == w.stream
            });
        let slot = &mut self.slots[self.tail & MASK];
        if slot.end == 0 && make_event(&mut slot.end) != 0 {
            return false;
        }
        if !chained {
            if slot.start == 0 && make_event(&mut slot.start) != 0 {
                return false;
            }
            if put_event(slot.start, stream) != 0 {
                drop_event(slot.start);
                slot.start = 0;
                return false;
            }
        }
        self.stream = stream;
        slot.chained = chained;
        slot.work = Some(w);
        true
    }
    unsafe fn finish(&mut self, success: bool) {
        let slot = &mut self.slots[self.tail & MASK];
        if !success {
            slot.work = None;
            return;
        }
        if put_event(slot.end, self.stream) != 0 {
            slot.work = None;
            drop_event(slot.end);
            slot.end = 0;
            lost();
            return;
        }
        self.chain = true;
        self.tail = (self.tail + 1) & MASK;
        self.len += 1;
    }
    unsafe fn release(&mut self) {
        if self.anchor == 0 {
            return;
        }
        drop_event(self.anchor);
        for slot in &self.slots {
            if slot.start != 0 {
                drop_event(slot.start);
            }
            if slot.end != 0 {
                drop_event(slot.end);
            }
        }
        *self = Self::new();
    }
}

// An in-flight call owns one timeline until its exit. Competing threads
// try another timeline. No waiting for either another caller or a GPU.
struct Lane(AtomicBool, UnsafeCell<Timeline>);
unsafe impl Sync for Lane {}
static LANES: [Lane; 16] = [const { Lane(AtomicBool::new(false), UnsafeCell::new(Timeline::new())) }; 16];
#[no_mangle]
unsafe extern "C" fn gpu_begin(context: usize, stream: u64, w: &Work) -> usize {
    for (i, lane) in LANES.iter().enumerate() {
        if lane.0.compare_exchange(false, true, Acquire, Relaxed).is_err() {
            continue;
        }
        let t = &mut *lane.1.get();
        if t.anchor == 0 || t.context == context {
            if t.begin(context, stream, *w) {
                return i + 1;
            }
            lane.0.store(false, Release);
            return 0;
        }
        lane.0.store(false, Release);
    }
    0
}
#[no_mangle]
unsafe extern "C" fn gpu_end(ticket: usize, success: bool) {
    if let Some(lane) = LANES.get(ticket.wrapping_sub(1)) {
        (*lane.1.get()).finish(success);
        lane.0.store(false, Release);
    }
}
#[no_mangle]
unsafe extern "C" fn gpu_flush(release: bool) {
    for lane in &LANES {
        if lane.0.compare_exchange(false, true, Acquire, Relaxed).is_ok() {
            let t = &mut *lane.1.get();
            t.poll(true, release);
            if release {
                t.release();
            }
            lane.0.store(false, Release);
        }
    }
}
