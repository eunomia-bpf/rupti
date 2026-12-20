use super::{emit_work, Work};
use core::{
    cell::UnsafeCell,
    sync::atomic::{AtomicBool, Ordering::*},
};
use rupti_core::event::{Pool, State};

extern "C" {
    fn make_event(out: &mut u64) -> i32;
    fn drop_event(handle: u64) -> i32;
    fn put_event(handle: u64, stream: u64) -> i32;
    fn ready_event(handle: u64) -> i32;
    fn elapsed(ms: &mut f32, a: u64, b: u64) -> i32;
    fn timestamp() -> u64;
    fn lost();
}
const N: usize = 64;
struct Timeline {
    context: usize,
    anchor: u64,
    epoch: u64,
    events: Pool<N>,
    pending: [Option<Work>; N],
    current: Option<usize>,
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
        Self { context: 0, anchor: 0, epoch: 0, events: Pool::new(), pending: [None; N], current: None }
    }
    fn poll(&mut self, force: bool) {
        for (slot, data) in self.events.slots.iter_mut().zip(&mut self.pending) {
            if slot.state != State::Pending {
                continue;
            }
            let q = unsafe { ready_event(slot.end) };
            if q == 600 && !force {
                continue;
            }
            let ready = slot.harvest(q == 0, q != 0);
            if let Some(w) = data.take() {
                if ready {
                    if let (Some(offset), Some(length)) =
                        (interval(self.anchor, slot.start), interval(slot.start, slot.end))
                    {
                        let start = self.epoch.saturating_add(offset);
                        emit_work(&w, start, start.saturating_add(length), 0);
                        continue;
                    }
                }
                unsafe { lost() }
            }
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
        if self.events.slots[0].state != State::Free {
            self.poll(false);
        }
        if let Some(s) = self.events.slots.iter_mut().find(|s| s.state == State::Free) {
            if s.start == 0 && make_event(&mut s.start) != 0 {
                return false;
            }
            if s.end == 0 && make_event(&mut s.end) != 0 {
                return false;
            }
        }
        let Some(i) = self.events.reserve(stream, 1, true) else { return false };
        if i >= N {
            return false;
        }
        if put_event(self.events.slots[i].start, stream) != 0 {
            self.events.recorded(i, false);
            return false;
        }
        self.pending[i] = Some(w);
        self.current = Some(i);
        true
    }
    unsafe fn finish(&mut self, success: bool) {
        if let Some(i) = self.current.take().filter(|&i| i < N) {
            let slot = self.events.slots[i];
            let ok = put_event(slot.end, slot.stream) == 0;
            self.events.recorded(i, ok);
            if !success || !ok {
                self.pending[i] = None;
            }
            if success && !ok {
                lost();
            }
        }
    }
    unsafe fn release(&mut self) {
        if self.anchor != 0 {
            drop_event(self.anchor);
        }
        for slot in &self.events.slots {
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
            t.poll(release);
            if release {
                t.release();
            }
            lane.0.store(false, Release);
        }
    }
}
