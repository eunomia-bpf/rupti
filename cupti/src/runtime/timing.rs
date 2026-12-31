use super::{emit_work_rs as emit_work, Work};
use core::{
    cell::UnsafeCell,
    sync::atomic::{AtomicBool, Ordering::*},
};
use rupti::clock::Clock;
use rupti::graph::{self, StampRing};
use rupti::hw_stamp;
use rupti::timeline::{self, Slot, TimelineCore, TimelineOs, N};

#[inline]
pub(crate) unsafe fn make_event(out: &mut u64) -> i32 {
    crate::loader::make_event_rs(out)
}
#[inline]
pub(crate) unsafe fn drop_event(handle: u64) -> i32 {
    crate::loader::drop_event_rs(handle)
}
#[inline]
pub(crate) unsafe fn put_event(handle: u64, stream: u64) -> i32 {
    crate::loader::put_event_rs(handle, stream)
}
#[inline]
pub(crate) unsafe fn ready_event(handle: u64) -> i32 {
    crate::loader::ready_event_rs(handle)
}
#[inline]
pub(crate) unsafe fn elapsed(ms: &mut f32, a: u64, b: u64) -> i32 {
    crate::loader::elapsed_rs(ms, a, b)
}
#[inline]
pub(crate) unsafe fn timestamp() -> u64 {
    crate::state::timestamp()
}
#[inline]
unsafe fn lost() {
    crate::buffers::lost()
}

struct CuptiTimelineOs;

impl TimelineOs for CuptiTimelineOs {
    fn make_event(&mut self) -> Option<u64> {
        let mut ev = 0;
        (unsafe { make_event(&mut ev) } == 0).then_some(ev)
    }
    fn drop_event(&mut self, handle: u64) {
        unsafe {
            drop_event(handle);
        }
    }
    fn put_event(&mut self, handle: u64, stream: u64) -> bool {
        unsafe { put_event(handle, stream) == 0 }
    }
    fn ready_event(&mut self, handle: u64) -> i32 {
        unsafe { ready_event(handle) }
    }
    fn elapsed_ns(&mut self, a: u64, b: u64) -> Option<u64> {
        if a == 0 || b == 0 {
            return None;
        }
        let mut ms = 0.;
        if unsafe { elapsed(&mut ms, a, b) } == 0 && ms.is_finite() && ms >= 0. {
            Some((ms as f64 * 1e6) as u64)
        } else {
            None
        }
    }
    fn timestamp(&mut self) -> u64 {
        unsafe { timestamp() }
    }
    fn lost(&mut self) {
        unsafe { lost() }
    }
    fn emit_work(&mut self, w: &Work, start: u64, end: u64) {
        emit_work(w, start, end, 0)
    }
    fn chain_epoch(&self) -> u64 {
        CHAIN_EPOCH.load(Acquire)
    }
}

struct Timeline {
    core: TimelineCore,
    slots: [Slot; N],
}

impl Timeline {
    const fn new() -> Self {
        Self {
            core: TimelineCore::new(),
            slots: [const { Slot::empty() }; N],
        }
    }
}

// An in-flight call owns one timeline until its exit. Competing threads
// try another timeline. No waiting for either another caller or a GPU.
struct Lane(AtomicBool, UnsafeCell<Timeline>);
unsafe impl Sync for Lane {}
static LANES: [Lane; timeline::MAX_LANES] =
    [const { Lane(AtomicBool::new(false), UnsafeCell::new(Timeline::new())) }; timeline::MAX_LANES];
static LIMIT: core::sync::atomic::AtomicUsize =
    core::sync::atomic::AtomicUsize::new(timeline::MAX_LANES);
// Mark even a busy lane: its owner observes this generation on the next begin.
static CHAIN_EPOCH: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

pub(crate) fn configure_limits(graphs: usize, lanes: usize) -> usize {
    LIMIT.store(timeline::lane_limit(lanes), Relaxed);
    rupti::graph::capacity(graphs)
}

// Borrow a context's calibration for graph replay. Finalization drains
// graph records before retiring the timelines that own their anchors.
pub(crate) unsafe fn gpu_anchor(
    context: usize,
    stream: u64,
    anchor: &mut u64,
    epoch: &mut u64,
) -> bool {
    let mut os = CuptiTimelineOs;
    for lane in LANES.iter().take(LIMIT.load(Relaxed)) {
        if lane
            .0
            .compare_exchange(false, true, Acquire, Relaxed)
            .is_err()
        {
            continue;
        }
        let t = unsafe { &mut *lane.1.get() };
        let ok = timeline::accepts(t.core.anchor, t.core.context, context)
            && t.core.calibrate_ops(&mut os, context, stream);
        if ok {
            // A graph with its own node markers is outside this event FIFO.
            t.core.q.break_chain();
            *anchor = t.core.anchor;
            *epoch = t.core.epoch;
        }
        lane.0.store(false, Release);
        if ok {
            return true;
        }
    }
    false
}

pub(crate) unsafe fn gpu_begin(context: usize, stream: u64, w: &Work, hint: &mut usize) -> usize {
    let limit = LIMIT.load(Relaxed);
    let mut os = CuptiTimelineOs;
    for step in 0..limit {
        let Some(i) = hint.wrapping_add(step).checked_rem(limit) else {
            return 0;
        };
        let Some(lane) = LANES.get(i) else { return 0 };
        if lane
            .0
            .compare_exchange(false, true, Acquire, Relaxed)
            .is_err()
        {
            continue;
        }
        let t = unsafe { &mut *lane.1.get() };
        if !timeline::accepts(t.core.anchor, t.core.context, context) {
            lane.0.store(false, Release);
            continue;
        }
        if t.core.begin_ops(&mut os, &mut t.slots, context, stream, *w) {
            *hint = i;
            return i + 1;
        }
        lane.0.store(false, Release);
        return 0;
    }
    0
}

pub(crate) unsafe fn gpu_end_rs(ticket: usize, success: bool, entry: u64, submit: u64) {
    if let Some(lane) = LANES.get(ticket.wrapping_sub(1)) {
        let mut os = CuptiTimelineOs;
        let t = unsafe { &mut *lane.1.get() };
        if crate::api::LATENCY_TIMESTAMPS.load(Relaxed) {
            if let Some(w) = t
                .slots
                .get_mut(t.core.q.tail)
                .and_then(|slot| slot.work.as_mut())
            {
                if matches!(w.kind, 3 | 10) && w.graph == 0 {
                    w.bytes = entry;
                    w.node = submit;
                }
            }
        }
        t.core.finish_ops(&mut os, &mut t.slots, success);
        lane.0.store(false, Release);
    }
}

pub(crate) fn gpu_break_chain(_context: usize) {
    CHAIN_EPOCH.fetch_add(1, Release);
}

// Skip unrelated slots in place. A hole can retire only when it reaches
// the FIFO head. A forced read never recycles an outstanding CUDA event.
fn poll_selected(
    t: &mut Timeline,
    os: &mut CuptiTimelineOs,
    filter: (u32, u32),
    force: bool,
    release: bool,
) {
    if filter == (0, 0) && !force {
        t.core.poll_ops(os, &mut t.slots, true, release);
        return;
    }
    let mut i = t.core.q.head;
    for _ in 0..t.core.q.scan(true) {
        let prev = t.slots[timeline::previous(i) & (N - 1)].end;
        let slot = &mut t.slots[i & (N - 1)];
        let cached = t.core.last_end_ns.take();
        if let Some(work) = slot.work {
            if crate::buffers::selected(filter, (work.context, work.stream)) {
                let end = slot.end;
                let status = os.ready_event(end);
                if force && status == 600 {
                    // Unknown start and end. Keep the event handle alive for
                    // chained successors and normal slot reuse.
                    t.core.q.poll_step(i, slot, 0, false);
                    os.emit_work(&work, 0, 0);
                } else if let Some(w) = t.core.q.poll_step(i, slot, status, false) {
                    t.core.emit_resolved_ops(
                        os,
                        &w,
                        status,
                        slot.chained,
                        slot.start,
                        prev,
                        end,
                        cached,
                    );
                }
            }
        } else {
            t.core.q.retire(i);
        }
        i = timeline::next(i);
    }
    t.core.last_end_ns = None;
}

pub(crate) unsafe fn gpu_flush(release: bool, filter: (u32, u32), force: bool) {
    let mut os = CuptiTimelineOs;
    for lane in &LANES {
        if lane
            .0
            .compare_exchange(false, true, Acquire, Relaxed)
            .is_ok()
        {
            let t = unsafe { &mut *lane.1.get() };
            poll_selected(t, &mut os, filter, force, release);
            if release {
                t.core.release_ops(&mut os, &mut t.slots);
            }
            lane.0.store(false, Release);
        }
    }
}

pub(crate) fn stamp_shift_rs(q: &mut StampRing, submit: bool) {
    if submit {
        // Timestamp graphs likewise insert GPU work outside the event FIFO.
        CHAIN_EPOCH.fetch_add(1, Release);
    }
    *q = graph::transition(*q, submit);
}

pub(crate) fn stamp_decode_rs(
    raw: &[u64; 64],
    slot: &graph::Slot,
    offset: i64,
    anchor: u64,
    rate: f64,
    work: &Work,
) {
    if let Some((start, end)) =
        graph::decode_slot(raw, slot.start as usize, slot.end as usize, offset)
    {
        // Custom timestamp callbacks may count CPU cycles. Scale only the
        // probe-relative displacement, preserving the full anchor precision.
        let ticks = |v: u64| {
            if rate == 1.0 {
                v
            } else {
                anchor.saturating_add((v.saturating_sub(anchor) as f64 * rate) as u64)
            }
        };
        emit_work(work, ticks(start), ticks(end), 0);
    }
}

struct HwClock(AtomicBool, UnsafeCell<Clock>);
unsafe impl Sync for HwClock {}
static HW_CLOCKS: [HwClock; 16] =
    [const { HwClock(AtomicBool::new(false), UnsafeCell::new(Clock::new())) }; 16];

fn acquire_hw_clock(slot: &HwClock) -> bool {
    crate::state::acquire(&slot.0)
}

pub(crate) fn hw_clock_calibrate(idx: usize, g0: u64, c0: u64, g1: u64, c1: u64) -> bool {
    let Some(slot) = HW_CLOCKS.get(idx) else {
        return false;
    };
    if !acquire_hw_clock(slot) {
        return false;
    }
    let ok = unsafe { (*slot.1.get()).calibrate(g0, c0, g1, c1) };
    slot.0.store(false, Release);
    ok
}

pub(crate) unsafe fn hw_emit_raw_rs(idx: usize, raw_s: u64, raw_e: u64, work: &Work) -> bool {
    let Some(slot) = HW_CLOCKS.get(idx) else {
        return false;
    };
    if !acquire_hw_clock(slot) {
        return false;
    }
    let clock = unsafe { *slot.1.get() };
    slot.0.store(false, Release);
    let Some((s, e)) = hw_stamp::calibrate_pair(&clock, raw_s, raw_e) else {
        return false;
    };
    emit_work(work, s, e, 0);
    true
}

pub(crate) unsafe fn hw_emit_pair(
    idx: usize,
    bp: u32,
    bt: u64,
    ep: u32,
    et: u64,
    work: &Work,
) -> bool {
    let Some((raw_s, raw_e)) = hw_stamp::decode_pair(bp, bt, ep, et) else {
        return false;
    };
    unsafe { hw_emit_raw_rs(idx, raw_s, raw_e, work) }
}

pub(crate) unsafe fn hw_emit_qmd_pair(idx: usize, beg_ts: u64, end_ts: u64, work: &Work) -> bool {
    let Some((raw_s, raw_e)) = hw_stamp::decode_qmd_pair(beg_ts, end_ts) else {
        return false;
    };
    unsafe { hw_emit_raw_rs(idx, raw_s, raw_e, work) }
}
