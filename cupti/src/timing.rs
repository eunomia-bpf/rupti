use super::{emit_work, Work};
use core::{
    cell::UnsafeCell,
    sync::atomic::{AtomicBool, Ordering::*},
};
use rupti_core::timeline::{self, Fifo, Slot, N};
extern "C" {
    fn make_event(out: &mut u64) -> i32;
    fn drop_event(handle: u64) -> i32;
    fn put_event(handle: u64, stream: u64) -> i32;
    fn ready_event(handle: u64) -> i32;
    fn elapsed(ms: &mut f32, a: u64, b: u64) -> i32;
    fn timestamp() -> u64;
    fn lost();
}
const REANCHOR_NS: u64 = 2_000_000_000;
struct Timeline {
    context: usize,
    chain_epoch: u64,
    anchor: u64,
    epoch: u64,
    max_end_ns: u64,
    last_end_ns: Option<u64>,
    slots: [Slot; N],
    q: Fifo,
}
fn interval(a: u64, b: u64) -> Option<u64> {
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
impl Timeline {
    const fn new() -> Self {
        Self {
            context: 0,
            chain_epoch: 0,
            anchor: 0,
            epoch: 0,
            max_end_ns: 0,
            last_end_ns: None,
            q: Fifo::empty(),
            slots: [const { Slot::empty() }; N],
        }
    }
    // Pressure polling stops on the first busy head. An explicit flush also
    // visits later streams, leaving completed holes until the head advances.
    unsafe fn poll(&mut self, flush: bool, release: bool) {
        let mut i = self.q.head;
        let mut left = self.q.scan(flush);
        if !flush {
            left = left.min(64);
        }
        while left != 0 {
            let cached = self.last_end_ns.take();
            let prev = self.slots[timeline::previous(i) & (N - 1)].end;
            let slot = &mut self.slots[i & (N - 1)];
            let end = slot.end;
            let q = if slot.work.is_some() {
                ready_event(end)
            } else {
                0
            };
            if let Some(w) = self.q.poll_step(i, slot, q, release) {
                let start = timeline::start(slot.chained, slot.start, prev);
                let offset = || {
                    cached
                        .filter(|_| slot.chained)
                        .or_else(|| interval(self.anchor, start))
                };
                if q != 0 {
                    lost();
                    drop_event(end);
                } else if let Some((a, dur)) = offset().zip(interval(start, end)) {
                    let (carry, t, u) = timeline::span(self.epoch, a, dur);
                    self.last_end_ns = Some(carry);
                    self.max_end_ns = timeline::advance_floor(self.max_end_ns, u);
                    emit_work(&w, t, u, 0);
                } else {
                    lost();
                }
            }
            let busy = slot.work.is_some();
            left = timeline::poll(busy, flush, release, left);
            i = timeline::next(i);
        }
        if flush || self.q.len == 0 {
            self.last_end_ns = None;
        }
    }
    unsafe fn calibrate(&mut self, context: usize, stream: u64) -> bool {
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
            self.epoch = timeline::reanchor(self.max_end_ns, t, timestamp());
            self.anchor = event;
            self.context = context;
        } else if self.q.len == 0 && timeline::stale_anchor(self.epoch, timestamp(), REANCHOR_NS) {
            let t = timestamp();
            if put_event(self.anchor, stream) == 0 {
                self.epoch = timeline::reanchor(self.max_end_ns, t, timestamp());
                self.last_end_ns = None;
                self.q.break_chain();
            }
        }
        true
    }
    unsafe fn begin(&mut self, context: usize, stream: u64, w: Work) -> bool {
        if !self.calibrate(context, stream) {
            return false;
        }
        if self.q.len >= N - 4 {
            self.poll(false, false);
        }
        let epoch = CHAIN_EPOCH.load(Acquire);
        if self.chain_epoch != epoch {
            self.q.break_chain();
            self.chain_epoch = epoch;
        }
        let last = &self.slots[timeline::previous(self.q.tail) & (N - 1)];
        let prev = last.end;
        if self.q.chain && (prev == 0 || ready_event(prev) != 600) {
            self.q.break_chain();
        }
        let Some(chained) = self.q.prepare(stream, &w, &last.work) else {
            return false;
        };
        let slot = &mut self.slots[self.q.tail & (N - 1)];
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
        slot.insert(w, chained, prev)
    }
    unsafe fn finish(&mut self, success: bool) {
        let slot = &mut self.slots[self.q.tail & (N - 1)];
        let end = slot.end;
        let recorded = success && put_event(end, self.q.stream) == 0;
        self.q.commit(slot, success, recorded);
        if success && !recorded {
            drop_event(end);
            lost();
        }
    }
    unsafe fn release(&mut self) {
        if self.anchor == 0 {
            return;
        }
        drop_event(self.anchor);
        for slot in &mut self.slots {
            let (a, b) = slot.release();
            for handle in [a, b] {
                if handle != 0 {
                    drop_event(handle);
                }
            }
        }
        self.context = 0;
        self.anchor = 0;
        self.epoch = 0;
        self.max_end_ns = 0;
        self.last_end_ns = None;
        self.q = Fifo::empty();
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

#[no_mangle]
extern "C" fn configure_limits(graphs: usize, lanes: usize) -> usize {
    LIMIT.store(timeline::lane_limit(lanes), Relaxed);
    rupti_core::graph::capacity(graphs)
}

// Borrow a context's calibration for graph replay. Finalization drains
// graph records before retiring the timelines that own their anchors.
#[no_mangle]
unsafe extern "C" fn gpu_anchor(
    context: usize,
    stream: u64,
    anchor: &mut u64,
    epoch: &mut u64,
) -> bool {
    for lane in LANES.iter().take(LIMIT.load(Relaxed)) {
        if lane
            .0
            .compare_exchange(false, true, Acquire, Relaxed)
            .is_err()
        {
            continue;
        }
        let t = &mut *lane.1.get();
        let ok = timeline::accepts(t.anchor, t.context, context) && t.calibrate(context, stream);
        if ok {
            // A graph with its own node markers is outside this event FIFO.
            t.q.break_chain();
            *anchor = t.anchor;
            *epoch = t.epoch;
        }
        lane.0.store(false, Release);
        if ok {
            return true;
        }
    }
    false
}
#[no_mangle]
unsafe extern "C" fn gpu_begin(context: usize, stream: u64, w: &Work, hint: &mut usize) -> usize {
    let limit = LIMIT.load(Relaxed);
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
        let t = &mut *lane.1.get();
        if !timeline::accepts(t.anchor, t.context, context) {
            lane.0.store(false, Release);
            continue;
        }
        if t.begin(context, stream, *w) {
            *hint = i;
            return i + 1;
        }
        lane.0.store(false, Release);
        return 0;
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
// Mark even a busy lane: its owner observes this generation on the next begin.
static CHAIN_EPOCH: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

#[no_mangle]
extern "C" fn gpu_break_chain(_context: usize) {
    CHAIN_EPOCH.fetch_add(1, Release);
}
#[no_mangle]
unsafe extern "C" fn gpu_flush(release: bool) {
    for lane in &LANES {
        if lane
            .0
            .compare_exchange(false, true, Acquire, Relaxed)
            .is_ok()
        {
            let t = &mut *lane.1.get();
            t.poll(true, release);
            if release {
                t.release();
            }
            lane.0.store(false, Release);
        }
    }
}

use rupti_core::graph::{self, StampRing};

// This adapter runs only under the graph registry lock. Only fresh starts
// need an incoming mask. The original node handles remain in enumeration order.
fn plan_stamps(g: &mut super::graph::Graph, source: u64, budget: usize) -> Option<usize> {
    let topology = g.inspect(source)?;
    let n = topology.n;
    if n > budget || topology.kinds.get(..n)?.iter().any(|&kind| kind != 0) {
        return None;
    }
    let incoming = g.incoming.get(..n)?;
    let mut ends = [0u64; 32];
    let mut next = 1;
    let mut done = 0;
    for slot in g.slots.get_mut(..n)? {
        let (i, mask) = graph::advance(incoming, done)?;
        done = mask;
        let deps = *incoming.get(i)?;
        let parent = deps.trailing_zeros() as usize;
        let (start, end, total, gate) = graph::shadow(
            deps.count_ones() as usize,
            topology.outgoing.get(parent).copied().unwrap_or(0),
            ends.get(parent).copied().unwrap_or(0),
            next,
        )?;
        let node = *g.nodes.get(i)?;
        let mut function = 0;
        if (g.params)(node, &mut function) != 0 {
            return None;
        }
        *slot = graph::Slot {
            node,
            function,
            start,
            end,
        };
        *ends.get_mut(i)? = end;
        *g.plan.get_mut((end as usize).checked_sub(1)?)? = if gate { u64::from(deps) } else { 0 };
        next = total;
    }
    Some(next as usize)
}

#[no_mangle]
unsafe extern "C" fn stamp_plan(g: &mut super::graph::Graph, source: u64, budget: usize) -> usize {
    plan_stamps(g, source, budget).unwrap_or(0)
}

#[no_mangle]
extern "C" fn stamp_shift(q: &mut StampRing, submit: bool) {
    if submit {
        // Timestamp graphs likewise insert GPU work outside the event FIFO.
        CHAIN_EPOCH.fetch_add(1, Release);
    }
    *q = graph::transition(*q, submit);
}

#[no_mangle]
extern "C" fn stamp_decode(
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
