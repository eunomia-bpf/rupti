//! Reserve one slot behind the head. Its end can still be borrowed by
//! the oldest pending interval, even after its own work has been read.
#![forbid(unsafe_code)]
use crate::activity::Work;
pub const N: usize = 16384;
pub fn next(i: usize) -> usize {
    if i >= 16383 {
        0
    } else {
        i + 1
    }
}
pub fn previous(i: usize) -> usize {
    if i == 0 {
        16383
    } else {
        i - 1
    }
}
pub struct Fifo {
    pub head: usize,
    pub tail: usize,
    pub len: usize,
    pub stream: u64,
    pub chain: bool,
}
impl Fifo {
    pub const fn empty() -> Self {
        Self {
            head: 0,
            tail: 0,
            len: 0,
            stream: 0,
            chain: false,
        }
    }
    pub fn prepare(&mut self, stream: u64, work: &Work, last: &Option<Work>) -> Option<bool> {
        let link = self.chain;
        self.chain = false;
        if self.len >= 16383 {
            return None;
        }
        let same = self.stream == stream;
        self.stream = stream;
        if link
            && same
            && self.len != 0
            && (work.kind == 1 || work.kind == 2 || work.kind == 3 || work.kind == 10)
        {
            if let Some(w) = last {
                return Some(
                    (w.kind == 1 || w.kind == 2 || w.kind == 3 || w.kind == 10)
                        && w.stream == work.stream,
                );
            }
        }
        Some(false)
    }
    pub fn break_chain(&mut self) {
        self.chain = false;
    }
    pub fn finish(&mut self) {
        if self.len < 16383 {
            self.tail = next(self.tail);
            self.len += 1;
            self.chain = true;
        }
    }
    pub fn retire(&mut self, i: usize) {
        if self.len != 0 && self.head == i {
            self.head = next(i);
            self.len -= 1;
        }
    }
    pub fn commit(&mut self, slot: &mut Slot, success: bool, recorded: bool) {
        if success && recorded {
            self.finish();
        } else {
            slot.clear(success);
        }
    }
    pub fn poll_step(
        &mut self,
        i: usize,
        slot: &mut Slot,
        status: i32,
        release: bool,
    ) -> Option<Work> {
        let w = slot.resolve(status, release);
        if slot.work.is_none() {
            self.retire(i);
        }
        w
    }
    pub fn scan(&mut self, flush: bool) -> usize {
        if flush {
            self.chain = false;
        }
        self.len
    }
}
pub fn poll(busy: bool, flush: bool, release: bool, remaining: usize) -> usize {
    if remaining == 0 || (busy && !flush && !release) {
        0
    } else {
        remaining - 1
    }
}
pub fn start(chained: bool, own: u64, predecessor: u64) -> u64 {
    if chained {
        predecessor
    } else {
        own
    }
}

/// Event handles stay in their slots between uses. Removing the work does
/// not release an end event borrowed by the successor.
pub struct Slot {
    pub start: u64,
    pub end: u64,
    pub chained: bool,
    pub work: Option<Work>,
}
impl Slot {
    pub const fn empty() -> Self {
        Self {
            start: 0,
            end: 0,
            chained: false,
            work: None,
        }
    }
    pub fn insert(&mut self, w: Work, chained: bool, prev: u64) -> bool {
        let a = start(chained, self.start, prev);
        if self.work.is_some() || a == 0 || self.end == 0 || a == self.end {
            return false;
        }
        self.stage(w, chained);
        true
    }
    pub fn resolve(&mut self, status: i32, release: bool) -> Option<Work> {
        let w = self.work;
        if w.is_none() || (status == 600 && !release) {
            return None;
        }
        self.clear(status != 0);
        w
    }
    pub fn release(&mut self) -> (u64, u64) {
        let pair = (self.start, self.end);
        *self = Self::empty();
        pair
    }
    pub fn stage(&mut self, w: Work, chained: bool) {
        self.chained = chained;
        self.work = Some(w);
    }
    pub fn clear(&mut self, failed: bool) {
        self.work = None;
        if failed {
            self.end = 0;
        }
    }
}
pub fn anchor(before: u64, after: u64) -> u64 {
    if after <= before {
        before
    } else {
        before + (after - before) / 2
    }
}
pub fn interval(epoch: u64, offset: u64, duration: u64) -> (u64, u64) {
    let time = epoch.saturating_add(offset);
    (time, time.saturating_add(duration))
}
/// Clamp a rounded anchor-relative end before carrying it to the next kernel.
pub fn bounds(start: u64, end: u64) -> (u64, u64) {
    if end < start {
        (start, 0)
    } else {
        (end, end - start)
    }
}

pub fn stamp(epoch: u64, a: u64, b: u64) -> (u64, u64, u64) {
    let (end, len) = bounds(a, b);
    let (t, u) = interval(epoch, a, len);
    (end, t, u)
}
/// Compute a monotonic interval from an anchor-relative start offset and a
/// direct start-to-end duration so long-lived anchors never collapse short
/// kernels to zero duration under float32 rounding.
pub fn span(epoch: u64, start: u64, duration: u64) -> (u64, u64, u64) {
    let end = start.saturating_add(duration);
    let (t, u) = interval(epoch, start, duration);
    (end, t, u)
}
/// Advance the anchor epoch without moving backwards past any emitted end.
pub fn reanchor(floor: u64, before: u64, after: u64) -> u64 {
    let next = anchor(before, after);
    if next < floor {
        floor
    } else {
        next
    }
}
pub fn advance_floor(floor: u64, end: u64) -> u64 {
    if end > floor {
        end
    } else {
        floor
    }
}
pub fn stale_anchor(epoch: u64, now: u64, max_age: u64) -> bool {
    now.saturating_sub(epoch) >= max_age
}
pub fn accepts(anchor: u64, owner: usize, context: usize) -> bool {
    anchor == 0 || owner == context
}

pub const MAX_LANES: usize = 64;
pub fn lane_limit(requested: usize) -> usize {
    if requested == 0 || requested > 64 {
        64
    } else {
        requested
    }
}

pub const REANCHOR_NS: u64 = 2_000_000_000;

pub trait TimelineOs {
    fn make_event(&mut self) -> Option<u64>;
    fn drop_event(&mut self, handle: u64);
    fn put_event(&mut self, handle: u64, stream: u64) -> bool;
    fn ready_event(&mut self, handle: u64) -> i32;
    fn elapsed_ns(&mut self, a: u64, b: u64) -> Option<u64>;
    fn timestamp(&mut self) -> u64;
    fn lost(&mut self);
    fn emit_work(&mut self, w: &Work, start: u64, end: u64);
    fn chain_epoch(&self) -> u64;
}

pub struct TimelineCore {
    pub context: usize,
    pub chain_epoch: u64,
    pub anchor: u64,
    pub epoch: u64,
    pub max_end_ns: u64,
    pub last_end_ns: Option<u64>,
    pub q: Fifo,
}

impl TimelineCore {
    pub const fn new() -> Self {
        Self {
            context: 0,
            chain_epoch: 0,
            anchor: 0,
            epoch: 0,
            max_end_ns: 0,
            last_end_ns: None,
            q: Fifo::empty(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn emit_resolved_ops<O: TimelineOs>(
        &mut self,
        os: &mut O,
        w: &Work,
        q: i32,
        chained: bool,
        own_start: u64,
        prev: u64,
        end: u64,
        cached: Option<u64>,
    ) {
        let s_ev = start(chained, own_start, prev);
        if q != 0 {
            os.lost();
            os.drop_event(end);
            return;
        }
        let offset = if chained {
            if let Some(v) = cached {
                Some(v)
            } else {
                os.elapsed_ns(self.anchor, s_ev)
            }
        } else {
            os.elapsed_ns(self.anchor, s_ev)
        };
        if let Some(a) = offset {
            if let Some(dur) = os.elapsed_ns(s_ev, end) {
                let (carry, t, u) = span(self.epoch, a, dur);
                self.last_end_ns = Some(carry);
                self.max_end_ns = advance_floor(self.max_end_ns, u);
                os.emit_work(w, t, u);
                return;
            }
        }
        os.lost();
    }

    pub fn poll_one_ops<O: TimelineOs>(
        &mut self,
        os: &mut O,
        slot: &mut Slot,
        i: usize,
        prev: u64,
        release: bool,
    ) -> bool {
        let cached = self.last_end_ns;
        self.last_end_ns = None;
        let end = slot.end;
        let has_work = slot.work.is_some();
        let q = if has_work { os.ready_event(end) } else { 0 };
        let resolved = self.q.poll_step(i, slot, q, release);
        let chained = slot.chained;
        let own_start = slot.start;
        let busy = slot.work.is_some();
        if let Some(w) = resolved {
            self.emit_resolved_ops(os, &w, q, chained, own_start, prev, end, cached);
        }
        busy
    }

    pub fn poll_ops<O: TimelineOs>(
        &mut self,
        os: &mut O,
        slots: &mut [Slot],
        flush: bool,
        release: bool,
    ) {
        if slots.len() < N {
            return;
        }
        let mut i = self.q.head;
        let mut left = self.q.scan(flush);
        if !flush && left > 64 {
            left = 64;
        }
        while left != 0 {
            let prev = slots[previous(i) & (N - 1)].end;
            let cur_idx = i & (N - 1);
            let busy = self.poll_one_ops(os, &mut slots[cur_idx], i, prev, release);
            left = poll(busy, flush, release, left);
            i = next(i);
        }
        if flush || self.q.len == 0 {
            self.last_end_ns = None;
        }
    }

    pub fn calibrate_ops<O: TimelineOs>(
        &mut self,
        os: &mut O,
        context: usize,
        stream: u64,
    ) -> bool {
        if self.anchor == 0 {
            let Some(event) = os.make_event() else {
                return false;
            };
            let t = os.timestamp();
            if !os.put_event(event, stream) {
                os.drop_event(event);
                return false;
            }
            let t2 = os.timestamp();
            self.epoch = reanchor(self.max_end_ns, t, t2);
            self.anchor = event;
            self.context = context;
        } else if self.q.len == 0 && stale_anchor(self.epoch, os.timestamp(), REANCHOR_NS) {
            let t = os.timestamp();
            if os.put_event(self.anchor, stream) {
                let t2 = os.timestamp();
                self.epoch = reanchor(self.max_end_ns, t, t2);
                self.last_end_ns = None;
                self.q.break_chain();
            }
        }
        true
    }

    pub fn stage_slot_ops<O: TimelineOs>(
        os: &mut O,
        slot: &mut Slot,
        stream: u64,
        w: Work,
        chained: bool,
        prev: u64,
    ) -> bool {
        if slot.end == 0 {
            let Some(ev) = os.make_event() else {
                return false;
            };
            slot.end = ev;
        }
        if !chained {
            if slot.start == 0 {
                let Some(ev) = os.make_event() else {
                    return false;
                };
                slot.start = ev;
            }
            if !os.put_event(slot.start, stream) {
                let h = slot.start;
                os.drop_event(h);
                slot.start = 0;
                return false;
            }
        }
        slot.insert(w, chained, prev)
    }

    pub fn begin_ops<O: TimelineOs>(
        &mut self,
        os: &mut O,
        slots: &mut [Slot],
        context: usize,
        stream: u64,
        w: Work,
    ) -> bool {
        if slots.len() < N || !self.calibrate_ops(os, context, stream) {
            return false;
        }
        if self.q.len >= N - 4 {
            self.poll_ops(os, slots, false, false);
        }
        let epoch = os.chain_epoch();
        if self.chain_epoch != epoch {
            self.q.break_chain();
            self.chain_epoch = epoch;
        }
        let last_idx = previous(self.q.tail) & (N - 1);
        let prev = slots[last_idx].end;
        let last_work = slots[last_idx].work;
        if self.q.chain && prev == 0 {
            self.q.break_chain();
        }
        let Some(chained) = self.q.prepare(stream, &w, &last_work) else {
            return false;
        };
        let cur_idx = self.q.tail & (N - 1);
        Self::stage_slot_ops(os, &mut slots[cur_idx], stream, w, chained, prev)
    }

    pub fn finish_ops<O: TimelineOs>(&mut self, os: &mut O, slots: &mut [Slot], success: bool) {
        if slots.len() < N {
            return;
        }
        let cur_idx = self.q.tail & (N - 1);
        let end = slots[cur_idx].end;
        let recorded = success && os.put_event(end, self.q.stream);
        self.q.commit(&mut slots[cur_idx], success, recorded);
        if success && !recorded {
            os.drop_event(end);
            os.lost();
        }
    }

    pub fn release_ops<O: TimelineOs>(&mut self, os: &mut O, slots: &mut [Slot]) {
        if self.anchor == 0 {
            return;
        }
        os.drop_event(self.anchor);
        let mut i = 0usize;
        while i < slots.len() {
            let (a, b) = slots[i].release();
            if a != 0 {
                os.drop_event(a);
            }
            if b != 0 {
                os.drop_event(b);
            }
            i += 1;
        }
        self.context = 0;
        self.anchor = 0;
        self.epoch = 0;
        self.max_end_ns = 0;
        self.last_end_ns = None;
        self.q = Fifo::empty();
    }
}

impl Default for TimelineCore {
    fn default() -> Self {
        Self::new()
    }
}
