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
