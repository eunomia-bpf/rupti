use core::sync::atomic::{AtomicU64, Ordering::*};
#[repr(C)]
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Record {
    pub kind: u64,
    pub time: u64,
    pub object: u64,
    pub stream: u64,
    pub a: u64,
    pub b: u64,
    pub c: u64,
    pub d: u64,
}
struct Slot {
    seq: AtomicU64,
    words: [AtomicU64; 8],
}
impl Slot {
    const fn new(i: u64) -> Self {
        Self {
            seq: AtomicU64::new(i),
            words: [const { AtomicU64::new(0) }; 8],
        }
    }
}
/// Bounded MPMC queue. A contended reservation fails immediately. No counter wrap:
/// after u64::MAX-N operations the queue fails closed until cold replacement.
pub struct Ring<const N: usize> {
    head: AtomicU64,
    tail: AtomicU64,
    slots: [Slot; N],
    pub dropped: AtomicU64,
}
impl<const N: usize> Ring<N> {
    pub const fn new() -> Self {
        let slots = [const { Slot::new(u64::MAX) }; N];
        Self {
            head: AtomicU64::new(0),
            tail: AtomicU64::new(0),
            slots,
            dropped: AtomicU64::new(0),
        }
    }
    /// Requires exclusive cold access, including after fork.
    pub fn reset(&mut self) {
        self.head.store(0, Relaxed);
        self.tail.store(0, Relaxed);
        self.dropped.store(0, Relaxed);
        for s in self.slots.iter_mut() {
            s.seq.store(u64::MAX, Relaxed);
        }
    }
    pub fn push(&self, r: Record) -> bool {
        let p = self.head.load(Relaxed);
        let next = p.checked_add(1);
        let slot = if N < 2 {
            None
        } else {
            self.slots.get((p % N as u64) as usize)
        };
        if let (Some(s), Some(n)) = (slot, next) {
            if p <= u64::MAX.saturating_sub(N as u64)
                && matches!(s.seq.load(Acquire), seq if seq == p || seq == u64::MAX)
                && self.head.compare_exchange(p, n, Relaxed, Relaxed).is_ok()
            {
                for (a, b) in s
                    .words
                    .iter()
                    .zip([r.kind, r.time, r.object, r.stream, r.a, r.b, r.c, r.d])
                {
                    a.store(b, Relaxed);
                }
                s.seq.store(n, Release);
                return true;
            }
        }
        self.dropped.fetch_add(1, Relaxed);
        false
    }
    pub fn pop(&self) -> Option<Record> {
        if N < 2 {
            return None;
        }
        let p = self.tail.load(Relaxed);
        let n = p.checked_add(1)?;
        let recycle = p.checked_add(N as u64)?;
        let s = self.slots.get((p % N as u64) as usize)?;
        if s.seq.load(Acquire) != n || self.tail.compare_exchange(p, n, Relaxed, Relaxed).is_err() {
            return None;
        }
        let mut words = [0; 8];
        for (a, b) in words.iter_mut().zip(s.words.iter()) {
            *a = b.load(Relaxed);
        }
        s.seq.store(recycle, Release);
        let [kind, time, object, stream, a, b, c, d] = words;
        Some(Record {
            kind,
            time,
            object,
            stream,
            a,
            b,
            c,
            d,
        })
    }
}
