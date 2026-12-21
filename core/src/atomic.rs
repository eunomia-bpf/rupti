use crate::ring::{index, offer, take, Record};
use core::sync::atomic::{AtomicU64, Ordering::*};
#[repr(C)]
struct Slot {
    seq: AtomicU64,
    words: [AtomicU64; 8],
}
impl Slot {
    const fn new(i: u64) -> Self {
        Self { seq: AtomicU64::new(i), words: [const { AtomicU64::new(0) }; 8] }
    }
}
/// Bounded MPMC queue. A contended reservation fails immediately. No counter wrap:
/// after u64::MAX-N operations the queue fails closed until cold replacement.
#[repr(C)]
pub struct Ring<const N: usize> {
    head: AtomicU64,
    tail: AtomicU64,
    pub dropped: AtomicU64,
    slots: [Slot; N],
}
impl<const N: usize> Ring<N> {
    pub const fn new() -> Self {
        let slots = [const { Slot::new(u64::MAX) }; N];
        Self { head: AtomicU64::new(0), tail: AtomicU64::new(0), slots, dropped: AtomicU64::new(0) }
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
        let (n, drop) = offer(p, self.tail.load(Acquire), N as u64);
        if !drop {
            if let Some(s) = self.slots.get(index(p, N as u64) as usize) {
                let seq = s.seq.load(Acquire);
                if crate::ring::writable(seq, p, N as u64)
                    && self.head.compare_exchange(p, n, Relaxed, Relaxed).is_ok()
                {
                    for (a, b) in s.words.iter().zip(Record::pack(r)) {
                        a.store(b, Relaxed);
                    }
                    s.seq.store(n, Release);
                    return true;
                }
            }
        }
        let _ = self.dropped.try_update(Relaxed, Relaxed, |d| d.checked_add(1));
        false
    }
    pub fn pop(&self) -> Option<Record> {
        let p = self.tail.load(Relaxed);
        let (n, recycle) = take(self.head.load(Relaxed), p, N as u64);
        if n == p {
            return None;
        }
        let s = self.slots.get(index(p, N as u64) as usize)?;
        if s.seq.load(Acquire) != n || self.tail.compare_exchange(p, n, Release, Relaxed).is_err() {
            return None;
        }
        let mut words = [0; 8];
        for (a, b) in words.iter_mut().zip(s.words.iter()) {
            *a = b.load(Relaxed);
        }
        s.seq.store(recycle, Release);
        Some(Record::unpack(words))
    }
}
impl<const N: usize> Default for Ring<N> {
    fn default() -> Self {
        Self::new()
    }
}
