#![forbid(unsafe_code)]
use crate::ring::{claim, index, orders, Record};
use core::sync::atomic::{AtomicU64, Ordering, Ordering::*};
#[repr(C)]
struct Slot {
    seq: AtomicU64,
    words: [AtomicU64; 8],
}
fn order(tag: u8) -> Ordering {
    match tag {
        1 => Acquire,
        2 => Release,
        _ => Relaxed,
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
        let slots = [const {
            Slot {
                seq: AtomicU64::new(u64::MAX),
                words: [const { AtomicU64::new(0) }; 8],
            }
        }; N];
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
    fn reserve(&self, push: bool) -> Option<(&Slot, u64)> {
        let (read, cas, _, _) = orders(push);
        let h = self.head.load(Relaxed);
        let t = self.tail.load(if push { Acquire } else { Relaxed });
        let (cursor, p) = if push {
            (&self.head, h)
        } else {
            (&self.tail, t)
        };
        let s = self.slots.get(index(p, N as u64) as usize)?;
        let (next, stamp) = claim(push, h, t, N as u64, s.seq.load(order(read)))?;
        cursor.compare_exchange(p, next, order(cas), Relaxed).ok()?;
        Some((s, stamp))
    }
    pub fn push(&self, r: Record) -> bool {
        let Some((s, stamp)) = self.reserve(true) else {
            let _ = self
                .dropped
                .try_update(Relaxed, Relaxed, |d| d.checked_add(1));
            return false;
        };
        let (_, _, word, publish) = orders(true);
        for (a, b) in s.words.iter().zip(Record::pack(r)) {
            a.store(b, order(word));
        }
        s.seq.store(stamp, order(publish));
        true
    }
    pub fn pop(&self) -> Option<Record> {
        let (s, stamp) = self.reserve(false)?;
        let (_, _, word, publish) = orders(false);
        let mut words = [0; 8];
        for (a, b) in words.iter_mut().zip(s.words.iter()) {
            *a = b.load(order(word));
        }
        s.seq.store(stamp, order(publish));
        Some(Record::unpack(words))
    }
}
impl<const N: usize> Default for Ring<N> {
    fn default() -> Self {
        Self::new()
    }
}
