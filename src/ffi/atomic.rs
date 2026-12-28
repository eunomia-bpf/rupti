#![forbid(unsafe_code)]
use crate::ring::{ring_pop_ops, ring_push_ops, ring_reset_ops, Record, RingOps};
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
struct Adapter<'a, const N: usize>(&'a Ring<N>);
impl<const N: usize> RingOps for Adapter<'_, N> {
    fn capacity(&self) -> u64 {
        N as u64
    }
    fn load_head(&self, ord: u8) -> u64 {
        self.0.head.load(order(ord))
    }
    fn load_tail(&self, ord: u8) -> u64 {
        self.0.tail.load(order(ord))
    }
    fn cas_head(&mut self, current: u64, next: u64, ord: u8) -> bool {
        self.0
            .head
            .compare_exchange(current, next, order(ord), Relaxed)
            .is_ok()
    }
    fn cas_tail(&mut self, current: u64, next: u64, ord: u8) -> bool {
        self.0
            .tail
            .compare_exchange(current, next, order(ord), Relaxed)
            .is_ok()
    }
    fn load_seq(&self, idx: usize, ord: u8) -> u64 {
        self.0
            .slots
            .get(idx)
            .map_or(0, |s| crate::ring::decode_sequence(s.seq.load(order(ord))))
    }
    fn store_seq(&mut self, idx: usize, val: u64, ord: u8) {
        if let Some(s) = self.0.slots.get(idx) {
            s.seq.store(val, order(ord));
        }
    }
    fn load_word(&self, idx: usize, lane: usize, ord: u8) -> u64 {
        self.0
            .slots
            .get(idx)
            .and_then(|s| s.words.get(lane))
            .map_or(0, |w| w.load(order(ord)))
    }
    fn store_word(&mut self, idx: usize, lane: usize, val: u64, ord: u8) {
        if let Some(w) = self.0.slots.get(idx).and_then(|s| s.words.get(lane)) {
            w.store(val, order(ord));
        }
    }
    fn inc_dropped(&mut self) {
        let _ = self
            .0
            .dropped
            .try_update(Relaxed, Relaxed, |d| d.checked_add(1));
    }
    fn reset_meta(&mut self) {
        self.0.head.store(0, Relaxed);
        self.0.tail.store(0, Relaxed);
        self.0.dropped.store(0, Relaxed);
    }
}
impl<const N: usize> Ring<N> {
    pub const fn new() -> Self {
        Self::with_empty_sequence::<{ u64::MAX }>()
    }
    pub(crate) const fn with_empty_sequence<const EMPTY: u64>() -> Self {
        let slots = [const {
            Slot {
                seq: AtomicU64::new(EMPTY),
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
        ring_reset_ops(&mut Adapter(self));
    }
    pub fn push(&self, r: Record) -> bool {
        ring_push_ops(&mut Adapter(self), r)
    }
    pub fn pop(&self) -> Option<Record> {
        ring_pop_ops(&mut Adapter(self))
    }
}
impl<const N: usize> Default for Ring<N> {
    fn default() -> Self {
        Self::new()
    }
}
