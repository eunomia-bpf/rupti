#![forbid(unsafe_code)]
wire!(#[derive(Clone, Copy, Default, PartialEq, Eq)]
Record 64 {kind:u64=0,time:u64=8,object:u64=16,
    stream:u64=24,a:u64=32,b:u64=40,c:u64=48,d:u64=56});

#[inline]
pub fn index(pos: u64, n: u64) -> u64 {
    if n == 0 {
        return 0;
    }
    let mask = n - 1;
    if n & mask == 0 {
        pos & mask
    } else {
        pos % n
    }
}
/// New head and whether this attempt counts as a drop. Stop before a
/// sequence number can alias a previous lap.
#[inline]
pub fn offer(head: u64, tail: u64, n: u64) -> (u64, bool) {
    if n < 2 || head > u64::MAX - n || head < tail || head - tail >= n {
        (head, true)
    } else {
        (head + 1, false)
    }
}
/// Unchanged tail denotes an empty or invalid snapshot.
#[inline]
pub fn take(head: u64, tail: u64, n: u64) -> (u64, u64) {
    if n < 2 || tail >= head || tail > u64::MAX - n {
        (tail, 0)
    } else {
        (tail + 1, tail + n)
    }
}
#[cfg(not(charon))]
pub use crate::atomic::Ring;
impl Record {
    pub fn pack(r: Self) -> [u64; 8] {
        [r.kind, r.time, r.object, r.stream, r.a, r.b, r.c, r.d]
    }
    pub fn unpack(words: [u64; 8]) -> Self {
        let [kind, time, object, stream, a, b, c, d] = words;
        Self {
            kind,
            time,
            object,
            stream,
            a,
            b,
            c,
            d,
        }
    }
}
pub fn writable(seq: u64, pos: u64, capacity: u64) -> bool {
    seq == pos || (pos < capacity && seq == u64::MAX)
}

/// Snapshot validation before the cursor CAS. Return cursor and publication stamp.
pub fn claim(push: bool, h: u64, t: u64, n: u64, seq: u64) -> Option<(u64, u64)> {
    if push {
        let (next, lost) = offer(h, t, n);
        if !lost && writable(seq, h, n) {
            return Some((next, next));
        }
    } else {
        let (next, free) = take(h, t, n);
        if next != t && seq == next {
            return Some((next, free));
        }
    }
    None
}
/// Sequence load, cursor success, payload, sequence store. 0 relaxed, 1 acquire, 2 release.
pub fn orders(push: bool) -> (u8, u8, u8, u8) {
    (1, if push { 0 } else { 2 }, 0, 2)
}
/// Unchanged means denied. Reserve the final epoch for permanent shutdown.
pub fn gate(users: u32, close: bool, epoch: u32) -> u32 {
    if epoch == u32::MAX || users >= 0x3fffffff || (close && users != 0) {
        users
    } else if close {
        0x40000000
    } else {
        users + 1
    }
}
pub fn fork_gen(epoch: u32, child: bool) -> u32 {
    if child {
        u32::MAX
    } else {
        epoch.saturating_add(1)
    }
}

/// Operands for release subtraction, reopen AND and shutdown OR.
pub fn gate_operand(op: u32) -> u32 {
    match op {
        0 => 1,
        1 => 0xbfffffff,
        _ => 0x80000000,
    }
}
pub fn fork_event(epoch: u32, registered: bool, child: bool) -> u32 {
    if registered && !child {
        epoch
    } else {
        fork_gen(epoch, true)
    }
}
pub fn callback_open(users: u32, epoch: u32) -> bool {
    users < 0x80000000 && epoch != u32::MAX
}

/// Validate a raw pointer span `(addr, align, elem_size, count)`.
pub fn valid_span(addr: usize, align: usize, elem_size: usize, count: usize) -> bool {
    if addr == 0 || align == 0 || (align & (align - 1)) != 0 {
        return false;
    }
    if (addr & (align - 1)) != 0 {
        return false;
    }
    let Some(bytes) = count.checked_mul(elem_size) else {
        return false;
    };
    if bytes == 0 || bytes > isize::MAX as usize {
        return false;
    }
    addr.checked_add(bytes).is_some()
}

pub trait RingOps {
    fn capacity(&self) -> u64;
    fn load_head(&self, ord: u8) -> u64;
    fn load_tail(&self, ord: u8) -> u64;
    fn cas_head(&mut self, current: u64, next: u64, ord: u8) -> bool;
    fn cas_tail(&mut self, current: u64, next: u64, ord: u8) -> bool;
    fn load_seq(&self, idx: usize, ord: u8) -> u64;
    fn store_seq(&mut self, idx: usize, val: u64, ord: u8);
    fn load_word(&self, idx: usize, lane: usize, ord: u8) -> u64;
    fn store_word(&mut self, idx: usize, lane: usize, val: u64, ord: u8);
    fn inc_dropped(&mut self);
    fn reset_meta(&mut self);
}

pub fn ring_reset_ops<R: RingOps>(r: &mut R) {
    r.reset_meta();
    let cap = r.capacity() as usize;
    let mut i = 0usize;
    while i < cap {
        r.store_seq(i, u64::MAX, 0);
        i += 1;
    }
}

pub fn ring_reserve_ops<R: RingOps>(r: &mut R, push: bool) -> Option<(usize, u64)> {
    let (read, cas, _, _) = orders(push);
    let h = r.load_head(0);
    let t = r.load_tail(if push { 1 } else { 0 });
    let cap = r.capacity();
    let p = if push { h } else { t };
    let idx = index(p, cap) as usize;
    if idx as u64 >= cap {
        return None;
    }
    let seq = r.load_seq(idx, read);
    let (next, stamp) = claim(push, h, t, cap, seq)?;
    let ok = if push {
        r.cas_head(p, next, cas)
    } else {
        r.cas_tail(p, next, cas)
    };
    if ok {
        Some((idx, stamp))
    } else {
        None
    }
}

pub fn ring_push_ops<R: RingOps>(r: &mut R, rec: Record) -> bool {
    let Some((idx, stamp)) = ring_reserve_ops(r, true) else {
        r.inc_dropped();
        return false;
    };
    let (_, _, word, publish) = orders(true);
    let packed = Record::pack(rec);
    let mut i = 0usize;
    while i < 8 {
        r.store_word(idx, i, packed[i], word);
        i += 1;
    }
    r.store_seq(idx, stamp, publish);
    true
}

pub fn ring_pop_ops<R: RingOps>(r: &mut R) -> Option<Record> {
    let (idx, stamp) = ring_reserve_ops(r, false)?;
    let (_, _, word, publish) = orders(false);
    let mut words = [0u64; 8];
    let mut i = 0usize;
    while i < 8 {
        words[i] = r.load_word(idx, i, word);
        i += 1;
    }
    r.store_seq(idx, stamp, publish);
    Some(Record::unpack(words))
}

pub trait RingAttachOs {
    fn init_ring(&mut self);
    fn publish_ring(&mut self);
}

pub fn ring_attach_ops<O: RingAttachOs>(
    os: &mut O,
    addr: usize,
    align: usize,
    len: usize,
    required: usize,
    initialize: i32,
) -> i32 {
    if !valid_span(addr, align, 1, len) || len < required {
        return -1;
    }
    if initialize != 0 {
        os.init_ring();
    }
    os.publish_ring();
    0
}

/// Zero is the cold local slot. Both publication (head + 1) and recycling
/// (tail + capacity) produce strictly positive stamps without wrapping.
#[inline]
pub fn decode_sequence(raw: u64) -> u64 {
    if raw == 0 {
        u64::MAX
    } else {
        raw
    }
}
