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
