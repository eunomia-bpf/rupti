#[repr(C)]
#[derive(Clone, Copy, Default, PartialEq, Eq)]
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
        Self { kind, time, object, stream, a, b, c, d }
    }
}
pub fn writable(seq: u64, pos: u64, capacity: u64) -> bool {
    seq == pos || (pos < capacity && seq == u64::MAX)
}
