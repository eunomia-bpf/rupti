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
