//! Topological ranks. Reserve three virtual slots per original node.
//! Keep each original edge and add a dependency between its outer endpoints.
pub const MAX_GRAPH_NODES: usize = 32;
pub fn bracket(rank: usize, n: usize, used: usize, budget: usize) -> Option<(usize, usize, usize)> {
    if rank >= n || n > 32 || used >= budget || used >= n {
        None
    } else {
        let a = 3 * rank;
        Some((a, a + 1, a + 2))
    }
}
pub fn bridge(src: usize, dst: usize, n: usize, left: bool, right: bool) -> Option<(usize, usize)> {
    if src >= dst || dst >= n || n > 32 {
        None
    } else {
        Some((3 * src + if left { 2 } else { 1 }, 3 * dst + if right { 0 } else { 1 }))
    }
}
/// Kahn step. Incoming masks are indexed by original enumeration.
pub fn ready(incoming: &[u32], done: u32) -> Option<usize> {
    let mut i = 0;
    while i < incoming.len() && i < 32 && (done & (1 << i) != 0 || incoming[i] & !done != 0) {
        i += 1;
    }
    if i < incoming.len() && i < 32 {
        Some(i)
    } else {
        None
    }
}
#[derive(Default, Clone, Copy)]
#[repr(C)]
pub struct Slot {
    pub node: u64,
    pub function: u64,
    pub start: u64,
    pub end: u64,
}
pub fn take(s: &mut Slot) -> (u64, u64) {
    let pair = (s.start, s.end);
    s.start = 0;
    s.end = 0;
    pair
}
pub fn owned(pid: u64, owner: u64, exec: u64, expected: u64) -> bool {
    pid != 0 && pid == owner && exec != 0 && exec == expected
}
pub type Registry = [Slot; MAX_GRAPH_NODES];
pub fn register(s: &mut Slot, node: u64, function: u64, start: u64, end: u64) -> bool {
    if s.start != 0 || s.end != 0 || start == 0 || end == 0 || start == end {
        false
    } else {
        *s = Slot { node, function, start, end };
        true
    }
}
