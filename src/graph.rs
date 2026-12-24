//! Topological ranks. Reserve three virtual slots per original node.
//! Keep each original edge and add a dependency between its outer endpoints.
#![forbid(unsafe_code)]
pub const MAX_GRAPH_NODES: usize = 4096;

/// Dynamic PTX planner. The fixed-size event ABI below has a separate layout.
pub mod scale {
    use super::MAX_GRAPH_NODES;

    pub fn per_node(n: usize, budget: usize) -> bool {
        n > 0 && n <= budget && n <= MAX_GRAPH_NODES
    }

    pub fn bracket(
        rank: usize,
        n: usize,
        used: usize,
        budget: usize,
    ) -> Option<(usize, usize, usize)> {
        if rank >= n || n > MAX_GRAPH_NODES || used >= budget || used >= n {
            None
        } else {
            let start = 3 * rank;
            Some((start, start + 1, start + 2))
        }
    }
}

/// Kahn step over residual indegrees. Removed vertices have a nonzero sentinel.
pub fn ready_words(pending: &[u32]) -> Option<usize> {
    if pending.len() > MAX_GRAPH_NODES {
        return None;
    }
    let mut i = 0;
    while i < pending.len() && pending[i] != 0 {
        i += 1;
    }
    if i < pending.len() {
        Some(i)
    } else {
        None
    }
}

// The public rupti_graph event ABI reserves 32 slots.

pub fn bracket(rank: usize, n: usize, used: usize, budget: usize) -> Option<(usize, usize, usize)> {
    if rank >= n || n > 32 || used >= budget || used >= n {
        None
    } else {
        let a = 3 * rank;
        Some((a, a + 1, a + 2))
    }
}
pub fn bridge(src: usize, dst: usize, n: usize, left: bool, right: bool) -> Option<(usize, usize)> {
    if src >= dst || dst >= n || n > 4096 {
        None
    } else {
        Some((
            3 * src + if left { 2 } else { 1 },
            3 * dst + if right { 0 } else { 1 },
        ))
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
wire!(#[derive(Default, Clone, Copy)]
Slot 32 {node:u64=0,function:u64=8,start:u64=16,end:u64=24});
pub fn take(s: &mut Slot) -> (u64, u64) {
    let pair = (s.start, s.end);
    s.start = 0;
    s.end = 0;
    pair
}
pub fn owned(pid: u64, owner: u64, exec: u64, expected: u64) -> bool {
    pid != 0 && pid == owner && exec != 0 && exec == expected
}
pub type Registry = [Slot; 32];
pub fn register(s: &mut Slot, node: u64, function: u64, start: u64, end: u64) -> bool {
    if s.start != 0 || s.end != 0 || start == 0 || end == 0 || start == end {
        false
    } else {
        *s = Slot {
            node,
            function,
            start,
            end,
        };
        true
    }
}

pub fn per_node(n: usize) -> bool {
    n > 0 && n <= 32
}
wire!(
/// A nonzero exec refers to an instrumented graph. Pending is the single
/// outstanding completion. Overwriting or destroying it accounts for a loss.
Replay 32 {owner:u64=0,exec:u64=8,pending:u64=16,lost:u64=24});
impl Replay {
    pub fn instantiate(&mut self, exec: u64) -> bool {
        if exec == 0 || self.owner == 0 || self.exec != 0 || self.pending != 0 {
            return false;
        }
        self.exec = exec;
        true
    }
    pub fn reclaim(&self, pid: u64) -> bool {
        pid != 0 && self.owner == pid && self.exec == 0 && self.pending == 0
    }
    pub fn claim(&mut self, pid: u64) -> bool {
        if pid == 0 || self.owner != 0 || self.pending != 0 || self.exec != 0 {
            return false;
        }
        self.owner = pid;
        true
    }
    pub fn discard(&mut self) {
        if self.pending != 0 {
            self.lost = self.lost.saturating_add(1);
            self.pending = 0;
        }
    }
    pub fn launch(&mut self, armed: bool) {
        self.pending = 1;
        if !armed {
            self.discard();
        }
    }
    pub fn complete(&mut self, status: i32) -> i32 {
        if self.pending == 0 || status == 600 {
            return 0;
        }
        if status != 0 {
            self.discard();
            return -1;
        }
        self.pending = 0;
        1
    }
    pub fn destroy(&mut self, success: bool) {
        if success {
            self.discard();
            self.exec = 0;
        }
    }
    pub fn release(&mut self, success: bool) {
        if success && self.exec == 0 && self.pending == 0 {
            self.owner = 0;
        }
    }
}

/// Translate opaque handles to a compact incoming-edge matrix. Reject
/// stale node lists before any event is inserted into the source graph.
pub fn find(nodes: &[u64; 32], n: usize, key: u64) -> Option<usize> {
    let mut i = 0;
    while i < n && i < 32 {
        if nodes[i] == key {
            return Some(i);
        }
        i += 1;
    }
    None
}
pub fn connect(nodes: &[u64; 32], n: usize, incoming: &mut [u32; 32], a: u64, b: u64) -> bool {
    let Some(i) = find(nodes, n, a) else {
        return false;
    };
    let Some(j) = find(nodes, n, b) else {
        return false;
    };
    if i >= 32 || j >= 32 || i == j {
        return false;
    }
    incoming[j] |= 1 << i;
    true
}
pub type Plan = [u64; 96];
pub fn rank(plan: &Plan, key: u64) -> Option<usize> {
    let mut i = 0;
    while i < 32 {
        if plan[3 * i + 1] == key {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Select a replay path for the intercepted handle. Only the owning process
/// may query or reuse event nodes. Unregistered handles can still be timed
/// by recording a start and end around the whole launch.
pub fn route(
    exec: u64,
    owner: u64,
    pid: u64,
    instrumented: u64,
    enabled: bool,
    capturing: bool,
) -> u32 {
    if !enabled || capturing || exec == 0 {
        0
    } else if owned(pid, owner, instrumented, exec) {
        1
    } else {
        2
    }
}

impl Slot {
    pub fn record(
        &self,
        time: u64,
        duration: u64,
        stream: u64,
        id: u64,
        epoch: u64,
    ) -> crate::ring::Record {
        crate::ring::Record {
            kind: 9,
            time,
            object: self.node,
            stream,
            a: duration,
            b: id,
            c: self.function,
            d: epoch,
        }
    }
}
pub fn advance(incoming: &[u32], done: u32) -> Option<(usize, u32)> {
    let i = ready(incoming, done)?;
    if i >= 32 {
        return None;
    }
    Some((i, done | (1 << i)))
}
pub fn plan(
    kind: i32,
    rank: usize,
    n: usize,
    used: usize,
    budget: usize,
) -> Option<(usize, usize, usize)> {
    if kind != 0 {
        return None;
    }
    bracket(rank, n, used, budget)
}

pub type Pair = (usize, usize, usize);
pub fn splice_step(
    incoming: &[u32],
    kinds: &[i32; 32],
    done: u32,
    rank: usize,
    used: usize,
    budget: usize,
) -> Option<(usize, u32, usize, Option<Pair>)> {
    let (i, next) = advance(incoming, done)?;
    if i >= 32 || rank >= incoming.len() || incoming.len() > 32 || used > rank {
        return None;
    }
    let pair = plan(kinds[i], rank, incoming.len(), used, budget);
    match pair {
        Some(_) => Some((i, next, used + 1, pair)),
        None => Some((i, next, used, None)),
    }
}
pub fn splice_edge(
    plan: &Plan,
    slots: &Registry,
    n: usize,
    a: u64,
    b: u64,
) -> Option<(usize, usize, bool)> {
    let (i, j) = (rank(plan, a)?, rank(plan, b)?);
    if i >= 32 || j >= 32 {
        return None;
    }
    let (l, r) = (slots[i].end != 0, slots[j].start != 0);
    let (x, y) = bridge(i, j, n, l, r)?;
    Some((x, y, l || r))
}

/// A unique kernel edge can use the source's end as the target's start.
/// A zero end denotes a predecessor outside the instrumentation budget.
pub fn boundary(inputs: usize, outputs: usize, end: u64) -> u64 {
    if inputs == 1 && outputs == 1 {
        end
    } else {
        0
    }
}

/// The producing slot owns its end, including after failed cleanup.
pub fn owned_start(start: u64, producer: u64) -> u64 {
    if start == producer {
        0
    } else {
        start
    }
}

/// In a finite DAG every path reaches a sink. A unique sink ranks last.
pub fn terminal(sinks: usize, last_end: u64) -> u64 {
    if sinks == 1 {
        last_end
    } else {
        0
    }
}

pub fn capacity(requested: usize) -> usize {
    if requested == 0 || requested > 256 {
        256
    } else {
        requested
    }
}

/// A topological step. Zero is the common root. A positive borrowed stamp
/// orders only the shadow chain. A fresh start must also gate the kernel.
pub fn shadow(
    inputs: usize,
    outputs: usize,
    parent: u64,
    next: u64,
) -> Option<(u64, u64, u64, bool)> {
    if next == 0 || next >= 64 || parent >= next {
        return None;
    }
    if inputs == 0 {
        Some((0, next, next + 1, false))
    } else if inputs == 1 && outputs == 1 && parent != 0 {
        Some((parent, next, next + 1, false))
    } else if next < 63 {
        Some((next, next + 1, next + 2, true))
    } else {
        None
    }
}

wire!(#[derive(Default,Clone,Copy)]
StampRing 40 {head:u64=0,pending:u64=8,submitted:u64=16,drained:u64=24,lost:u64=32});

/// Commit only successful launches. An unready oldest row is lost on wrap.
pub fn transition(mut q: StampRing, submit: bool) -> StampRing {
    if submit {
        if q.submitted == u64::MAX {
            return q;
        }
        q.submitted += 1;
        if q.pending < 64 {
            q.pending += 1;
            return q;
        }
        q.lost = q.lost.saturating_add(1);
    } else {
        if q.pending == 0 {
            return q;
        }
        q.pending -= 1;
        q.drained = q.drained.saturating_add(1);
    }
    q.head = if q.head < 63 { q.head + 1 } else { 0 };
    q
}

pub fn host_stamp(raw: u64, offset: i64) -> u64 {
    if offset < 0 {
        raw.saturating_sub(offset.unsigned_abs())
    } else {
        raw.saturating_add(offset as u64)
    }
}

pub fn decode_slot(raw: &[u64; 64], start: usize, end: usize, offset: i64) -> Option<(u64, u64)> {
    if start >= end || end >= 64 {
        return None;
    }
    let a = host_stamp(raw[start], offset);
    let b = host_stamp(raw[end], offset);
    Some((a, if b < a { a } else { b }))
}
