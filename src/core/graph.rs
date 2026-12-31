//! Topological ranks. Reserve three virtual slots per original node.
//! Keep each original edge and add a dependency between its outer endpoints.
#![forbid(unsafe_code)]
pub const MAX_GRAPH_NODES: usize = 16384;
pub const GRAPH_CAP: usize = 4096;
pub const GRAPH_CHUNK: usize = 64;
pub const GRAPH_CHUNKS: usize = 64;
pub const STAMP_REPLAY_CAP: usize = 256;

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
    if src >= dst || dst >= n || n > MAX_GRAPH_NODES {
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
    if requested == 0 || requested > GRAPH_CAP {
        GRAPH_CAP
    } else {
        requested
    }
}

/// Map a live graph-registry index (`0..GRAPH_CAP`) into `(chunk, offset)`
/// coordinates for lazily `mmap`-backed 64-entry chunks.
pub fn graph_chunk_coords(idx: usize) -> Option<(usize, usize)> {
    if idx >= GRAPH_CAP {
        None
    } else {
        Some((idx / GRAPH_CHUNK, idx % GRAPH_CHUNK))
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
        if q.pending < STAMP_REPLAY_CAP as u64 {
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
    q.head = if q.head < (STAMP_REPLAY_CAP - 1) as u64 {
        q.head + 1
    } else {
        0
    };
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

#[repr(C)]
pub struct GraphCore {
    pub state: Replay,
    pub completion: u64,
    pub stream: u64,
    pub id: u64,
    pub epoch: u64,
    pub ptimer: u64,
    pub pending_time: u64,
    pub reference: u64,
    pub slots: Registry,
    pub nodes: [u64; 32],
    pub from: [u64; 128],
    pub to: [u64; 128],
    pub plan: Plan,
    pub incoming: [u32; 32],
}

pub struct GraphTopology {
    pub n: usize,
    pub m: usize,
    pub outgoing: [usize; 32],
    pub kinds: [i32; 32],
}

pub trait GraphOs {
    fn pid(&self) -> u64;
    fn now(&mut self) -> u64;
    fn query_node_count(&mut self, g: u64) -> Option<usize>;
    fn query_edge_count(&mut self, g: u64) -> Option<usize>;
    fn fill_nodes(&mut self, g: u64, nodes: &mut [u64; 32], n: usize) -> Option<usize>;
    fn fill_edges(
        &mut self,
        g: u64,
        from: &mut [u64; 128],
        to: &mut [u64; 128],
        m: usize,
    ) -> Option<usize>;
    fn node_kind(&mut self, node: u64) -> Option<i32>;
    fn node_params(&mut self, node: u64) -> Option<u64>;
    fn event_create(&mut self) -> Option<u64>;
    fn event_destroy(&mut self, ev: u64) -> i32;
    fn event_record(&mut self, ev: u64, stream: u64) -> i32;
    fn event_query(&mut self, ev: u64) -> i32;
    fn event_elapsed_ns(&mut self, a: u64, b: u64) -> Option<u64>;
    fn add_event_node(&mut self, g: u64, has_dep: bool, dep: u64, ev: u64) -> Option<u64>;
    fn add_dep(&mut self, g: u64, from: u64, to: u64) -> i32;
    fn remove_node(&mut self, node: u64) -> i32;
    fn observe(&mut self, r: crate::ring::Record);
    fn call_instantiate(&mut self) -> (i32, u64);
    fn call_launch(&mut self) -> i32;
    fn call_destroy(&mut self) -> i32;
}

impl GraphCore {
    fn outgoing_counts(&self, n: usize) -> [usize; 32] {
        let mut outgoing = [0usize; 32];
        let mut i = 0usize;
        while i < n && i < 32 {
            let mask = self.incoming[i];
            let mut bit = 0usize;
            while bit < 32 {
                if (mask & (1u32 << bit)) != 0 {
                    outgoing[bit] += 1;
                }
                bit += 1;
            }
            i += 1;
        }
        outgoing
    }

    fn sink_count(top: &GraphTopology) -> usize {
        let mut sinks = 0usize;
        let mut i = 0usize;
        while i < top.n && i < 32 {
            if top.outgoing[i] == 0 {
                sinks += 1;
            }
            i += 1;
        }
        sinks
    }

    pub fn inspect_ops<O: GraphOs>(&mut self, os: &mut O, g: u64) -> Option<GraphTopology> {
        let n = os.query_node_count(g)?;
        if !per_node(n) {
            return None;
        }
        let m = os.query_edge_count(g)?;
        if m > 128 {
            return None;
        }
        let n = os.fill_nodes(g, &mut self.nodes, n)?;
        if !per_node(n) {
            return None;
        }
        let m = os.fill_edges(g, &mut self.from, &mut self.to, m)?;
        if m > 128 {
            return None;
        }
        let mut idx = 0usize;
        while idx < 32 {
            self.incoming[idx] = 0;
            idx += 1;
        }
        let mut e = 0usize;
        let mut ok = true;
        while ok && e < m && e < 128 {
            if !connect(&self.nodes, n, &mut self.incoming, self.from[e], self.to[e]) {
                ok = false;
            }
            e += 1;
        }
        if !ok {
            return None;
        }
        let outgoing = self.outgoing_counts(n);
        let mut kinds = [0i32; 32];
        let mut k = 0usize;
        let mut kinds_ok = true;
        while kinds_ok && k < n && k < 32 {
            if let Some(kind) = os.node_kind(self.nodes[k]) {
                kinds[k] = kind;
            } else {
                kinds_ok = false;
            }
            k += 1;
        }
        if !kinds_ok {
            return None;
        }
        Some(GraphTopology {
            n,
            m,
            outgoing,
            kinds,
        })
    }

    pub fn splice_node_ops<O: GraphOs>(
        &mut self,
        os: &mut O,
        g: u64,
        pos: (usize, usize),
        pair: (usize, usize, usize),
        outgoing: &[usize; 32],
        ends: &mut [u64; 32],
    ) -> Option<()> {
        let (rank, i) = pos;
        let (a, _, z) = pair;
        if i >= 32 || rank >= 32 || a >= 96 || z >= 96 {
            return None;
        }
        let node = self.nodes[i];
        let incoming = self.incoming[i];
        let parent = trailing_zeros_u32(incoming) as usize;
        let out_deg = if parent < 32 { outgoing[parent] } else { 0 };
        let parent_end = if parent < 32 { ends[parent] } else { 0 };
        let shared = boundary(incoming.count_ones() as usize, out_deg, parent_end);
        let function = os.node_params(node)?;
        let start = if shared == 0 {
            os.event_create()?
        } else {
            shared
        };
        let end = match os.event_create() {
            Some(ev) => ev,
            None => {
                self.slots[rank].start = start;
                return None;
            }
        };
        if !register(&mut self.slots[rank], node, function, start, end) {
            self.slots[rank].start = start;
            if start != end {
                self.slots[rank].end = end;
            }
            return None;
        }
        ends[i] = end;
        if shared == 0 {
            let marker = os.add_event_node(g, false, 0, start)?;
            self.plan[a] = marker;
            if os.add_dep(g, marker, node) != 0 {
                return None;
            }
        }
        let end_node = os.add_event_node(g, true, node, end)?;
        self.plan[z] = end_node;
        Some(())
    }

    pub fn splice_edges_ops<O: GraphOs>(
        &mut self,
        os: &mut O,
        g: u64,
        n: usize,
        m: usize,
    ) -> Option<()> {
        if m > 128 {
            return None;
        }
        let mut e = 0usize;
        let mut ok = true;
        while ok && e < m && e < 128 {
            let a = self.from[e];
            let b = self.to[e];
            if let Some((x, y, link)) = splice_edge(&self.plan, &self.slots, n, a, b) {
                if x >= 96 || y >= 96 {
                    ok = false;
                } else {
                    let target = if self.plan[y] == 0 { b } else { self.plan[y] };
                    if link && os.add_dep(g, self.plan[x], target) != 0 {
                        ok = false;
                    }
                }
            } else {
                ok = false;
            }
            e += 1;
        }
        if ok {
            Some(())
        } else {
            None
        }
    }

    pub fn splice_ops<O: GraphOs>(&mut self, os: &mut O, g: u64, budget: usize) -> Option<()> {
        let top = self.inspect_ops(os, g)?;
        if top.n == 0 || top.n > 32 || top.m > 128 {
            return None;
        }
        let mut ends = [0u64; 32];
        let mut done = 0u32;
        let mut used = 0usize;
        let mut rank = 0usize;
        let mut ok = true;
        while ok && rank < top.n && rank < 32 {
            if let Some((i, next, count, pair)) = splice_step(
                &self.incoming[..top.n],
                &top.kinds,
                done,
                rank,
                used,
                budget,
            ) {
                done = next;
                used = count;
                let mid = rank.saturating_mul(3).saturating_add(1);
                if mid >= 96 || i >= 32 {
                    ok = false;
                } else {
                    self.plan[mid] = self.nodes[i];
                    if let Some(p) = pair {
                        if self
                            .splice_node_ops(os, g, (rank, i), p, &top.outgoing, &mut ends)
                            .is_none()
                        {
                            ok = false;
                        }
                    }
                }
            } else {
                ok = false;
            }
            rank += 1;
        }
        if !ok {
            return None;
        }
        self.splice_edges_ops(os, g, top.n, top.m)?;
        let sinks = Self::sink_count(&top);
        let last_idx = top.n.checked_sub(1)?;
        if last_idx >= 32 {
            return None;
        }
        let term = terminal(sinks, self.slots[last_idx].end);
        if used == 0 {
            return None;
        }
        if term == 0 {
            self.completion = os.event_create()?;
        }
        Some(())
    }

    pub fn completion_event_ops(&self) -> u64 {
        if self.completion != 0 {
            return self.completion;
        }
        let mut i = 32usize;
        let mut found = 0u64;
        while found == 0 && i > 0 {
            i -= 1;
            if self.slots[i].end != 0 {
                found = self.slots[i].end;
            }
        }
        found
    }

    pub fn restore_ops<O: GraphOs>(&mut self, os: &mut O) -> bool {
        let mut ok = true;
        let mut i = 96usize;
        while i > 0 {
            i -= 1;
            let v = self.plan[i];
            if i % 3 != 1 && v != 0 && os.remove_node(v) != 0 {
                ok = false;
            } else {
                self.plan[i] = 0;
            }
        }
        ok
    }

    pub fn owns_ops<O: GraphOs>(&self, os: &O, x: u64) -> bool {
        owned(os.pid(), self.state.owner, self.state.exec, x)
    }

    pub fn release_ops<O: GraphOs>(&mut self, os: &mut O) -> i32 {
        if !self.state.reclaim(os.pid()) || !self.restore_ops(os) {
            return -1;
        }
        let mut rc = 0i32;
        let mut i = 32usize;
        while i > 0 {
            i -= 1;
            let mut j = 0usize;
            while j < i && j < 32 {
                let pe = self.slots[j].end;
                self.slots[i].start = owned_start(self.slots[i].start, pe);
                j += 1;
            }
        }
        let mut k = 0usize;
        while k < 32 {
            let (a, b) = take(&mut self.slots[k]);
            if a != 0 && os.event_destroy(a) != 0 {
                self.slots[k].start = a;
                rc = -1;
            }
            if b != 0 && os.event_destroy(b) != 0 {
                self.slots[k].end = b;
                rc = -1;
            }
            k += 1;
        }
        if self.completion != 0 && os.event_destroy(self.completion) != 0 {
            rc = -1;
        } else {
            self.completion = 0;
        }
        if self.reference != 0 && os.event_destroy(self.reference) != 0 {
            rc = -1;
        } else {
            self.reference = 0;
        }
        self.state.release(rc == 0);
        rc
    }

    pub fn instantiate_ops<O: GraphOs>(
        &mut self,
        os: &mut O,
        budget: usize,
        g: u64,
        out_valid: bool,
        err_ok: bool,
        log_ok: bool,
    ) -> i32 {
        if !out_valid || !err_ok || !log_ok {
            return -1;
        }
        let pid = os.pid();
        if budget == 0 || !self.state.claim(pid) {
            let (rc, _) = os.call_instantiate();
            return rc;
        }
        let ok = self.splice_ops(os, g, budget).is_some();
        if !ok {
            let _ = self.release_ops(os);
        }
        let (rc, exec) = os.call_instantiate();
        if ok {
            let _ = self.restore_ops(os);
            if rc != 0 || !self.state.instantiate(exec) {
                let _ = self.release_ops(os);
            }
        }
        rc
    }

    pub fn poll_ops<O: GraphOs>(&mut self, os: &mut O) -> i32 {
        if !self.owns_ops(os, self.state.exec) || self.state.pending == 0 {
            return 0;
        }
        let ev = self.completion_event_ops();
        let rc = self.state.complete(os.event_query(ev));
        if rc != 1 {
            return rc;
        }
        let mut last: Option<(u64, u64)> = None;
        let mut i = 0usize;
        while i < 32 {
            let x = self.slots[i];
            if x.start != 0 {
                let prev_time = match last {
                    Some((ev_id, t)) if ev_id == x.start => Some(t),
                    _ => None,
                };
                last = None;
                let time = match prev_time {
                    Some(t) => Some(t),
                    None => {
                        if self.epoch == 0 {
                            match os.event_elapsed_ns(self.reference, x.start) {
                                Some(v) => self.pending_time.checked_add(v),
                                None => None,
                            }
                        } else {
                            match os.event_elapsed_ns(self.epoch, x.start) {
                                Some(v) => self.ptimer.checked_add(v),
                                None => None,
                            }
                        }
                    }
                };
                let dur = os.event_elapsed_ns(x.start, x.end);
                match (time, dur) {
                    (Some(t), Some(a)) => {
                        if let Some(end_t) = t.checked_add(a) {
                            last = Some((x.end, end_t));
                        }
                        os.observe(x.record(t, a, self.stream, self.id, self.epoch));
                    }
                    _ => {
                        self.state.lost = self.state.lost.saturating_add(1);
                    }
                }
            }
            i += 1;
        }
        1
    }

    pub fn launch_ops<O: GraphOs>(&mut self, os: &mut O, id: u64, x: u64, stream: u64) -> i32 {
        let tracked = self.owns_ops(os, x);
        let mut armed = false;
        if tracked {
            if self.state.pending != 0 {
                let _ = self.poll_ops(os);
                self.state.discard();
            }
            armed = self.epoch != 0;
            if !armed {
                let has_ref = if self.reference != 0 {
                    true
                } else if let Some(ev) = os.event_create() {
                    self.reference = ev;
                    true
                } else {
                    false
                };
                if has_ref {
                    self.pending_time = os.now();
                    armed = os.event_record(self.reference, stream) == 0;
                }
            }
        }
        let rc = os.call_launch();
        if tracked && rc == 0 {
            self.id = id;
            self.stream = stream;
            if !armed {
                self.state.launch(false);
            } else if self.completion == 0 || os.event_record(self.completion, stream) == 0 {
                self.state.launch(true);
            } else {
                self.state.launch(false);
            }
        }
        rc
    }

    pub fn destroy_ops<O: GraphOs>(&mut self, os: &mut O, x: u64) -> i32 {
        let tracked = self.owns_ops(os, x);
        if tracked {
            let _ = self.poll_ops(os);
        }
        let rc = os.call_destroy();
        if tracked && rc == 0 {
            self.state.destroy(true);
            let _ = self.release_ops(os);
        }
        rc
    }

    pub fn plan_stamp_step_ops<O: GraphOs>(
        &mut self,
        os: &mut O,
        rank: usize,
        i: usize,
        outgoing: &[usize; 32],
        ends: &mut [u64; 32],
        next: u64,
    ) -> Option<u64> {
        if rank >= 32 || i >= 32 {
            return None;
        }
        let deps = self.incoming[i];
        let parent = trailing_zeros_u32(deps) as usize;
        let out_deg = if parent < 32 { outgoing[parent] } else { 0 };
        let parent_end = if parent < 32 { ends[parent] } else { 0 };
        let (start, end, total, gate) =
            shadow(deps.count_ones() as usize, out_deg, parent_end, next)?;
        let plan_idx = (end as usize).checked_sub(1)?;
        if plan_idx >= 96 {
            return None;
        }
        let node = self.nodes[i];
        let function = os.node_params(node)?;
        self.slots[rank] = Slot {
            node,
            function,
            start,
            end,
        };
        ends[i] = end;
        self.plan[plan_idx] = if gate { deps as u64 } else { 0 };
        Some(total)
    }

    pub fn plan_stamps_ops<O: GraphOs>(
        &mut self,
        os: &mut O,
        source: u64,
        budget: usize,
    ) -> Option<usize> {
        let topology = self.inspect_ops(os, source)?;
        let n = topology.n;
        if n == 0 || n > 32 || n > budget {
            return None;
        }
        let mut all_kernels = true;
        let mut k = 0usize;
        while all_kernels && k < n && k < 32 {
            if topology.kinds[k] != 0 {
                all_kernels = false;
            }
            k += 1;
        }
        if !all_kernels {
            return None;
        }
        let mut ends = [0u64; 32];
        let mut next = 1u64;
        let mut done = 0u32;
        let mut rank = 0usize;
        let mut ok = true;
        while ok && rank < n && rank < 32 {
            if let Some((i, mask)) = advance(&self.incoming[..n], done) {
                done = mask;
                if let Some(total) =
                    self.plan_stamp_step_ops(os, rank, i, &topology.outgoing, &mut ends, next)
                {
                    next = total;
                } else {
                    ok = false;
                }
            } else {
                ok = false;
            }
            rank += 1;
        }
        if ok {
            Some(next as usize)
        } else {
            None
        }
    }
}

fn trailing_zeros_u32(mut x: u32) -> u32 {
    if x == 0 {
        return 32;
    }
    let mut n = 0u32;
    while n < 32 && (x & 1) == 0 {
        x >>= 1;
        n += 1;
    }
    n
}

/// Hash-table starting slot for a graph node handle inside the `2 * MAX_GRAPH_NODES`
/// open-addressing index table (always `< 2 * MAX_GRAPH_NODES`).
pub fn dyn_bucket_start(handle: u64) -> usize {
    let h = handle ^ (handle >> 8) ^ (handle >> 17);
    (h as usize) & (2 * MAX_GRAPH_NODES - 1)
}

/// Map CUDA `CUmemorytype` source/destination kinds to CUPTI memcpy direction codes
/// (`1` = HtoD, `2` = DtoH, `9` = HtoH, `8` = DtoD/unified).
pub fn dyn_memcpy_dir(src_type: u32, dst_type: u32) -> u32 {
    if src_type == 1 && dst_type == 2 {
        1
    } else if src_type == 2 && dst_type == 1 {
        2
    } else if src_type == 1 && dst_type == 1 {
        9
    } else {
        8
    }
}

/// Classify a CUDA Graph node type into dynamic-stamp work kind
/// (`1` = kernel, `2` = memcpy, `3` = memset, `4` = child graph, `0` = untimed).
pub fn dyn_node_kind(ty: i32, has_mc: bool, has_ms: bool) -> u8 {
    if ty == 0 {
        1
    } else if ty == 1 && has_mc {
        2
    } else if ty == 2 && has_ms {
        3
    } else if ty == 4 {
        4
    } else {
        0
    }
}

/// Whether a timed dynamic-graph work node should emit under the launch activity mask.
pub fn dyn_kind_enabled(work_kind: u32, launch_kind: u32, mask: u64) -> bool {
    if work_kind == 1 {
        (mask & ((1u64 << 1) | (1u64 << 22))) != 0
    } else if work_kind == 2 {
        (mask & (1u64 << 2)) != 0
    } else {
        launch_kind != 0
    }
}

/// Saturating byte count for a 3D memcpy graph node (treating zero height/depth as 1).
pub fn dyn_memcpy_bytes(width_in_bytes: u64, height: u64, depth: u64) -> u64 {
    let h = if height == 0 { 1 } else { height };
    let d = if depth == 0 { 1 } else { depth };
    let row = crate::activity::sat_mul_u64(width_in_bytes, h);
    crate::activity::sat_mul_u64(row, d)
}

/// Saturating byte count for a 2D memset graph node (treating zero height as 1).
pub fn dyn_memset_bytes(elem_size: u32, width: u64, height: u64) -> u64 {
    let h = if height == 0 { 1 } else { height };
    let row = crate::activity::sat_mul_u64(elem_size as u64, width);
    crate::activity::sat_mul_u64(row, h)
}

/// Compute host-to-GPU midpoint calibration offset from a synchronous probe.
pub fn dyn_probe_offset(t0: u64, t1: u64, gpu: u64) -> Option<i64> {
    let max_i64 = i64::MAX as u64;
    if gpu == 0 || t1 < t0 || t1 > max_i64 || gpu > max_i64 {
        return None;
    }
    let anchor = t0 + (t1 - t0) / 2;
    Some((anchor as i64) - (gpu as i64))
}

/// Resolve a dynamic-graph raw GPU timestamp pair with signed calibration offset,
/// clamping reversed intervals and rejecting overflow or non-positive host times.
pub fn dyn_resolve_timestamps(s_raw: u64, e_raw: u64, offset: i64) -> Option<(u64, u64)> {
    let max_i64 = i64::MAX as u64;
    if s_raw == 0 || e_raw == 0 || s_raw > max_i64 || e_raw > max_i64 {
        return None;
    }
    let e = if e_raw < s_raw { s_raw } else { e_raw };
    let si = s_raw as i64;
    let ei = e as i64;
    if offset >= 0 {
        if ei > i64::MAX - offset {
            return None;
        }
        Some(((si + offset) as u64, (ei + offset) as u64))
    } else {
        if offset == i64::MIN || si <= -offset {
            return None;
        }
        Some(((si + offset) as u64, (ei + offset) as u64))
    }
}

/// Validate assigned dynamic-graph timestamp row width (`1..=2 * MAX_GRAPH_NODES + 1`).
pub fn dyn_row_slots_valid(next_slot: u32) -> bool {
    next_slot > 0 && next_slot <= (2 * MAX_GRAPH_NODES + 1) as u32
}

pub const CAPTURE_CAP: usize = 4 * MAX_GRAPH_NODES;

/// Advance an ASCII decimal parse for `RUPTI_GRAPH_NODE_BUDGET`, clamping at
/// `MAX_GRAPH_NODES` and rejecting any non-ASCII-digit byte.
#[allow(clippy::manual_range_contains)]
pub fn parse_budget_step(acc: u32, byte: u8) -> Option<u32> {
    if byte < b'0' || byte > b'9' {
        return None;
    }
    let digit = (byte - b'0') as u32;
    let cap = MAX_GRAPH_NODES as u32;
    if acc >= cap {
        Some(cap)
    } else {
        let next = acc * 10 + digit;
        if next > cap {
            Some(cap)
        } else {
            Some(next)
        }
    }
}

/// Checked byte size for a graph's dynamic metadata allocation (`count` `Work` entries
/// plus two parallel `u64` handle arrays), rejecting zero or over-budget counts.
pub fn graph_storage_bytes(count: usize, work_size: usize) -> Option<usize> {
    if count == 0 || count > MAX_GRAPH_NODES || work_size == 0 || work_size > 4096 {
        return None;
    }
    Some(count * (work_size + 16))
}

/// Open-addressing hash bucket start for a captured graph node (`< CAPTURE_CAP = 16384`).
pub fn capture_bucket_start(node: u64) -> usize {
    let h = node ^ (node >> 9);
    (h as usize) & (CAPTURE_CAP - 1)
}

/// Split a contiguous circular stamp-buffer DtoH copy starting at `head`
/// (`< STAMP_REPLAY_CAP`) into `(first, second)` contiguous wrap segments.
pub fn ptx_drain_split(head: usize, count: usize) -> Option<(usize, usize)> {
    if head >= STAMP_REPLAY_CAP || count == 0 || count > STAMP_REPLAY_CAP {
        return None;
    }
    let tail = STAMP_REPLAY_CAP - head;
    let first = if count < tail { count } else { tail };
    let second = count - first;
    Some((first, second))
}

/// Next active event bank index in `0..banks`, rejecting invalid bank state.
#[allow(clippy::manual_range_contains)]
pub fn bank_next(active: usize, banks: usize) -> Option<usize> {
    if banks < 2 || banks > 8 || active >= banks {
        return None;
    }
    let next = active + 1;
    if next == banks {
        Some(0)
    } else {
        Some(next)
    }
}

/// Track whether fixed-stamp slots still form a strict `0 -> 1 -> ... -> count` chain.
pub fn ptx_is_linear_step(linear: bool, start: u64, end: u64, index: u32) -> bool {
    let idx = index as u64;
    linear && start == idx && end == idx + 1
}

/// Map a CUDA graph node type for QMD metadata enumeration (`0` -> kernel `10`,
/// `1` -> memcpy `1`, `2` -> memset `2`, otherwise `0` = non-leaf / skipped).
pub fn graph_describe_kind(ty: i32) -> u32 {
    if ty == 0 {
        10
    } else if ty == 1 {
        1
    } else if ty == 2 {
        2
    } else {
        0
    }
}

/// Locate the contiguous `[first, end)` slice of leaf entries belonging to child-graph
/// `container` within `originals[..count]`.
pub fn graph_child_range(
    originals: &[u64],
    count: usize,
    container: u64,
) -> Option<(usize, usize)> {
    if count > originals.len() || count > MAX_GRAPH_NODES {
        return None;
    }
    let mut first = 0usize;
    while first < count && originals[first] != container {
        first += 1;
    }
    if first == count {
        return None;
    }
    let mut end = first;
    while end < count && originals[end] == container {
        end += 1;
    }
    Some((first, end))
}

/// Write a bounded non-negative decimal integer (`0..=MAX_GRAPH_NODES`) into `out`
/// starting at `pos` (`pos <= 70`), returning the updated cursor position.
pub fn write_small_dec(val: usize, out: &mut [u8; 80], mut pos: usize) -> usize {
    if val > MAX_GRAPH_NODES || pos > 70 {
        return pos;
    }
    if val >= 10000 {
        out[pos] = b'0' + (val / 10000) as u8;
        pos += 1;
    }
    if val >= 1000 {
        out[pos] = b'0' + ((val / 1000) % 10) as u8;
        pos += 1;
    }
    if val >= 100 {
        out[pos] = b'0' + ((val / 100) % 10) as u8;
        pos += 1;
    }
    if val >= 10 {
        out[pos] = b'0' + ((val / 10) % 10) as u8;
        pos += 1;
    }
    out[pos] = b'0' + (val % 10) as u8;
    pos + 1
}

/// Copy `src` into `out[pos..pos + src.len()]` when it fits with room for a trailing NUL.
pub fn copy_label_bytes(src: &[u8], out: &mut [u8; 80], pos: usize) -> usize {
    if pos >= 80 || src.len() >= 80 - pos {
        return pos;
    }
    let mut i = 0usize;
    while i < src.len() {
        out[pos + i] = src[i];
        i += 1;
    }
    pos + src.len()
}

/// Format a NUL-terminated `<graph:{sources}_nodes,{kernels}_kernels>` label into `out`,
/// returning the string length (excluding the trailing NUL) or `0` if out of bounds.
pub fn format_graph_label(sources: usize, kernels: usize, out: &mut [u8; 80]) -> usize {
    if sources > MAX_GRAPH_NODES || kernels > MAX_GRAPH_NODES {
        out[0] = 0;
        return 0;
    }
    let pos = copy_label_bytes(b"<graph:", out, 0);
    let pos = write_small_dec(sources, out, pos);
    let pos = copy_label_bytes(b"_nodes,", out, pos);
    let pos = write_small_dec(kernels, out, pos);
    let pos = copy_label_bytes(b"_kernels>", out, pos);
    out[pos] = 0;
    pos
}
