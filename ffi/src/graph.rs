extern "C" {
    fn getpid() -> i32;
}
fn graph_pid() -> u64 {
    unsafe { getpid() as u64 }
}
use super::{
    common::{valid, Callbacks},
    rupti_observe, SavedErrno,
};
use rupti_core::graph;
type H = *mut u8;
type Instantiate = unsafe extern "C" fn(*mut H, H, *mut H, H, usize) -> i32;
#[repr(C)]
pub struct Graph {
    cb: Callbacks,
    nodes_fn: extern "C" fn(u64, *mut u64, *mut usize) -> i32,
    kind: extern "C" fn(u64, *mut i32) -> i32,
    pub(crate) params: extern "C" fn(u64, *mut u64) -> i32,
    edges: extern "C" fn(u64, *mut u64, *mut u64, *mut usize) -> i32,
    event: extern "C" fn(*mut u64, u64, *const u64, usize, u64) -> i32,
    depend: extern "C" fn(u64, *const u64, *const u64, usize) -> i32,
    remove: extern "C" fn(u64) -> i32,
    state: graph::Replay,
    completion: u64,
    stream: u64,
    id: u64,
    epoch: u64,
    ptimer: u64,
    pending_time: u64,
    reference: u64,
    pub(crate) slots: graph::Registry,
    pub(crate) nodes: [u64; 32],
    from: [u64; 128],
    to: [u64; 128],
    pub(crate) plan: graph::Plan,
    pub(crate) incoming: [u32; 32],
}
macro_rules! state {
    ($s:ident $(, $f:ident)?) => {
        if !valid($s, 1)
            || (0..13).any(|i| unsafe { $s.cast::<usize>().add(i).read() } == 0)
        {
            return -1;
        }
        $(let Some($f) = $f else { return -1; };)?
        let $s = unsafe { &mut *$s };
    };
}
pub(crate) struct Topology {
    pub n: usize,
    pub m: usize,
    pub outgoing: [usize; 32],
    pub kinds: [i32; 32],
}
impl Graph {
    pub(crate) fn inspect(&mut self, g: u64) -> Option<Topology> {
        let (mut n, mut m) = (0, 0);
        let edges = self.edges;
        if (self.nodes_fn)(g, core::ptr::null_mut(), &mut n) != 0
            || !graph::per_node(n)
            || edges(g, core::ptr::null_mut(), core::ptr::null_mut(), &mut m) != 0
            || m > 128
        {
            return None;
        }
        if (self.nodes_fn)(g, self.nodes.as_mut_ptr(), &mut n) != 0
            || edges(g, self.from.as_mut_ptr(), self.to.as_mut_ptr(), &mut m) != 0
        {
            return None;
        }
        self.incoming.fill(0);
        for (&a, &b) in self.from.get(..m)?.iter().zip(&self.to) {
            if !graph::connect(&self.nodes, n, &mut self.incoming, a, b) {
                return None;
            }
        }
        let mut outgoing = [0usize; 32];
        for mask in self.incoming.get(..n)? {
            for (index, degree) in outgoing.iter_mut().enumerate() {
                *degree += usize::from(mask & (1 << index) != 0);
            }
        }
        let mut kinds = [0; 32];
        for (&node, kind) in self.nodes.get(..n)?.iter().zip(&mut kinds) {
            if (self.kind)(node, kind) != 0 {
                return None;
            }
        }
        Some(Topology {
            n,
            m,
            outgoing,
            kinds,
        })
    }
    fn splice_node(
        &mut self,
        g: u64,
        rank: usize,
        i: usize,
        pair: (usize, usize, usize),
        outgoing: &[usize; 32],
        ends: &mut [u64; 32],
    ) -> Option<()> {
        let (a, _, z) = pair;
        let node = *self.nodes.get(i)?;
        let incoming = *self.incoming.get(i)?;
        let parent = incoming.trailing_zeros() as usize;
        let shared = graph::boundary(
            incoming.count_ones() as usize,
            outgoing.get(parent).copied().unwrap_or(0),
            ends.get(parent).copied().unwrap_or(0),
        );
        let s = self.slots.get_mut(rank)?;
        let (mut function, mut start, mut end) = (0, shared, 0);
        if (self.params)(node, &mut function) != 0
            || (start == 0 && (self.cb.create)(&mut start) != 0)
        {
            return None;
        }
        if (self.cb.create)(&mut end) != 0 || !graph::register(s, node, function, start, end) {
            s.start = start;
            if start != end {
                s.end = end;
            }
            return None;
        }
        *ends.get_mut(i)? = end;
        if shared == 0 {
            let marker = self.plan.get_mut(a)?;
            if (self.event)(marker, g, core::ptr::null(), 0, start) != 0
                || (self.depend)(g, marker, &node, 1) != 0
            {
                return None;
            }
        }
        if (self.event)(self.plan.get_mut(z)?, g, &node, 1, end) != 0 {
            return None;
        }
        Some(())
    }
    fn splice_edges(&mut self, g: u64, n: usize, m: usize) -> Option<()> {
        for (&a, &b) in self.from.get(..m)?.iter().zip(&self.to) {
            let (x, y, link) = graph::splice_edge(&self.plan, &self.slots, n, a, b)?;
            // A borrowed start has no marker. Link the producer directly to the kernel.
            let target = if *self.plan.get(y)? == 0 {
                b
            } else {
                *self.plan.get(y)?
            };
            if link && (self.depend)(g, self.plan.get(x)?, &target, 1) != 0 {
                return None;
            }
        }
        Some(())
    }
    fn splice(&mut self, g: u64, budget: usize) -> Option<()> {
        let Topology {
            n,
            m,
            outgoing,
            kinds,
        } = self.inspect(g)?;
        let mut ends = [0; 32];
        let (mut done, mut used) = (0, 0);
        for rank in 0..n {
            let (i, next, count, pair) =
                graph::splice_step(self.incoming.get(..n)?, &kinds, done, rank, used, budget)?;
            (done, used) = (next, count);
            *self.plan.get_mut(3 * rank + 1)? = *self.nodes.get(i)?;
            if let Some(pair) = pair {
                self.splice_node(g, rank, i, pair, &outgoing, &mut ends)?;
            }
        }
        self.splice_edges(g, n, m)?;
        let sinks = outgoing.get(..n)?.iter().filter(|&&d| d == 0).count();
        let terminal = graph::terminal(sinks, self.slots.get(n.checked_sub(1)?)?.end);
        if used == 0 || (terminal == 0 && (self.cb.create)(&mut self.completion) != 0) {
            return None;
        }
        Some(())
    }
    fn completion_event(&self) -> u64 {
        if self.completion != 0 {
            return self.completion;
        }
        self.slots
            .iter()
            .rev()
            .find(|s| s.end != 0)
            .map_or(0, |s| s.end)
    }
    fn restore(&mut self) -> bool {
        let mut ok = true;
        for (i, v) in self.plan.iter_mut().enumerate().rev() {
            if i % 3 != 1 && *v != 0 && (self.remove)(*v) != 0 {
                ok = false;
            } else {
                *v = 0;
            }
        }
        ok
    }
    fn owns(&self, x: H) -> bool {
        graph::owned(graph_pid(), self.state.owner, self.state.exec, x as u64)
    }
}
#[no_mangle]
pub unsafe extern "C" fn rupti_graph_release(s: *mut Graph) -> i32 {
    state!(s);
    let _e = SavedErrno::new();
    if !s.state.reclaim(graph_pid()) || !s.restore() {
        return -1;
    }
    let mut rc = 0;
    // Clear all aliases before the first destruction, including failed splices.
    // A retry can then see only the handles that failed to be destroyed.
    for i in (0..s.slots.len()).rev() {
        let (parents, tail) = s.slots.split_at_mut(i);
        let Some(slot) = tail.first_mut() else {
            continue;
        };
        for parent in parents {
            slot.start = graph::owned_start(slot.start, parent.end);
        }
    }
    for slot in &mut s.slots {
        let (a, b) = graph::take(slot);
        if a != 0 && (s.cb.destroy)(a) != 0 {
            slot.start = a;
            rc = -1;
        }
        if b != 0 && (s.cb.destroy)(b) != 0 {
            slot.end = b;
            rc = -1;
        }
    }
    if s.completion != 0 && (s.cb.destroy)(s.completion) != 0 {
        rc = -1;
    } else {
        s.completion = 0;
    }
    if s.reference != 0 && (s.cb.destroy)(s.reference) != 0 {
        rc = -1;
    } else {
        s.reference = 0;
    }
    s.state.release(rc == 0);
    rc
}
#[no_mangle]
pub unsafe extern "C" fn rupti_graph_instantiate(
    s: *mut Graph,
    budget: usize,
    f: Option<Instantiate>,
    out: *mut H,
    g: H,
    err: *mut H,
    log: H,
    len: usize,
) -> i32 {
    state!(s, f);
    if !valid(out, 1) || (!err.is_null() && !valid(err, 1)) || (len != 0 && !valid(log, len)) {
        return -1;
    }
    let pid = graph_pid();
    if budget == 0 || !s.state.claim(pid) {
        return unsafe { f(out, g, err, log, len) };
    }
    let saved = SavedErrno::new();
    let ok = s.splice(g as u64, budget).is_some();
    if !ok {
        unsafe { rupti_graph_release(s) };
    }
    drop(saved);
    let rc = unsafe { f(out, g, err, log, len) };
    let _e = SavedErrno::new();
    if ok {
        s.restore();
        if rc != 0 || !s.state.instantiate(unsafe { *out } as u64) {
            unsafe { rupti_graph_release(s) };
        }
    }
    rc
}
#[no_mangle]
pub unsafe extern "C" fn rupti_graph_poll(s: *mut Graph) -> i32 {
    state!(s);
    let _e = SavedErrno::new();
    if !s.owns(s.state.exec as H) || s.state.pending == 0 {
        return 0;
    }
    let rc = s.state.complete((s.cb.query)(s.completion_event()));
    if rc != 1 {
        return rc;
    }
    let elapsed = |a, b| {
        let mut ms = 0.0;
        if (s.cb.elapsed)(&mut ms, a, b) == 0 && ms.is_finite() && ms >= 0.0 {
            Some((ms as f64 * 1e6) as u64)
        } else {
            None
        }
    };
    let mut last = None;
    for x in &s.slots {
        if x.start == 0 {
            continue;
        }
        let previous = last.take().filter(|&(event, _)| event == x.start);
        let time = if let Some((_, time)) = previous {
            Some(time)
        } else if s.epoch == 0 {
            elapsed(s.reference, x.start).and_then(|v| s.pending_time.checked_add(v))
        } else {
            elapsed(s.epoch, x.start).and_then(|v| s.ptimer.checked_add(v))
        };
        if let (Some(time), Some(a)) = (time, elapsed(x.start, x.end)) {
            last = time.checked_add(a).map(|end| (x.end, end));
            rupti_observe(x.record(time, a, s.stream, s.id, s.epoch));
        } else {
            s.state.lost = s.state.lost.saturating_add(1);
        }
    }
    1
}
#[no_mangle]
pub unsafe extern "C" fn rupti_graph_launch(
    s: *mut Graph,
    id: u64,
    f: Option<unsafe extern "C" fn(H, H) -> i32>,
    x: H,
    stream: H,
) -> i32 {
    state!(s, f);
    let tracked = s.owns(x);
    let mut armed = false;
    if tracked {
        let _e = SavedErrno::new();
        if s.state.pending != 0 {
            unsafe { rupti_graph_poll(s) };
            s.state.discard();
        }
        armed = s.epoch != 0;
        if !armed && (s.reference != 0 || (s.cb.create)(&mut s.reference) == 0) {
            s.pending_time = (s.cb.now)();
            armed = (s.cb.record)(s.reference, stream as u64) == 0;
        }
    }
    let rc = unsafe { f(x, stream) };
    let _e = SavedErrno::new();
    if tracked && rc == 0 {
        s.id = id;
        s.stream = stream as u64;
        s.state
            .launch(armed && (s.completion == 0 || (s.cb.record)(s.completion, s.stream) == 0));
    }
    rc
}
#[no_mangle]
pub unsafe extern "C" fn rupti_graph_destroy(
    s: *mut Graph,
    f: Option<unsafe extern "C" fn(H) -> i32>,
    x: H,
) -> i32 {
    state!(s, f);
    let tracked = s.owns(x);
    if tracked {
        unsafe { rupti_graph_poll(s) };
    }
    let rc = unsafe { f(x) };
    if tracked && rc == 0 {
        s.state.destroy(true);
        unsafe { rupti_graph_release(s) };
    }
    rc
}
