use super::{adapters::rupti_cuGraphLaunch, rupti_observe, Acquire, Callbacks, Record, SavedErrno, PID};
use rupti_core::graph;
type H = *mut u8;
type Instantiate = unsafe extern "C" fn(*mut H, H, *mut H, H, usize) -> i32;
#[repr(C)]
pub struct Graph {
    cb: Callbacks,
    nodes_fn: extern "C" fn(u64, *mut u64, *mut usize) -> i32,
    kind: extern "C" fn(u64, *mut i32) -> i32,
    params: extern "C" fn(u64, *mut u64) -> i32,
    edges: extern "C" fn(u64, *mut u64, *mut u64, *mut usize) -> i32,
    event: extern "C" fn(*mut u64, u64, *const u64, usize, u64) -> i32,
    depend: extern "C" fn(u64, *const u64, *const u64, usize) -> i32,
    remove: extern "C" fn(u64) -> i32,
    owner: u64,
    exec: u64,
    completion: u64,
    stream: u64,
    id: u64,
    pending: u64,
    lost: u64,
    epoch: u64,
    ptimer: u64,
    pending_time: u64,
    reference: u64,
    slots: graph::Registry,
    nodes: [u64; 32],
    from: [u64; 128],
    to: [u64; 128],
    plan: [u64; 96],
    incoming: [u32; 32],
}
impl Graph {
    fn splice(&mut self, g: u64, budget: usize) -> Option<()> {
        let (mut n, mut m) = (0, 0);
        let edges = self.edges;
        if (self.nodes_fn)(g, core::ptr::null_mut(), &mut n) != 0
            || n == 0
            || n > 32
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
        let nodes = self.nodes.get(..n)?;
        let incoming = self.incoming.get_mut(..n)?;
        incoming.fill(0);
        for (&a, &b) in self.from.get(..m)?.iter().zip(&self.to) {
            let i = nodes.iter().position(|v| *v == a)?;
            let j = nodes.iter().position(|v| *v == b)?;
            *incoming.get_mut(j)? |= 1u32.checked_shl(i as u32)?;
        }
        let (mut done, mut used) = (0, 0);
        for rank in 0..n {
            let i = graph::ready(incoming, done)?;
            done |= 1u32.checked_shl(i as u32)?;
            let node = *nodes.get(i)?;
            *self.plan.get_mut(3 * rank + 1)? = node;
            let mut kind = 0;
            if (self.kind)(node, &mut kind) != 0 {
                return None;
            }
            if kind != 0 || used >= budget {
                continue;
            }
            let (a, _, z) = graph::bracket(rank, n, used, budget)?;
            let s = self.slots.get_mut(rank)?;
            let (mut function, mut a_ev, mut z_ev) = (0, 0, 0);
            if (self.params)(node, &mut function) != 0 || (self.cb.create)(&mut a_ev) != 0 {
                return None;
            }
            if (self.cb.create)(&mut z_ev) != 0 || !graph::register(s, node, function, a_ev, z_ev) {
                s.start = a_ev;
                if a_ev != z_ev {
                    s.end = z_ev;
                }
                return None;
            }
            let start = self.plan.get_mut(a)?;
            if (self.event)(start, g, core::ptr::null(), 0, s.start) != 0
                || (self.depend)(g, start, &node, 1) != 0
                || (self.event)(self.plan.get_mut(z)?, g, &node, 1, s.end) != 0
            {
                return None;
            }
            used += 1;
        }
        for (&a, &b) in self.from.get(..m)?.iter().zip(&self.to) {
            let rank = |x| self.plan.as_chunks::<3>().0.iter().position(|c| c[1] == x);
            let (i, j) = (rank(a)?, rank(b)?);
            let (l, r) = (self.slots.get(i)?.end != 0, self.slots.get(j)?.start != 0);
            let (x, y) = graph::bridge(i, j, n, l, r)?;
            if (l || r) && (self.depend)(g, self.plan.get(x)?, self.plan.get(y)?, 1) != 0 {
                return None;
            }
        }
        if used == 0
            || (self.epoch == 0 && (self.cb.create)(&mut self.reference) != 0)
            || (self.cb.create)(&mut self.completion) != 0
        {
            None
        } else {
            Some(())
        }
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
        graph::owned(PID.load(Acquire), self.owner, self.exec, x as u64)
    }
}
#[no_mangle]
pub unsafe extern "C" fn rupti_graph_release(s: &mut Graph) -> i32 {
    let _e = SavedErrno::new();
    if s.owner != PID.load(Acquire) || s.exec != 0 || !s.restore() {
        return -1;
    }
    let mut rc = 0;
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
    s.pending = 0;
    if rc == 0 {
        s.owner = 0;
    }
    rc
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuGraphInstantiate(
    s: &mut Graph,
    budget: usize,
    f: Instantiate,
    out: *mut H,
    g: H,
    err: *mut H,
    log: H,
    len: usize,
) -> i32 {
    let pid = PID.load(Acquire);
    if pid == 0 || s.owner != 0 || budget == 0 || out.is_null() {
        return f(out, g, err, log, len);
    }
    s.owner = pid;
    let saved = SavedErrno::new();
    let ok = s.splice(g as u64, budget).is_some();
    if !ok {
        rupti_graph_release(s);
    }
    drop(saved);
    let rc = f(out, g, err, log, len);
    let _e = SavedErrno::new();
    if ok {
        s.restore();
        if rc == 0 {
            s.exec = *out as u64;
        } else {
            rupti_graph_release(s);
        }
    }
    rc
}
#[no_mangle]
pub unsafe extern "C" fn rupti_graph_poll(s: &mut Graph) -> i32 {
    let _e = SavedErrno::new();
    if !s.owns(s.exec as H) || s.pending == 0 {
        return 0;
    }
    let rc = (s.cb.query)(s.completion);
    if rc == 600 {
        return 0;
    }
    s.pending = 0;
    if rc != 0 {
        s.lost = s.lost.saturating_add(1);
        return -1;
    }
    let elapsed = |a, b| {
        let mut ms = 0.0;
        if (s.cb.elapsed)(&mut ms, a, b) == 0 && ms.is_finite() && ms >= 0.0 {
            Some((ms as f64 * 1e6) as u64)
        } else {
            None
        }
    };
    for x in &s.slots {
        if x.start == 0 {
            continue;
        }
        let time = if s.epoch == 0 {
            elapsed(s.reference, x.start).and_then(|v| s.pending_time.checked_add(v))
        } else {
            elapsed(s.epoch, x.start).and_then(|v| s.ptimer.checked_add(v))
        };
        if let (Some(time), Some(a)) = (time, elapsed(x.start, x.end)) {
            rupti_observe(Record {
                kind: 9,
                time,
                object: x.node,
                stream: s.stream,
                a,
                b: s.id,
                c: x.function,
                d: s.epoch,
            });
        } else {
            s.lost = s.lost.saturating_add(1);
        }
    }
    1
}
#[no_mangle]
pub unsafe extern "C" fn rupti_graph_launch(
    s: &mut Graph,
    id: u64,
    f: unsafe extern "C" fn(H, H) -> i32,
    x: H,
    stream: H,
) -> i32 {
    let tracked = s.owns(x);
    let mut armed = false;
    if tracked {
        let _e = SavedErrno::new();
        rupti_graph_poll(s);
        if s.pending != 0 {
            s.lost = s.lost.saturating_add(1);
            s.pending = 0;
        }
        s.pending_time = (s.cb.now)();
        armed = s.epoch != 0 || (s.cb.record)(s.reference, stream as u64) == 0;
    }
    let rc = rupti_cuGraphLaunch(f, x, stream);
    let _e = SavedErrno::new();
    if tracked && rc == 0 {
        s.id = id;
        s.stream = stream as u64;
        s.pending = (armed && (s.cb.record)(s.completion, s.stream) == 0) as u64;
        if s.pending == 0 {
            s.lost = s.lost.saturating_add(1);
        }
    }
    rc
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuGraphExecDestroy(
    s: &mut Graph,
    f: unsafe extern "C" fn(H) -> i32,
    x: H,
) -> i32 {
    let tracked = s.owns(x);
    if tracked {
        rupti_graph_poll(s);
    }
    let rc = f(x);
    if tracked && rc == 0 {
        s.exec = 0;
        rupti_graph_release(s);
    }
    rc
}
