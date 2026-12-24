extern "C" {
    fn getpid() -> i32;
}
use super::ring::Record;
use super::{
    common::{valid, Callbacks},
    rupti_observe, SavedErrno,
};
use crate::graph::{GraphCore, GraphOs};
pub(crate) type H = *mut u8;
pub(crate) type Instantiate = unsafe extern "C" fn(*mut H, H, *mut H, H, usize) -> i32;
pub(crate) type Launch = unsafe extern "C" fn(H, H) -> i32;
pub(crate) type Destroy = unsafe extern "C" fn(H) -> i32;

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct GraphApi {
    cb: Callbacks,
    nodes_fn: extern "C" fn(u64, *mut u64, *mut usize) -> i32,
    kind: extern "C" fn(u64, *mut i32) -> i32,
    params: extern "C" fn(u64, *mut u64) -> i32,
    edges: extern "C" fn(u64, *mut u64, *mut u64, *mut usize) -> i32,
    event: extern "C" fn(*mut u64, u64, *const u64, usize, u64) -> i32,
    depend: extern "C" fn(u64, *const u64, *const u64, usize) -> i32,
    remove: extern "C" fn(u64) -> i32,
}

#[repr(C)]
pub struct Graph {
    api: GraphApi,
    core: GraphCore,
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

struct GraphAdapter {
    api: GraphApi,
    inst: Option<(Instantiate, *mut H, H, *mut H, H, usize)>,
    launch: Option<(Launch, H, H)>,
    destroy: Option<(Destroy, H)>,
}

impl GraphApi {
    #[allow(dead_code, clippy::too_many_arguments)]
    pub(crate) const fn new(
        now: extern "C" fn() -> u64,
        create: extern "C" fn(*mut u64) -> i32,
        destroy: extern "C" fn(u64) -> i32,
        record: extern "C" fn(u64, u64) -> i32,
        query: extern "C" fn(u64) -> i32,
        elapsed: extern "C" fn(*mut f32, u64, u64) -> i32,
        nodes_fn: extern "C" fn(u64, *mut u64, *mut usize) -> i32,
        kind: extern "C" fn(u64, *mut i32) -> i32,
        params: extern "C" fn(u64, *mut u64) -> i32,
        edges: extern "C" fn(u64, *mut u64, *mut u64, *mut usize) -> i32,
        event: extern "C" fn(*mut u64, u64, *const u64, usize, u64) -> i32,
        depend: extern "C" fn(u64, *const u64, *const u64, usize) -> i32,
        remove: extern "C" fn(u64) -> i32,
    ) -> Self {
        Self {
            cb: Callbacks {
                now,
                create,
                destroy,
                record,
                query,
                elapsed,
            },
            nodes_fn,
            kind,
            params,
            edges,
            event,
            depend,
            remove,
        }
    }
}

#[allow(dead_code)]
pub(crate) fn core_plan_stamps(
    api: GraphApi,
    core: &mut GraphCore,
    source: u64,
    budget: usize,
) -> Option<usize> {
    let mut os = GraphAdapter::new(api);
    core.plan_stamps_ops(&mut os, source, budget)
}

#[allow(dead_code, clippy::too_many_arguments)]
pub(crate) fn core_instantiate(
    api: GraphApi,
    core: &mut GraphCore,
    budget: usize,
    f: Instantiate,
    out: *mut H,
    g: H,
    err: *mut H,
    log: H,
    len: usize,
) -> i32 {
    let mut os = GraphAdapter {
        api,
        inst: Some((f, out, g, err, log, len)),
        launch: None,
        destroy: None,
    };
    let _e = SavedErrno::new();
    core.instantiate_ops(
        &mut os,
        budget,
        g as u64,
        valid(out, 1),
        err.is_null() || valid(err, 1),
        len == 0 || valid(log, len),
    )
}

#[allow(dead_code)]
pub(crate) fn core_launch(
    api: GraphApi,
    core: &mut GraphCore,
    id: u64,
    f: Launch,
    x: H,
    stream: H,
) -> i32 {
    let mut os = GraphAdapter {
        api,
        inst: None,
        launch: Some((f, x, stream)),
        destroy: None,
    };
    let _e = SavedErrno::new();
    core.launch_ops(&mut os, id, x as u64, stream as u64)
}

#[allow(dead_code)]
pub(crate) fn core_poll(api: GraphApi, core: &mut GraphCore) -> i32 {
    let _e = SavedErrno::new();
    let mut os = GraphAdapter::new(api);
    core.poll_ops(&mut os)
}

#[allow(dead_code)]
pub(crate) fn core_destroy(api: GraphApi, core: &mut GraphCore, f: Destroy, x: H) -> i32 {
    let _e = SavedErrno::new();
    let mut os = GraphAdapter {
        api,
        inst: None,
        launch: None,
        destroy: Some((f, x)),
    };
    core.destroy_ops(&mut os, x as u64)
}

#[allow(dead_code)]
pub(crate) fn core_release(api: GraphApi, core: &mut GraphCore) -> i32 {
    let _e = SavedErrno::new();
    let mut os = GraphAdapter::new(api);
    core.release_ops(&mut os)
}

impl GraphAdapter {
    fn new(api: GraphApi) -> Self {
        Self {
            api,
            inst: None,
            launch: None,
            destroy: None,
        }
    }
}

impl GraphOs for GraphAdapter {
    fn pid(&self) -> u64 {
        unsafe { getpid() as u64 }
    }
    fn now(&mut self) -> u64 {
        (self.api.cb.now)()
    }
    fn query_node_count(&mut self, g: u64) -> Option<usize> {
        let mut n = 0usize;
        ((self.api.nodes_fn)(g, core::ptr::null_mut(), &mut n) == 0).then_some(n)
    }
    fn query_edge_count(&mut self, g: u64) -> Option<usize> {
        let mut m = 0usize;
        ((self.api.edges)(g, core::ptr::null_mut(), core::ptr::null_mut(), &mut m) == 0)
            .then_some(m)
    }
    fn fill_nodes(&mut self, g: u64, nodes: &mut [u64; 32], mut n: usize) -> Option<usize> {
        ((self.api.nodes_fn)(g, nodes.as_mut_ptr(), &mut n) == 0).then_some(n)
    }
    fn fill_edges(
        &mut self,
        g: u64,
        from: &mut [u64; 128],
        to: &mut [u64; 128],
        mut m: usize,
    ) -> Option<usize> {
        ((self.api.edges)(g, from.as_mut_ptr(), to.as_mut_ptr(), &mut m) == 0).then_some(m)
    }
    fn node_kind(&mut self, node: u64) -> Option<i32> {
        let mut k = 0i32;
        ((self.api.kind)(node, &mut k) == 0).then_some(k)
    }
    fn node_params(&mut self, node: u64) -> Option<u64> {
        let mut f = 0u64;
        ((self.api.params)(node, &mut f) == 0).then_some(f)
    }
    fn event_create(&mut self) -> Option<u64> {
        let mut ev = 0u64;
        ((self.api.cb.create)(&mut ev) == 0).then_some(ev)
    }
    fn event_destroy(&mut self, ev: u64) -> i32 {
        (self.api.cb.destroy)(ev)
    }
    fn event_record(&mut self, ev: u64, stream: u64) -> i32 {
        (self.api.cb.record)(ev, stream)
    }
    fn event_query(&mut self, ev: u64) -> i32 {
        (self.api.cb.query)(ev)
    }
    fn event_elapsed_ns(&mut self, a: u64, b: u64) -> Option<u64> {
        let mut ms = 0.0f32;
        if (self.api.cb.elapsed)(&mut ms, a, b) == 0 && ms.is_finite() && ms >= 0.0 {
            Some((ms as f64 * 1e6) as u64)
        } else {
            None
        }
    }
    fn add_event_node(&mut self, g: u64, has_dep: bool, dep: u64, ev: u64) -> Option<u64> {
        let mut out = 0u64;
        let (ptr, cnt) = if has_dep {
            (&dep as *const u64, 1)
        } else {
            (core::ptr::null(), 0)
        };
        ((self.api.event)(&mut out, g, ptr, cnt, ev) == 0).then_some(out)
    }
    fn add_dep(&mut self, g: u64, from: u64, to: u64) -> i32 {
        (self.api.depend)(g, &from, &to, 1)
    }
    fn remove_node(&mut self, node: u64) -> i32 {
        (self.api.remove)(node)
    }
    fn observe(&mut self, r: Record) {
        rupti_observe(r);
    }
    fn call_instantiate(&mut self) -> (i32, u64) {
        if let Some((f, out, g, err, log, len)) = self.inst {
            let rc = unsafe { f(out, g, err, log, len) };
            let exec = if rc == 0 { unsafe { *out as u64 } } else { 0 };
            (rc, exec)
        } else {
            (-1, 0)
        }
    }
    fn call_launch(&mut self) -> i32 {
        self.launch.map_or(-1, |(f, x, s)| unsafe { f(x, s) })
    }
    fn call_destroy(&mut self) -> i32 {
        self.destroy.map_or(-1, |(f, x)| unsafe { f(x) })
    }
}

#[no_mangle]
pub unsafe extern "C" fn rupti_graph_release(s: *mut Graph) -> i32 {
    state!(s);
    let _e = SavedErrno::new();
    let mut os = GraphAdapter::new(s.api);
    s.core.release_ops(&mut os)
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
    let mut os = GraphAdapter {
        api: s.api,
        inst: Some((f, out, g, err, log, len)),
        launch: None,
        destroy: None,
    };
    let _e = SavedErrno::new();
    s.core.instantiate_ops(
        &mut os,
        budget,
        g as u64,
        valid(out, 1),
        err.is_null() || valid(err, 1),
        len == 0 || valid(log, len),
    )
}

#[no_mangle]
pub unsafe extern "C" fn rupti_graph_poll(s: *mut Graph) -> i32 {
    state!(s);
    let _e = SavedErrno::new();
    let mut os = GraphAdapter::new(s.api);
    s.core.poll_ops(&mut os)
}

#[no_mangle]
pub unsafe extern "C" fn rupti_graph_launch(
    s: *mut Graph,
    id: u64,
    f: Option<Launch>,
    x: H,
    stream: H,
) -> i32 {
    state!(s, f);
    let mut os = GraphAdapter {
        api: s.api,
        inst: None,
        launch: Some((f, x, stream)),
        destroy: None,
    };
    let _e = SavedErrno::new();
    s.core.launch_ops(&mut os, id, x as u64, stream as u64)
}

#[no_mangle]
pub unsafe extern "C" fn rupti_graph_destroy(s: *mut Graph, f: Option<Destroy>, x: H) -> i32 {
    let _errno = SavedErrno::new();
    state!(s, f);
    let mut os = GraphAdapter {
        api: s.api,
        inst: None,
        launch: None,
        destroy: Some((f, x)),
    };
    s.core.destroy_ops(&mut os, x as u64)
}
