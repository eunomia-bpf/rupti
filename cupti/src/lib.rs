#![no_std]
use core::mem::{offset_of, size_of};
use rupti_core::ring::{Record, Ring};
#[path = "../../ffi/src/common.rs"]
mod common;
#[path = "../../ffi/src/graph.rs"]
mod graph;
use common::{Callbacks, SavedErrno};

extern "C" {
    fn getpid() -> i32;
}
fn graph_pid() -> u64 {
    unsafe { getpid() as u64 }
}
unsafe fn forward_graph(
    f: unsafe extern "C" fn(*mut u8, *mut u8) -> i32,
    exec: *mut u8,
    stream: *mut u8,
) -> i32 {
    f(exec, stream)
}
// Graph polling and draining are serialized by the graph registry.
static NODES: Ring<64> = Ring::new();
fn rupti_observe(record: Record) {
    NODES.push(record);
}
#[no_mangle]
extern "C" fn rupti_ring_pop(out: &mut Record) -> i32 {
    if let Some(r) = NODES.pop() {
        *out = r;
        1
    } else {
        0
    }
}

mod timing;

// One shared free list lets independent kinds interleave without moving IDs.
#[repr(C)]
struct Stack {
    ids: [u64; 65],
    links: [u8; 65],
    heads: [u8; 6],
    free: u8,
    used: u8,
}
const _: () = assert!(size_of::<Stack>() == 600);
impl Stack {
    fn push(&mut self, kind: usize, id: u64) -> i32 {
        if kind == 0 || kind >= self.heads.len() {
            return 1;
        }
        let i = if self.free != 0 {
            let i = self.free as usize;
            if i > 64 {
                return 12;
            }
            self.free = self.links[i];
            i
        } else {
            if self.used >= 64 {
                return 12;
            }
            self.used += 1;
            self.used as usize
        };
        self.ids[i] = id;
        self.links[i] = self.heads[kind];
        self.heads[kind] = i as u8;
        0
    }
    fn pop(&mut self, kind: usize, out: Option<&mut u64>) -> i32 {
        if kind == 0 || kind >= self.heads.len() {
            return 1;
        }
        let i = self.heads[kind] as usize;
        if i == 0 || i > 64 {
            return 18;
        }
        if let Some(dst) = out {
            *dst = self.ids[i];
        }
        self.heads[kind] = self.links[i];
        self.links[i] = self.free;
        self.free = i as u8;
        0
    }
}
#[no_mangle]
extern "C" fn stack_push(s: &mut Stack, k: u32, id: u64, error: &mut i32) -> i32 {
    let rc = s.push(k as usize, id);
    if rc != 0 {
        *error = rc;
    }
    rc
}
#[no_mangle]
extern "C" fn stack_pop(s: &mut Stack, k: u32, out: Option<&mut u64>, error: &mut i32) -> i32 {
    let rc = s.pop(k as usize, out);
    if rc != 0 {
        *error = rc;
    }
    rc
}

#[repr(C)]
struct External {
    kind: u32,
    domain: u32,
    external: u64,
    id: u32,
    reserved: u32,
}
#[repr(C)]
struct Api {
    kind: u32,
    cbid: u32,
    start: u64,
    end: u64,
    pid: u32,
    tid: u32,
    id: u32,
    result: i32,
}
#[repr(C)]
#[derive(Default)]
struct Kernel {
    kind: u32,
    config: [u32; 3],
    start: u64,
    end: u64,
    completed: u64,
    device: u32,
    context: u32,
    stream: u32,
    grid: [u32; 3],
    block: [u32; 3],
    shared: u32,
    dynamic: u32,
    local: [u32; 2],
    id: u32,
    grid_id: u64,
    name: usize,
    reserved: u64,
    queued: u64,
    submitted: u64,
    launch: u32,
    executed: u32,
    node: u64,
    limit: u32,
    graph: u32,
    window: usize,
    channel: [u32; 2],
    cluster: [u32; 4],
    total: u64,
    occupancy: [u32; 2],
    device_launch: u64,
    priority: i32,
    pad: u32,
}
#[repr(C)]
#[derive(Default)]
struct Memory {
    kind: u32,
    detail: u32,
    bytes: u64,
    start: u64,
    end: u64,
    device: u32,
    context: u32,
    stream: u32,
    id: u32,
    source: u32,
    pad: u32,
    reserved: u64,
    node: u64,
    graph: u32,
    channel: [u32; 2],
    flags: u32,
    copies: u64,
}
#[repr(C)]
struct Sync {
    kind: u32,
    operation: u32,
    start: u64,
    end: u64,
    id: u32,
    context: u32,
    stream: u32,
    event: u32,
    sequence: u64,
    result: i32,
    pad: u32,
}
#[repr(C)]
struct Event {
    kind: u32,
    id: u32,
    context: u32,
    stream: u32,
    event: u32,
    pad: u32,
    device: u32,
    pad2: u32,
    reserved: u64,
    time: u64,
    sequence: u64,
}
const _: () = {
    assert!(size_of::<External>() == 24 && offset_of!(External, id) == 16);
    assert!(size_of::<Api>() == 40 && offset_of!(Api, id) == 32);
    assert!(
        size_of::<Kernel>() == 224
            && offset_of!(Kernel, priority) == 216
            && offset_of!(Kernel, device_launch) == 208
    );
    assert!(
        offset_of!(Kernel, start) == 16 && offset_of!(Kernel, grid) == 52 && offset_of!(Kernel, block) == 64
    );
    assert!(
        offset_of!(Kernel, id) == 92 && offset_of!(Kernel, name) == 104 && offset_of!(Kernel, dynamic) == 80
    );
    assert!(offset_of!(Kernel, node) == 144 && offset_of!(Kernel, graph) == 156);
    assert!(
        size_of::<Memory>() == 96
            && offset_of!(Memory, copies) == 88
            && offset_of!(Memory, id) == 44
            && offset_of!(Memory, source) == 48
    );
    assert!(size_of::<Sync>() == 56 && offset_of!(Sync, sequence) == 40 && offset_of!(Sync, id) == 24);
    assert!(size_of::<Event>() == 56 && offset_of!(Event, time) == 40 && offset_of!(Event, sequence) == 48);
};
#[no_mangle]
extern "C" fn record_size(kind: u32) -> usize {
    let legacy = cfg!(feature = "cuda12");
    match kind {
        1 if !legacy => 96,
        1 | 2 => 88,
        3 | 10 if legacy => 208,
        3 | 10 if cfg!(feature = "kernel11") => 224,
        3 | 10 => 216,
        4 | 5 => 40,
        36 => 56,
        38 if legacy => 40,
        38 => 56,
        39 => 24,
        _ => 0,
    }
}

#[repr(C)]
#[derive(Default, Clone, Copy)]
struct Work {
    kind: u32,
    id: u32,
    device: u32,
    context: u32,
    stream: u32,
    detail: u32,
    bytes: u64,
    name: usize,
    grid: [u32; 3],
    block: [u32; 3],
    dynamic: u32,
    graph: u32,
    node: u64,
    event: u32,
    runtime: u32,
    sequence: u64,
}
const _: () = assert!(size_of::<Work>() == 96);

extern "C" {
    // Synchronously copy the prefix into a subscriber buffer.
    fn append_record(data: *const u8, size: usize);
}
macro_rules! emit {
    ($value:expr) => {{
        let v = $value;
        let n = record_size(v.kind);
        if n <= core::mem::size_of_val(&v) {
            unsafe { append_record(core::ptr::from_ref(&v).cast(), n) }
        }
    }};
}

#[no_mangle]
extern "C" fn emit_api(api: &Api, stack: Option<&Stack>) {
    if let Some(s) = stack {
        // Buffer callbacks may themselves enter a new correlation region.
        let ids = s.heads.map(|index| if index == 0 { None } else { s.ids.get(index as usize).copied() });
        for (domain, value) in ids.into_iter().enumerate().skip(1) {
            if let Some(external) = value {
                emit!(External { kind: 39, domain: domain as u32, external, id: api.id, reserved: 0 });
            }
        }
    }
    unsafe { append_record(core::ptr::from_ref(api).cast(), size_of::<Api>()) }
}
#[no_mangle]
extern "C" fn emit_work(w: &Work, start: u64, end: u64, result: i32) {
    let Work {
        kind,
        id,
        device,
        context,
        stream,
        detail,
        bytes,
        name,
        grid,
        block,
        dynamic,
        graph,
        node,
        event,
        runtime,
        sequence,
    } = *w;
    let end = end.max(start);
    match kind {
        3 | 10 => emit!(Kernel {
            kind,
            id,
            device,
            context,
            stream,
            grid,
            block,
            dynamic,
            name,
            graph,
            node,
            start,
            end,
            completed: end,
            grid_id: id as u64,
            ..Kernel::default()
        }),
        1 | 2 => {
            let source = if kind == 2 {
                1 | (3 << 16)
            } else if runtime != 0 {
                id
            } else {
                0
            };
            emit!(Memory {
                kind,
                id,
                device,
                context,
                stream,
                detail,
                bytes,
                start,
                end,
                source,
                copies: sequence.max(1),
                ..Memory::default()
            });
        }
        36 => emit!(Event {
            kind,
            id,
            context,
            stream,
            event,
            pad: 0,
            device,
            pad2: 0,
            reserved: 0,
            time: end,
            sequence
        }),
        38 => emit!(Sync {
            kind,
            operation: detail,
            start,
            end,
            id,
            context,
            stream,
            event,
            sequence,
            result,
            pad: 0
        }),
        _ => {}
    }
}
