//! Native little-endian Kineto records, always in complete 8-byte words.
//! CUDA 12, 13 and the optional priority extension use different prefixes.
wire!(#[derive(Clone, Copy)]
Work 96 {kind:u32=0,id:u32=4,device:u32=8,context:u32=12,stream:u32=16,
    detail:u32=20,bytes:u64=24,name:usize=32,grid:[u32; 3]=40,block:[u32; 3]=52,dynamic:u32=64,
    graph:u32=68,node:u64=72,event:u32=80,runtime:u32=84,sequence:u64=88});
pub fn size(kind: u32, profile: u32) -> usize {
    match kind {
        1 => {
            if profile == 12 {
                88
            } else {
                96
            }
        }
        2 => 88,
        3 | 10 => {
            if profile == 12 {
                208
            } else if profile == 13 {
                216
            } else {
                224
            }
        }
        4 | 5 => 40,
        12 | 17 | 36 => 56,
        22 => {
            if profile == 12 {
                96
            } else {
                112
            }
        }
        37 => 24,
        45 => 80,
        49 => 128,
        38 => {
            if profile == 12 {
                40
            } else {
                56
            }
        }
        39 => 24,
        _ => 0,
    }
}
/// Return the exclusive end, or zero on failure. Check subtraction before addition.
#[expect(clippy::manual_is_multiple_of, reason = "extract remainder into Lean")]
pub fn advance(pos: usize, len: usize, n: usize) -> usize {
    if pos % 8 != 0 || n == 0 || n % 8 != 0 || pos > len || n > len - pos {
        0
    } else {
        pos + n
    }
}
pub fn append(pos: usize, len: usize, count: usize, max: usize, n: usize) -> usize {
    if max != 0 && count >= max {
        0
    } else {
        advance(pos, len, n)
    }
}
#[expect(clippy::manual_is_multiple_of, reason = "extract remainder into Lean")]
pub fn readable(pos: usize, len: usize) -> bool {
    pos % 8 == 0 && pos <= len && len - pos >= 4
}
pub fn cursor(pos: usize, len: usize, kind: u32, profile: u32) -> usize {
    advance(pos, len, size(kind, profile))
}
fn pair(lo: u32, hi: u32) -> u64 {
    lo as u64 | ((hi as u64) << 32)
}
pub fn external(domain: u32, value: u64, id: u32) -> [u64; 3] {
    [pair(39, domain), value, id as u64]
}
pub fn encode(w: &Work, start: u64, stop: u64, result: i32) -> [u64; 28] {
    let mut r = [0; 28];
    let end = if stop < start { start } else { stop };
    r[0] = w.kind as u64;
    match w.kind {
        3 | 10 => {
            r[2] = start;
            r[3] = end;
            r[4] = end;
            r[5] = pair(w.device, w.context);
            r[6] = pair(w.stream, w.grid[0]);
            r[7] = pair(w.grid[1], w.grid[2]);
            r[8] = pair(w.block[0], w.block[1]);
            r[9] = w.block[2] as u64;
            r[10] = w.dynamic as u64;
            r[11] = pair(0, w.id);
            r[12] = w.id as u64;
            r[13] = w.name as u64;
            r[18] = w.node;
            r[19] = pair(0, w.graph);
        }
        1 | 2 => {
            r[0] = pair(w.kind, w.detail);
            r[1] = w.bytes;
            r[2] = start;
            r[3] = end;
            r[4] = pair(w.device, w.context);
            r[5] = pair(w.stream, w.id);
            if w.kind == 2 {
                r[6] = 1 | (3 << 16);
            } else if w.runtime != 0 {
                r[6] = w.id as u64;
            }
            r[11] = if w.sequence == 0 { 1 } else { w.sequence };
        }
        12 => {
            r[0] = pair(w.kind, w.detail);
            r[1] = start;
            r[2] = pair(w.id, 2);
            r[3] = pair(w.dynamic, w.stream);
            r[5] = w.name as u64;
        }
        17 => {
            r[0] = pair(w.kind, 65536);
            r[1] = pair(2, w.dynamic);
            r[2] = w.stream as u64;
            r[3] = start;
            r[4] = end;
        }
        22 => {
            r[0] = pair(w.kind, w.detail);
            r[1] = w.bytes;
            r[2] = start;
            r[3] = end;
            r[4] = pair(w.device, w.context);
            r[5] = pair(w.stream, w.grid[0]);
            r[6] = pair(w.grid[1], w.block[0]);
            r[7] = pair(w.block[1], w.id);
        }
        37 => {
            r[0] = pair(w.kind, w.context);
            r[1] = pair(w.stream, w.dynamic);
            r[2] = pair(w.detail, w.id);
        }
        45 => {
            r[0] = pair(w.kind, w.detail);
            r[1] = w.node;
            r[2] = w.bytes;
            r[3] = start;
            r[4] = stop;
            r[7] = pair(w.dynamic, w.device);
            r[8] = w.context as u64;
        }
        49 => {
            r[0] = pair(w.kind, w.event);
            r[1] = pair(w.detail, w.id);
            r[2] = w.node;
            r[3] = w.bytes;
            r[4] = start;
            r[6] = pair(w.dynamic, w.device);
            r[7] = pair(w.context, w.stream);
        }
        36 => {
            r[0] = pair(w.kind, w.id);
            r[1] = pair(w.context, w.stream);
            r[2] = w.event as u64;
            r[3] = w.device as u64;
            r[5] = end;
            r[6] = w.sequence;
        }
        38 => {
            r[0] = pair(w.kind, w.detail);
            r[1] = start;
            r[2] = end;
            r[3] = pair(w.id, w.context);
            r[4] = pair(w.stream, w.event);
            r[5] = w.sequence;
            r[6] = result as u32 as u64;
        }
        _ => {}
    }
    r
}

/// Filter driver and runtime activities independently while preserving
/// graph teardown hooks for executables that outlive a collection range.
pub fn site_mask(kinds: u64, driver: bool, api: bool, callback: bool, cleanup: bool) -> u64 {
    let mut mask = kinds & !48;
    if api {
        mask |= if driver { 16 } else { 32 };
    }
    if callback {
        mask |= 1 << 63;
    }
    if cleanup {
        mask |= 1 << 62;
    }
    mask
}
pub fn capture(depth: u32, status: i32, begin: bool) -> u32 {
    if begin {
        if status == 0 && depth < u32::MAX {
            return depth + 1;
        }
    } else if depth > 0 && (status == 0 || status == 901) {
        return depth - 1;
    }
    depth
}
pub fn select(
    w: &mut Work,
    mut mask: u64,
    id: u32,
    runtime: bool,
    stream: u32,
    timestamps: bool,
) -> bool {
    w.runtime = runtime as u32;
    w.id = id;
    w.stream = if w.kind == 38 && (w.detail == 1 || w.detail == 4) {
        u32::MAX
    } else {
        stream
    };
    if w.kind == 10 && mask & (1 << 10) == 0 {
        w.kind = 3;
    }
    if w.kind == 36 {
        w.sequence = id as u64;
        if mask & (1 << 38) != 0 {
            mask |= 1 << 36;
        }
    }
    if w.kind >= 64 || mask & (1 << w.kind) == 0 {
        w.kind = 0;
    }
    w.kind != 0 && w.graph == 0 && w.kind != 38 && (w.kind != 36 || timestamps)
}
/// A cursor is either positioned at the candidate record or must first
/// skip the previously returned record. A successful call reads ≤2 headers.
pub struct Cursor {
    pub pos: usize,
    pub len: usize,
    pub skip: bool,
}
impl Cursor {
    pub fn check(&self) -> i32 {
        if !self.skip && self.pos == self.len {
            12
        } else if readable(self.pos, self.len) {
            0
        } else {
            1
        }
    }
    pub fn consume(&mut self, kind: u32, profile: u32) -> i32 {
        let end = cursor(self.pos, self.len, kind, profile);
        if end == 0 {
            return 21;
        }
        if !self.skip {
            return 0;
        }
        self.skip = false;
        self.pos = end;
        -1
    }
}

/// Metadata from the intercepted launch survives until asynchronous graph
/// completion. The node's dimensions, shared memory and symbol stay intact.
pub fn graph_work(node: &mut Work, launch: &Work, id: u32, stream: u32) {
    node.kind = launch.kind;
    node.device = launch.device;
    node.context = launch.context;
    node.graph = launch.graph;
    node.id = id;
    node.stream = stream;
}
/// Fold a 64-bit handle into Kineto's 32-bit identifier space.
pub fn uid(value: u64) -> u32 {
    (value ^ (value >> 32)) as u32
}
pub fn copy_detail(dir: u32) -> u32 {
    let from = match dir {
        1 | 9 => 1,
        2 | 8 | 10 => 3,
        _ => 0,
    };
    let to = match dir {
        2 | 9 => 1,
        1 | 8 | 10 => 3,
        _ => 0,
    };
    dir | (from << 8) | (to << 16) | (1 << 24)
}
wire!(
/// Subscriber storage is acquired and returned by the ABI layer. A failed
/// reservation leaves the cursor unchanged so delivery can use the old size.
Buffer 32 {capacity:usize=0,limit:usize=8,count:usize=16,used:usize=24});
impl Buffer {
    pub fn reserve(&mut self, n: usize) -> bool {
        let end = append(self.used, self.capacity, self.count, self.limit, n);
        if end == 0 || self.count == usize::MAX {
            return false;
        }
        self.used = end;
        self.count += 1;
        true
    }
}

/// Raw buffers must be aligned, addressable and representable as a Rust slice.
pub fn region(base: usize, len: usize) -> bool {
    base != 0 && base & 7 == 0 && len <= isize::MAX as usize && base <= usize::MAX - len
}
