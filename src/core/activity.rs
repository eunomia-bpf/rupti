//! Native little-endian Kineto records, always in complete 8-byte words.
//! CUDA 12, 13 and the optional priority extension use different prefixes.
#![forbid(unsafe_code)]
wire!(#[derive(Clone, Copy)]
Work 96 {kind:u32=0,id:u32=4,device:u32=8,context:u32=12,stream:u32=16,
    detail:u32=20,bytes:u64=24,name:usize=32,grid:[u32; 3]=40,block:[u32; 3]=52,dynamic:u32=64,
    graph:u32=68,node:u64=72,event:u32=80,runtime:u32=84,sequence:u64=88});
// Kernel variant of Work. The transport is shared with graph and timing queues.
// Reuse the copy/event payload after select() so their ABI stays unchanged.
wire!(#[derive(Clone, Copy)]
KernelResources 32 {registers_per_thread:u16=0,shared_memory_config:u8=2,cache_config:u8=3,
    static_shared_memory:u32=4,local_memory_per_thread:u32=8,shared_memory_executed:u32=12,
    cluster:[u32; 3]=16,padding:u32=28});
wire!(#[derive(Clone, Copy)]
KernelExtra 32 {channel_id:u32=0,channel_type:u32=4,max_potential_cluster_size:u32=8,
    max_active_clusters:u32=12,local_memory_total:u64=16,priority:i32=24,
    is_carveout_requested:u8=28,carveout_requested:u8=29,shmem_limit_config:u8=30,pad:u8=31});
impl Work {
    pub fn set_kernel(&mut self, k: &KernelResources) {
        self.detail = k.static_shared_memory;
        let header = ((k.registers_per_thread as u32) << 16)
            | ((k.shared_memory_config as u32) << 8)
            | (k.cache_config as u32);
        let floor = k.static_shared_memory.saturating_add(self.dynamic);
        let executed = if k.shared_memory_executed >= floor {
            k.shared_memory_executed
        } else {
            floor
        };
        self.bytes = pair(header, executed);
        self.event = k.local_memory_per_thread;
        self.sequence = pair(k.cluster[0], k.cluster[1]);
        self.runtime = k.cluster[2];
    }
}
fn volume(d: [u32; 3], n: u64) -> u64 {
    n.saturating_mul(d[0] as u64)
        .saturating_mul(d[1] as u64)
        .saturating_mul(d[2] as u64)
}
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
            let total = volume(w.grid, volume(w.block, w.event as u64));
            r[0] = pair(w.kind, w.bytes as u32);
            r[2] = start;
            r[3] = end;
            r[4] = end;
            r[5] = pair(w.device, w.context);
            r[6] = pair(w.stream, w.grid[0]);
            r[7] = pair(w.grid[1], w.grid[2]);
            r[8] = pair(w.block[0], w.block[1]);
            r[9] = pair(w.block[2], w.detail); // kernel static shared bytes
            r[10] = pair(w.dynamic, w.event);
            r[11] = pair(total as u32, w.id);
            r[12] = w.id as u64;
            r[13] = w.name as u64;
            r[17] = w.bytes & 0xffff_ffff_0000_0000;
            r[18] = w.node;
            r[19] = pair(0, w.graph);
            r[22] = w.sequence;
            r[23] = w.runtime as u64;
            r[24] = total;
        }
        1 | 2 => {
            r[0] = pair(w.kind, w.detail);
            r[1] = w.bytes;
            r[2] = start;
            r[3] = end;
            r[4] = pair(w.device, w.context);
            r[5] = pair(w.stream, w.id);
            if w.kind == 2 {
                r[6] = if w.event == 0 { 1 } else { 0 } | (3 << 16);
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
            r[9] = w.sequence;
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

/// Remove a stream from the capturing-stream table on end-capture iff the
/// driver status actually ended capture (matching `capture(_, status, false)`).
pub fn capture_should_remove_stream(status: i32) -> bool {
    status == 0 || status == 901
}

/// Compute NVTX marker activity detail strictly from callback ID:
/// 1 = mark, 2 = range start/push, 4 = range end/pop.
pub fn nvtx_marker_detail(id: u32) -> u32 {
    if id == 1 {
        1
    } else if id == 4 || id == 8 {
        2
    } else {
        4
    }
}

/// Knuth Algorithm R backward-shift predicate for a power-of-two table of size
/// `cap`: returns `true` iff element at `cur` (hashed to `home`) must shift
/// into the vacated slot `pos` to preserve linear-probing chains without
/// tombstones.
pub fn nvtx_should_shift(pos: u32, cur: u32, home: u32, cap: u32) -> bool {
    if cap == 0 || (cap & (cap - 1)) != 0 {
        return false;
    }
    let mask = cap - 1;
    let d_pos = pos.wrapping_sub(home) & mask;
    let d_cur = cur.wrapping_sub(home) & mask;
    d_pos < d_cur
}
pub fn select(
    w: &mut Work,
    mask: u64,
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
/// IDs above the Linux TID range keep per-thread default streams disjoint.
/// Zero signals exhaustion. Never wrap into an earlier generation.
pub fn next_handle(last: u32) -> u32 {
    if last >= 0xffff_fffe {
        0
    } else {
        last + 1
    }
}
/// A retired (zero ID) or mismatched slot is never a hit.
pub fn lookup_handle(key: u64, stored: u64, id: u32) -> u32 {
    if key != 0 && key == stored {
        id
    } else {
        0
    }
}
/// Linear probing over all 65536 intern slots, including wraparound.
pub fn intern_slot(hash: u32, step: u32) -> u32 {
    (hash % 65536 + step % 65536) % 65536
}
pub fn intern_action(occupied: bool, same_hash: bool, equal: bool) -> u32 {
    if !occupied {
        1
    } else if same_hash && equal {
        2
    } else {
        0
    }
}
/// A zero return rejects a request without changing the previous setting.
pub fn buffer_bound(pool: bool, value: usize) -> usize {
    if pool {
        if value > 64 {
            64
        } else {
            value
        }
    } else if value < 8 || value > isize::MAX as usize {
        0
    } else {
        value
    }
}

/// Stable indices into the CUPTI chip-name table. Zero means unknown.
pub fn chip_id_from_rm(arch: u32, implementation: u32) -> u32 {
    if implementation > 15 || arch & 15 != 0 {
        return 0;
    }
    match arch | implementation {
        0x130 => 1,
        0x132 => 2,
        0x134 => 3,
        0x136 => 4,
        0x137 => 5,
        0x138 => 6,
        0x140 => 7,
        0x14b => 8,
        0x162 => 9,
        0x164 => 10,
        0x166 => 11,
        0x168 => 12,
        0x167 => 13,
        0x170 => 14,
        0x172 => 15,
        0x173 => 16,
        0x174 => 17,
        0x176 => 18,
        0x177 => 19,
        0x17b => 20,
        0x180 | 0x181 => 21,
        0x192 => 22,
        0x193 => 23,
        0x194 => 24,
        0x196 => 25,
        0x197 => 26,
        0x1a0 => 27,
        0x1a2 => 28,
        0x1a3 => 29,
        0x1a4 => 30,
        0x1b2 => 31,
        0x1b3 => 32,
        0x1b5 => 33,
        0x1b6 => 34,
        0x1b7 => 35,
        0x1bb => 36,
        0x1bc => 37,
        0x1ac => 38,
        _ => 0,
    }
}
/// Compute capability identifies a family, not a specific SKU.
pub fn chip_id_from_cc(major: u32, minor: u32) -> u32 {
    match (major, minor) {
        (6, 0) => 1,
        (6, 1) => 2,
        (6, 2) => 39,
        (7, 0) => 7,
        (7, 2) => 8,
        (7, 5) => 9,
        (8, 0) => 14,
        (8, 6) => 15,
        (8, 7) => 20,
        (8, 9) => 22,
        (9, 0) => 21,
        (10, 0) => 27,
        (10, 3) => 29,
        (11, 0) => 38,
        (12, 0) => 31,
        (12, 1) => 36,
        _ => 0,
    }
}
pub fn copy_detail_mem(dir: u32, src_mem: u32, dst_mem: u32) -> u32 {
    let from = if src_mem != 0 {
        src_mem & 0xff
    } else {
        match dir {
            1 | 9 => 1,
            2 | 8 | 10 => 3,
            _ => 0,
        }
    };
    let to = if dst_mem != 0 {
        dst_mem & 0xff
    } else {
        match dir {
            2 | 9 => 1,
            1 | 8 | 10 => 3,
            _ => 0,
        }
    };
    dir | (from << 8) | (to << 16) | (1 << 24)
}
pub fn copy_detail(dir: u32) -> u32 {
    copy_detail_mem(dir, 0, 0)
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

/// Synchronization calls carry a stream for scoping, but do not submit
/// a new graph leaf. Event recording passes the stream after the event.
pub fn etbl_sync_stream_arg_slot(domain: u32, id: u32) -> i32 {
    if domain == 6 {
        match id {
            125 | 126 | 295 | 436 | 439 | 440 => 0,
            119 | 441 | 587 | 588 => 1,
            _ => -1,
        }
    } else if domain == 7 {
        match id {
            131 | 132 | 147 | 239 | 240 | 247 => 0,
            135 | 242 | 370 | 371 => 1,
            _ => -1,
        }
    } else {
        -1
    }
}

/// 64-bit word index of the `CUstream`/`cudaStream_t` field inside CUPTI
/// `functionParams` for export-table callback `(domain, id)`.
/// Returns `0..=8` for a direct `args[slot]` stream field, `-2` for
/// `LaunchConfig` indirection (`args[0]->stream`), or `-1` if the API has
/// no stream parameter.
pub fn etbl_stream_arg_slot(domain: u32, id: u32) -> i32 {
    if domain == 7 {
        match id {
            145 | 163 | 246 | 250 | 311 | 312 => 1,
            51 | 235 => 3,
            41 | 225 => 4,
            52 | 161 | 236 => 5,
            211 | 214 | 269 | 270 | 505 | 506 => 6,
            44 | 228 => 7,
            143 | 244 => 8,
            430 | 431 => -2,
            _ => etbl_sync_stream_arg_slot(domain, id),
        }
    } else if domain == 6 {
        match id {
            68 | 69 | 70 | 234 | 289 | 291 | 321 | 424 | 425 | 427 | 514 | 515 => 1,
            62 | 64 => 2,
            60 | 67 | 216 | 218 | 220 | 277 | 279 | 281 | 306 | 418 | 421 | 422 | 423 | 428
            | 429 | 430 | 798 | 799 => 3,
            66 | 283 | 293 | 419 | 420 | 778 | 779 => 4,
            307 | 319 | 426 | 442 | 477 | 478 => 5,
            796 | 797 => 7,
            776 | 777 => 8,
            652 | 653 => -2,
            _ => etbl_sync_stream_arg_slot(domain, id),
        }
    } else {
        -1
    }
}

/// Activity record kinds whose delivery order must remain strictly FIFO across
/// concurrent `bufferCompleted` callbacks (CUPTI_ACTIVITY_KIND_MARKER = 12,
/// CUPTI_ACTIVITY_KIND_MARKER_DATA = 13).
pub fn buffer_is_ordered_kind(kind: u32) -> bool {
    kind == 12 || kind == 13
}

/// Number of pool buffer slots to probe for an activity record.
/// Ordered records route through the single dedicated slot `0` so START and END
/// markers can never split across buffers or deliver out of order.
/// Unordered records avoid slot `0` whenever `reserve_ordered && pool > 1`.
pub fn buffer_probe_count(pool: usize, ordered: bool, reserve_ordered: bool) -> usize {
    let p = if pool > 64 { 64 } else { pool };
    if p == 0 {
        0
    } else if ordered {
        1
    } else if reserve_ordered && p > 1 {
        p - 1
    } else {
        p
    }
}

/// Pool slot index `< min(pool, 64)` for probe iteration `step`.
/// Ordered records always select slot `0`. Unordered records stay in `1..p`
/// whenever `reserve_ordered && p > 1`.
pub fn buffer_probe_slot(
    pool: usize,
    step: usize,
    tid: usize,
    per_thread: bool,
    ordered: bool,
    reserve_ordered: bool,
) -> usize {
    let p = if pool > 64 { 64 } else { pool };
    if p <= 1 || ordered {
        0
    } else if reserve_ordered {
        let span = p - 1;
        let base = if per_thread { tid % span } else { 0 };
        1 + ((step % span + base) % span)
    } else {
        let base = if per_thread { tid % p } else { 0 };
        (step % p + base) % p
    }
}

/// Synchronous memory allocation/release classifier for export-table exit
/// dispatch (`domain == 1` Driver, `domain == 2` Runtime).
///
/// Returns `0` for non-memory CBIDs, or `(layout_tag << 4) | (alloc << 3) | mkind`:
/// - `mkind`: `2` PINNED, `3` DEVICE, `4` ARRAY, `5` MANAGED
/// - `alloc`: `8` = allocation, `0` = release
/// - `layout_tag`:
///   - `1`: standard 64-bit (`alloc ? (*p[0], p[1]) : (p[0], 0)`)
///   - `2`: direct 64-bit with byte length (`p[0], p[1]`: `cuMemMap`/`cuMemUnmap`)
///   - `3`: legacy 32-bit `CUdeviceptr_v1` (`cuMemAlloc` 29 / `cuMemFree` 33)
///   - `4`: legacy 32-bit pitch (`cuMemAllocPitch` 31)
///   - `5`: 64-bit pitch (`cuMemAllocPitch_v2` 244 / `cudaMallocPitch` 21)
///   - `6`: array with channel format (`cudaMallocArray` 23)
///   - `7`: 3D pitched allocation (`cudaMalloc3D` 140)
pub fn sync_mem_op_kind(domain: u32, id: u32) -> u32 {
    if domain == 1 {
        match id {
            29 => 0x3b,
            31 => 0x4b,
            33 => 0x33,
            38 => 0x12,
            243 | 549 => 0x1b,
            244 => 0x5b,
            245 | 550 => 0x13,
            294 => 0x1a,
            371 => 0x1d,
            551 => 0x2b,
            552 => 0x23,
            _ => 0,
        }
    } else if domain == 2 {
        match id {
            20 => 0x1b,
            21 => 0x5b,
            22 => 0x13,
            23 => 0x6c,
            24 => 0x14,
            25 => 0x1a,
            26 => 0x12,
            140 => 0x7b,
            206 => 0x1d,
            _ => 0,
        }
    } else {
        0
    }
}

/// Saturating `u64` multiplication without overflow.
pub fn sat_mul_u64(a: u64, b: u64) -> u64 {
    if a == 0 || b == 0 {
        0
    } else if a > u64::MAX / b {
        u64::MAX
    } else {
        a * b
    }
}

/// Overflow-safe allocated byte count for pitched, 2D/3D, and array allocations.
pub fn alloc_extent_bytes(row: u64, h: u64, d: u64, elem: u64) -> u64 {
    sat_mul_u64(sat_mul_u64(sat_mul_u64(row, h), d), elem)
}

/// Bytes per element for `cudaChannelFormatDesc { x, y, z, w }` (clamping any
/// negative channel bit-width to zero, rounding bit sum up to whole bytes).
#[expect(clippy::manual_div_ceil, reason = "extract division into Lean")]
pub fn channel_elem_bytes(x: i32, y: i32, z: i32, w: i32) -> u64 {
    let bx = if x > 0 { x as u64 } else { 0 };
    let by = if y > 0 { y as u64 } else { 0 };
    let bz = if z > 0 { z as u64 } else { 0 };
    let bw = if w > 0 { w as u64 } else { 0 };
    (bx + by + bz + bw + 7) / 8
}

fn mem_class(m: u32) -> u32 {
    match m {
        1 | 2 => 1,
        3 | 5 | 6 | 7 => 2,
        4 => 3,
        _ => 0,
    }
}

/// Translate CUDA runtime `cudaMemcpyKind` (`0=H2H`, `1=H2D`, `2=D2H`, `3=D2D`, `4=Default`)
/// into `CUpti_ActivityMemcpyKind`, resolving `cudaMemcpyDefault` from pointer memory kinds.
pub fn runtime_memcpy_dir(cuda_kind: u32, src_mem: u32, dst_mem: u32) -> u32 {
    match cuda_kind {
        0 => 9,
        1 => 1,
        2 => 2,
        3 => 8,
        4 => match (mem_class(src_mem), mem_class(dst_mem)) {
            (1, 1) => 9,
            (1, 2) => 1,
            (2, 1) => 2,
            (2, 2) => 8,
            (1, 3) => 3,
            (3, 1) => 4,
            (3, 3) => 5,
            (3, 2) => 6,
            (2, 3) => 7,
            _ => 0,
        },
        _ => 0,
    }
}

/// Clamp shared-memory bank configuration to valid `CUsharedconfig` (`0..=2`).
pub fn sanitize_shared_memory_config(cfg: u32) -> u8 {
    if cfg <= 2 {
        cfg as u8
    } else {
        0
    }
}

fn snap_carveout(target: u32, max_cap: u32) -> u32 {
    let step = if target <= 8_192 {
        8_192
    } else if target <= 16_384 {
        16_384
    } else if target <= 32_768 {
        32_768
    } else if target <= 65_536 {
        65_536
    } else if target <= 98_304 && max_cap == 98_304 {
        98_304
    } else if target <= 102_400 {
        102_400
    } else if target <= 135_168 {
        135_168
    } else if target <= 167_936 {
        167_936
    } else if target <= 200_704 {
        200_704
    } else {
        233_472
    };
    if step <= max_cap {
        step
    } else {
        max_cap
    }
}

fn sm_carveout_cap(cc_major: u32, cc_minor: u32, max_optin: u32) -> u32 {
    match (cc_major, cc_minor) {
        (9, _) | (10, 0) | (10, 3) => 233_472,
        (8, 0) => 167_936,
        (8, 7) => {
            if max_optin > 102_400 {
                167_936
            } else {
                102_400
            }
        }
        (8, _) | (12, _) => 102_400,
        (7, 5) => 65_536,
        (7, _) => 98_304,
        _ => 0,
    }
}

/// Compute the hardware SM shared-memory carveout (`sharedMemoryExecuted`) for a
/// kernel launch on compute capability `(cc_major, cc_minor)`.
pub fn sm_shared_memory_executed(
    cc_major: u32,
    cc_minor: u32,
    max_optin: u32,
    static_smem: u32,
    dynamic_smem: u32,
    carveout_pct: u32,
) -> u32 {
    let raw = static_smem.saturating_add(dynamic_smem);
    let reserve = if cc_major >= 8 && raw > 0 { 1024 } else { 0 };
    let need = raw.saturating_add(reserve);
    let pct = if carveout_pct <= 100 { carveout_pct } else { 0 };
    let cap = sm_carveout_cap(cc_major, cc_minor, max_optin);
    if cap != 0 {
        let req = (cap as u64 * pct as u64 / 100) as u32;
        let target = if need >= req { need } else { req };
        if cap == 65_536 {
            if target <= 32_768 {
                32_768
            } else {
                65_536
            }
        } else {
            snap_carveout(target, cap)
        }
    } else if max_optin >= need {
        if max_optin > 0 {
            max_optin
        } else {
            49_152
        }
    } else if need >= 49_152 {
        need
    } else {
        49_152
    }
}

/// Unify default-stream handles (`NULL`, `CU_STREAM_LEGACY`, and the driver's
/// internal per-context default `CUstream` object) onto one context `default_id`.
pub fn resolve_stream_id(
    api_known: bool,
    api_handle: u64,
    drv_handle: u64,
    default_drv_handle: u64,
    default_id: u32,
    tid: u32,
    mapped_id: u32,
) -> u32 {
    let h = if api_known { api_handle } else { drv_handle };
    if h == 2 {
        tid
    } else if h <= 1 || (default_drv_handle > 2 && h == default_drv_handle) {
        default_id
    } else {
        mapped_id
    }
}

/// Compute per-launch device local-memory allocation total (`localMemoryTotal_v2`).
pub fn kernel_local_memory_total(
    local_per_thread: u32,
    grid: [u32; 3],
    block: [u32; 3],
    stack_limit: u64,
    max_dev_threads: u64,
) -> u64 {
    let per_grid = volume(grid, volume(block, local_per_thread as u64));
    let dev_total = sat_mul_u64(stack_limit, max_dev_threads);
    if per_grid >= dev_total {
        per_grid
    } else {
        dev_total
    }
}

/// Compute `CUpti_FuncShmemLimitConfig` (`0` = DEFAULT, `1` = OPTIN) from
/// per-launch static/dynamic shared memory and the function's opt-in max dynamic limit.
pub fn kernel_shmem_limit_config(
    static_smem: u32,
    dynamic_smem: u32,
    max_dynamic_optin: u32,
    default_max_per_block: u32,
) -> u8 {
    let limit = if default_max_per_block > 0 {
        default_max_per_block as u64
    } else {
        49_152
    };
    let total = (static_smem as u64) + (dynamic_smem as u64);
    if (max_dynamic_optin as u64) > limit || total > limit {
        1
    } else {
        0
    }
}

/// Populate `CUpti_ActivityKernel11` extended metadata fields into an encoded
/// 28-word record without disturbing core timing or layout fields.
pub fn apply_kernel_extra(mut r: [u64; 28], ext: &KernelExtra) -> [u64; 28] {
    let carve_req = ((ext.is_carveout_requested & 1) as u64) << 8;
    let carve_pct = (ext.carveout_requested as u64) << 16;
    r[17] = (r[17] & 0xffff_ffff_0000_00ff) | carve_req | carve_pct;
    r[19] = pair((ext.shmem_limit_config & 1) as u32, (r[19] >> 32) as u32);
    r[21] = pair(ext.channel_id, ext.channel_type);
    if ext.local_memory_total != 0 {
        r[11] = (r[11] & 0xffff_ffff_0000_0000) | (ext.local_memory_total as u32 as u64);
        r[24] = ext.local_memory_total;
    }
    r[25] = pair(ext.max_potential_cluster_size, ext.max_active_clusters);
    r[27] = ext.priority as u32 as u64;
    r
}

/// Populate graph and HW channel metadata fields (`graphNodeId`, `graphId`,
/// `channelID`, `channelType`) into an encoded Memcpy/Memset record.
pub fn apply_mem_extra(
    mut r: [u64; 28],
    graph_node: u64,
    graph_id: u32,
    channel_id: u32,
    channel_type: u32,
) -> [u64; 28] {
    r[8] = graph_node;
    r[9] = pair(graph_id, channel_id);
    r[10] = channel_type as u64;
    r
}

/// Encode a completed activity `Work` item and apply its kernel or memory
/// extension fields in one verified step.
pub fn encode_work(w: &Work, start: u64, end: u64, result: i32, kext: &KernelExtra) -> [u64; 28] {
    let words = encode(w, start, end, result);
    if w.kind == 3 || w.kind == 10 {
        apply_kernel_extra(words, kext)
    } else if w.kind == 1 || w.kind == 2 {
        let ctype = if (w.kind == 1 && w.event == 1) || w.kind == 2 {
            1
        } else {
            2
        };
        apply_mem_extra(words, w.node, w.graph, w.stream & 0x3f, ctype)
    } else {
        words
    }
}

/// Pack up to five external-correlation records (three words each) followed by
/// the five-word API record into a contiguous 20-word buffer.
/// Returns `(words, byte_len, record_count)`.
pub fn pack_api_records(
    api: &[u64; 5],
    stack: &crate::correlation::Stack,
) -> ([u64; 20], usize, usize) {
    let mut buf = [0u64; 20];
    let mut used = 0usize;
    let mut count = 1usize;
    let mut k = 1usize;
    while k <= 5 {
        if let Some(v) = stack.peek(k) {
            let rec = external(k as u32, v, api[4] as u32);
            if used <= 12 {
                buf[used] = rec[0];
                buf[used + 1] = rec[1];
                buf[used + 2] = rec[2];
                used += 3;
                count += 1;
            }
        }
        k += 1;
    }
    if used <= 15 {
        buf[used] = api[0];
        buf[used + 1] = api[1];
        buf[used + 2] = api[2];
        buf[used + 3] = api[3];
        buf[used + 4] = api[4];
    }
    (buf, (used + 5) * 8, count)
}

/// Zero independently wildcards either coordinate, including the global (0,0).
pub fn flush_matches(context: u32, stream: u32, record_context: u32, record_stream: u32) -> bool {
    (context == 0 || context == record_context) && (stream == 0 || stream == record_stream)
}

/// Host stamps are in the same units as the calibrated activity clock.
/// Zero entry means capture was disabled at submission.
pub fn kernel_latency(entry: u64, submit: u64) -> (u64, u64) {
    if entry == 0 {
        (0, 0)
    } else if submit < entry {
        (entry, entry)
    } else {
        (entry, submit)
    }
}

/// Cooperative launch and cluster scheduling policy occupy disjoint bytes
/// in the kernel variant of Work.event before resource encoding.
pub fn launch_flags(cooperative: u32, policy: u32) -> u32 {
    let launch = if cooperative == 0 { 0 } else { 1 };
    if policy <= 2 {
        launch | (policy << 8)
    } else {
        launch
    }
}

/// Non-graph kernel Work uses the otherwise idle bytes/node words for the
/// entry and submission samples. Never expose submission as a graph node ID.
pub fn kernel_fields(mut words: [u64; 28], entry: u64, submit: u64, flags: u32) -> [u64; 28] {
    let (queued, submitted) = kernel_latency(entry, submit);
    words[15] = queued;
    words[16] = submitted;
    words[17] |= (flags & 1) as u64;
    words[18] = 0;
    words[23] |= ((flags >> 8) as u64) << 32;
    words
}

/// Kernel11 adds a signed priority at byte 216. A present launch override
/// (including zero) takes precedence over the priority of the stream.
pub fn launch_priority(present: bool, priority: u32, stream: i32) -> i32 {
    if present {
        priority as i32
    } else {
        stream
    }
}
