//! OpenRM ctrlb0ccprofiler.h and ctrl2080gpu.h. All limits are exclusive.
wire!(ChipProfile 12 {first:u32=0,read_end:u32=4,write_end:u32=8});
wire!(#[derive(Default, Clone, Copy)]
RegOp 32 {op:u8=0,kind:u8=1,status:u8=2,quad:u8=3,group:u32=4,
    subgroup:u32=8,offset:u32=12,hi:u32=16,value:u32=20,mask_hi:u32=24,mask:u32=28});
pub fn valid(p: &ChipProfile, r: &RegOp) -> bool {
    let end = if r.op == 0 { p.read_end } else { p.write_end };
    r.op <= 1
        && r.kind <= 1
        && r.offset & 3 == 0
        && r.offset >= p.first
        && end >= 4
        && r.offset <= end - 4
        && r.mask != 0
        && r.hi == 0
        && r.mask_hi == 0
        && (r.op == 0 || r.value & !r.mask == 0)
}
pub fn validate(p: &ChipProfile, ops: &[RegOp]) -> bool {
    if ops.is_empty() || ops.len() > 124 {
        return false;
    }
    let mut ok = true;
    let mut i = 0;
    while ok && i < ops.len() {
        ok = valid(p, &ops[i]);
        i += 1;
    }
    ok
}
/// Split one DMA read at the physical end. A full PMA stream is legal.
pub fn span(get: u64, available: u64, size: u64, overflow: bool) -> Option<(u64, u64, u64)> {
    if overflow || get >= size || available > size {
        return None;
    }
    let tail = size - get;
    if available < tail {
        Some((available, 0, get + available))
    } else {
        let rest = available - tail;
        Some((tail, rest, rest))
    }
}
/// Profile supplies byte offsets for SM, tensor, L2 and HBM in a counter image.
pub fn deltas(words: &[u32], previous: &mut [u32; 4], offsets: [u32; 4]) -> Option<[u32; 4]> {
    let mut i = 0;
    let mut next = [0; 4];
    let mut out = [0; 4];
    let mut ok = true;
    while i < 4 {
        let j = (offsets[i] >> 2) as usize;
        if offsets[i] & 3 != 0 || j >= words.len() {
            ok = false;
        } else {
            next[i] = words[j];
            out[i] = words[j].wrapping_sub(previous[i]);
        }
        i += 1;
    }
    if ok {
        *previous = next;
        Some(out)
    } else {
        None
    }
}
/// tinygrad runtime/ops_nv.py (MIT), logical GPC order and two SMs per TPC.
pub fn sm_base(bw: bool, g: u32, t: u32, sm: u32, count: u32, max: u32) -> Option<u32> {
    if g >= 63 || sm >= 2 || t >= count || count > max || max > 16 {
        return None;
    }
    if bw {
        Some(0x200000 + g * 0x4000 + 0x800 + (t * 2 + sm) * 0x200)
    } else {
        Some(
            0x180000
                + g * 0x4000
                + (max - count + t) * 0x200
                + if sm == 0 { 0x400 } else { 0x1000 },
        )
    }
}

/// Indexed PC sampler register programs. The caller owns submission and
/// separates global, per-TPC and per-SM phases at RM batch boundaries.
pub fn global_write(bw: bool, i: u32, n: u32) -> Option<(u32, u32)> {
    if n == 0 || n > 63 {
        return None;
    }
    if bw {
        match i {
            0..=9 => Some((0x2b1128 + i * 4, if i & 1 == 0 { 480 } else { 0x80000000 })),
            10 => Some((0x2b0a24, 0x04000001)),
            11 => Some((0x2b0a10, 0x80000002)),
            _ => None,
        }
    } else if i < n * 2 {
        Some((0x24a65c + i * 4, u32::MAX))
    } else if i == n * 2 {
        Some((0x24a620, 0x2000007))
    } else {
        None
    }
}
pub fn sm_write(bw: bool, g: u32, t: u32, sm: u32, i: u32) -> Option<(u32, u32)> {
    if g >= 63 || t >= 16 || sm >= 2 {
        return None;
    }
    match i {
        0 => Some((0x128, (g << 5) | (t << 1) | sm)),
        1 => Some((0x40, 0x19181716)),
        2 => Some((0x48, 0x1d1c1b1a)),
        3 => Some((0x50, 0x1e201f)),
        4 => Some((0xec, 1)),
        5 => Some((0x6c, 2)),
        6 => Some((0x9c, 5)),
        7 => Some((0x108, if bw { 0xa0 } else { 0x20 })),
        8 if bw => Some((0x120, 0x100000)),
        _ => None,
    }
}
pub fn valid_mode(mode: u32) -> bool {
    mode <= 1
}

/// Select only register families with a known PC packet format.
pub fn register_family(architecture: u32) -> Option<bool> {
    match architecture {
        0x170 | 0x180 | 0x190 => Some(false),
        0x1a0 | 0x1b0 => Some(true),
        _ => None,
    }
}
