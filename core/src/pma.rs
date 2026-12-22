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

/// Register layouts selected by both architecture and implementation.
#[derive(Clone, Copy)]
pub enum Variant {
    Legacy,
    Gb202,
    Gb100,
    Gb20b,
}

pub fn variant(arch: u32, implementation: u32) -> Option<Variant> {
    match arch {
        0x170 | 0x180 | 0x190 => Some(Variant::Legacy),
        0x1a0 => Some(Variant::Gb100),
        0x1b0 if implementation == 0xb => Some(Variant::Gb20b),
        0x1b0 => Some(Variant::Gb202),
        _ => None,
    }
}

/// Physical selectors may contain holes even when logical counts are dense.
pub fn sm_base_for(
    v: Variant,
    g: u32,
    phys_tpc: u32,
    sm: u32,
    count: u32,
    max: u32,
) -> Option<u32> {
    if g >= 63 || sm >= 2 || phys_tpc >= 16 || count > max || max > 16 {
        return None;
    }
    match v {
        Variant::Legacy => sm_base(false, g, phys_tpc, sm, count, max),
        Variant::Gb202 => Some(0x200000 + g * 0x4000 + 0x800 + (phys_tpc * 2 + sm) * 0x200),
        Variant::Gb100 => {
            Some(0x180000 + g * 0x8000 + (if sm == 0 { 0xa00 } else { 0x1e00 }) + phys_tpc * 0x200)
        }
        Variant::Gb20b => {
            Some(0x180000 + g * 0x4000 + (if sm == 0 { 0x400 } else { 0x1000 }) + phys_tpc * 0x200)
        }
    }
}

pub fn global_write_for(v: Variant, i: u32, n: u32) -> Option<(u32, u32)> {
    if n == 0 || n > 63 {
        return None;
    }
    let pair = match v {
        Variant::Legacy => return global_write(false, i, n),
        Variant::Gb202 => return global_write(true, i, n),
        Variant::Gb100 => (0x1e000000, 0x800),
        Variant::Gb20b => (0x8, 0x400),
    };
    if i >= 15 {
        return None;
    }
    match i {
        0 => Some((0x2b1158, 0)),
        1 => Some((0x2b115c, 0)),
        2 => Some((0x2b1170, 0)),
        3..=8 => Some((
            0x2b1128 + (i - 3) * 4,
            if i & 1 == 1 { pair.0 } else { pair.1 },
        )),
        9 => Some((0x2b1140, 0)),
        10 => Some((0x2b1144, 0)),
        11 => Some((0x424304, 0)),
        12 => Some((0x424304, 0x80808a)),
        13 => Some((0x2b0a24, 0x04000001)),
        14 => Some((0x2b0a10, 0x80000002)),
        _ => None,
    }
}

pub fn sm_write_for(v: Variant, g: u32, logical_tpc: u32, sm: u32, i: u32) -> Option<(u32, u32)> {
    if g >= 63 || logical_tpc >= 16 || sm >= 2 {
        return None;
    }
    let (control, mux) = match v {
        Variant::Legacy => return sm_write(false, g, logical_tpc, sm, i),
        Variant::Gb202 => return sm_write(true, g, logical_tpc, sm, i),
        Variant::Gb100 => (0x20, 0x1e001f),
        Variant::Gb20b => (0xa0, 0x1e201f),
    };
    if i >= 21 {
        return None;
    }
    match i {
        0 => Some((0xec, 1)),
        1 => Some((0x6c, 2)),
        2 => Some((0x108, control)),
        3 => Some((0x120, 0x100000)),
        4 => Some((0x100, 0)),
        5..=9 => Some((0xcc + (i - 5) * 4, 0)),
        10..=15 => Some((0x40 + (i - 10) * 4, 0)),
        16 => Some((0x40, 0x19181716)),
        17 => Some((0x48, 0x1d1c1b1a)),
        18 => Some((0x50, mux)),
        19 => Some((0x128, (g << 5) | (logical_tpc << 1) | sm)),
        20 => Some((0x9c, 5)),
        _ => None,
    }
}

pub fn gpc_router_reset(v: Variant, g: u32, i: u32) -> Option<(u32, u32)> {
    if g >= 63 {
        return None;
    }
    match v {
        Variant::Gb100 => {
            if i >= 5 {
                return None;
            }
            let base = 0x180600 + g * 0x8000;
            match i {
                0 => Some((base + 0x108, 0)),
                1 => Some((base + 0x110, 0)),
                2 => Some((base + 0x120, 0)),
                3 => Some((base + 0x100, 0)),
                4 => Some((base + 0xec, 1)),
                _ => None,
            }
        }
        Variant::Gb20b => {
            if i >= 10 {
                return None;
            }
            let base = 0x180000 + g * 0x4000 + if i < 5 { 0 } else { 0x200 };
            let step = if i < 5 { i } else { i - 5 };
            match step {
                0 => Some((base + 0x108, 0)),
                1 => Some((base + 0x110, 0)),
                2 => Some((base + 0x120, 0)),
                3 => Some((base + 0x100, 0)),
                4 => Some((base + 0xec, 1)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// SM0, SM1, FBP and SYS (GPC on GB202) PMM units.
pub fn pmm_domains(v: Variant) -> Option<[u32; 4]> {
    match v {
        Variant::Legacy => None,
        Variant::Gb202 => Some([0x200800, 0x200a00, 0x180400, 0x200000]),
        Variant::Gb100 => Some([0x180a00, 0x181e00, 0x201800, 0x24c000]),
        Variant::Gb20b => Some([0x180400, 0x181000, 0x200200, 0x240000]),
    }
}

pub fn pmm_program_write(base: u32, i: u32) -> Option<(u32, u32)> {
    if base & 3 != 0 || base > u32::MAX - 0xec || i >= 9 {
        return None;
    }
    let (offset, value) = match i {
        0 => (0x9c, 0),
        1 => (0xec, 1),
        2 => (0x50, 0x1b1a1918),
        3 => (0x40, 0x00001d1c),
        4 => (0x20, 0x0c10003f),
        5 => (0x30, 0x08000000),
        6 => (0x34, 0x0a000000),
        7 => (0x6c, 2),
        8 => (0x9c, 5),
        _ => return None,
    };
    Some((base + offset, value))
}

pub fn pmm_counter_profile(v: Variant) -> Option<[u32; 9]> {
    let [sm0, sm1, fbp, sys] = pmm_domains(v)?;
    Some([
        sm0 + 0x9c,
        5,
        sm0 + 0x9c,
        0,
        sm0 + 0x78,
        sm1 + 0x78,
        fbp + 0x78,
        sys + 0x78,
        sm0 + 0xbc,
    ])
}
