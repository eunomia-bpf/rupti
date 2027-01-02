//! OpenRM ctrlb0ccprofiler.h and ctrl2080gpu.h. All limits are exclusive.
#![forbid(unsafe_code)]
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

// GraphBoundary.architecture uses the original symbol for the subset
// supported by the graph path. Only its name changes during extraction.
// The public sampling API extends this same predicate on both builds.
macro_rules! graph_family {
    ($name:ident) => {
        pub fn $name(architecture: u32) -> Option<bool> {
            match architecture {
                0x170 | 0x180 | 0x190 => Some(false),
                0x1a0 | 0x1b0 => Some(true),
                _ => None,
            }
        }
    };
}
#[cfg(charon)]
graph_family!(register_family);
#[cfg(charon)]
use register_family as graph_register_family;
#[cfg(not(charon))]
graph_family!(graph_register_family);
#[cfg(not(charon))]
pub use sampling_register_family as register_family;

pub fn sampling_register_family(architecture: u32) -> Option<bool> {
    match architecture {
        0x140 | 0x160 => Some(false),
        _ => graph_register_family(architecture),
    }
}

/// Register layouts selected by both architecture and implementation.
#[derive(Clone, Copy)]
pub enum Variant {
    /// Unspecified pre-Blackwell chip, retained for callers without a chip ID.
    Legacy,
    Volta,
    Turing,
    Ampere, // GA100
    Ga10x,
    Ga10b,
    Hopper,
    Ada,
    Gb202,
    Gb100,
    Gb20b,
}

pub fn variant(arch: u32, implementation: u32) -> Option<Variant> {
    match arch {
        0x140 => Some(Variant::Volta),
        0x160 => Some(Variant::Turing),
        0x170 if implementation == 0 => Some(Variant::Ampere),
        0x170 if implementation == 0xb => Some(Variant::Ga10b),
        0x170 => Some(Variant::Ga10x),
        0x180 => Some(Variant::Hopper),
        0x190 => Some(Variant::Ada),
        0x1a0 => Some(Variant::Gb100),
        0x1b0 if implementation == 0xb => Some(Variant::Gb20b),
        0x1b0 => Some(Variant::Gb202),
        _ => None,
    }
}

pub fn bank_capacity(v: Variant) -> u32 {
    match v {
        Variant::Gb202 => 16,
        Variant::Gb100 => 10,
        Variant::Hopper => 9,
        _ => 6,
    }
}

/// Stream banks end before the first fixed FBP or SYS unit. GB202 has
/// eight selectors per split stream bank, separate from the PC layout.
pub fn stream_topology_valid(v: Variant, gpcs: u32, max: u32) -> bool {
    let (groups, selectors) = match v {
        Variant::Gb202 => (24, 8),
        Variant::Hopper | Variant::Gb100 => (16, bank_capacity(v)),
        _ => (32, bank_capacity(v)),
    };
    gpcs != 0 && gpcs <= groups && max != 0 && max <= selectors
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
    if g >= 63 || sm >= 2 || phys_tpc >= max || count > max || max > 16 {
        return None;
    }
    let capacity = bank_capacity(v);
    if max > capacity {
        return None;
    }
    match v {
        Variant::Legacy
        | Variant::Volta
        | Variant::Turing
        | Variant::Ampere
        | Variant::Ga10x
        | Variant::Ga10b
        | Variant::Ada => sm_base(false, g, phys_tpc, sm, count, max),
        Variant::Hopper => {
            Some(0x180000 + g * 0x8000 + (if sm == 0 { 0xa00 } else { 0x1c00 }) + phys_tpc * 0x200)
        }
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
        Variant::Legacy
        | Variant::Volta
        | Variant::Turing
        | Variant::Ampere
        | Variant::Ga10x
        | Variant::Ga10b
        | Variant::Ada => return global_write(false, i, n),
        Variant::Gb202 => return global_write(true, i, n),
        Variant::Hopper => {
            return match i {
                0 => Some((0x24ab38, 0)),
                1 => Some((0x24ab3c, 0)),
                2 => Some((0x24ab50, 0)),
                3..=8 => Some((
                    0x24ab08 + (i - 3) * 4,
                    if i & 1 == 1 { 0x1e000000 } else { 0x800 },
                )),
                9 => Some((0x24ab20, 0)),
                10 => Some((0x24ab24, 0)),
                11 => Some((0x424304, 0)),
                12 => Some((0x424304, 0x8080_808a)),
                13 => Some((0x24aa44, 0x04000001)),
                14 => Some((0x24aa20, 0x80000002)),
                _ => None,
            }
        }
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
        12 => Some((
            0x424304,
            if matches!(v, Variant::Gb100) {
                0x8080_808a
            } else {
                0x80808a
            },
        )),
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
        Variant::Legacy
        | Variant::Volta
        | Variant::Turing
        | Variant::Ampere
        | Variant::Ga10x
        | Variant::Ga10b
        | Variant::Hopper
        | Variant::Ada => return sm_write(false, g, logical_tpc, sm, i),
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

/// Resolve the first active GPC and physical TPC for the initial PMM program.
pub fn initial_domains(v: Variant, gpcs: u32, max: u32, masks: &[u32; 32]) -> Option<[u32; 4]> {
    let [mut a, mut b, fbp, sys] = pmm_domains(v)?;
    if matches!(
        v,
        Variant::Hopper | Variant::Gb100 | Variant::Gb202 | Variant::Gb20b
    ) {
        let (g, t, _) = pmm_stream_tpc_slot(gpcs, max, masks, 0)?;
        a = pmm_stream_unit(v, g, t, 0)?.0;
        b = pmm_stream_unit(v, g, t, 1)?.0;
    }
    Some([a, b, fbp, sys])
}

/// SM0, SM1, FBP and SYS PMM units.
pub fn pmm_domains(v: Variant) -> Option<[u32; 4]> {
    match v {
        Variant::Legacy => None,
        Variant::Gb202 => Some([0x200800, 0x201800, 0x180400, 0x263000]),
        Variant::Gb100 => Some([0x180a00, 0x181e00, 0x201800, 0x24c000]),
        Variant::Hopper => Some([0x180a00, 0x181c00, 0x200800, 0x260000]),
        Variant::Volta
        | Variant::Turing
        | Variant::Ampere
        | Variant::Ga10x
        | Variant::Ga10b
        | Variant::Ada
        | Variant::Gb20b => Some([0x180400, 0x181000, 0x200200, 0x240000]),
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
    pmm_counter_profile_at(pmm_domains(v)?)
}

pub fn pmm_counter_profile_at(domains: [u32; 4]) -> Option<[u32; 9]> {
    let [sm0, sm1, fbp, sys] = domains;
    if (sm0 | sm1 | fbp | sys) > 0x1fff_ffff {
        return None;
    }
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

pub fn pc_enable_value(v: Variant) -> u32 {
    match v {
        Variant::Gb100 => 0x0f,
        Variant::Gb20b => 0x0b,
        _ => 1,
    }
}

pub fn pm_stream_enable_write(v: Variant, i: u32) -> Option<(u32, u32)> {
    match v {
        Variant::Gb100 | Variant::Gb202 | Variant::Gb20b => match i {
            0 => Some((0x2b111c, 1)),
            1 => Some((0x2b0a24, 0x04000001)),
            2 => Some((0x2b0a10, 0x80000002)),
            _ => None,
        },
        Variant::Hopper => match i {
            0 => Some((0x24aafc, 1)),
            1 => Some((0x24aa44, 0x04000001)),
            2 => Some((0x24aa20, 0x80000002)),
            _ => None,
        },
        _ if i == 0 => Some((0x24a620, 0x02000007)),
        _ => None,
    }
}

#[allow(clippy::manual_range_contains)]
pub fn pm_interval_valid(interval_ns: u64) -> bool {
    interval_ns >= 50_000 && interval_ns <= 100_000_000
}

/// Convert cycles to whole nanoseconds, rounding down only after scaling.
pub fn sysclk_cycles_to_ns(cycles: u64, sysclk_khz: u32) -> Option<u64> {
    if sysclk_khz == 0 {
        return None;
    }
    let ns = (cycles as u128 * 1_000_000) / sysclk_khz as u128;
    if ns > u64::MAX as u128 {
        None
    } else {
        Some(ns as u64)
    }
}

/// Monotone producer/consumer cursors. Advance a lagging reader to the
/// oldest complete sample and retain the loss indication until reported.
pub struct SampleRing {
    pub read: u64,
    pub overflow: bool,
}
impl SampleRing {
    pub fn catch_up(self, published: u64, capacity: u64) -> Self {
        if published > capacity && self.read < published - capacity {
            Self {
                read: published - capacity,
                overflow: true,
            }
        } else {
            self
        }
    }
    pub fn index(sequence: u64, capacity: u64) -> u64 {
        if capacity == 0 {
            0
        } else {
            sequence % capacity
        }
    }
}

/// Exact rational percentage. Zero exposure yields zero. Clamp inconsistent
/// hardware snapshots before scaling. The largest product fits in 40 bits.
pub fn percentage(events: u32, exposure: u64) -> (u64, u128) {
    if exposure == 0 {
        (0, 1)
    } else if events as u64 >= exposure {
        (100, 1)
    } else {
        (events as u64 * 100, exposure as u128)
    }
}

/// Exact rational rate in events/second over `elapsed_ns`. Zero duration yields
/// `(0, 1)`. The numerator is `u128`: a 32-bit sector count scaled by 32 bytes
/// and 10^9 ns/s reaches ~1.4e20, past `u64::MAX`.
pub fn rate_per_second(events: u32, elapsed_ns: u64) -> (u128, u128) {
    if elapsed_ns == 0 {
        (0, 1)
    } else {
        (events as u128 * 1_000_000_000, elapsed_ns as u128)
    }
}

/// Exact rational rate in bytes/second for a 32-byte-sector counter.
pub fn sector_rate(sectors: u32, elapsed_ns: u64) -> (u128, u128) {
    if elapsed_ns == 0 {
        (0, 1)
    } else {
        (sectors as u128 * 32 * 1_000_000_000, elapsed_ns as u128)
    }
}

/// Exact rational average per-partition rate in events/second over `elapsed_ns`,
/// normalizing by `partitions` (clamped to `>= 1`) with a denominator of at most 96 bits.
/// Zero duration yields `(0, 1)`.
pub fn avg_rate_per_second(events: u32, elapsed_ns: u64, partitions: u32) -> (u128, u128) {
    if elapsed_ns == 0 {
        return (0, 1);
    }
    let parts = if partitions == 0 {
        1u128
    } else {
        partitions as u128
    };
    (events as u128 * 1_000_000_000, elapsed_ns as u128 * parts)
}

/// Values outside the representable range are unavailable.
fn peak_rate(units: u32, khz: u32, scale: u32) -> u64 {
    let rate = units as u128 * khz as u128 * scale as u128;
    if rate > u64::MAX as u128 {
        0
    } else {
        rate as u64
    }
}

/// Discrete devices report a half-rate DDR clock in MEMORY_CLOCK_RATE.
/// Unified LPDDR variants and integrated GPUs report an effective transfer
/// rate and have no discrete dram__bytes metric, even with a known bus width.
pub fn is_discrete_dram_device(variant: Option<Variant>, integrated: Option<u32>) -> bool {
    match variant {
        Some(Variant::Ga10b | Variant::Gb20b) => false,
        Some(_) => !matches!(integrated, Some(1)),
        None => matches!(integrated, Some(0)),
    }
}

/// DDR transfers two bus widths per memory clock.
pub fn peak_dram_bytes_per_sec(bus_width_bits: u32, mclk_khz: u32) -> u64 {
    if bus_width_bits & 7 != 0 {
        return 0;
    }
    peak_rate(bus_width_bits / 8, mclk_khz, 2_000)
}

/// Per-slice lts__t_sectors.avg.peak_sustained, in sectors per LTS clock.
/// GA100, discrete GA10x and GA10B have different tag throughput.
pub fn peak_lts_sectors_per_sec(variant: Variant, lts_count: u32, ltc_clk_khz: u32) -> u64 {
    let sectors = match variant {
        Variant::Legacy => 0,
        Variant::Volta | Variant::Turing | Variant::Ga10x => 1,
        Variant::Ga10b | Variant::Ada | Variant::Gb202 | Variant::Gb20b => 2,
        Variant::Ampere | Variant::Hopper | Variant::Gb100 => 3,
    };
    peak_rate(lts_count, ltc_clk_khz, sectors * 1_000)
}

/// Zero denotes an unavailable or overflowing peak and cannot certify a window.
/// True when the window's peak count fits in a 32-bit counter without modulo-2^32 wrap.
pub fn throughput_window_representable(peak_per_sec: u64, elapsed_ns: u64) -> bool {
    peak_per_sec != 0
        && (peak_per_sec as u128) * (elapsed_ns as u128) <= (u32::MAX as u128) * 1_000_000_000
}

/// Mixed-port L2 tag bursts can exceed sustained LTS throughput. Reserve
/// at least four sectors per slice per cycle on every supported SKU.
pub const LTS_BURST_HEADROOM: u64 = 4;

/// DRAM peak bytes/second against the 32-byte sector counter limit: the
/// peak sector count (`peak_bps / 32` per second) must fit in `u32::MAX`
/// sectors over the window, exactly as `throughput_window_representable`
/// bounds bytes. `d[3]`, `d[9]`, `d[10]` are raw sector counts.
pub fn dram_window_representable(peak_dram_bps: u64, elapsed_ns: u64) -> bool {
    peak_dram_bps != 0
        && (peak_dram_bps as u128) * (elapsed_ns as u128) <= (u32::MAX as u128) * 32 * 1_000_000_000
}

pub fn lts_window_representable(peak_lts_sps: u64, elapsed_ns: u64) -> bool {
    // Scale the limit so even two maximal u64 inputs fit in u128.
    peak_lts_sps != 0
        && (peak_lts_sps as u128) * (elapsed_ns as u128)
            <= (u32::MAX as u128) * 1_000_000_000 / (LTS_BURST_HEADROOM as u128)
}

fn sampled_dram_throughput(sectors: u32, peak_bps: u64, elapsed_ns: u64) -> (u128, u128) {
    if !dram_window_representable(peak_bps, elapsed_ns) {
        return (0, 1);
    }
    let (num, den) = throughput_pct_of_peak(sectors as u64 * 32, peak_bps, elapsed_ns);
    (num as u128, den)
}

/// Floor to 10^-8 percentage points. Even u64::MAX * 10^19 fits in u128.
/// Comparing before narrowing preserves strict sub-peak results.
pub fn throughput_pct_of_peak(count: u64, peak_per_sec: u64, elapsed_ns: u64) -> (u64, u128) {
    let exposure = peak_per_sec as u128 * elapsed_ns as u128;
    if exposure == 0 {
        return (0, 1);
    }
    let scaled = count as u128 * 10_000_000_000_000_000_000 / exposure;
    if scaled >= 10_000_000_000 {
        (100, 1)
    } else {
        (scaled as u64, 100_000_000)
    }
}

/// A periodic image has one elapsed word (group 0) and tensor cycles
/// from group 1; the slot 0 + slot 3 combination programs both banks in
/// a single pass, so metric 5 is periodic-capable (#86).
pub fn periodic_metric_slot_mask(metric: u32) -> u32 {
    metric_slot_mask(metric)
}

/// Bitmask of hardware counter slots (`delta[0..20]`) required to evaluate
/// canonical metric `metric`. Returns `0` for unknown metric IDs so metric
/// spellings and aliases decouple cleanly from the 20-bit counter-slot plan.
pub fn metric_slot_mask(metric: u32) -> u32 {
    match metric {
        0 => 1 << 0,
        1 => 1 << 4,
        2 => 1 << 5,
        3 => (1 << 0) | (1 << 6),
        4 => 1 << 1,
        5 => (1 << 1) | (1 << 4),
        6 => 1 << 7,
        7 => 1 << 2,
        8 => (1 << 2) | (1 << 8),
        9 => 1 << 3,
        10..=15 => 1u32 << (metric - 1),
        16..=20 => (1 << 6) | (1u32 << (metric - 1)),
        21 => (1 << 0) | (1 << 4),
        22 => (1 << 4) | (1 << 5),
        23 => 1 << 4,
        24 => 1 << 3,
        25 => 1 << 9,
        26 => 1 << 10,
        27 => 1 << 11,
        28 => 1 << 12,
        29 => 1 << 13,
        30 => 1 << 14,
        31 => 1 << 2,
        32 => 1 << 3,
        33 => 1 << 9,
        34 => 1 << 10,
        43 => 1 << 1,
        44 => (1 << 4) | (1 << 6),
        45 => 1 << 6,
        46 => 1 << 4,
        47 => (1 << 13) | (1 << 14),
        48 => 1 << 3,
        49 => 1 << 9,
        50 => 1 << 10,
        51 => 1 << 2,
        52 => 1 << 7,
        53 => 1 << 3,
        54 => 1 << 9,
        55 => 1 << 10,
        56 => 1 << 2,
        57 => 1 << 7,
        _ => 0,
    }
}

/// Evaluate a sample without device peaks. Throughput percentages default to zero.
pub fn eval_metric(
    metric: u32,
    d: &[u32; 20],
    peak_warps: u32,
    elapsed_ns: u64,
    sm0_partitions: u32,
) -> (u128, u128) {
    eval_metric_with_peaks(metric, d, peak_warps, elapsed_ns, sm0_partitions, 0, 0)
}

/// Raw words 0..4 retain the original collector ABI. Additional signals are
/// issued, active warps, L1 sectors, L2 hits, DRAM reads/writes, NVLink RX/TX,
/// PCIe reads/writes and five warp stall reasons, in that order.
/// Canonical IDs 0..21 are raw/percentage counters, 21..23 are derived SM
/// `%_of_peak_sustained_elapsed` percentages, 23 is per-partition GPC/SM clock
/// Hz normalized by `sm0_partitions.max(1)`, and 24..31 are `.sum.per_second`
/// rates. IDs 31..35 normalize LTS sectors and DRAM total/read/write bytes.
/// Widen a `(u64, u128)` exact rational to `(u128, u128)`.
fn widen(v: (u64, u128)) -> (u128, u128) {
    (v.0 as u128, v.1)
}

pub fn eval_metric_with_peaks(
    metric: u32,
    d: &[u32; 20],
    peak_warps: u32,
    elapsed_ns: u64,
    sm0_partitions: u32,
    peak_dram_bps: u64,
    peak_lts_sps: u64,
) -> (u128, u128) {
    match metric {
        0 => (d[0] as u128, 1),
        1 => (d[4] as u128, 1),
        2 => (d[5] as u128, 1),
        3 => widen(percentage(d[6], d[0] as u64 * peak_warps as u64)),
        4 => (d[1] as u128, 1),
        // Tensor watchbus has 4 SMSPs per SM: 4 * elapsed cycles of exposure.
        5 => widen(percentage(d[1], d[4] as u64 * 4)),
        6 => (d[7] as u128, 1),
        7 => (d[2] as u128, 1),
        8 => widen(percentage(d[8], d[2] as u64)),
        // d[3], d[9], d[10] are raw 32-byte sector counts.
        9 => (d[3] as u128 * 32, 1),
        10 => (d[9] as u128 * 32, 1),
        11 => (d[10] as u128 * 32, 1),
        12..=15 => (d[(metric - 1) as usize] as u128, 1),
        16..=20 => widen(percentage(d[(metric - 1) as usize], d[6] as u64)),
        21 => widen(percentage(d[0], d[4] as u64)),
        22 => widen(percentage(d[5], d[4] as u64 * 4)),
        23 => avg_rate_per_second(d[4], elapsed_ns, sm0_partitions),
        24 => sector_rate(d[3], elapsed_ns),
        25 => sector_rate(d[9], elapsed_ns),
        26 => sector_rate(d[10], elapsed_ns),
        27 => rate_per_second(d[11], elapsed_ns),
        28 => rate_per_second(d[12], elapsed_ns),
        29 => rate_per_second(d[13], elapsed_ns),
        30 => rate_per_second(d[14], elapsed_ns),
        31 => {
            if lts_window_representable(peak_lts_sps, elapsed_ns) {
                widen(throughput_pct_of_peak(
                    d[2] as u64,
                    peak_lts_sps,
                    elapsed_ns,
                ))
            } else {
                (0, 1)
            }
        }
        32 => sampled_dram_throughput(d[3], peak_dram_bps, elapsed_ns),
        33 => sampled_dram_throughput(d[9], peak_dram_bps, elapsed_ns),
        34 => sampled_dram_throughput(d[10], peak_dram_bps, elapsed_ns),
        _ => (0, 1),
    }
}

/// Canonical formulas are distinct from the physical counter bitmap in
/// the wire format. Duration depends only on the sample timestamps.
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum Formula {
    Counter(u32),
    Duration,
    PcieTotal,
    ActiveWarps,
    Rate(u32),
    WarpsAvgElapsed,
    PcieBytesRate,
    Sectors(u32),
    TBytes(u32),
    TBytesRate(u32),
}

pub fn formula(id: u32) -> Option<Formula> {
    match id {
        35 => Some(Formula::Duration),
        36 => Some(Formula::PcieTotal),
        37 => Some(Formula::ActiveWarps),
        38 => Some(Formula::Rate(0)),
        39 => Some(Formula::Rate(5)),
        40 => Some(Formula::Rate(7)),
        41 => Some(Formula::Rate(2)),
        43 => Some(Formula::Rate(1)),
        44 => Some(Formula::WarpsAvgElapsed),
        45 => Some(Formula::Rate(6)),
        46 => Some(Formula::Rate(4)),
        47 => Some(Formula::PcieBytesRate),
        48 => Some(Formula::Sectors(3)),
        49 => Some(Formula::Sectors(9)),
        50 => Some(Formula::Sectors(10)),
        51 => Some(Formula::TBytes(2)),
        52 => Some(Formula::TBytes(7)),
        53 => Some(Formula::Rate(3)),
        54 => Some(Formula::Rate(9)),
        55 => Some(Formula::Rate(10)),
        56 => Some(Formula::TBytesRate(2)),
        57 => Some(Formula::TBytesRate(7)),
        _ if periodic_metric_slot_mask(id) != 0 => Some(Formula::Counter(id)),
        _ => None,
    }
}

pub fn formula_bit(id: u32) -> u64 {
    if id < 64 && formula(id).is_some() {
        1u64 << id
    } else {
        0
    }
}

pub fn formula_slots(f: Formula) -> u32 {
    match f {
        Formula::Counter(id) => periodic_metric_slot_mask(id),
        Formula::Duration => 0,
        Formula::PcieTotal => (1 << 13) | (1 << 14),
        Formula::ActiveWarps => 1 << 6,
        Formula::Rate(slot) if slot < 20 => 1 << slot,
        Formula::WarpsAvgElapsed => (1 << 4) | (1 << 6),
        Formula::PcieBytesRate => (1 << 13) | (1 << 14),
        Formula::Sectors(slot) if slot < 20 => 1 << slot,
        Formula::TBytes(slot) if slot < 20 => 1 << slot,
        Formula::TBytesRate(slot) if slot < 20 => 1 << slot,
        _ => 0,
    }
}

pub fn eval_formula(
    id: u32,
    d: &[u32; 20],
    peak: u32,
    ns: u64,
    parts: u32,
    dram: u64,
    lts: u64,
) -> (u128, u128) {
    match formula(id) {
        Some(Formula::Duration) => (ns as u128, 1),
        Some(Formula::PcieTotal) => ((d[13] as u128 + d[14] as u128), 1),
        Some(Formula::ActiveWarps) => (d[6] as u128, 1),
        Some(Formula::Rate(slot)) if slot < 20 => rate_per_second(d[slot as usize], ns),
        Some(Formula::WarpsAvgElapsed) => widen(percentage(d[6], d[4] as u64 * peak as u64)),
        Some(Formula::PcieBytesRate) => {
            if ns == 0 {
                (0, 1)
            } else {
                ((d[13] as u128 + d[14] as u128) * 1_000_000_000, ns as u128)
            }
        }
        Some(Formula::Sectors(slot)) if slot < 20 => (d[slot as usize] as u128, 1),
        Some(Formula::TBytes(slot)) if slot < 20 => (d[slot as usize] as u128 * 32, 1),
        Some(Formula::TBytesRate(slot)) if slot < 20 => sector_rate(d[slot as usize], ns),
        Some(Formula::Counter(metric)) => {
            eval_metric_with_peaks(metric, d, peak, ns, parts, dram, lts)
        }
        _ => (0, 1),
    }
}

/// Maximum resident warps per SM for each supported GPU family.
pub fn max_warps_per_sm(v: Variant) -> u32 {
    match v {
        Variant::Legacy => 0,
        Variant::Turing => 32,
        Variant::Ga10x | Variant::Ga10b | Variant::Ada | Variant::Gb202 | Variant::Gb20b => 48,
        Variant::Volta | Variant::Ampere | Variant::Hopper | Variant::Gb100 => 64,
    }
}

/// Device-wide peak warps for occupancy normalization, overflow-safe.
pub fn peak_warps(v: Variant, sm_count: u32) -> u32 {
    let total = (sm_count as u64) * (max_warps_per_sm(v) as u64);
    if total > u32::MAX as u64 {
        u32::MAX
    } else {
        total as u32
    }
}

/// Fifteen additional aligned PMM counter registers extending the five basic
/// counters for register snapshots. Periodic support is reported separately.
pub fn pmm_extra_registers(v: Variant) -> Option<[u32; 15]> {
    pmm_extra_registers_at(pmm_domains(v)?)
}

pub fn pmm_extra_registers_at(domains: [u32; 4]) -> Option<[u32; 15]> {
    let [sm0, sm1, fbp, sys] = domains;
    if (sm0 | sm1 | fbp | sys) > 0x1fff_ffff {
        return None;
    }
    Some([
        sm0 + 0x70,
        sm1 + 0x70,
        sm0 + 0x74,
        fbp + 0x70,
        fbp + 0x74,
        fbp + 0x7c,
        sys + 0x70,
        sys + 0x74,
        sys + 0x7c,
        sys + 0x80,
        sm0 + 0x7c,
        sm0 + 0x80,
        sm0 + 0x84,
        sm1 + 0x7c,
        sm1 + 0x80,
    ])
}

/// Convert a validated GPU time-interval period (ns) to 108 MHz PMASYS
/// fixed-frequency periodic trigger ticks (`interval_ns * 108 / 1000`).
pub fn pm_periodic_ticks(v: Variant, interval_ns: u64) -> Option<u64> {
    if !pm_interval_valid(interval_ns) {
        return None;
    }
    match v {
        Variant::Hopper | Variant::Ada | Variant::Gb100 | Variant::Gb202 | Variant::Gb20b => {
            Some((interval_ns * 108) / 1000)
        }
        _ => None,
    }
}

/// Indexed PMASYS-only register-op writes `(offset, value, mask)` that arm
/// Hopper, Ada, and Blackwell autonomous hardware periodic PMA DMA streaming.
/// Individual PMM stream units are programmed exclusively by `pmm_stream_unit`
/// with a dedicated SYS tag on GB202 at 0x263000.
pub fn pm_periodic_setup_write(v: Variant, interval_ns: u64, i: u32) -> Option<(u32, u32, u32)> {
    let ticks = pm_periodic_ticks(v, interval_ns)?;
    let all = u32::MAX;
    match v {
        Variant::Gb100 | Variant::Gb202 | Variant::Gb20b => match i {
            0 => Some((0x2b111c, 0, 1)),
            1 => Some((0x2b0a24, 0, all)),
            2 => Some((0x2b0a10, 0x8000_0002, all)),
            3 => Some((0x2b111c, 0x0010_0000, 0x0010_0000)),
            4 => Some((0x2b1158, 0, all)),
            5 => Some((0x2b115c, 0, all)),
            6 => Some((0x2b1170, 0, all)),
            7 => Some((0x2b1128, all, all)),
            8 => Some((0x2b112c, all, all)),
            9 => Some((0x2b1130, all, all)),
            10 => Some((0x2b1134, all, all)),
            11 => Some((0x2b1140, all, all)),
            12 => Some((0x2b1144, all, all)),
            13 => Some((0x2b1174, 0, all)),
            14 => Some((0x2b1178, 0, all)),
            15 => Some((0x2b117c, 0, all)),
            16 => Some((0x2b1120, ticks as u32, all)),
            17 => Some((0x2b1124, (ticks >> 32) as u32, all)),
            18 => Some((0x2b111c, 0x0010_0106, all)),
            19 => Some((0x2b0a24, 0x0400_0000, all)),
            20 => Some((0x2b0a10, 0x8000_0002, all)),
            21 => Some((0x2b0a24, 1, 1)),
            22 => Some((0x2b111c, 1, 1)),
            _ => None,
        },
        Variant::Hopper => match i {
            0 => Some((0x24aafc, 0, 1)),
            1 => Some((0x24aa44, 0, all)),
            2 => Some((0x24aa20, 0x8000_0002, all)),
            3 => Some((0x24aafc, 0x0010_0000, 0x0010_0000)),
            4 => Some((0x24ab38, 0, all)),
            5 => Some((0x24ab3c, 0, all)),
            6 => Some((0x24ab50, 0, all)),
            7 => Some((0x24ab08, all, all)),
            8 => Some((0x24ab0c, all, all)),
            9 => Some((0x24ab10, all, all)),
            10 => Some((0x24ab14, all, all)),
            11 => Some((0x24ab20, all, all)),
            12 => Some((0x24ab24, all, all)),
            13 => Some((0x24ab54, 0, all)),
            14 => Some((0x24ab58, 0, all)),
            15 => Some((0x24ab5c, 0, all)),
            16 => Some((0x24ab00, ticks as u32, all)),
            17 => Some((0x24ab04, (ticks >> 32) as u32, all)),
            18 => Some((0x24aafc, 0x0010_0106, all)),
            19 => Some((0x24aa44, 0x0400_0000, all)),
            20 => Some((0x24aa20, 0x8000_0002, all)),
            21 => Some((0x24aa44, 1, 1)),
            22 => Some((0x24aafc, 1, 1)),
            _ => None,
        },
        Variant::Ada => match i {
            0 => Some((0x24a694, 0, 1)),
            1 => Some((0x24a620, 0, 1)),
            2 => Some((0x24a63c, 0x0000_1700, 0x0000_3f00)),
            3..=14 => Some((0x24a65c + (i - 3) * 4, all, all)),
            15..=20 => Some((0x24a6b8 + (i - 15) * 4, all, all)),
            21 => Some((0x24a698, ticks as u32, all)),
            22 => Some((0x24a69c, 0, all)),
            23 => Some((0x24a72c, 0, all)),
            24 => Some((0x24a694, 0x0000_0046, all)),
            25 => Some((0x24a620, 0x0200_0007, all)),
            26 => Some((0x24a694, 1, 1)),
            _ => None,
        },
        _ => None,
    }
}

/// First `pm_periodic_setup_write` index that arms the periodic trigger pulse.
pub fn pm_periodic_start_index(v: Variant) -> Option<u32> {
    match v {
        Variant::Gb100 | Variant::Gb202 | Variant::Gb20b | Variant::Hopper => Some(21),
        Variant::Ada => Some(26),
        _ => None,
    }
}

/// Indexed register-op writes `(offset, value, mask)` to disarm hardware
/// periodic PMA triggering.
pub fn pm_periodic_stop_write(v: Variant, i: u32) -> Option<(u32, u32, u32)> {
    match v {
        Variant::Gb100 | Variant::Gb202 | Variant::Gb20b => match i {
            0 => Some((0x2b111c, 0, 1)),
            1 => Some((0x2b0a24, 0, 1)),
            _ => None,
        },
        Variant::Hopper => match i {
            0 => Some((0x24aafc, 0, 1)),
            1 => Some((0x24aa44, 0, 1)),
            _ => None,
        },
        Variant::Ada => match i {
            0 => Some((0x24a694, 0, 1)),
            1 => Some((0x24a620, 0, 1)),
            _ => None,
        },
        _ => None,
    }
}

/// Stream slots that require each variant's broadcast mux write.
pub fn pmm_unit_mux_slot_mask(i: u32) -> u32 {
    match i {
        0 => 1 << 2,
        1 => 0x01ff,
        2 | 4 => 1 << 10,
        3 => 1 << 9,
        5 => 1 << 12,
        _ => 0,
    }
}

pub fn mux_slots_for(v: Variant, i: u32) -> u32 {
    match v {
        Variant::Gb20b if i == 3 => 1 << 10,
        Variant::Ampere | Variant::Ga10x | Variant::Ga10b if i == 4 || i == 5 => 1 << 9,
        _ => pmm_unit_mux_slot_mask(i),
    }
}

/// Stream slots sharing the unicast mux for a logical TPC group.
pub fn pmm_tpc_mux_slot_mask(group: u32) -> u32 {
    match group {
        0 => (1 << 0) | (1 << 1),
        1 => (1 << 2) | (1 << 3),
        2 => 1 << 4,
        3 => 1 << 5,
        4 => 1 << 6,
        5 => (1 << 7) | (1 << 8),
        _ => 0,
    }
}

/// Broadcast unit-level PM signal-generator enables `(offset, value, mask)`
/// that expose SM, L1TEX, LTS, FBPA/DRAM and PCIe events on PMM watchbuses.
/// SM_PM_CTRL is set exclusively by the group-specific unicast writes.
pub fn pmm_unit_mux_write(v: Variant, i: u32) -> Option<(u32, u32, u32)> {
    match v {
        Variant::Gb202 => match i {
            0 => Some((0x42440c, 0x3000_6f6f, 0x3000_ffff)),
            2 => Some((0x17e350, 0x21, 0x1fff)),
            3 => Some((0x9a01e0, 0x6c1, 0x1ff1)),
            4 => Some((0x17e378, 0, 0xfe0)),
            5 => Some((0x879e0, 0x8000_0000, 0x8000_3fff)),
            _ => None,
        },
        Variant::Gb100 => match i {
            0 => Some((0x42440c, 0x3000_6f6f, 0x3000_ffff)),
            2 => Some((0x1c6350, 0x21, 0x1fff)),
            3 => Some((0x9a01e0, 0x561, 0x1ff1)),
            4 => Some((0x1c6378, 0, 0xfe0)),
            5 => Some((0xe6e0b4, 0x108, 0x17f)),
            _ => None,
        },
        Variant::Hopper => match i {
            0 => Some((0x42440c, 0x3000_6f6f, 0x3000_ffff)),
            2 => Some((0x17e350, 1, 0x7ff)),
            3 => Some((0x9a01e0, 0x5a1, 0xff1)),
            4 => Some((0x17e378, 0, 0x7e0)),
            5 => Some((0x879e0, 0x8000_0000, 0x8000_3fff)),
            _ => None,
        },
        Variant::Gb20b => match i {
            0 => Some((0x42440c, 0x3000_6f6f, 0x3000_ffff)),
            2 => Some((0x1c6350, 0x21, 0x1fff)),
            3 => Some((0x1c6378, 0, 0xfe0)),
            _ => None,
        },
        Variant::Ada => match i {
            0 => Some((0x419c0c, 0x3000_6f6f, 0x3000_ffff)),
            2 => Some((0x17e350, 1, 0x7ff)),
            3 => Some((0x9a01e0, 0xe1, 0xff1)),
            5 => Some((0x884f4, 0x8000_01cb, 0x8000_03ff)),
            _ => None,
        },
        Variant::Ampere | Variant::Ga10x | Variant::Ga10b => match i {
            0 => Some((0x0041_9c0c, 0x3000_6f6f, 0x3000_ffff)),
            1 => Some((0x0041_9b04, 0x00b1_8281, 0x00ff_ffff)),
            2 => Some((0x0017_e350, 0x0000_0021, 0x0000_1fff)),
            3 => Some((0x0014_0550, 0x0000_0001, 0x0000_1fff)),
            4 => Some((0x009a_01e0, 0x0000_06c1, 0x0000_1ff1)),
            5 => Some((0x009a_01e4, 0x0000_06c1, 0x0000_1ff1)),
            6 => Some((0x0008_79e0, 0x8000_0000, 0x8000_3fff)),
            _ => None,
        },
        _ => None,
    }
}

/// Single-pass periodic sampling excludes L2 hits, separate NVLink units
/// and stalls without complete passes and matching active warps (#86).
pub fn pmm_supported_counter_mask(v: Variant) -> u32 {
    match v {
        Variant::Gb100 | Variant::Hopper | Variant::Gb202 | Variant::Ada => 0x66ff,
        Variant::Gb20b => 0xf7,
        _ => 0,
    }
}

/// Only groups 0 and 1 supply complete single-pass counters.
pub fn stream_routes(v: Variant, available: u32) -> u32 {
    available
        & match v {
            Variant::Gb20b => 0x40f,
            _ => 0x160f,
        }
}

/// Physical PMM slots. DRAM needs an active FBPA, LTS a live LTC,
/// and both need a framebuffer partition. SYS PCIe is discrete only.
pub fn available_units(fbp: u32, fbpa: u32, ltc: u32, discrete: bool) -> u32 {
    let mut units = 0xf;
    if fbp != 0 && fbpa != 0 && discrete {
        units |= 1 << 9;
    }
    if fbp != 0 && ltc != 0 {
        units |= 1 << 10;
    }
    if discrete {
        units |= 1 << 12;
    }
    units
}

pub fn topology_counter_mask(
    v: Variant,
    gpcs: u32,
    max: u32,
    masks: &[u32; 32],
    available: u32,
) -> u32 {
    let mut units = stream_routes(v, available);
    if pmm_stream_tpc_slot(gpcs, max, masks, 0).is_none() {
        units &= !pmm_tpc_mux_slot_mask(0);
    }
    if pmm_stream_tpc_slot(gpcs, max, masks, 1).is_none() {
        units &= !pmm_tpc_mux_slot_mask(1);
    }
    pmm_supported_counter_mask(v) & pmm_armed_counter_mask(units)
}

/// CPOL SM_PM_CTRL fields for one metric. Inactive bytes carry 0x80.
pub fn sm_mux(v: Variant, profile: u32) -> u32 {
    let low = match profile {
        0 => 0x0080_8081,
        1 => 0x0080_8280,
        2 => 0x00b1_8080,
        3 => {
            if matches!(v, Variant::Hopper | Variant::Ada) {
                0x0080_ff80
            } else {
                0x0080_fe80
            }
        }
        4 => 0x0080_8086,
        5 => 0x0080_8680,
        6 => 0x0080_8a80,
        7 => 0x0080_8580,
        _ => 0x0080_8980,
    };
    match v {
        Variant::Hopper | Variant::Gb100 => low | 0x8000_0000,
        _ => low,
    }
}

/// Per-TPC unicast SM_PM_CTRL profiles. Only groups 0 and 1 are
/// enabled by the single-pass collector. Stall profiles require replay.
/// On Blackwell (`GB100`/`GB202`/`GB20b`), `0x0050_4304 + gpc * 0x10000` is
/// the GPC-wide TPC broadcast register; unicast logical TPC `t` is addressed
/// at `0x0050_5304 + gpc * 0x10000 + t * 0x1000`.
pub fn pmm_tpc_mux_write(
    v: Variant,
    gpc: u32,
    local_tpc: u32,
    slot: u32,
) -> Option<(u32, u32, u32)> {
    if gpc >= 63 || local_tpc >= 16 || slot >= 8 {
        return None;
    }
    // Combo codes combine conflict-free SM_PM_CTRL fields: codes 0 and 1
    // are the same-bank pairs, codes 6 and 7 the cross-bank pairs whose
    // banks and selector bytes are disjoint.
    let val = match slot {
        0 => sm_mux(v, 0) | sm_mux(v, 1),
        1 => sm_mux(v, 2) | sm_mux(v, 3),
        2 => sm_mux(v, 5),
        3 => sm_mux(v, 6),
        4 => sm_mux(v, 7),
        5 => sm_mux(v, 8),
        6 => sm_mux(v, 0) | sm_mux(v, 3),
        _ => sm_mux(v, 2) | sm_mux(v, 1),
    };
    match v {
        Variant::Gb202 | Variant::Gb20b => Some((
            0x0050_5304 + gpc * 0x10000 + local_tpc * 0x1000,
            val,
            0x00ff_ffff,
        )),
        Variant::Gb100 | Variant::Hopper => Some((
            0x0050_5304 + gpc * 0x10000 + local_tpc * 0x1000,
            val,
            0x80ff_ffff,
        )),
        Variant::Ada => Some((
            0x0050_4304 + gpc * 0x8000 + local_tpc * 0x0800,
            val,
            0x00ff_ffff,
        )),
        _ => None,
    }
}

/// Resolve logical stream TPC rank `target` (`0..192`) to `(gpc, phys_tpc,
/// local_tpc)` by scanning active TPC bits across `masks[0..gpcs]`, spilling
/// cleanly onto GPC 1+ whenever earlier GPCs are sparse.
pub fn pmm_stream_tpc_slot(
    gpcs: u32,
    max_tpc: u32,
    masks: &[u32; 32],
    target: u32,
) -> Option<(u32, u32, u32)> {
    if gpcs == 0 || gpcs > 32 || max_tpc == 0 || max_tpc > 16 || target >= 192 {
        return None;
    }
    let mut g = 0u32;
    let mut phys = 0u32;
    let mut local = 0u32;
    let mut seen = 0u32;
    while g < gpcs && g < 32 {
        if phys >= max_tpc || phys >= 16 {
            g += 1;
            phys = 0;
            local = 0;
        } else {
            if (masks[g as usize] & (1u32 << phys)) != 0 {
                if seen == target {
                    return Some((g, phys, local));
                }
                seen += 1;
                local += 1;
            }
            phys += 1;
        }
    }
    None
}

/// Zero is the unfiltered diagnostic probe. An explicit plan selects one
/// configuration per physical bank: slots 0 & 2 conflict on the `sm0`
/// PMM bank, while slots 1 & 3 conflict on both the `sm1` PMM bank and
/// `SM_PM_CTRL` byte 1. Only the same-bank pairs conflict, since they
/// need different values of one selector byte.
pub fn requested_routes(available: u32, required: u32) -> u32 {
    if required == 0 {
        return available;
    }
    let mut selected = 0;
    let mut slot = 0u32;
    while slot < 13 {
        if required & pmm_unit_counter_mask(slot) != 0 {
            selected |= 1u32 << slot;
        }
        slot += 1;
    }
    if (selected & 5) == 5 || (selected & 10) == 10 {
        return 0;
    }
    selected & available
}

/// Physical PMM descriptors. Slot 11 is reserved. Slot 12 carries PCIe only.
pub fn pmm_stream_unit(v: Variant, gpc: u32, local_tpc: u32, slot: u32) -> Option<(u32, u32, u32)> {
    if gpc >= 63 || local_tpc >= 16 {
        return None;
    }
    let (sm0_base, sm1_base, gpc_stride, dram, lts, sys) = match v {
        Variant::Gb202 => (
            0x20_0800, 0x20_1800, 0x4000, 0x18_0400, 0x18_0800, 0x26_3000,
        ),
        Variant::Gb100 => (
            0x18_0a00, 0x18_1e00, 0x8000, 0x20_1800, 0x20_1c00, 0x24_c000,
        ),
        Variant::Hopper => (
            0x18_0a00, 0x18_1c00, 0x8000, 0x20_0800, 0x20_0c00, 0x26_0000,
        ),
        Variant::Ada | Variant::Gb20b => (
            0x18_0400, 0x18_1000, 0x4000, 0x20_0200, 0x20_0600, 0x24_0000,
        ),
        _ => return None,
    };
    let sm0 = sm0_base + gpc * gpc_stride + local_tpc * 0x200;
    let sm1 = sm1_base + gpc * gpc_stride + local_tpc * 0x200;
    match slot {
        0 => Some((sm0, 0, 0x3f5)),
        1 => Some((sm1, 1, 0x3f6)),
        2 => Some((sm0, 2, 0x3f7)),
        3 => Some((sm1, 3, 0x3f8)),
        4 => Some((sm1, 5, 0x3fa)),
        5 => Some((sm0, 6, 0x3fb)),
        6 => Some((sm0, 7, 0x3fc)),
        7 => Some((sm0, 5, 0x3fd)),
        8 => Some((sm1, 7, 0x3fe)),
        9 => Some((dram, 8, 0x54f)),
        10 => Some((lts, 9, 0x551)),
        12 => Some((sys, 11, 0x3f3)),
        _ => None,
    }
}

/// Count only confirmed units with a working mux route.
pub fn routed_units(armed: u32, muxes: u32) -> u32 {
    armed & muxes
}

/// FullSnapshot counters supplied by successfully armed periodic units.
pub fn pmm_armed_counter_mask(unit_mask: u32) -> u32 {
    let mut counters = 0;
    if unit_mask & 1 != 0 {
        counters |= (1 << 0) | (1 << 4) | (1 << 6);
    }
    if unit_mask & (1 << 1) != 0 {
        counters |= 1 << 5;
    }
    if unit_mask & (1 << 2) != 0 {
        counters |= 1 << 7;
    }
    if unit_mask & (1 << 3) != 0 {
        counters |= 1 << 1;
    }
    if unit_mask & (1 << 9) != 0 {
        counters |= (1 << 3) | (1 << 9) | (1 << 10);
    }
    if unit_mask & (1 << 10) != 0 {
        counters |= 1 << 2;
    }
    if unit_mask & (1 << 12) != 0 {
        counters |= 0x6000;
    }
    counters
}

/// Single-pass counter dependencies.
pub fn pmm_unit_counter_mask(slot: u32) -> u32 {
    match slot {
        0 => (1 << 0) | (1 << 4) | (1 << 6),
        1 => 1 << 5,
        2 => 1 << 7,
        3 => 1 << 1,
        9 => (1 << 3) | (1 << 9) | (1 << 10),
        10 => 1 << 2,
        12 => (1 << 13) | (1 << 14),
        _ => 0,
    }
}

/// The sequence counts failed batches across both mux and unit programming.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SlotFailure {
    pub rc: i32,
    pub seq: u32,
    pub ioctl: bool,
}

impl SlotFailure {
    pub const fn none() -> Self {
        Self {
            rc: 0,
            seq: 0,
            ioctl: false,
        }
    }
}

pub fn pmm_failure_rank(f: SlotFailure) -> u8 {
    if f.rc == 0 {
        0
    } else if f.ioctl && (f.rc == -16 || f.rc == -11) {
        3
    } else if f.ioctl {
        2
    } else {
        1
    }
}

pub fn pmm_prefer_failure(a: SlotFailure, b: SlotFailure) -> SlotFailure {
    let prior = pmm_failure_rank(a);
    let next = pmm_failure_rank(b);
    if next > prior || (next == prior && next > 0 && b.seq < a.seq) {
        b
    } else {
        a
    }
}

pub fn pmm_programming_error(
    required_mask: u32,
    armed_units: u32,
    failures: &[SlotFailure; 13],
    default_rc: i32,
) -> i32 {
    let missing = required_mask & !pmm_armed_counter_mask(armed_units);
    let mut best = SlotFailure::none();
    let mut slot = 0u32;
    while slot < 13 {
        if armed_units & (1u32 << slot) == 0
            && (required_mask == 0 || pmm_unit_counter_mask(slot) & missing != 0)
        {
            best = pmm_prefer_failure(best, failures[slot as usize]);
        }
        slot += 1;
    }
    if best.ioctl {
        best.rc
    } else {
        default_rc
    }
}

/// Logical TPC group (`0..6`) required for SM stream slot `slot` (`0..9`),
/// or `None` for non-SM (FBP/SYS) slots `9..13`.
pub fn pmm_stream_slot_tpc(slot: u32) -> Option<u32> {
    match slot {
        0 | 1 => Some(0),
        2 | 3 => Some(1),
        4 => Some(2),
        5 => Some(3),
        6 => Some(4),
        7 | 8 => Some(5),
        _ => None,
    }
}

/// CPOL signal bytes in hardware watchbus order (+50, +40, +48, +58).
/// The two scoreboard slots share a counter layout but differ on GH100.
fn watchbus(v: Variant, profile: u32, tag: u32) -> (u32, u32, u32, u32) {
    let dc = matches!(v, Variant::Gb100 | Variant::Hopper);
    match profile {
        0 => (0x1b1a_1918, 0x0017_1d1c, 0, 0),
        1 => (
            match v {
                Variant::Ada => 0x7262_5242,
                Variant::Gb100 | Variant::Hopper => 0x7464_5444,
                _ => 0x8474_6454,
            },
            0,
            0,
            0,
        ),
        2 => {
            if dc || matches!(v, Variant::Ada) {
                (0x7978_7776, 0x7d7c_7b7a, 0x7f7e, 0)
            } else {
                (0x8988_8786, 0x9291_908a, 0x9493, 0)
            }
        }
        // SM_A on GH100/GB100/GB110 packs three groups of five.
        // The fourth group needs a second pass (#86).
        3 => (
            if dc || matches!(v, Variant::Ada) {
                0x6f5f_4f3f
            } else {
                0x7f6f_5f4f
            },
            0,
            0,
            0,
        ),
        4 => (0x16, 0, 0, 0),
        5 => {
            if matches!(v, Variant::Hopper) && tag == 0x3fa {
                (0x4342_4140, 0x5251_5044, 0x6160_5453, 0x0064_6362)
            } else if dc {
                (0x3e3d_3c3b, 0x4d4c_4b3f, 0x5c5b_4f4e, 0x005f_5e5d)
            } else {
                (0x4e4d_4c4b, 0x5e5d_5c5b, 0x6e6d_6c6b, 0x7e7d_7c7b)
            }
        }
        6 => {
            if dc {
                (0x4342_4140, 0x5251_5044, 0x6160_5453, 0x0064_6362)
            } else {
                (0x5352_5150, 0x6362_6160, 0x7372_7170, 0x8382_8180)
            }
        }
        7 => {
            if dc {
                (0x3938_3736, 0x4847_463a, 0x5756_4a49, 0x005a_5958)
            } else {
                (0x4948_4746, 0x5958_5756, 0x6968_6766, 0x7978_7776)
            }
        }
        8 => (0x1716, 0, 0, 0),
        9 if matches!(v, Variant::Ada) => (0x5958_5756, 0x17, 0, 0),
        9 => (0x1918_1716, 0x1c, 0, 0),
        10 => (0x1c, 0, 0, 0),
        // Only PCIe belongs to this unit. NVLink RX/TX use separate PMMs.
        _ => match v {
            Variant::Gb100 => (0x1617, 0, 0, 0),
            Variant::Ada => (0x1a34, 0, 0, 0),
            Variant::Hopper => (0x3938, 0, 0, 0),
            Variant::Gb20b => (0, 0, 0, 0),
            _ => (0x5958, 0, 0, 0),
        },
    }
}

fn metric_control(profile: u32, five: bool, i: u32) -> u32 {
    match i {
        13 => match profile {
            0 => 0x0c10_003f,
            1 | 3 | 4 | 8 | 10 | 11 => 0x0008_0001,
            2 => 0x0c10_001f,
            5..=7 if five => 0x0c10_001f,
            5..=7 => 0x0c10_000f,
            _ => 0x0010_000f,
        },
        14 => match profile {
            0 => 0x0208_0001,
            1 | 3 | 8 | 11 => 0x0208_0001,
            2 => 0x0c38_001f,
            5..=7 if five => 0x0c38_001f,
            5..=7 => 0x0c30_000f,
            _ => 0,
        },
        15 => match profile {
            1 | 3 => 0x0408_0001,
            5..=7 if five => 0x0c60_001f,
            5..=7 => 0x0c50_000f,
            _ => 0,
        },
        16 => match profile {
            1 | 3 => 0x0608_0001,
            5..=7 if five => 0,
            5..=7 => 0x0c70_000f,
            _ => 0,
        },
        _ => 0,
    }
}

fn metric_value(v: Variant, profile: u32, tag: u32, i: u32) -> u32 {
    let signals = watchbus(v, profile, tag);
    let five = matches!(v, Variant::Hopper | Variant::Gb100);
    match i {
        1 => 1,
        0 | 2..=5 => 0,
        6 => 0x100,
        7 => 0x0800_0000,
        8 => 0x0a00_0000,
        9 => match profile {
            1 | 3 | 4 | 8 | 10 | 11 => 0x0200_0000,
            9 => 0x0600_0000,
            _ => 0,
        },
        10 => match profile {
            0 => 0x0800_0000,
            1 | 3 | 8 | 11 => 0x0300_0000,
            _ => 0,
        },
        11 => match profile {
            1 | 3 => 0x0400_0000,
            _ => 0,
        },
        12 => match profile {
            1 | 3 => 0x0500_0000,
            _ => 0,
        },
        13..=16 => metric_control(profile, five, i),
        17 => signals.1,
        18 => match profile {
            0 | 1 | 3 | 8 | 11 => 0x0000_ff00,
            _ => 0,
        },
        19 => signals.2,
        20 => match profile {
            1 | 3 => 0x0000_ff00,
            _ => 0,
        },
        21 => signals.0,
        22 => match profile {
            1 | 3 | 4 | 8 | 9 | 10 | 11 => 0x0000_ff00,
            _ => 0,
        },
        23 => signals.3,
        24 => match profile {
            1 | 3 => 0x0000_ff00,
            _ => 0,
        },
        25 => 2,
        26 => 0x0400_0000,
        27 => tag,
        _ => 5,
    }
}

/// Default program for clients using the GB202 layout.
pub fn pmm_metric_program_write(base: u32, profile: u32, tag: u32, i: u32) -> Option<(u32, u32)> {
    pmm_metric_program_write_for(Variant::Gb202, base, profile, tag, i)
}

/// Per-metric Mode-E PMM register program `(offset, value)` for `profile`
/// `0..12`, resetting stale mux state before arming `tag`.
pub fn pmm_metric_program_write_for(
    v: Variant,
    base: u32,
    profile: u32,
    tag: u32,
    i: u32,
) -> Option<(u32, u32)> {
    if base & 3 != 0 || base > u32::MAX - 0x130 || profile >= 12 || tag > 0x0fff || i >= 29 {
        return None;
    }
    let value = metric_value(v, profile, tag, i);
    let offset = match i {
        0 => 0x9c,
        1 => 0xec,
        2 => 0x108,
        3 => 0x110,
        4 => 0x100,
        5 => 0x124,
        6 => 0xc8,
        7 => 0x30,
        8 => 0x34,
        9 => 0x00,
        10 => 0x04,
        11 => 0x08,
        12 => 0x0c,
        13 => 0x20,
        14 => 0x24,
        15 => 0x28,
        16 => 0x2c,
        17 => 0x40,
        18 => 0x44,
        19 => 0x48,
        20 => 0x4c,
        21 => 0x50,
        22 => 0x54,
        23 => 0x58,
        24 => 0x5c,
        25 => 0x6c,
        26 => 0x108,
        27 => 0x128,
        _ => 0x9c,
    };
    Some((base + offset, value))
}

pub const PMA_TAG_PCIE: u32 = 0x1f3;
pub const PMA_TAG_SYS: u32 = 0x1f4;
pub const PMA_TAG_SM0: u32 = 0x1f5;
pub const PMA_TAG_SM1: u32 = 0x1f6;
pub const PMA_TAG_SM_L1: u32 = 0x1f7;
pub const PMA_TAG_SM_TENSOR: u32 = 0x1f8;
pub const PMA_TAG_SM_ACTIVE: u32 = 0x1f9;
pub const PMA_TAG_SM_STALL_LSB: u32 = 0x1fa;
pub const PMA_TAG_SM_STALL_WAIT: u32 = 0x1fb;
pub const PMA_TAG_SM_STALL_BAR: u32 = 0x1fc;
pub const PMA_TAG_SM_STALL_SSB: u32 = 0x1fd;
pub const PMA_TAG_SM_STALL_MATH: u32 = 0x1fe;
pub const PMA_TAG_FBP: u32 = 0x14f;
pub const PMA_TAG_FBP_LTS: u32 = 0x151;
pub const PMA_TAG_FBP_LTS_HIT: u32 = 0x152;

/// Decoded 32-byte hardware PMA DMA record.
/// `kind == 1`: periodic trigger marker carrying sample `seq` and hardware
/// PTIMER `timestamp_ns`.
/// `kind == 2`: PMM counter record (GPC/SYS header `0x06` or FBP header
/// `0x0a`) carrying `seq`, 12-bit stream `tag`, `elapsed` cycles and four
/// event counter words.
/// `kind == 0`: unrecognized or padding packet.
pub struct PmaRecord {
    pub kind: u8,
    pub seq: u32,
    pub tag: u32,
    pub timestamp_ns: u64,
    pub elapsed: u32,
    pub ev0: u32,
    pub ev1: u32,
    pub ev2: u32,
    pub ev3: u32,
}

/// Decode one 32-byte little-endian hardware PMA DMA packet.
pub fn decode_pma_packet(w: &[u32; 8]) -> PmaRecord {
    let hdr = w[1] >> 24;
    if hdr == 0x0e && ((w[1] >> 8) & 0xff) == 0xff {
        PmaRecord {
            kind: 1,
            seq: w[4],
            tag: 0xff,
            timestamp_ns: (w[6] as u64) | ((w[7] as u64) << 32),
            elapsed: w[0],
            ev0: 0,
            ev1: 0,
            ev2: 0,
            ev3: 0,
        }
    } else if hdr == 0x06 || hdr == 0x0a {
        PmaRecord {
            kind: 2,
            seq: w[6],
            tag: (w[1] >> 8) & 0x0fff,
            timestamp_ns: 0,
            elapsed: w[0],
            ev0: w[2],
            ev1: w[3],
            ev2: w[4],
            ev3: w[5],
        }
    } else {
        PmaRecord {
            kind: 0,
            seq: 0,
            tag: 0,
            timestamp_ns: 0,
            elapsed: 0,
            ev0: 0,
            ev1: 0,
            ev2: 0,
            ev3: 0,
        }
    }
}

/// Fold one decoded PMM counter packet into the 20-word metric accumulator
/// using wrapping addition so multi-partition packets aggregate cleanly across
/// all 20 metric words (21 CUPTI PM Sampling metrics).
pub fn pma_record_apply(acc: &mut [u32; 20], rec: &PmaRecord) -> bool {
    if rec.kind != 2 {
        return false;
    }
    let sum4 = rec
        .ev0
        .wrapping_add(rec.ev1)
        .wrapping_add(rec.ev2)
        .wrapping_add(rec.ev3);
    if rec.tag == PMA_TAG_SM0 {
        acc[4] = acc[4].wrapping_add(rec.elapsed);
        acc[6] = acc[6].wrapping_add(rec.ev0);
        acc[0] = acc[0].wrapping_add(rec.ev1);
        true
    } else if rec.tag == PMA_TAG_SM1 {
        acc[5] = acc[5].wrapping_add(sum4);
        true
    } else if rec.tag == PMA_TAG_SM_L1 {
        acc[7] = acc[7].wrapping_add(rec.ev0.wrapping_add(rec.ev1));
        true
    } else if rec.tag == PMA_TAG_SM_TENSOR {
        acc[1] = acc[1].wrapping_add(sum4);
        true
    } else if rec.tag == PMA_TAG_SM_ACTIVE {
        acc[0] = acc[0].wrapping_add(rec.ev0);
        true
    } else if rec.tag == PMA_TAG_SM_STALL_LSB {
        acc[15] = acc[15].wrapping_add(sum4);
        true
    } else if rec.tag == PMA_TAG_SM_STALL_WAIT {
        acc[16] = acc[16].wrapping_add(sum4);
        true
    } else if rec.tag == PMA_TAG_SM_STALL_BAR {
        acc[17] = acc[17].wrapping_add(sum4);
        true
    } else if rec.tag == PMA_TAG_SM_STALL_SSB {
        acc[18] = acc[18].wrapping_add(sum4);
        true
    } else if rec.tag == PMA_TAG_SM_STALL_MATH {
        acc[19] = acc[19].wrapping_add(sum4);
        true
    } else if rec.tag == PMA_TAG_FBP {
        acc[9] = acc[9].wrapping_add(rec.ev0);
        acc[10] = acc[10].wrapping_add(rec.ev1);
        acc[3] = acc[3].wrapping_add(rec.ev0.wrapping_add(rec.ev1));
        true
    } else if rec.tag == PMA_TAG_FBP_LTS {
        acc[2] = acc[2].wrapping_add(rec.ev0);
        true
    } else if rec.tag == PMA_TAG_FBP_LTS_HIT {
        acc[8] = acc[8].wrapping_add(rec.ev0);
        true
    } else if rec.tag == PMA_TAG_PCIE {
        acc[13] = acc[13].wrapping_add(rec.ev0);
        acc[14] = acc[14].wrapping_add(rec.ev1);
        true
    } else if rec.tag == PMA_TAG_SYS {
        acc[13] = acc[13].wrapping_add(rec.ev0);
        acc[14] = acc[14].wrapping_add(rec.ev1);
        acc[11] = acc[11].wrapping_add(rec.ev2);
        acc[12] = acc[12].wrapping_add(rec.ev3);
        true
    } else {
        false
    }
}

/// Packet budgets follow the seven periodic tags in any order within
/// one trigger. A zero mask is the unfiltered diagnostic stream.
#[derive(Clone, Copy, Default)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub struct Tick {
    pub seq: u32,
    remaining: [u32; 7],
    words: [u32; 20],
}

pub fn begin_tick(seq: u32, required: u32, tpcs: u32) -> Tick {
    Tick {
        seq,
        remaining: [
            if required & 0x51 != 0 { tpcs } else { 0 },
            if required & 0x20 != 0 { tpcs } else { 0 },
            if required & 0x80 != 0 { tpcs } else { 0 },
            if required & 2 != 0 { tpcs } else { 0 },
            u32::from(required & 0x608 != 0),
            u32::from(required & 4 != 0),
            u32::from(required & 0x6000 != 0),
        ],
        words: [0; 20],
    }
}

pub fn complete_tick(tick: &Tick) -> bool {
    let mut i = 0;
    while i < 7 {
        if tick.remaining[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

fn consume_tag(tick: &mut Tick, tag: u32) -> bool {
    let i = match tag {
        PMA_TAG_SM0 => 0,
        PMA_TAG_SM1 => 1,
        PMA_TAG_SM_L1 => 2,
        PMA_TAG_SM_TENSOR => 3,
        PMA_TAG_FBP => 4,
        PMA_TAG_FBP_LTS => 5,
        PMA_TAG_PCIE => 6,
        _ => return false,
    };
    if tick.remaining[i] == 0 {
        return false;
    }
    tick.remaining[i] -= 1;
    true
}

pub fn tick_sum(current: u32, delta: u32) -> Option<u32> {
    if delta > u32::MAX - current {
        None
    } else {
        Some(current + delta)
    }
}

fn packet_fits(rec: &PmaRecord, required: u32) -> bool {
    // Individual directions are already u32. Only check the combined
    // count when its own slot is requested, or in diagnostic mode.
    let pair = rec.ev0 as u64 + rec.ev1 as u64;
    match rec.tag {
        PMA_TAG_FBP => (required != 0 && required & 8 == 0) || pair <= u32::MAX as u64,
        PMA_TAG_SM_L1 => (required != 0 && required & 128 == 0) || pair <= u32::MAX as u64,
        PMA_TAG_SM1 | PMA_TAG_SM_TENSOR | PMA_TAG_SM_STALL_LSB..=PMA_TAG_SM_STALL_MATH => {
            let mask = match rec.tag {
                PMA_TAG_SM1 => 32,
                PMA_TAG_SM_TENSOR => 2,
                _ => 1 << (15 + rec.tag - PMA_TAG_SM_STALL_LSB),
            };
            (required != 0 && required & mask == 0)
                || pair + rec.ev2 as u64 + rec.ev3 as u64 <= u32::MAX as u64
        }
        _ => true,
    }
}

fn selected_delta(required: u32, slot: usize, delta: u32) -> u32 {
    if required == 0 || required & (1 << slot) != 0 {
        delta
    } else {
        0
    }
}

/// The wire snapshots are cumulative modulo 2^32. Check each *interval*
/// separately so a subtraction recovers the exact delta, even across wrap.
pub fn accept_packet(tick: &mut Tick, rec: &PmaRecord, required: u32) -> bool {
    if rec.seq != tick.seq || !packet_fits(rec, required) {
        return false;
    }
    if required != 0 && !consume_tag(tick, rec.tag) {
        return false;
    }
    let mut delta = [0; 20];
    if !pma_record_apply(&mut delta, rec) {
        return required == 0;
    }
    let mut i = 0;
    while i < 20 {
        let Some(total) = tick_sum(tick.words[i], selected_delta(required, i, delta[i])) else {
            return false;
        };
        tick.words[i] = total;
        i += 1;
    }
    true
}

/// Index in CUPTI SUPPORTED_CHIPS. Index 6 is GB203 (metadata spelling).
/// The host accepts the old GB103 spelling at that same index. Both 6 and
/// 7 use the GB202 periodic mask for planning, not device identification.
/// Indices 8 and 9 are GB20B and its GB10 alias.
pub fn chip_supported_mask(index: usize) -> u32 {
    pmm_supported_counter_mask(match index {
        0 => Variant::Ampere,
        1 | 2 => Variant::Ada,
        3 => Variant::Hopper,
        4 | 5 => Variant::Gb100,
        6 | 7 => Variant::Gb202,
        8 | 9 => Variant::Gb20b,
        _ => Variant::Legacy,
    })
}

/// Every requested word must have a source in the same periodic pass.
pub fn periodic_mask_feasible(mask: u32, available: u32) -> bool {
    if mask == 0 || mask > crate::cupti_ops::PM_ALL_METRICS || mask & !available != 0 {
        return false;
    }
    let routes = requested_routes(u32::MAX, mask);
    routes != 0 && mask & !pmm_armed_counter_mask(routes) == 0
}
