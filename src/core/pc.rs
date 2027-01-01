//! Wire fields and reason groups from tinygrad extra/nv_pma/decode.py (MIT).
#![forbid(unsafe_code)]
#![allow(clippy::manual_range_contains)]
#[derive(Clone, Copy)]
pub struct Header {
    pub len: u32,
    pub tpc: u32,
    pub dropped: bool,
}
pub fn header(word: u32) -> Option<Header> {
    let len = word & 31;
    if len > 28 {
        None
    } else {
        Some(Header {
            len,
            tpc: ((word >> 8) & 255) | ((word >> 17) & 1792),
            dropped: word & 0x10000000 != 0,
        })
    }
}
pub fn decode_tpc_id(id: u32) -> (u32, u32, u32) {
    (id >> 5, (id >> 1) & 15, id & 1)
}
wire!(#[derive(Default, Clone, Copy)]
Sample 16 {pc:u64=0,key:u8=8,wave:u8=9,active:bool=10,
    reason:u8=11});
pub fn reason(key: u8, bw: bool) -> u8 {
    if bw {
        match key {
            1 | 14 => 9,
            2 => 6,
            5 | 10 => 2,
            6 | 9 => 3,
            8 => 4,
            11 | 15 => 8,
            17 => 1,
            _ => 11,
        }
    } else {
        match key {
            1 | 15 => 9,
            2 => 7,
            3 => 6,
            6 | 11 => 2,
            7 | 10 => 3,
            9 => 4,
            12 => 8,
            18 => 1,
            _ => 11,
        }
    }
}
pub fn ampere(x: u64) -> Sample {
    let key = ((x >> 45) & 31) as u8;
    Sample {
        pc: (x & 0x1fff_ffff_ffff) << 4,
        key,
        wave: ((x >> 50) & 63) as u8,
        active: x & (1 << 62) != 0,
        reason: reason(key, false),
    }
}
pub fn blackwell(x: u64, y: u8) -> Sample {
    let key = (x & 63) as u8;
    Sample {
        pc: ((x >> 8) & 0x1f_ffff_ffff_ffff) << 4,
        key,
        wave: (((x >> 6) & 3) as u8) << 4 | (y >> 4),
        active: y & 8 != 0,
        reason: reason(key, true),
    }
}
wire!(#[derive(Default, Clone, Copy)]
Partial 16 {bits:u64=0,used:u8=8});
impl Partial {
    pub fn reset(&mut self, dropped: bool) {
        if dropped {
            self.bits = 0;
            self.used = 0;
        }
    }
    pub fn feed(&mut self, byte: u8, bw: bool) -> Option<Sample> {
        let size = if bw { 9 } else { 8 };
        if self.used >= size {
            self.reset(true);
        }
        if self.used < 8 {
            self.bits |= (byte as u64) << (self.used * 8);
        }
        self.used += 1;
        if self.used < size {
            None
        } else {
            let bits = self.bits;
            self.reset(true);
            if bw {
                Some(blackwell(bits, byte))
            } else {
                Some(ampere(bits))
            }
        }
    }
}
#[allow(clippy::question_mark)]
pub fn packet(
    data: &[u8; 32],
    states: &mut [Partial],
    bw: bool,
    out: &mut [Sample; 4],
) -> Option<(Header, usize)> {
    let word = u32::from_le_bytes([data[4], data[5], data[6], data[7]]);
    let Some(h) = header(word) else {
        return None;
    };
    let idx = h.tpc as usize;
    if idx >= states.len() {
        return None;
    }
    let s = &mut states[idx];
    s.reset(h.dropped);
    let mut i = 0;
    let mut n = 0;
    while i < h.len && i < 28 && n < 4 {
        let j = i as usize;
        if let Some(v) = s.feed(data[if j < 4 { j } else { j + 4 }], bw) {
            out[n] = v;
            n += 1;
        }
        i += 1;
    }
    Some((h, n))
}
wire!(
/// Space-Saving, keyed by PC and raw stall key. Lane counts require an external source.
#[derive(Clone, Copy, Default)]
Hot 48 {pc:u64=0,key:u64=8,samples:u64=16,error:u64=24,
    active_lanes:u64=32,issued_lanes:u64=40});
pub fn credit(h: &mut Hot, n: u64, active: u64, issued: u64) {
    h.samples = h.samples.saturating_add(n);
    h.active_lanes = h.active_lanes.saturating_add(active);
    h.issued_lanes = h.issued_lanes.saturating_add(issued);
}
pub fn add(table: &mut [Hot], pc: u64, key: u64, n: u64, active: u64, issued: u64) {
    if table.is_empty() || n == 0 {
        return;
    }
    let mut i = 0;
    let mut low = table.len();
    while i < table.len() && !(table[i].pc == pc && table[i].key == key) {
        if low >= table.len() || table[i].samples < table[low].samples {
            low = i;
        }
        i += 1;
    }
    if i == table.len() && low < table.len() {
        i = low;
        let error = table[i].samples;
        table[i] = Hot {
            pc,
            key,
            samples: error,
            error,
            active_lanes: 0,
            issued_lanes: 0,
        };
    }
    if i < table.len() {
        credit(&mut table[i], n, active, issued);
    }
}

pub const PC_STALL_REASON_COUNT: usize = 12;
pub const PC_PERIOD_MIN: u32 = 5;
pub const PC_PERIOD_MAX: u32 = 31;
pub const PC_PERIOD_DEFAULT: u32 = 12;
pub const PC_MODE_CONTINUOUS: u32 = 1;
pub const PC_MODE_SERIALIZED: u32 = 2;
pub const PC_OUTPUT_PARSED: u32 = 1;
pub const PC_SCRATCH_MIN: u64 = 4096;
pub const PC_SCRATCH_DEFAULT: u64 = 1 << 20;
pub const PC_SCRATCH_MAX: u64 = 1 << 30;
pub const PC_HW_BUF_MIN: u64 = 4096;
pub const PC_HW_BUF_DEFAULT: u64 = 32 << 20;
pub const PC_HW_BUF_GB100_DEFAULT: u64 = 64 << 20;
pub const PC_HW_BUF_MAX: u64 = 512 << 20;
pub const PC_SLEEP_DEFAULT: u32 = 100;
pub const PC_SLEEP_MAX: u64 = 60_000;
pub const PC_STALL_ALL_MASK: u32 = (1u32 << PC_STALL_REASON_COUNT) - 1;
pub const PC_MAX_SESSIONS: usize = 16;
pub const PC_BUCKET_CAP: usize = 4096;
pub const PC_PROBE_LIMIT: usize = 64;

pub fn pc_sampling_period_valid(period: u32) -> bool {
    period >= PC_PERIOD_MIN && period <= PC_PERIOD_MAX
}

pub fn pc_stall_reason_valid(index: u32) -> bool {
    index >= 1 && index <= PC_STALL_REASON_COUNT as u32
}

pub fn pc_stall_mask_bit(index: u32) -> u32 {
    if pc_stall_reason_valid(index) {
        1u32 << (index - 1)
    } else {
        0
    }
}

pub fn pc_build_stall_mask(indices: &[u32]) -> Option<u32> {
    if indices.is_empty() {
        return None;
    }
    let mut mask = 0u32;
    let mut i = 0usize;
    while i < indices.len() {
        let bit = pc_stall_mask_bit(indices[i]);
        if bit == 0 {
            return None;
        }
        mask |= bit;
        i += 1;
    }
    Some(mask)
}

/// Clamp and page-align a requested hardware DMA buffer size into safe bounds.
/// The result is always `>= PC_HW_BUF_MIN`, `<= PC_HW_BUF_MAX`, page-aligned
/// and 32-byte aligned. `page == 0` (no page size known) uses the
/// `PC_HW_BUF_MIN` floor directly; a page that does not divide
/// `PC_HW_BUF_MAX` rounds down from the cap instead of overflowing it.
#[allow(clippy::manual_clamp)]
pub fn pc_dma_buffer_bytes(requested: u64, page: u64, gb100: bool) -> u64 {
    if page == 0 {
        return PC_HW_BUF_MIN;
    }
    let align = if page >= 4096 && page <= (1 << 20) {
        page
    } else {
        4096
    };
    let raw = if requested == 0 {
        if gb100 {
            PC_HW_BUF_GB100_DEFAULT
        } else {
            PC_HW_BUF_DEFAULT
        }
    } else if requested < align {
        align
    } else if requested > PC_HW_BUF_MAX {
        PC_HW_BUF_MAX
    } else {
        requested
    };
    let rem = raw % align;
    let page_rounded = if rem == 0 {
        raw
    } else if raw > PC_HW_BUF_MAX - (align - rem) {
        // Rounding up would overflow the cap: round down from the cap
        // to a page boundary instead.
        PC_HW_BUF_MAX - (PC_HW_BUF_MAX % align)
    } else {
        raw + (align - rem)
    };
    // The final value must also be 32-byte aligned (a page that is not a
    // multiple of 32 cannot satisfy both, so 32-byte alignment wins and
    // the floor/cap are 32-byte aligned by construction).
    let aligned = page_rounded - (page_rounded % 32);
    // `u64::clamp`/`max`/`min` are not in the extracted Ord surface, so
    // spell the floor/cap as a plain conditional.
    if aligned < PC_HW_BUF_MIN {
        PC_HW_BUF_MIN
    } else if aligned > PC_HW_BUF_MAX {
        PC_HW_BUF_MAX
    } else {
        aligned
    }
}

/// Validate a CUpti_PCSamplingConfigurationAttributeType write request.
pub fn pc_validate_attr_set(attr: u32, val: u64, ptr_nonnull: bool) -> i32 {
    match attr {
        1 => {
            if val <= u32::MAX as u64 && pc_sampling_period_valid(val as u32) {
                0
            } else {
                1
            }
        }
        2 => {
            if val > 0 && ptr_nonnull {
                0
            } else {
                1
            }
        }
        3 => {
            if val >= PC_SCRATCH_MIN && val <= PC_SCRATCH_MAX {
                0
            } else {
                1
            }
        }
        4 => {
            if val >= PC_HW_BUF_MIN && val <= PC_HW_BUF_MAX {
                0
            } else {
                1
            }
        }
        5 => {
            if val == PC_MODE_CONTINUOUS as u64 || val == PC_MODE_SERIALIZED as u64 {
                0
            } else {
                1
            }
        }
        6 => {
            if val <= 1 {
                0
            } else {
                1
            }
        }
        7 => {
            if val == PC_OUTPUT_PARSED as u64 {
                0
            } else {
                1
            }
        }
        8 => {
            if ptr_nonnull {
                0
            } else {
                1
            }
        }
        9 if val <= PC_SLEEP_MAX => 0,
        _ => 1,
    }
}

/// Validate a CUpti_PCSamplingConfigurationAttributeType read request.
pub fn pc_validate_attr_get(attr: u32) -> i32 {
    match attr {
        1 | 3 | 4 | 5 | 6 | 9 => 0,
        2 | 7 | 8 => 7,
        _ => 1,
    }
}

/// Lifecycle transition guard for CUPTI PC Sampling APIs:
/// op: 0=Enable, 1=Disable, 2=SetConfig, 3=GetConfig, 4=Start, 5=Stop, 6=GetData.
pub fn pc_lifecycle_op(op: u32, enabled: bool, start_stop: bool, running: bool) -> i32 {
    match op {
        0 => {
            if enabled {
                7
            } else {
                0
            }
        }
        1 | 3 | 6 => {
            if enabled {
                0
            } else {
                7
            }
        }
        2 => {
            if enabled && !(start_stop && running) {
                0
            } else {
                7
            }
        }
        4 => {
            if enabled && start_stop && !running {
                0
            } else {
                7
            }
        }
        5 => {
            if enabled && start_stop && running {
                0
            } else {
                7
            }
        }
        _ => 1,
    }
}

/// Decode legacy CUpti_ActivityPCSamplingConfig period into exponent 5..=31.
pub fn pc_activity_period_exp(size: u32, period: u32, period2: u32) -> Option<u32> {
    if size < 12 {
        return None;
    }
    if period2 != 0 {
        if pc_sampling_period_valid(period2) {
            Some(period2)
        } else {
            None
        }
    } else {
        match period {
            1 => Some(5),
            2 => Some(8),
            3 => Some(12),
            4 => Some(16),
            5 => Some(20),
            _ => None,
        }
    }
}

/// Plan a bounded pagination slice for cuptiPCSamplingGetData.
pub fn pc_drain_plan(total: usize, cursor: usize, collect_cap: usize) -> (usize, usize) {
    let avail = total.saturating_sub(cursor);
    let emit = if avail < collect_cap {
        avail
    } else {
        collect_cap
    };
    (emit, avail - emit)
}

/// GR PC sampler enable/disable register offset for each supported architecture.
pub fn pc_disarm_gr_offset(v: crate::pma::Variant) -> u32 {
    match v {
        crate::pma::Variant::Hopper
        | crate::pma::Variant::Gb100
        | crate::pma::Variant::Gb202
        | crate::pma::Variant::Gb20b => 0x4243dc,
        _ => 0x419bdc,
    }
}

/// True for 9-byte Blackwell wire packets; false for 8-byte pre-Blackwell/Hopper packets.
pub fn pc_is_blackwell(v: crate::pma::Variant) -> bool {
    matches!(
        v,
        crate::pma::Variant::Gb100 | crate::pma::Variant::Gb202 | crate::pma::Variant::Gb20b
    )
}

/// Map a negative Linux errno from the OpenRM PC stream backend to a CUptiResult code.
pub fn pc_status_from_errno(rc: i32) -> i32 {
    if rc == 0 {
        0
    } else if rc == -13 {
        35
    } else if rc == -16 {
        26
    } else if rc == -12 {
        8
    } else if rc == -22 {
        1
    } else if rc == -19 || rc == -95 {
        27
    } else {
        9
    }
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct PcBucket {
    pub pc: u64,
    pub cubin_crc: u64,
    pub func_idx: u32,
    pub total: u32,
    pub stalls: [u32; PC_STALL_REASON_COUNT],
}

pub fn pc_bucket_slot(pc: u64, step: usize, cap: usize) -> usize {
    if cap == 0 {
        return 0;
    }
    let h = ((pc >> 4) ^ (pc >> 20)) as usize;
    h.wrapping_add(step) % cap
}

/// Record outcome for [`pc_bucket_record`]: filtered-out sample, stored
/// (existing or new bucket), or dropped because the bounded table probe
/// limit was exhausted. Callers must count [`PC_RECORD_DROPPED`] results
/// as dropped samples; filtered results are not drops.
pub const PC_RECORD_FILTERED: u8 = 0;
pub const PC_RECORD_STORED: u8 = 1;
pub const PC_RECORD_DROPPED: u8 = 2;

/// Open-addressed bounded aggregation of one decoded PC sample.
/// Returns [`PC_RECORD_FILTERED`] when the PC or stall reason is filtered
/// out (or the table is empty), [`PC_RECORD_STORED`] when an existing PC
/// bucket was updated or a new PC bucket was allocated, or
/// [`PC_RECORD_DROPPED`] when the probe limit was exhausted without
/// finding the PC or a free slot.
pub fn pc_bucket_record(buckets: &mut [PcBucket], pc: u64, reason: u8, stall_mask: u32) -> u8 {
    let bit = pc_stall_mask_bit(reason as u32);
    if pc == 0 || bit == 0 || (stall_mask & bit) == 0 || buckets.is_empty() {
        return PC_RECORD_FILTERED;
    }
    let ridx = (reason as usize).wrapping_sub(1);
    let cap = buckets.len();
    if ridx >= PC_STALL_REASON_COUNT || cap == 0 {
        return PC_RECORD_FILTERED;
    }
    let limit = if cap < PC_PROBE_LIMIT {
        cap
    } else {
        PC_PROBE_LIMIT
    };
    let mut step = 0usize;
    while step < limit {
        let idx = pc_bucket_slot(pc, step, cap);
        if idx >= cap {
            break;
        }
        let cur_pc = buckets[idx].pc;
        if cur_pc == pc {
            buckets[idx].total = buckets[idx].total.saturating_add(1);
            buckets[idx].stalls[ridx] = buckets[idx].stalls[ridx].saturating_add(1);
            return PC_RECORD_STORED;
        }
        if cur_pc == 0 {
            buckets[idx] = PcBucket {
                pc,
                cubin_crc: 0,
                func_idx: 0,
                total: 1,
                stalls: [0; PC_STALL_REASON_COUNT],
            };
            buckets[idx].stalls[ridx] = 1;
            return PC_RECORD_STORED;
        }
        step += 1;
    }
    PC_RECORD_DROPPED
}

/// Deterministic 64-bit FNV-1a hash used as the default cubin CRC when no
/// user callback is registered via cuptiRegisterComputeCrcCallback.
pub fn pc_cubin_crc(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut i = 0usize;
    while i < bytes.len() {
        h ^= bytes[i] as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
        i += 1;
    }
    h
}
