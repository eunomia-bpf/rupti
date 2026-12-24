//! Verified pure state machines and bounds checks for the CUPTI shim layer.

#![forbid(unsafe_code)]

use crate::activity::nvtx_should_shift;

pub const SCOPE_CAP: usize = 64;
pub const ALLOC_CAP: usize = 65536;
pub const NVTX_STACK_CAP: usize = 64;
pub const NVTX_INTERN_CAP: usize = 65536;
pub const NVTX_ARENA_BYTES: usize = 32 * 1024 * 1024;
pub const NVTX_START_SHARDS: usize = 256;
pub const NVTX_START_SHARD_CAP: usize = 256;
pub const NVTX_REG_CAP: usize = 4096;
pub const NVTX_DOM_CAP: usize = 256;
pub const DRIVER_CBID_COUNT: usize = 846;
pub const RUNTIME_CBID_COUNT: usize = 559;
pub const CHIP_NAME_COUNT: usize = 40;

#[repr(C)]
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, Default, PartialEq, Eq))]
pub struct NvtxFrame {
    pub domain: u64,
    pub key: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
#[cfg_attr(not(charon), derive(Debug, Default, PartialEq, Eq))]
pub struct NvtxStartSlot {
    pub gen: u32,
    pub pad: u32,
    pub range: u64,
}

#[cfg(not(charon))]
const _: () = {
    assert!(core::mem::size_of::<NvtxFrame>() == 16);
    assert!(core::mem::size_of::<NvtxStartSlot>() == 16);
};

// --- Scopes & callback domain masks ---

pub fn scope_slot(uid: u32, step: usize) -> usize {
    (uid as usize).wrapping_add(step) & 63
}

pub fn apply_scope_mask(mask: u64, enabled: u64, disabled: u64) -> u64 {
    (mask | enabled) & !disabled
}

pub fn validate_scope_kind(in_fork: bool, ctx_null: bool, kind: u32, rec_size: usize) -> i32 {
    if in_fork || ctx_null {
        1
    } else if kind >= 61 || rec_size == 0 {
        21
    } else {
        0
    }
}

#[allow(clippy::manual_range_contains)]
pub fn domain_mask_index(domain: u32) -> Option<usize> {
    if domain >= 3 && domain <= 5 {
        Some((domain - 3) as usize)
    } else {
        None
    }
}

pub fn domain_callback_active(domain_bits: u64, id: u32) -> bool {
    id < 64 && (domain_bits & (1u64 << id)) != 0
}

pub fn domain_update_bits(id: u32) -> u64 {
    if id == 0 {
        u64::MAX
    } else if id < 64 {
        1u64 << id
    } else {
        0
    }
}

// --- CBID & chip-name lookup bounds + metadata routing ---

pub fn cbid_table_index(domain: u32, id: u32) -> Option<(u32, usize)> {
    let idx = id as usize;
    if domain == 1 && idx < DRIVER_CBID_COUNT {
        Some((1, idx))
    } else if domain == 2 && idx < RUNTIME_CBID_COUNT {
        Some((2, idx))
    } else {
        None
    }
}

pub fn chip_query_valid(
    in_fork: bool,
    invalid_ptr: bool,
    size: usize,
    min_size: usize,
    reserved: u64,
    index: usize,
) -> i32 {
    if in_fork || invalid_ptr || size < min_size || reserved != 0 || index >= 256 {
        1
    } else {
        0
    }
}

pub fn chip_name_index(id: u32) -> Option<usize> {
    let idx = id as usize;
    if id != 0 && idx < CHIP_NAME_COUNT {
        Some(idx)
    } else {
        None
    }
}

#[allow(clippy::too_many_arguments)]
pub fn stream_id_route(
    in_fork: bool,
    invalid_out: bool,
    thread_default: u8,
    stream: u64,
    is_default: bool,
    has_ctx: bool,
    ctx_def: u32,
    tid: u32,
    stream_uid: u32,
) -> (i32, u32) {
    if in_fork || invalid_out || thread_default > 1 {
        return (1, 0);
    }
    if stream == 2 || (stream == 0 && thread_default != 0) {
        return (0, tid);
    }
    if stream <= 1 || is_default {
        return (0, if has_ctx { ctx_def } else { stream as u32 });
    }
    if stream_uid == 0 {
        (12, 0)
    } else {
        (0, stream_uid)
    }
}

pub fn metadata_handle_status(
    in_fork: bool,
    null_handle: bool,
    invalid_out: bool,
    resolved_uid: u32,
) -> i32 {
    if in_fork || null_handle || invalid_out {
        1
    } else if resolved_uid != 0 {
        0
    } else {
        12
    }
}

// --- Activity allocation table & event routing ---

pub fn alloc_probe_slot(hash: usize, step: usize) -> usize {
    hash.wrapping_add(step) & (ALLOC_CAP - 1)
}

pub fn alloc_match_entry(
    alloc: bool,
    entry_addr: u64,
    entry_kind: u32,
    entry_ctx: u32,
    addr: u64,
    kind: u32,
    ctx: u32,
) -> u32 {
    if alloc {
        if entry_addr == 0 {
            return 1;
        }
    } else if entry_addr == addr {
        if kind == 2 {
            if entry_kind == 2 {
                return 2;
            }
        } else if entry_ctx == ctx {
            return 2;
        }
    }
    if entry_addr == 0 && entry_kind == 0 {
        3
    } else {
        0
    }
}

pub fn stream_work_detail(flags: u32, create: bool) -> u32 {
    if create {
        if (flags & 1) != 0 {
            2
        } else {
            1
        }
    } else {
        0
    }
}

pub fn should_emit_memory_record(mask: u64, tracked: bool, alloc: bool) -> (bool, bool) {
    let emit_v2 = (mask & (1u64 << 49)) != 0;
    let emit_v1 = (mask & (1u64 << 45)) != 0 && (!tracked || !alloc);
    (emit_v2, emit_v1)
}

pub fn peer_copy_detail(base_detail: u32, async_op: bool) -> u32 {
    if async_op {
        base_detail
    } else {
        base_detail & 0x00ff_ffff
    }
}

// --- NVTX range stack, sharded start hash table & string interning ---

pub fn nvtx_live_tag(gen: u32) -> u32 {
    let g = gen & 0x3fff_ffff;
    if g != 0 {
        g << 1
    } else {
        2
    }
}

pub fn nvtx_start_gen(raw: u32) -> u32 {
    if raw != 0 {
        raw
    } else {
        1
    }
}

pub fn nvtx_range_hash(range_id: u64) -> u32 {
    ((range_id ^ (range_id >> 32)) as u32).wrapping_mul(2_654_435_761)
}

pub fn nvtx_range_shard_home(range_id: u64) -> (usize, usize) {
    let h = nvtx_range_hash(range_id) as usize;
    (h & 255, (h >> 8) & 255)
}

pub fn nvtx_start_record_shard(slots: &mut [NvtxStartSlot], gen: u32, range_id: u64) {
    if slots.len() < NVTX_START_SHARD_CAP {
        return;
    }
    let (_, home) = nvtx_range_shard_home(range_id);
    let mut step = 0usize;
    let mut done = false;
    while step < NVTX_START_SHARD_CAP && !done {
        let pos = home.wrapping_add(step) & 255;
        if slots[pos].gen == gen {
            if slots[pos].range == range_id {
                done = true;
            }
        } else {
            slots[pos & 255] = NvtxStartSlot {
                gen,
                pad: 0,
                range: range_id,
            };
            done = true;
        }
        step += 1;
    }
}

pub fn nvtx_start_consume_shard(slots: &mut [NvtxStartSlot], gen: u32, range_id: u64) -> bool {
    if slots.len() < NVTX_START_SHARD_CAP {
        return false;
    }
    let (_, home) = nvtx_range_shard_home(range_id);
    let mut step = 0usize;
    let mut found = false;
    let mut stop = false;
    let mut pos = 0usize;
    while step < NVTX_START_SHARD_CAP && !stop {
        let p = home.wrapping_add(step) & 255;
        if slots[p].gen != gen {
            stop = true;
        } else if slots[p].range == range_id {
            found = true;
            pos = p;
            stop = true;
        }
        step += 1;
    }
    if found {
        // Knuth Algorithm R backward-shift deletion: zero tombstones.
        let mut cur = pos.wrapping_add(1) & 255;
        let mut k = 1usize;
        let mut shifting = true;
        while k < NVTX_START_SHARD_CAP && shifting {
            let entry = slots[cur & 255];
            if entry.gen != gen {
                shifting = false;
            } else {
                let (_, chome) = nvtx_range_shard_home(entry.range);
                if nvtx_should_shift(
                    pos as u32,
                    cur as u32,
                    chome as u32,
                    NVTX_START_SHARD_CAP as u32,
                ) {
                    slots[pos & 255] = entry;
                    pos = cur;
                }
                cur = cur.wrapping_add(1) & 255;
            }
            k += 1;
        }
        slots[pos & 255] = NvtxStartSlot {
            gen: 0,
            pad: 0,
            range: 0,
        };
    }
    found
}

pub fn nvtx_stack_push(
    frames: &mut [NvtxFrame],
    depth: u32,
    domain: u64,
    key: u32,
) -> (u32, u32, bool) {
    let next_depth = if depth != u32::MAX { depth + 1 } else { depth };
    if (depth as usize) < NVTX_STACK_CAP && (depth as usize) < frames.len() {
        frames[depth as usize] = NvtxFrame { domain, key };
        (next_depth, key, false)
    } else {
        (next_depth, 0, true)
    }
}

fn nvtx_stack_find(frames: &[NvtxFrame], d: usize, domain: u64) -> usize {
    let mut m = d;
    let mut k = if d < frames.len() { d } else { frames.len() };
    while k > 0 && m == d {
        let prev = k - 1;
        if prev < frames.len() && frames[prev].domain == domain {
            m = prev;
        }
        k = prev;
    }
    m
}

fn nvtx_stack_compact(frames: &mut [NvtxFrame], start: usize, end: usize) {
    let mut j = start;
    while j < end && j + 1 < frames.len() {
        let next = frames[j + 1];
        frames[j] = next;
        j += 1;
    }
}

pub fn nvtx_stack_pop(frames: &mut [NvtxFrame], depth: u32, domain: u64) -> (u32, u32) {
    if depth == 0 {
        return (0, 0);
    }
    let next_depth = depth - 1;
    let d = depth as usize;
    if d > NVTX_STACK_CAP || d > frames.len() {
        return (next_depth, 0);
    }
    let m = nvtx_stack_find(frames, d, domain);
    if m < d {
        let key = frames[m].key;
        nvtx_stack_compact(frames, m, d - 1);
        (next_depth, key)
    } else {
        (next_depth, 0)
    }
}

pub fn nvtx_intern_fits(offset: usize, len: usize) -> bool {
    offset <= NVTX_ARENA_BYTES && len < NVTX_ARENA_BYTES - offset
}

pub fn nvtx_reg_handle_index(handle: usize, used: u32) -> Option<usize> {
    if handle >= 1 && handle <= (used as usize) && handle <= NVTX_REG_CAP {
        Some(handle - 1)
    } else {
        None
    }
}

#[allow(clippy::manual_range_contains)]
pub fn nvtx_narrow_ascii(ch: u32) -> u8 {
    if ch >= 0x20 && ch < 0x7f {
        ch as u8
    } else {
        b'?'
    }
}

pub fn fnv1a_bytes(bytes: &[u8]) -> u32 {
    let mut hash = 2_166_136_261u32;
    let mut i = 0usize;
    while i < bytes.len() {
        hash = (hash ^ (bytes[i] as u32)).wrapping_mul(16_777_619);
        i += 1;
    }
    hash
}

pub const PLAN_SIGNATURE: u32 = 0x5255_5032;
pub const PM_MAX_SAMPLES: usize = 65_536;
pub const PM_MAX_GPUS: usize = 16;
pub const PM_METRIC_COUNT: usize = 21;
pub const PM_ALL_METRICS: u32 = (1u32 << PM_METRIC_COUNT) - 1;
pub const PM_BASIC_METRICS: u32 = 0x2b3;
pub const PM_HEADER_SIZE: usize = 16;
pub const PM_SAMPLE_SIZE: usize = 104;

pub fn profiler_valid_plan(signature: u32, mask: u32) -> bool {
    signature == PLAN_SIGNATURE && mask > 0 && mask <= PM_ALL_METRICS
}

#[allow(clippy::manual_is_multiple_of)]
pub fn profiler_image_capacity(bytes: usize) -> Option<usize> {
    if bytes < PM_HEADER_SIZE {
        return None;
    }
    let payload = bytes - PM_HEADER_SIZE;
    let cap = payload / PM_SAMPLE_SIZE;
    if cap == 0 || cap > PM_MAX_SAMPLES || payload % PM_SAMPLE_SIZE != 0 {
        return None;
    }
    Some(cap)
}

pub fn profiler_image_header_valid(
    signature: u32,
    mask: u32,
    count: usize,
    capacity: usize,
) -> bool {
    profiler_valid_plan(signature, mask) && count <= capacity
}

pub fn profiler_data_size(max_samples: u32) -> Option<usize> {
    let n = max_samples as usize;
    if n == 0 || n > PM_MAX_SAMPLES {
        None
    } else {
        Some(PM_HEADER_SIZE + n * PM_SAMPLE_SIZE)
    }
}

pub fn profiler_sample_offset(index: usize) -> Option<usize> {
    if index < PM_MAX_SAMPLES {
        Some(PM_HEADER_SIZE + index * PM_SAMPLE_SIZE)
    } else {
        None
    }
}

pub fn profiler_pm_status(rc: i32) -> i32 {
    if rc == -13 || rc == -1 || rc == 0x1b || rc == 0x6b {
        35
    } else if rc == 0 {
        0
    } else if rc == -16 {
        12
    } else {
        27
    }
}

#[allow(clippy::too_many_arguments)]
pub fn profiler_configure_check(
    running: bool,
    stopped: bool,
    sampling_interval: u64,
    hw_buf_bytes: usize,
    plan_sig: u32,
    plan_mask: u32,
    trigger_mode: u32,
    available: u32,
) -> (i32, u64) {
    if running || stopped || sampling_interval == 0 || hw_buf_bytes == 0 {
        return (1, 0);
    }
    if !profiler_valid_plan(plan_sig, plan_mask)
        || trigger_mode > 1
        || (plan_mask & !available) != 0
    {
        return (27, 0);
    }
    let continuous = trigger_mode == 0;
    if continuous && !crate::pma::pm_interval_valid(sampling_interval) {
        return (1, 0);
    }
    let cap = if continuous {
        hw_buf_bytes / PM_SAMPLE_SIZE
    } else {
        1
    };
    if cap == 0 {
        return (1, 0);
    }
    let clamped = if cap > PM_MAX_SAMPLES {
        PM_MAX_SAMPLES
    } else {
        cap
    };
    (0, clamped as u64)
}

pub fn profiler_decode_stop_reason(count: usize, capacity: usize) -> u32 {
    if count == capacity {
        1
    } else {
        2
    }
}

pub fn profiler_sample_deltas(prev: &[u32; 20], cur: &[u32; 20]) -> [u32; 20] {
    let mut out = [0u32; 20];
    let mut i = 0usize;
    while i < 20 {
        out[i] = cur[i].wrapping_sub(prev[i]);
        i += 1;
    }
    out
}

pub fn profiler_deadline_catchup(deadline: u64, now: u64, interval: u64) -> u64 {
    if interval != 0 && now > deadline {
        deadline.wrapping_add(((now - deadline) / interval).wrapping_mul(interval))
    } else {
        deadline
    }
}
