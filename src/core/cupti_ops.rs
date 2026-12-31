//! Verified pure state machines and bounds checks for the CUPTI shim layer.

#![forbid(unsafe_code)]

use crate::activity::nvtx_should_shift;

pub const SCOPE_CAP: usize = 256;
pub const SCOPE_TOMBSTONE: usize = usize::MAX;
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
    (uid as usize).wrapping_add(step) & (SCOPE_CAP - 1)
}

/// Classify an open-addressing scope table probe step:
/// `0` = empty (end of probe chain), `1` = matched `target`,
/// `2` = retired tombstone (reusable on insert, skip on lookup),
/// `3` = occupied by another context (continue probing).
pub fn scope_probe_action(slot_key: usize, target: usize) -> u8 {
    if slot_key == 0 {
        0
    } else if slot_key == target && target != SCOPE_TOMBSTONE {
        1
    } else if slot_key == SCOPE_TOMBSTONE {
        2
    } else {
        3
    }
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
    let id = if stream <= 1 || is_default {
        if !has_ctx {
            return (0, stream as u32);
        }
        ctx_def
    } else {
        stream_uid
    };
    // Registry exhaustion must never supply a successful flush wildcard.
    if id == 0 {
        (12, 0)
    } else {
        (0, id)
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
pub const IMAGE_SIGNATURE_V2: u32 = 0x5255_5033;
// A u32 count must also accommodate the priming snapshot.
pub const PM_COUNT_LIMIT: usize = 4_294_967_294;
/// Only the worker ring is eagerly allocated and initialized at Start.
pub const PM_RING_MAX_SAMPLES: usize = 65_536;
pub const PM_MAX_HOSTS: usize = 256;
pub const PM_MAX_GPUS: usize = 16;
pub const PM_COUNTER_SLOTS: usize = 20;
pub const PM_ALL_METRICS: u32 = (1u32 << PM_COUNTER_SLOTS) - 1;
pub const PM_BASIC_METRICS: u32 = (1u32 << 5) - 1;
pub const PM_HEADER_SIZE_V1: usize = 16;
pub const PM_HEADER_SIZE: usize = 32;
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
    if cap == 0 || cap > PM_COUNT_LIMIT || payload % PM_SAMPLE_SIZE != 0 {
        return None;
    }
    Some(cap)
}

/// The remainder selects a candidate header size. Its signature must also match.
pub fn profiler_image_layout(bytes: usize) -> Option<(usize, usize)> {
    let header = bytes % PM_SAMPLE_SIZE;
    let cap = bytes / PM_SAMPLE_SIZE;
    if (header == PM_HEADER_SIZE || header == PM_HEADER_SIZE_V1) && cap > 0 && cap <= PM_COUNT_LIMIT
    {
        Some((header, cap))
    } else {
        None
    }
}

pub fn profiler_sample_offset_in(header_size: usize, index: usize) -> Option<usize> {
    if (header_size == PM_HEADER_SIZE || header_size == PM_HEADER_SIZE_V1)
        && index < PM_COUNT_LIMIT
        && index <= (usize::MAX - PM_HEADER_SIZE) / PM_SAMPLE_SIZE
    {
        Some(header_size + index * PM_SAMPLE_SIZE)
    } else {
        None
    }
}

pub fn profiler_image_header_valid(
    signature: u32,
    mask: u32,
    count: usize,
    capacity: usize,
) -> bool {
    profiler_image_header_valid_for(PM_HEADER_SIZE, signature, mask, count, capacity)
}

pub fn profiler_image_header_valid_for(
    header_size: usize,
    signature: u32,
    mask: u32,
    count: usize,
    capacity: usize,
) -> bool {
    mask > 0
        && mask <= PM_ALL_METRICS
        && count <= capacity
        && ((header_size == PM_HEADER_SIZE && signature == IMAGE_SIGNATURE_V2)
            || (header_size == PM_HEADER_SIZE_V1 && signature == PLAN_SIGNATURE))
}

pub fn profiler_data_size(max_samples: u32) -> Option<usize> {
    let n = max_samples as usize;
    if n == 0 || n > PM_COUNT_LIMIT || n > (usize::MAX - PM_HEADER_SIZE) / PM_SAMPLE_SIZE {
        None
    } else {
        Some(PM_HEADER_SIZE + n * PM_SAMPLE_SIZE)
    }
}

pub fn profiler_sample_offset(index: usize) -> Option<usize> {
    profiler_sample_offset_in(PM_HEADER_SIZE, index)
}

pub fn profiler_pm_status(rc: i32) -> i32 {
    if rc == -13 || rc == -1 || rc == 0x1b || rc == 0x6b {
        35
    } else if rc == 0 {
        0
    } else if rc == -16 || rc == -11 {
        13
    } else {
        27
    }
}

pub fn profiler_continuous(trigger_mode: u32) -> bool {
    trigger_mode <= 1
}

/// Only an attached collector can supply counter snapshots without DMA.
pub fn profiler_backend_status(owned: bool, dma: bool) -> i32 {
    if owned && !dma {
        27
    } else {
        0
    }
}

pub fn profiler_stop_snapshot(owned: bool, dma: bool, published: u64) -> bool {
    !owned && !dma && published == 0
}

/// Both periodic triggers use the same ring and a normalized nanosecond period.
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
    if !profiler_continuous(trigger_mode) || !crate::pma::pm_interval_valid(sampling_interval) {
        return (1, 0);
    }
    if !profiler_valid_plan(plan_sig, plan_mask) || (plan_mask & !available) != 0 {
        return (27, 0);
    }
    let cap = hw_buf_bytes / PM_SAMPLE_SIZE;
    if cap == 0 {
        return (1, 0);
    }
    let clamped = if cap > PM_RING_MAX_SAMPLES {
        PM_RING_MAX_SAMPLES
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

/// Parse an unsigned decimal environment variable value.
/// When `clamp_max == 0`, returns `None` if any non-digit is seen or if the
/// accumulator already exceeds `pre_limit` before a digit.
/// When `clamp_max > 0`, returns `None` on any non-digit and clamps to `clamp_max`.
#[allow(clippy::manual_range_contains)]
pub fn parse_env_u32(bytes: &[u8], pre_limit: u32, clamp_max: u32) -> Option<u32> {
    let mut result = 0u32;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b < b'0' || b > b'9' {
            return None;
        }
        let digit = (b - b'0') as u32;
        if clamp_max == 0 {
            if result > pre_limit {
                return None;
            }
            result = result.saturating_mul(10).saturating_add(digit);
        } else {
            let next = result.saturating_mul(10).saturating_add(digit);
            result = if next > clamp_max { clamp_max } else { next };
        }
        i += 1;
    }
    Some(result)
}

/// 64-bit SplitMix/Murmur3 pointer/handle hash reduced to 32 bits.
#[inline]
pub fn handle_hash(key: u64) -> u32 {
    let k1 = key ^ (key >> 33);
    let k2 = k1.wrapping_mul(0xff51_afd7_ed55_8ccd);
    (k2 ^ (k2 >> 33)) as u32
}

/// Public callback queries never accept the bulk-update wildcards.
pub fn callback_query_valid(domain: u32, id: u32) -> bool {
    domain > 0 && domain <= 5 && id > 0 && id < if domain <= 2 { 1024 } else { 64 }
}

pub fn activity_attr_size(attr: u32) -> Option<usize> {
    match attr {
        0 | 2 => Some(8), // size_t on both supported LP64 targets
        5 | 9 | 15..=18 => Some(1),
        21 => Some(4),
        _ => None,
    }
}

pub fn compute_capability_supported(major: i32, _minor: i32) -> bool {
    major >= 6
}

pub fn thread_id_type_valid(kind: u32) -> bool {
    kind < 2
}

pub fn profiler_type_valid(kind: u32) -> bool {
    kind < 2
}

pub fn activity_flag_valid(enable: u8) -> bool {
    enable <= 1
}

/// Map a CUPTI result code to its static name table index (`None` => unknown).
pub fn cupti_result_index(rc: i32) -> Option<usize> {
    match rc {
        0 => Some(0),
        1 => Some(1),
        3 => Some(2),
        12 => Some(3),
        18 => Some(4),
        19 => Some(5),
        21 => Some(6),
        27 => Some(7),
        35 => Some(8),
        39 => Some(9),
        2 => Some(10),
        7 => Some(11),
        10 => Some(12),
        13 => Some(13),
        15 => Some(14),
        17 => Some(15),
        46 => Some(16),
        8 => Some(17),
        _ => None,
    }
}

/// Classify CUDA stream lifecycle APIs: `0` = none, `1` = create, `2` = destroy.
pub fn stream_lifecycle_kind(domain: u32, id: u32) -> u8 {
    if domain == 1 {
        match id {
            124 | 367 => 1,
            127 | 326 => 2,
            _ => 0,
        }
    } else if domain == 2 {
        match id {
            129 | 198 | 202 => 1,
            130 | 201 => 2,
            _ => 0,
        }
    } else {
        0
    }
}

/// Classify CUDA stream-ordered async allocator APIs.
/// Bit 0 (`1`): valid async allocator, bit 1 (`2`): alloc (else free),
/// bit 2 (`4`): pool allocator, bit 3 (`8`): per-thread default stream (`_ptsz`).
pub fn async_alloc_flags(domain: u32, id: u32) -> u8 {
    if domain == 1 {
        match id {
            598 => 3,
            599 => 11,
            600 => 1,
            601 => 9,
            611 => 7,
            612 => 15,
            _ => 0,
        }
    } else if domain == 2 {
        match id {
            373 => 3,
            374 => 11,
            375 => 1,
            376 => 9,
            391 => 7,
            392 => 15,
            _ => 0,
        }
    } else {
        0
    }
}

/// Whether `(domain, id)` is a synchronous memcpy/memset API tracked by metadata dispatch.
#[allow(clippy::manual_range_contains)]
pub fn sync_transfer_id(domain: u32, id: u32) -> bool {
    if domain == 1 {
        (id >= 249 && id <= 251)
            || id == 276
            || id == 278
            || id == 280
            || (id >= 397 && id <= 399)
            || (id >= 411 && id <= 413)
    } else if domain == 2 {
        id == 31 || id == 49 || id == 215 || id == 233
    } else {
        false
    }
}

/// Classify driver/runtime kernel launch APIs carrying launch geometry in export-table callbacks.
/// `1` = driver Ex, `2` = runtime Ex, `3` = driver standard, `4` = runtime standard, `0` = none.
pub fn launch_dims_kind(domain: u32, id: u32) -> u8 {
    if domain == 6 {
        match id {
            652 | 653 => 1,
            307 | 442 | 477 | 478 => 3,
            _ => 0,
        }
    } else if domain == 7 {
        match id {
            430 | 431 => 2,
            211 | 214 | 269 | 270 | 505 | 506 => 4,
            _ => 0,
        }
    } else {
        0
    }
}

/// Classify driver lifecycle metadata exit actions:
/// `1` = forget context, `2` = invalidate symbols, `3` = forget id,
/// `4` = forget primary ctx, `5` = remember primary ctx, `6` = refresh current ctx.
pub fn driver_meta_action(id: u32) -> u8 {
    match id {
        11 | 322 => 1,
        22 | 680 => 2,
        122 | 127 | 325 | 326 | 516 | 517 => 3,
        389 | 545 => 4,
        386 => 5,
        10 | 14 | 15 | 235 | 303 | 323 | 324 | 645 | 757 => 6,
        _ => 0,
    }
}

/// Classify CUDA pointer memory kind from `cuPointerGetAttribute` return codes and values.
pub fn ptr_mem_kind(rc_m: i32, is_managed: u32, rc_t: i32, mtype: u32) -> u32 {
    if rc_m == 0 && is_managed != 0 {
        5
    } else if rc_t == 1 {
        1
    } else if rc_t != 0 {
        0
    } else {
        match mtype {
            1 => 2,
            2 => 3,
            3 => 4,
            4 => 5,
            _ => 0,
        }
    }
}

/// Compute a non-zero cache key for CGA occupancy lookups.
pub fn cga_cache_key(cu_func: u64, dev: u32, bsz: u64, dyn_smem: u32, csz: u64) -> u64 {
    let k = cu_func
        ^ (dev as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        ^ (bsz << 17)
        ^ ((dyn_smem as u64) << 33)
        ^ (csz << 50);
    if k == 0 {
        1
    } else {
        k
    }
}

/// Whether a driver hook symbol suffix matches an allowed versioned/per-thread variant.
pub fn hook_suffix_valid(suffix: &[u8]) -> bool {
    let n = suffix.len();
    if n == 0 {
        true
    } else if n == 3 {
        suffix[0] == b'_'
            && suffix[1] == b'v'
            && (suffix[2] == b'2' || suffix[2] == b'3' || suffix[2] == b'4')
    } else if n == 5 {
        suffix[0] == b'_'
            && suffix[1] == b'p'
            && suffix[2] == b't'
            && suffix[3] == b's'
            && suffix[4] == b'z'
    } else if n == 8 {
        suffix[0] == b'_'
            && suffix[1] == b'v'
            && suffix[2] == b'2'
            && suffix[3] == b'_'
            && suffix[4] == b'p'
            && suffix[5] == b't'
            && suffix[6] == b's'
            && suffix[7] == b'z'
    } else {
        false
    }
}

/// Determine synchronization callback ID (`1` = stream sync, `2` = context sync, `0` = none).
pub fn sync_callback_event(detail: u32, site_id: u32) -> u32 {
    if (detail == 3 || detail == 4)
        && (site_id == 17
            || site_id == 800
            || site_id == 126
            || site_id == 440
            || site_id == 131
            || site_id == 239
            || site_id == 165)
    {
        if detail == 3 {
            1
        } else {
            2
        }
    } else {
        0
    }
}

fn is_dot_entry(sibling: &[u8]) -> bool {
    if sibling.len() == 1 {
        sibling[0] == b'.'
    } else if sibling.len() == 2 {
        sibling[0] == b'.' && sibling[1] == b'.'
    } else {
        false
    }
}

fn valid_sibling_name(sibling: &[u8]) -> bool {
    if sibling.is_empty() || is_dot_entry(sibling) {
        return false;
    }
    let mut ok = true;
    let mut i = 0usize;
    while ok && i < sibling.len() {
        if sibling[i] == 0 || sibling[i] == b'/' {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn sibling_dir_len(self_path: &[u8]) -> Option<usize> {
    let mut dir_len = 0usize;
    let mut i = 0usize;
    while i < self_path.len() && self_path[i] != 0 {
        if self_path[i] == b'/' {
            dir_len = i + 1;
        }
        i += 1;
    }
    if dir_len == 0 {
        None
    } else {
        Some(dir_len)
    }
}

/// Join the directory prefix of `self_path` (up to and including its last `/`)
/// with `sibling` and a trailing NUL byte into `out`.
pub fn format_sibling_path(self_path: &[u8], sibling: &[u8], out: &mut [u8]) -> Option<usize> {
    if !valid_sibling_name(sibling) {
        return None;
    }
    let dir_len = sibling_dir_len(self_path)?;
    let sib_len = sibling.len();
    let out_len = out.len();
    if dir_len > self_path.len() || dir_len > out_len || sib_len >= out_len - dir_len {
        return None;
    }
    let total = dir_len + sib_len;
    let mut j = 0usize;
    while j < dir_len && j < self_path.len() && j < out_len {
        out[j] = self_path[j];
        j += 1;
    }
    let mut k = 0usize;
    while k < sib_len && dir_len + k < out_len {
        out[dir_len + k] = sibling[k];
        k += 1;
    }
    if total < out_len {
        out[total] = 0;
        Some(total)
    } else {
        None
    }
}

// OpenRM supplies at most 32 devices. Reject unrepresentable ordinals
// before shifting, even for callers with a larger device count.
fn mark_visible(seen: u64, value: u32) -> Option<u64> {
    if value >= 64 || (seen >> value) & 1 != 0 {
        return None;
    }
    Some(seen | (1u64 << value))
}

/// Stop at the first invalid entry. A duplicate anywhere in the valid
/// prefix invalidates even an earlier selection.
pub fn parse_cuda_visible_ordinal(
    raw: &[u8],
    logical_index: usize,
    device_count: u32,
) -> Option<u32> {
    let mut remaining = logical_index;
    let mut selected = None;
    let mut seen = 0u64;
    let mut value = 0u32;
    const LEADING: u8 = 0;
    const DIGITS: u8 = 1;
    const TRAILING: u8 = 2;
    let mut phase = LEADING;
    let mut i = 0;
    while i < raw.len() {
        let byte = raw[i];
        if byte == b',' {
            if phase == LEADING || value >= device_count {
                return selected;
            }
            seen = mark_visible(seen, value)?;
            if selected.is_none() {
                if remaining == 0 {
                    selected = Some(value);
                } else {
                    remaining -= 1;
                }
            }
            value = 0;
            phase = LEADING;
        } else if byte == b' ' || byte == b'\t' {
            if phase == DIGITS {
                phase = TRAILING;
            }
        } else {
            if phase == TRAILING || byte < b'0' {
                return selected;
            }
            let digit = byte - b'0';
            if digit > 9 {
                return selected;
            }
            let next = value as u64 * 10 + digit as u64;
            if next > u32::MAX as u64 {
                return selected;
            }
            value = next as u32;
            phase = DIGITS;
        }
        i += 1;
    }
    if phase == LEADING || value >= device_count {
        return selected;
    }
    mark_visible(seen, value)?;
    if selected.is_none() && remaining == 0 {
        Some(value)
    } else {
        selected
    }
}

pub const DMA_DRAIN_BATCH: usize = 256;

/// Bound one read by unused sample cells. The first snapshot only primes the clock.
pub fn profiler_dma_limit(capacity: u64, published: u64, consumed: u64, primed: bool) -> usize {
    if published < consumed || published - consumed >= capacity {
        return 0;
    }
    let free = capacity - (published - consumed);
    if free >= DMA_DRAIN_BATCH as u64 {
        DMA_DRAIN_BATCH
    } else if primed {
        free as usize
    } else {
        free as usize + 1
    }
}

pub fn activity_thread_id(kind: u32, pthread: u32, system: u32) -> u32 {
    if kind == 0 {
        pthread
    } else {
        system
    }
}

/// Device and semaphore preallocation counts must be below their pool limits.
pub fn activity_attr_valid(attr: u32, value: usize, limit: usize) -> bool {
    match attr {
        0 => value >= 8 && value <= isize::MAX as usize,
        2 => value != 0 && value <= limit,
        5 | 9 | 15..=18 | 21 => value <= 1,
        _ => false,
    }
}

pub fn implicit_sync(enabled: bool, mask: u64, domain: u32, id: u32) -> bool {
    enabled
        && mask & (1 << 38) != 0
        && (crate::activity::sync_mem_op_kind(domain, id) != 0 || sync_transfer_id(domain, id))
}

pub fn flush_due(period: u32, generation: u32, current: u32, now: u64, deadline: u64) -> bool {
    period != 0 && generation == current && now >= deadline
}
