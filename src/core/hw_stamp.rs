//! Lock-free hardware semaphore timestamp ring and export-table normalization.
#![forbid(unsafe_code)]
use crate::clock::Clock;

pub const HW_RING_CAP: usize = 65536;
pub const HW_SLOT_BYTES: u64 = 32;
pub const HW_END_OFFSET: u64 = 16;

/// Map a monotonic sequence number to a bounded slot index in `0..HW_RING_CAP`.
pub fn slot_index(seq: u64) -> usize {
    (seq % HW_RING_CAP as u64) as usize
}

/// Compute the 16-byte-aligned GPU virtual address for a slot's begin or end report.
pub fn slot_va(base_va: u64, slot: usize, is_end: bool) -> u64 {
    let idx = (slot % HW_RING_CAP) as u64;
    let off = idx * HW_SLOT_BYTES + if is_end { HW_END_OFFSET } else { 0 };
    base_va.wrapping_add(off)
}

/// Decode a pair of 16-byte GPU semaphore timestamp reports (`payload != 0` means retired).
pub fn decode_pair(
    begin_payload: u32,
    begin_ts: u64,
    end_payload: u32,
    end_ts: u64,
) -> Option<(u64, u64)> {
    if begin_payload == 0 || end_payload == 0 {
        return None;
    }
    let stop = if end_ts < begin_ts { begin_ts } else { end_ts };
    Some((begin_ts, stop))
}

/// Convert a GPU PTIMER span into the host clock domain via a calibrated affine `Clock`.
pub fn calibrate_pair(clock: &Clock, raw_start: u64, raw_end: u64) -> Option<(u64, u64)> {
    let raw_stop = if raw_end < raw_start {
        raw_start
    } else {
        raw_end
    };
    let s = clock.map(raw_start);
    let e = clock.map(raw_stop);
    if s == 0 || e == 0 || s > u64::MAX as u128 || e > u64::MAX as u128 {
        return None;
    }
    let start = s as u64;
    let end = if (e as u64) < start { start } else { e as u64 };
    Some((start, end))
}

/// Bounded ring cursor state (`head <= tail`, `tail - head <= HW_RING_CAP`).
#[derive(Clone, Copy, Default)]
pub struct HwCursor {
    pub head: u64,
    pub tail: u64,
    pub dropped: u64,
}

impl HwCursor {
    pub const fn new() -> Self {
        Self {
            head: 0,
            tail: 0,
            dropped: 0,
        }
    }
    pub fn pending(&self) -> u64 {
        self.tail.saturating_sub(self.head)
    }
    pub fn reserve(&mut self) -> Option<usize> {
        if self.tail < self.head
            || self.tail - self.head >= HW_RING_CAP as u64
            || self.tail == u64::MAX
        {
            self.dropped = self.dropped.saturating_add(1);
            return None;
        }
        let slot = slot_index(self.tail);
        self.tail += 1;
        Some(slot)
    }
    pub fn retire(&mut self, ready: bool) -> Option<usize> {
        if !ready || self.head >= self.tail {
            return None;
        }
        let slot = slot_index(self.head);
        self.head += 1;
        Some(slot)
    }
    pub fn scan_limit(&self, flush: bool) -> usize {
        let p = self.pending();
        let cap = if flush { HW_RING_CAP as u64 } else { 256 };
        if p < cap {
            p as usize
        } else {
            cap as usize
        }
    }
}

/// Normalize CUDA 13 internal `__cudaLaunchKernel` CBIDs (505/506) to public
/// `cudaLaunchKernel` CBIDs (211/214) expected by Kineto.
pub fn normalize_runtime_cbid(cbid: u32) -> u32 {
    if cbid == 505 {
        211
    } else if cbid == 506 {
        214
    } else {
        cbid
    }
}

/// Select a valid hardware pushbuffer timestamp engine for a GPU activity kind.
pub fn pushbuf_engine(kind: u32, hint: u32) -> u32 {
    if kind == 3 || kind == 10 {
        0
    } else if kind == 2 {
        if hint == 0 {
            0
        } else {
            6
        }
    } else if kind == 1 || kind == 22 {
        if hint == 2 || hint == 3 || hint == 6 {
            hint
        } else {
            2
        }
    } else {
        0
    }
}

/// Map an internal driver callback domain to a public CUPTI callback domain (0 = internal only).
pub fn map_driver_domain(internal: u32) -> u32 {
    if internal == 6 {
        1
    } else if internal == 7 {
        2
    } else if internal == 2 {
        3
    } else if internal == 5 {
        4
    } else {
        0
    }
}

fn runtime_sync_action(cbid: u32) -> u32 {
    if cbid == 135 || cbid == 242 || cbid == 370 || cbid == 371 {
        5
    } else if cbid == 137 {
        1
    } else if cbid == 147 || cbid == 247 {
        2
    } else if cbid == 131 || cbid == 239 {
        3
    } else if cbid == 165 || cbid == 126 {
        4
    } else {
        0
    }
}

fn runtime_ptsz(id: u32) -> bool {
    id == 214
        || id == 225
        || id == 228
        || id == 235
        || id == 236
        || id == 239
        || id == 240
        || id == 242
        || id == 244
        || id == 246
        || id == 247
        || id == 250
        || id == 270
        || id == 312
        || id == 371
        || id == 431
        || id == 442
        || id == 506
}

/// Map a `(public_domain, cbid)` pair to a synchronization action:
/// 0=none, 1=EventSync, 2=StreamWaitEvent, 3=StreamSync, 4=Context/DeviceSync, 5=EventRecord.
pub fn sync_action(domain: u32, cbid: u32) -> u32 {
    if domain == 2 {
        runtime_sync_action(cbid)
    } else if domain == 1 {
        if cbid == 119 || cbid == 441 || cbid == 587 || cbid == 588 {
            5
        } else if cbid == 121 {
            1
        } else if cbid == 295 || cbid == 436 {
            2
        } else if cbid == 126 || cbid == 440 {
            3
        } else if cbid == 17 || cbid == 800 {
            4
        } else {
            0
        }
    } else {
        0
    }
}

/// Compute a bounded stamp index inside a multi-bank device timestamp buffer for large graphs.
pub fn graph_stamp_offset(bank: usize, slot: usize, row_slots: usize) -> Option<usize> {
    if bank >= crate::graph::STAMP_REPLAY_CAP
        || row_slots == 0
        || row_slots > 2 * crate::graph::MAX_GRAPH_NODES + 1
        || slot >= row_slots
    {
        return None;
    }
    Some(bank * row_slots + slot)
}

/// Select the clean-room start-timestamp trampoline architecture family from CUDA SM
/// `(major, minor)`: 0 = unsupported, 1 = sm120, 2 = sm100, 3 = sm90, 4 = sm89, 5 = sm80/86.
pub fn qmd_trampoline_arch(major: u32, minor: u32) -> u32 {
    if major == 12 {
        1
    } else if major == 10 {
        2
    } else if major == 9 {
        3
    } else if major == 8 && minor == 9 {
        4
    } else if major == 8 {
        5
    } else {
        0
    }
}

/// Driver layouts extend the original v3+ public classifiers with QMD v2.
pub mod qmd {
    pub fn qmd_trampoline_arch(major: u32, minor: u32) -> u32 {
        if major == 7 && (minor == 0 || minor == 2 || minor == 5) {
            6
        } else {
            super::qmd_trampoline_arch(major, minor)
        }
    }

    pub fn qmd_cb0_ts_offset(ver: u16) -> Option<u64> {
        if ver == 2 || ver == 0x0202 || ver == 0x0302 {
            Some(0x1880)
        } else {
            super::qmd_cb0_ts_offset(ver)
        }
    }

    /// Architectural constant-bank-0 byte offset holding the original kernel entry PC
    /// jumped to by the clean-room start-timestamp trampoline.
    pub fn qmd_cb0_pc_offset(ver: u16) -> Option<u64> {
        if ver == 0x0005 || ver == 0x0104 {
            Some(0x298)
        } else if ver == 0x0004 {
            Some(0x118)
        } else if ver == 0x0003 || ver == 2 || ver == 0x0202 || ver == 0x0302 {
            Some(0x1860)
        } else {
            None
        }
    }

    /// Decode the original 16-byte-aligned kernel entry VA from raw QMD program words.
    pub fn qmd_decode_prog(ver: u16, lo: u32, hi: u32) -> Option<u64> {
        if ver == 0x0005 {
            let va = (((hi & 0x001f_ffff) as u64) << 36) | ((lo as u64) << 4);
            if va == 0 {
                None
            } else {
                Some(va)
            }
        } else if ver == 0x0104 || ver == 0x0004 {
            let va = (((hi & 0x01ff_ffff) as u64) << 32) | (lo as u64);
            if va == 0 || (va & 0xf) != 0 {
                None
            } else {
                Some(va)
            }
        } else if ver == 0x0003 || ver == 2 || ver == 0x0202 || ver == 0x0302 {
            let va = (((hi & 0x0001_ffff) as u64) << 32) | (lo as u64);
            if va == 0 || (va & 0xf) != 0 {
                None
            } else {
                Some(va)
            }
        } else {
            None
        }
    }
}

/// Extract the non-zero constant-bank-0 base GPU virtual address from raw QMD words.
pub fn qmd_cb0_va(qmd_ver: u16, w_lo: u32, w_hi: u32) -> Option<u64> {
    if qmd_ver == 0x0005 || qmd_ver == 0x0104 || qmd_ver == 0x0004 {
        let hi = (w_hi & 0x0007_ffff) as u64;
        let va = ((hi << 32) | (w_lo as u64)) << 6;
        if va == 0 {
            None
        } else {
            Some(va)
        }
    } else if qmd_ver == 3 || qmd_ver == 2 || qmd_ver == 0x0202 || qmd_ver == 0x0302 {
        let hi = (w_hi & 0x0001_ffff) as u64;
        let va = (hi << 32) | (w_lo as u64);
        if va == 0 {
            None
        } else {
            Some(va)
        }
    } else {
        None
    }
}

/// Architectural constant-bank-0 byte offset holding the start-timestamp GPU VA pointer.
pub fn qmd_cb0_ts_offset(qmd_ver: u16) -> Option<u64> {
    if qmd_ver == 0x0005 || qmd_ver == 0x0104 {
        Some(0x170)
    } else if qmd_ver == 0x0004 {
        Some(0x120)
    } else if qmd_ver == 0x0003 {
        Some(0x1880)
    } else {
        None
    }
}

/// Compute patched QMD `(prog_lo, prog_hi)` words to redirect execution to `tramp_va`
/// while preserving all upper non-address control bits of `orig_hi`.
pub fn qmd_patch_prog(qmd_ver: u16, tramp_va: u64, orig_hi: u32) -> Option<(u32, u32)> {
    if tramp_va == 0 || (tramp_va & 0xf) != 0 {
        return None;
    }
    if qmd_ver == 0x0005 {
        let lo = (tramp_va >> 4) as u32;
        let hi = (orig_hi & 0xffe0_0000) | (((tramp_va >> 36) as u32) & 0x001f_ffff);
        Some((lo, hi))
    } else if qmd_ver == 0x0104 || qmd_ver == 0x0004 {
        let lo = tramp_va as u32;
        let hi = (orig_hi & 0xfe00_0000) | (((tramp_va >> 32) as u32) & 0x01ff_ffff);
        Some((lo, hi))
    } else if qmd_ver == 3 || qmd_ver == 2 || qmd_ver == 0x0202 || qmd_ver == 0x0302 {
        let lo = tramp_va as u32;
        let hi = (orig_hi & 0xfffe_0000) | (((tramp_va >> 32) as u32) & 0x0001_ffff);
        Some((lo, hi))
    } else {
        None
    }
}

/// Compute patched QMD `(rel_lo, rel_hi, ctrl)` words to arm the hardware completion
/// semaphore timestamp report at 16-byte-aligned `end_va`.
pub fn qmd_patch_rel(
    qmd_ver: u16,
    end_va: u64,
    orig_hi: u32,
    orig_ctrl: u32,
) -> Option<(u32, u32, u32)> {
    if end_va == 0 || (end_va & 0xf) != 0 {
        return None;
    }
    if qmd_ver == 0x0005 || qmd_ver == 0x0104 || qmd_ver == 0x0004 {
        let lo = end_va as u32;
        let hi = (orig_hi & 0xfe00_0000) | (((end_va >> 32) as u32) & 0x01ff_ffff);
        let ctrl = (orig_ctrl & 0xeff9_ffff) | 0x0001_0000;
        Some((lo, hi, ctrl))
    } else if qmd_ver == 0x0003 {
        let lo = end_va as u32;
        let hi = (orig_hi & 0x1fff_ff00) | (((end_va >> 32) as u32) & 0xff) | 0x0080_0000;
        Some((lo, hi, orig_ctrl))
    } else if qmd_ver == 2 || qmd_ver == 0x0202 || qmd_ver == 0x0302 {
        // QMD 02_02/03 release 1, four-word, no reduction. Enable at bit 139.
        let hi = (orig_hi & 0x7bff_ff00) | (((end_va >> 32) as u32) & 0xff);
        Some((end_va as u32, hi, orig_ctrl | 0x800))
    } else {
        None
    }
}

/// Prepare both halves in one call. Reject wrapping or unencodable reports.
pub fn qmd_prepare_slot(
    ver: u16,
    base: u64,
    slot: usize,
    hi: u32,
    ctrl: u32,
) -> Option<(u64, u32, u32, u32)> {
    if base == 0 || base > 0x01ff_ffff_ffe0_0000 || slot >= HW_RING_CAP {
        return None;
    }
    let begin = base + (slot as u64) * HW_SLOT_BYTES;
    let end = begin + HW_END_OFFSET;
    if (ver == 2 || ver == 0x0202 || ver == 0x0302 || ver == 3) && end >= 0x100_0000_0000 {
        return None;
    }
    let (lo, high, control) = qmd_patch_rel(ver, end, hi, ctrl)?;
    Some((begin + 8, lo, high, control))
}

/// Decode a QMD trampoline + completion-semaphore timestamp pair (both non-zero means retired).
pub fn decode_qmd_pair(begin_ts: u64, end_ts: u64) -> Option<(u64, u64)> {
    if begin_ts == 0 || end_ts == 0 {
        return None;
    }
    let stop = if end_ts < begin_ts { begin_ts } else { end_ts };
    Some((begin_ts, stop))
}

/// CUDA uses a unit dimension for an omitted axis.
pub fn qmd_dim(x: u32) -> u32 {
    if x == 0 {
        1
    } else {
        x
    }
}

/// Grid and block layouts for QMD 2/3 (legacy) and 4/5.
pub fn qmd_extract_dims(
    legacy: bool,
    x: u32,
    y: u32,
    z: u32,
    a: u32,
    b: u32,
) -> (u32, u32, u32, u32, u32, u32) {
    let (bx, by, bz) = if legacy {
        (a >> 16, b & 0xffff, b >> 16)
    } else {
        (a & 0xffff, a >> 16, b & 0xff)
    };
    (
        qmd_dim(x),
        qmd_dim(y & 0xffff),
        qmd_dim(z & 0xffff),
        qmd_dim(bx),
        qmd_dim(by),
        qmd_dim(bz),
    )
}

/// Decode the existing Release-0 target GPU VA from raw QMD `(rel_lo, rel_hi)` words.
pub fn qmd_decode_rel_va(qmd_ver: u16, lo: u32, hi: u32) -> u64 {
    if qmd_ver == 0x0005 || qmd_ver == 0x0104 || qmd_ver == 0x0004 {
        (((hi & 0x01ff_ffff) as u64) << 32) | (lo as u64)
    } else if qmd_ver == 0x0003 || qmd_ver == 2 || qmd_ver == 0x0202 || qmd_ver == 0x0302 {
        (((hi & 0xff) as u64) << 32) | (lo as u64)
    } else {
        0
    }
}

/// Check whether Release-0 is already enabled in raw QMD control/header words.
pub fn qmd_rel0_armed(qmd_ver: u16, orig_hi: u32, orig_ctrl: u32) -> bool {
    if qmd_ver == 0x0005 || qmd_ver == 0x0104 || qmd_ver == 0x0004 {
        (orig_ctrl & 0x0001_0000) != 0
    } else if qmd_ver == 0x0003 {
        (orig_hi & 0x0080_0000) != 0
    } else if qmd_ver == 2 || qmd_ver == 0x0202 || qmd_ver == 0x0302 {
        (orig_ctrl & 0x0800) != 0
    } else {
        true
    }
}

/// Check whether `va` lies strictly inside `[ring_base, ring_base + ring_bytes)` without overflow.
pub fn qmd_va_in_ring(va: u64, ring_base: u64, ring_bytes: u64) -> bool {
    ring_base != 0 && ring_bytes != 0 && va >= ring_base && (va - ring_base) < ring_bytes
}

/// Permit patching QMD Release-0 only when it is currently unarmed or already points
/// into this profiler's timestamp ring (never overwriting an external CUDA dependency).
pub fn qmd_can_patch_rel0(
    qmd_ver: u16,
    ring_base: u64,
    ring_bytes: u64,
    orig_lo: u32,
    orig_hi: u32,
    orig_ctrl: u32,
) -> bool {
    if !qmd_rel0_armed(qmd_ver, orig_hi, orig_ctrl) {
        true
    } else {
        qmd_va_in_ring(
            qmd_decode_rel_va(qmd_ver, orig_lo, orig_hi),
            ring_base,
            ring_bytes,
        )
    }
}

/// Auto-calibrate the driver-internal DOM=3 CBID=1 dimension layout against a
/// launch whose exact dimensions are known from the public Driver/Runtime ABI.
/// Returns `1` for CUDA 13 layout (`w5=(gx,gy), w6=(bx,by), w7=(bz,gz)`),
/// `2` for legacy layout (`w5=(gx,gy), w6=(gz,bx), w7=(by,bz)`), or `0` if
/// ambiguous / unmatched.
pub fn dom3_calibrate(w5: u64, w6: u64, w7: u64, grid: [u32; 3], block: [u32; 3]) -> u8 {
    let gx = grid[0];
    let gy = grid[1];
    let gz = grid[2];
    let bx = block[0];
    let by = block[1];
    let bz = block[2];
    let v13 = (w5 as u32) == gx
        && ((w5 >> 32) as u32) == gy
        && ((w7 >> 32) as u32) == gz
        && (w6 as u32) == bx
        && ((w6 >> 32) as u32) == by
        && (w7 as u32) == bz;
    let leg = (w5 as u32) == gx
        && ((w5 >> 32) as u32) == gy
        && (w6 as u32) == gz
        && ((w6 >> 32) as u32) == bx
        && (w7 as u32) == by
        && ((w7 >> 32) as u32) == bz;
    if v13 && !leg {
        1
    } else if leg && !v13 {
        2
    } else {
        0
    }
}

/// Decode `[grid_x, grid_y, grid_z, block_x, block_y, block_z]` from DOM=3 CBID=1
/// words using the calibrated layout (`2` = legacy, otherwise CUDA 13 layout).
/// Never interprets `w8` (a monotonic launch ID on CUDA 13) as shared memory.
pub fn dom3_decode_dims(layout: u8, w5: u64, w6: u64, w7: u64) -> [u32; 6] {
    let gx = w5 as u32;
    let gy = (w5 >> 32) as u32;
    if layout == 2 {
        [
            gx,
            gy,
            w6 as u32,
            (w6 >> 32) as u32,
            w7 as u32,
            (w7 >> 32) as u32,
        ]
    } else {
        [
            gx,
            gy,
            (w7 >> 32) as u32,
            w6 as u32,
            (w6 >> 32) as u32,
            w7 as u32,
        ]
    }
}

/// Allow `qmd_disarm_if_patched` to clear `QmdOrig.active` and decrement live
/// counters only when the entry is still active, hardware restoration succeeded
/// (`err == 0`), and no concurrent patch bumped `seq` during the unlock window.
pub fn qmd_disarm_can_clear(active: bool, seq_before: u32, seq_now: u32, err: i32) -> bool {
    active && err == 0 && seq_before == seq_now
}

/// Bounded wait decision for `etbl_retire_ctx` draining active ring users.
/// Returns `0` when safe to drain and free (`active == 0`), `1` to yield and
/// retry (`elapsed_ns < limit_ns`), or `2` to defer cleanup and quarantine the
/// slot without hanging or causing use-after-free.
pub fn retire_wait_action(active: u32, elapsed_ns: u64, limit_ns: u64) -> u32 {
    if active == 0 {
        0
    } else if elapsed_ns >= limit_ns {
        2
    } else {
        1
    }
}

/// Classify legacy QMD versions (Volta/Turing v2 and Ampere/Ada v3).
pub fn qmd_is_legacy(ver: u16) -> bool {
    ver == 2 || ver == 0x202 || ver == 0x302 || ver == 3
}

/// Whether `ver` is a supported QMD hardware descriptor version (v2, v3, v4, v5).
pub fn qmd_ver_supported(ver: u16) -> bool {
    qmd_is_legacy(ver) || ver == 4 || ver == 0x104 || ver == 5
}

/// Byte offsets `[cb0, grid, block, prog, rel, ctrl]` inside a QMD descriptor for `ver`.
/// Returns `None` for unsupported QMD versions; `ctrl == 0` means no separate control word.
pub fn qmd_layout_offsets(ver: u16) -> Option<[u16; 6]> {
    if ver == 2 || ver == 0x202 || ver == 0x302 {
        Some([0x80, 0x30, 0x48, 0xc0, 0x68, 0x10])
    } else if ver == 3 {
        Some([0x80, 0x30, 0x48, 0xc0, 0x70, 0])
    } else if ver == 5 {
        Some([0xa8, 0x9c, 0x88, 0x80, 0x60, 0x24])
    } else if ver == 4 || ver == 0x104 {
        Some([0xc0, 0x80, 0x90, 0x98, 0x60, 0x28])
    } else {
        None
    }
}

/// Clamp a non-zero dimension into `[1, hi]` (returns `1` for `0`).
pub fn qmd_clamp(v: u32, hi: u32) -> u32 {
    if v == 0 {
        1
    } else if v > hi {
        hi
    } else {
        v
    }
}

/// Clamp extracted QMD grid and block dimensions into legal CUDA launch bounds
/// (`gx <= 2^31 - 1`, `gy, gz <= 65535`, `bx * by * bz <= 1024`, `bz <= 64`).
pub fn qmd_clamp_dims(grid: [u32; 3], block: [u32; 3]) -> ([u32; 3], [u32; 3]) {
    let gx = qmd_clamp(grid[0], 0x7fff_ffff);
    let gy = qmd_clamp(grid[1], 65535);
    let gz = qmd_clamp(grid[2], 65535);
    let bx = qmd_clamp(block[0], 1024);
    let by = qmd_clamp(block[1], 1024 / bx);
    let max_z = 1024 / (bx * by);
    let bz = qmd_clamp(block[2], if max_z < 64 { max_z } else { 64 });
    ([gx, gy, gz], [bx, by, bz])
}

/// Validate that a hardware timestamp ring GPU VA is non-zero, 16-byte aligned,
/// and fits within the 40-bit Release-1 address range on legacy QMD 2/3 (`arch >= 4`).
pub fn qmd_ring_va_valid(arch: u32, gpu_va: u64, ring_bytes: u64) -> bool {
    let limit: u64 = 1u64 << 40;
    arch != 0
        && gpu_va != 0
        && (gpu_va & 15) == 0
        && (arch < 4 || (ring_bytes <= limit && gpu_va <= limit - ring_bytes))
}

/// Validate that a loaded QMD start-timestamp trampoline code VA is non-zero,
/// 16-byte aligned, and fits inside the architecture's QMD program VA width.
pub fn qmd_tramp_va_valid(arch: u32, va: u64) -> bool {
    let limit: u64 = if arch >= 4 { 1u64 << 49 } else { 1u64 << 57 };
    va != 0 && (va & 15) == 0 && va < limit
}

/// Map a QMD trampoline architecture code (`1..=6`) to `(sm_code, e_flags, isa_variant)`.
/// `isa_variant`: `0` = sm100/120, `1` = sm90, `2` = sm80/89, `3` = sm70/75.
pub fn qmd_cubin_params(arch: u32) -> Option<(u16, u32, u8)> {
    match arch {
        1 => Some((0x78, 0x0600_7804, 0)),
        2 => Some((0x64, 0x0600_6404, 0)),
        3 => Some((0x5a, 0x0600_5a04, 1)),
        4 => Some((0x59, 0x0500_5904, 2)),
        5 => Some((0x50, 0x0500_5004, 2)),
        6 => Some((0x46, 0x0500_4604, 3)),
        _ => None,
    }
}

/// Compute a masked hash table slot from a pointer address (`shift_hi < 32`).
pub fn qmd_hash_slot(addr: usize, shift_hi: u32, mask: usize) -> usize {
    if shift_hi >= 32 {
        0
    } else {
        ((addr >> 8) ^ (addr >> shift_hi)) & mask
    }
}

/// Whether a dirty QMD program pointer requires recording an original entry PC.
pub fn qmd_orig_need_record(prog_dirty: bool, orig_pc: u64, tramp_va: u64) -> bool {
    prog_dirty && orig_pc != tramp_va
}

/// Map `(pub_dom, id)` into `(dom_idx, word_idx, bit_mask)` for the 2x16x64 CBID bitsets.
#[allow(clippy::manual_range_contains)]
#[inline]
pub fn etbl_bit_pos(pub_dom: u32, id: u32) -> Option<(usize, usize, u64)> {
    if pub_dom < 1 || pub_dom > 2 || id >= 1024 {
        return None;
    }
    let dom_idx = (pub_dom - 1) as usize;
    let word_idx = (id >> 6) as usize;
    let mask = 1u64 << (id & 63);
    Some((dom_idx, word_idx, mask))
}

/// CUDA 13 internal runtime launch CBID alias mirrored alongside public CBIDs 211/214.
pub fn etbl_cbid_alias(pub_dom: u32, id: u32) -> Option<u32> {
    if pub_dom == 2 && id == 211 {
        Some(505)
    } else if pub_dom == 2 && id == 214 {
        Some(506)
    } else {
        None
    }
}

/// Runtime memcpy CBIDs that require matching driver-level transfer attribution.
pub fn etbl_is_runtime_memcpy(cbid: u32) -> bool {
    cbid == 31 || cbid == 41 || cbid == 215 || cbid == 225
}

/// Driver graph instantiation CBIDs (CUDA 12/13 standard, flags, params).
pub fn etbl_is_graph_inst(cbid: u32) -> bool {
    cbid == 513 || cbid == 578 || cbid == 643 || cbid == 656 || cbid == 657
}

pub const HW_MAX_CTXS: usize = 128;

/// Driver graph-exec update CBIDs (whole-graph and per-node updates).
pub fn etbl_is_graph_update(id: u32) -> bool {
    id == 561
        || id == 696
        || id == 538
        || id == 692
        || id == 562
        || id == 563
        || id == 586
        || id == 714
}

/// Map standalone runtime graph-exec update CBIDs (`domain == 7`) to their
/// canonical driver update CBIDs (`domain == 6`).
pub fn etbl_runtime_graph_update_to_driver(cbid: u32) -> Option<u32> {
    match cbid {
        326 => Some(538),
        333 => Some(563),
        335 => Some(696),
        361 => Some(586),
        447 => Some(714),
        _ => None,
    }
}

/// Whether `(domain, id)` is a per-thread default stream (`_ptsz`) variant.
#[allow(clippy::manual_range_contains)]
pub fn etbl_is_ptsz_api(domain: u32, id: u32) -> bool {
    if domain == 7 {
        runtime_ptsz(id)
    } else {
        (id >= 418 && id <= 442)
            || id == 478
            || id == 515
            || id == 588
            || id == 653
            || id == 777
            || id == 779
            || id == 797
            || id == 799
    }
}

/// Compute the 7-bit fixed export-table domain mask for `etbl_sync_domains`.
pub fn etbl_want_fixed_mask(
    kinds: u64,
    qmd_ready: bool,
    qmd_disarm: bool,
    force_all: bool,
    scope_res: bool,
    scope_sync: bool,
) -> u32 {
    let k_mc = (kinds & ((1u64 << 1) | (1u64 << 22))) != 0;
    let k_ms = (kinds & (1u64 << 2)) != 0;
    let k_kn = (kinds & ((1u64 << 3) | (1u64 << 10))) != 0;
    let need_gpu = k_mc || k_ms || k_kn || force_all;
    let mut mask = 0u32;
    if qmd_ready && (need_gpu || qmd_disarm) {
        mask |= 1u32 << 0;
    }
    if k_mc || k_kn || force_all {
        mask |= 1u32 << 1;
    }
    if qmd_ready && (k_kn || force_all || qmd_disarm) {
        mask |= 1u32 << 2;
    }
    if k_mc || force_all {
        mask |= 1u32 << 3;
    }
    if k_ms || force_all {
        mask |= 1u32 << 4;
    }
    if scope_res {
        mask |= 1u32 << 5;
    }
    if scope_sync {
        mask |= 1u32 << 6;
    }
    mask
}

/// Decode `cuGraphExecUpdateNode` tagged union (`cbid == 714`) type into normalized driver CBID
/// and byte offset from `CUgraphNodeParams` (`None` means unsupported/ignored).
pub fn etbl_update_v2_dispatch(node_type: i32) -> Option<(u32, usize, bool)> {
    match node_type {
        0 => Some((692, 16, false)),
        1 => Some((562, 32, false)),
        2 => Some((563, 16, false)),
        4 => Some((586, 16, true)),
        _ => None,
    }
}

/// Next slot state after retiring or aborting a hardware timestamp ring entry.
pub fn etbl_ring_next_state(advancing: bool) -> u8 {
    if advancing {
        0
    } else {
        3
    }
}
