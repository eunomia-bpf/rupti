//! Lock-free hardware semaphore timestamp ring and export-table normalization.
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
        6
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

/// Map a `(public_domain, cbid)` pair to a synchronization action:
/// 0=none, 1=EventSync, 2=StreamWaitEvent, 3=StreamSync, 4=Context/DeviceSync, 5=EventRecord.
pub fn sync_action(domain: u32, cbid: u32) -> u32 {
    if domain == 2 {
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
    if bank >= 64 || row_slots == 0 || row_slots > 4097 || slot >= row_slots {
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
    } else if qmd_ver == 0x0003 {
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
    if tramp_va == 0 {
        return None;
    }
    if qmd_ver == 0x0005 {
        if (tramp_va & 0xf) != 0 {
            return None;
        }
        let lo = (tramp_va >> 4) as u32;
        let hi = (orig_hi & 0xffe0_0000) | (((tramp_va >> 36) as u32) & 0x001f_ffff);
        Some((lo, hi))
    } else if qmd_ver == 0x0104 || qmd_ver == 0x0004 {
        let lo = tramp_va as u32;
        let hi = (orig_hi & 0xfe00_0000) | (((tramp_va >> 32) as u32) & 0x01ff_ffff);
        Some((lo, hi))
    } else if qmd_ver == 0x0003 {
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
    } else {
        None
    }
}

/// Decode a QMD trampoline + completion-semaphore timestamp pair (both non-zero means retired).
pub fn decode_qmd_pair(begin_ts: u64, end_ts: u64) -> Option<(u64, u64)> {
    if begin_ts == 0 || end_ts == 0 {
        return None;
    }
    let stop = if end_ts < begin_ts { begin_ts } else { end_ts };
    Some((begin_ts, stop))
}
