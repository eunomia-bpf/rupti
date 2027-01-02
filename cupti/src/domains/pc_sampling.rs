use core::cell::UnsafeCell;
use core::ffi::{c_char, c_int, c_void, CStr};
use core::mem::{align_of, offset_of, size_of};
use core::ptr::{addr_of, addr_of_mut, copy_nonoverlapping, null_mut};
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, Ordering};

use rupti::pc::{
    self, PcBucket, Sample, PC_BUCKET_CAP, PC_HW_BUF_DEFAULT, PC_MAX_SESSIONS, PC_MODE_CONTINUOUS,
    PC_OUTPUT_PARSED, PC_PERIOD_DEFAULT, PC_SCRATCH_DEFAULT, PC_SLEEP_DEFAULT, PC_STALL_ALL_MASK,
    PC_STALL_REASON_COUNT,
};

use crate::common::{self, SavedErrno};
use crate::{ffi, fn_from_ptr, registries, state};

const DRAIN_BATCH: usize = 1024;
const DRAIN_ROUNDS: usize = 16;
const EACCES: c_int = 13;
const STALL_STRING_SIZE: usize = 128;

// Official CUPTI PC sampling stall reason names (indices 1..=12 matching
// CUpti_ActivityPCSamplingStallReason and rupti::pc::reason).
static STALL_REASON_NAMES: [&CStr; PC_STALL_REASON_COUNT] = [
    c"smsp__pcsamp_warps_issue_stalled_selected",
    c"smsp__pcsamp_warps_issue_stalled_no_instruction",
    c"smsp__pcsamp_warps_issue_stalled_short_scoreboard",
    c"smsp__pcsamp_warps_issue_stalled_long_scoreboard",
    c"smsp__pcsamp_warps_issue_stalled_tex_throttle",
    c"smsp__pcsamp_warps_issue_stalled_barrier",
    c"smsp__pcsamp_warps_issue_stalled_imc_miss",
    c"smsp__pcsamp_warps_issue_stalled_math_pipe_throttle",
    c"smsp__pcsamp_warps_issue_stalled_drain",
    c"smsp__pcsamp_warps_issue_stalled_not_selected",
    c"smsp__pcsamp_warps_issue_stalled_misc",
    c"smsp__pcsamp_warps_issue_stalled_sleeping",
];

static DEFAULT_FN_NAME: &CStr = c"<gpu_pc>";

#[repr(C, align(8))]
#[derive(Clone, Copy)]
struct PcSamplingStallReason {
    index: u32,
    samples: u32,
}

#[repr(C, align(8))]
#[derive(Clone, Copy)]
struct PcSamplingPcData {
    size: usize,
    cubin_crc: u64,
    pc_offset: u64,
    function_index: u32,
    pad: u32,
    function_name: *mut c_char,
    stall_reason_count: usize,
    stall_reason: *mut PcSamplingStallReason,
    correlation_id: u32,
    tail_pad: u32,
}

#[repr(C, align(8))]
#[derive(Clone, Copy)]
struct PcSamplingData {
    size: usize,
    collect_num_pcs: usize,
    total_samples: u64,
    dropped_samples: u64,
    total_num_pcs: usize,
    remaining_num_pcs: usize,
    range_id: u64,
    p_pc_data: *mut PcSamplingPcData,
    non_usr_kernels_total_samples: u64,
    hardware_buffer_full: u8,
    tail_pad: [u8; 7],
}

#[repr(C)]
#[derive(Clone, Copy)]
struct PcSamplingConfigInfo {
    attribute_type: u32,
    attribute_status: c_int,
    data: [u64; 3],
}

#[repr(C)]
struct PcSamplingCtxParams {
    size: usize,
    p_priv: *mut c_void,
    ctx: *mut c_void,
}

#[repr(C)]
struct PcSamplingConfigParams {
    size: usize,
    p_priv: *mut c_void,
    ctx: *mut c_void,
    num_attributes: usize,
    p_info: *mut PcSamplingConfigInfo,
}

#[repr(C)]
struct PcSamplingGetDataParams {
    size: usize,
    p_priv: *mut c_void,
    ctx: *mut c_void,
    pc_sampling_data: *mut PcSamplingData,
}

#[repr(C)]
struct PcSamplingGetNumStallReasonsParams {
    size: usize,
    p_priv: *mut c_void,
    ctx: *mut c_void,
    num_stall_reasons: *mut usize,
}

#[repr(C)]
struct PcSamplingGetStallReasonsParams {
    size: usize,
    p_priv: *mut c_void,
    ctx: *mut c_void,
    num_stall_reasons: usize,
    stall_reason_index: *mut u32,
    stall_reasons: *mut *mut c_char,
}

#[repr(C)]
struct GetCubinCrcParams {
    size: usize,
    cubin_size: usize,
    cubin: *const c_void,
    cubin_crc: u64,
}

#[repr(C, align(8))]
struct ActivityPcSamplingConfig {
    size: u32,
    sampling_period: u32,
    sampling_period2: u32,
    pad: u32,
}

const _: () = {
    assert!(size_of::<PcSamplingStallReason>() == 8 && align_of::<PcSamplingStallReason>() == 8);
    assert!(offset_of!(PcSamplingStallReason, samples) == 4);
    assert!(size_of::<PcSamplingPcData>() == 64 && align_of::<PcSamplingPcData>() == 8);
    assert!(offset_of!(PcSamplingPcData, cubin_crc) == 8);
    assert!(offset_of!(PcSamplingPcData, pc_offset) == 16);
    assert!(offset_of!(PcSamplingPcData, function_index) == 24);
    assert!(offset_of!(PcSamplingPcData, function_name) == 32);
    assert!(offset_of!(PcSamplingPcData, stall_reason_count) == 40);
    assert!(offset_of!(PcSamplingPcData, stall_reason) == 48);
    assert!(offset_of!(PcSamplingPcData, correlation_id) == 56);
    assert!(size_of::<PcSamplingData>() == 80 && align_of::<PcSamplingData>() == 8);
    assert!(offset_of!(PcSamplingData, collect_num_pcs) == 8);
    assert!(offset_of!(PcSamplingData, total_samples) == 16);
    assert!(offset_of!(PcSamplingData, dropped_samples) == 24);
    assert!(offset_of!(PcSamplingData, total_num_pcs) == 32);
    assert!(offset_of!(PcSamplingData, remaining_num_pcs) == 40);
    assert!(offset_of!(PcSamplingData, range_id) == 48);
    assert!(offset_of!(PcSamplingData, p_pc_data) == 56);
    assert!(offset_of!(PcSamplingData, non_usr_kernels_total_samples) == 64);
    assert!(offset_of!(PcSamplingData, hardware_buffer_full) == 72);
    assert!(size_of::<PcSamplingConfigInfo>() == 32);
    assert!(offset_of!(PcSamplingConfigInfo, attribute_status) == 4);
    assert!(offset_of!(PcSamplingConfigInfo, data) == 8);
    assert!(size_of::<PcSamplingCtxParams>() == 24);
    assert!(size_of::<PcSamplingConfigParams>() == 40);
    assert!(size_of::<PcSamplingGetDataParams>() == 32);
    assert!(size_of::<PcSamplingGetNumStallReasonsParams>() == 32);
    assert!(size_of::<PcSamplingGetStallReasonsParams>() == 48);
    assert!(size_of::<GetCubinCrcParams>() == 32);
    assert!(offset_of!(GetCubinCrcParams, cubin_size) == 8);
    assert!(offset_of!(GetCubinCrcParams, cubin) == 16);
    assert!(offset_of!(GetCubinCrcParams, cubin_crc) == 24);
    assert!(
        size_of::<ActivityPcSamplingConfig>() == 16 && align_of::<ActivityPcSamplingConfig>() == 8
    );
};

type PcOpenFn = unsafe extern "C" fn(u32, usize) -> c_int;
type PcUnitFn = unsafe extern "C" fn(u32) -> c_int;
type PcDrainFn =
    unsafe extern "C" fn(u32, *mut Sample, usize, *mut usize, *mut u64, *mut c_int) -> c_int;
type ComputeCrcFn = unsafe extern "C" fn(*const c_void, usize, *mut u64);

static SYM_PC_OPEN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_PC_START: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_PC_DRAIN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_PC_STOP: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_PC_CLOSE: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static CRC_CALLBACK: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static LEGACY_PC_PERIOD: AtomicU32 = AtomicU32::new(PC_PERIOD_DEFAULT);

#[derive(Clone, Copy)]
struct Backend {
    open: Option<PcOpenFn>,
    start: Option<PcUnitFn>,
    drain: Option<PcDrainFn>,
    stop: Option<PcUnitFn>,
    close: Option<PcUnitFn>,
}

impl Backend {
    const fn empty() -> Self {
        Self {
            open: None,
            start: None,
            drain: None,
            stop: None,
            close: None,
        }
    }
    fn ready(&self) -> bool {
        self.open.is_some()
            && self.start.is_some()
            && self.drain.is_some()
            && self.stop.is_some()
            && self.close.is_some()
    }
}

struct SessionState {
    enabled: bool,
    stream_open: bool,
    started: bool,
    running: bool,
    start_stop: bool,
    hw_overflow: bool,
    ordinal: u32,
    period: u32,
    mode: u32,
    output_fmt: u32,
    sleep_span: u32,
    stall_mask: u32,
    stall_selected_count: usize,
    scratch_size: usize,
    hw_buf_size: usize,
    data_buf: *mut PcSamplingData,
    range_id: u64,
    total_samples: u64,
    dropped_samples: u64,
    unique_pcs: usize,
    drain_cursor: usize,
    hw_pending: bool,
    buckets: *mut PcBucket,
    drain_buf: *mut Sample,
    backend: Backend,
}

impl SessionState {
    const fn empty() -> Self {
        Self {
            enabled: false,
            stream_open: false,
            started: false,
            running: false,
            start_stop: false,
            hw_overflow: false,
            ordinal: 0,
            period: PC_PERIOD_DEFAULT,
            mode: PC_MODE_CONTINUOUS,
            output_fmt: PC_OUTPUT_PARSED,
            sleep_span: PC_SLEEP_DEFAULT,
            stall_mask: PC_STALL_ALL_MASK,
            stall_selected_count: PC_STALL_REASON_COUNT,
            scratch_size: PC_SCRATCH_DEFAULT as usize,
            hw_buf_size: PC_HW_BUF_DEFAULT as usize,
            data_buf: null_mut(),
            range_id: 0,
            total_samples: 0,
            dropped_samples: 0,
            unique_pcs: 0,
            drain_cursor: 0,
            hw_pending: false,
            buckets: null_mut(),
            drain_buf: null_mut(),
            backend: Backend::empty(),
        }
    }
}

struct PcSessionSlot {
    busy: AtomicBool,
    ctx: AtomicPtr<c_void>,
    state: UnsafeCell<SessionState>,
}
unsafe impl Sync for PcSessionSlot {}

impl PcSessionSlot {
    const fn empty() -> Self {
        Self {
            busy: AtomicBool::new(false),
            ctx: AtomicPtr::new(null_mut()),
            state: UnsafeCell::new(SessionState::empty()),
        }
    }
}

static PC_SESSIONS: [PcSessionSlot; PC_MAX_SESSIONS] =
    [const { PcSessionSlot::empty() }; PC_MAX_SESSIONS];

fn load_backend() -> Result<Backend, c_int> {
    let mut b = resolve_backend_syms();
    if b.ready() {
        return Ok(b);
    }
    let lib = ffi::dlopen_local_nodelete(c"librupti.so");
    if lib.is_null() {
        let denied = ffi::access_rw(c"/dev/nvidiactl") != 0
            && unsafe { *common::__errno_location() } == EACCES;
        return Err(if denied { 35 } else { 27 });
    }
    b = resolve_backend_syms();
    unsafe { ffi::dlclose_handle(lib) };
    if b.ready() {
        Ok(b)
    } else {
        Err(27)
    }
}

fn resolve_backend_syms() -> Backend {
    unsafe {
        Backend {
            open: fn_from_ptr(ffi::load_rupti_sym(&SYM_PC_OPEN, c"rupti_pc_stream_open")),
            start: fn_from_ptr(ffi::load_rupti_sym(&SYM_PC_START, c"rupti_pc_stream_start")),
            drain: fn_from_ptr(ffi::load_rupti_sym(&SYM_PC_DRAIN, c"rupti_pc_stream_drain")),
            stop: fn_from_ptr(ffi::load_rupti_sym(&SYM_PC_STOP, c"rupti_pc_stream_stop")),
            close: fn_from_ptr(ffi::load_rupti_sym(&SYM_PC_CLOSE, c"rupti_pc_stream_close")),
        }
    }
}

fn resolve_ctx_key(ctx: *mut c_void) -> *mut c_void {
    if !ctx.is_null() {
        return ctx;
    }
    let cur = crate::loader::current_context();
    if !cur.is_null() {
        cur
    } else {
        core::ptr::dangling_mut::<c_void>()
    }
}

fn resolve_ordinal(ctx: *mut c_void) -> u32 {
    let mut dev = 0u32;
    if !ctx.is_null() && (ctx as usize) > 1 && registries::context_device(ctx, &mut dev, false) {
        return dev;
    }
    0
}

fn claim_existing(ctx_key: *mut c_void) -> Result<&'static PcSessionSlot, c_int> {
    for slot in &PC_SESSIONS {
        if slot.ctx.load(Ordering::Acquire) == ctx_key {
            if slot.busy.swap(true, Ordering::AcqRel) {
                return Err(12);
            }
            if slot.ctx.load(Ordering::Acquire) != ctx_key {
                slot.busy.store(false, Ordering::Release);
                return Err(7);
            }
            return Ok(slot);
        }
    }
    Err(7)
}

/// Bounded table-level lock serializing `claim_new` lookup + slot claim.
/// The 1024-spin bound makes contention fail with `Err(12)` instead of
/// blocking forever; the lock is released immediately after the slot is
/// claimed, so no I/O ever runs under it.
static PC_TABLE_LOCK: AtomicBool = AtomicBool::new(false);

struct TableLockGuard;
impl Drop for TableLockGuard {
    fn drop(&mut self) {
        PC_TABLE_LOCK.store(false, Ordering::Release);
    }
}

fn acquire_table_lock() -> Option<TableLockGuard> {
    for _ in 0..1024 {
        if PC_TABLE_LOCK
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_ok()
        {
            return Some(TableLockGuard);
        }
        core::hint::spin_loop();
    }
    None
}

fn claim_new(ctx_key: *mut c_void) -> Result<&'static PcSessionSlot, c_int> {
    // Hold the table lock across the duplicate check and the slot claim
    // so two concurrent enables cannot both pass the checks and claim
    // the same (or a duplicate-context) slot.
    let Some(_guard) = acquire_table_lock() else {
        return Err(12);
    };
    let mut empty: Option<&'static PcSessionSlot> = None;
    for slot in &PC_SESSIONS {
        let cur = slot.ctx.load(Ordering::Acquire);
        if cur == ctx_key {
            return Err(7);
        }
        if cur.is_null() && empty.is_none() {
            empty = Some(slot);
        }
    }
    let Some(slot) = empty else {
        return Err(12);
    };
    if slot.busy.swap(true, Ordering::AcqRel) {
        return Err(12);
    }
    if !slot.ctx.load(Ordering::Acquire).is_null() {
        slot.busy.store(false, Ordering::Release);
        return Err(12);
    }
    // Publish the context and release the table lock before any I/O:
    // `slot.busy` alone serializes this slot from here on.
    slot.ctx.store(ctx_key, Ordering::Release);
    drop(_guard);
    Ok(slot)
}

/// Clear only the collected PC buckets and pagination state (used when
/// the stall-reason mask changes, so no stale stall reasons survive).
/// Also clears `hw_pending`; `fill_sampling_data` captures it before
/// resetting and restores it so the next `GetData` drains the tail.
unsafe fn reset_collection(s: &mut SessionState) {
    if !s.buckets.is_null() {
        unsafe {
            core::ptr::write_bytes(s.buckets, 0, PC_BUCKET_CAP);
        }
    }
    s.unique_pcs = 0;
    s.drain_cursor = 0;
    s.hw_pending = false;
}

unsafe fn reset_buckets(s: &mut SessionState) {
    unsafe { reset_collection(s) };
    s.total_samples = 0;
    s.dropped_samples = 0;
    s.hw_overflow = false;
}

unsafe fn free_session_mem(s: &mut SessionState) {
    if !s.buckets.is_null() {
        unsafe {
            ffi::munmap_anon(s.buckets.cast(), PC_BUCKET_CAP * size_of::<PcBucket>());
        }
        s.buckets = null_mut();
    }
    if !s.drain_buf.is_null() {
        unsafe {
            ffi::munmap_anon(s.drain_buf.cast(), DRAIN_BATCH * size_of::<Sample>());
        }
        s.drain_buf = null_mut();
    }
}

unsafe fn drain_hw_into_buckets(s: &mut SessionState) -> c_int {
    let Some(drain_fn) = s.backend.drain else {
        return 27;
    };
    if s.buckets.is_null() || s.drain_buf.is_null() || !s.stream_open {
        return 0;
    }
    let buckets = unsafe { core::slice::from_raw_parts_mut(s.buckets, PC_BUCKET_CAP) };
    let mut round = 0usize;
    let mut last_full = false;
    while round < DRAIN_ROUNDS {
        let mut count = 0usize;
        let mut dropped = 0u64;
        let mut ov: c_int = 0;
        let rc = unsafe {
            drain_fn(
                s.ordinal,
                s.drain_buf,
                DRAIN_BATCH,
                &mut count,
                &mut dropped,
                &mut ov,
            )
        };
        if rc != 0 {
            return pc::pc_status_from_errno(rc);
        }
        s.dropped_samples = s.dropped_samples.saturating_add(dropped);
        if ov != 0 {
            s.hw_overflow = true;
            s.hw_pending = false;
            break;
        }
        let n = count.min(DRAIN_BATCH);
        last_full = n == DRAIN_BATCH;
        for i in 0..n {
            let sample = unsafe { s.drain_buf.add(i).read() };
            s.total_samples = s.total_samples.saturating_add(1);
            if pc::pc_bucket_record(buckets, sample.pc, sample.reason, s.stall_mask)
                == pc::PC_RECORD_DROPPED
            {
                s.dropped_samples = s.dropped_samples.saturating_add(1);
            }
        }
        if !last_full {
            break;
        }
        round += 1;
    }
    // `unique_pcs` is derived: count occupied buckets once per drain
    // instead of tracking allocation vs update during recording.
    s.unique_pcs = buckets.iter().filter(|b| b.pc != 0).count();
    // A full final batch at the round cap means the ring may still hold
    // unread bytes; the next GetData must drain again instead of
    // silently dropping them.
    s.hw_pending = last_full && round >= DRAIN_ROUNDS;
    0
}

unsafe fn write_pc_bucket(
    dst: *mut PcSamplingPcData,
    bucket: &PcBucket,
    stall_cap: usize,
    stall_mask: u32,
) {
    let mut written = 0usize;
    let sr_ptr = unsafe { addr_of!((*dst).stall_reason).read() };
    if !sr_ptr.is_null() && common::valid(sr_ptr, stall_cap) {
        for r in 0..PC_STALL_REASON_COUNT {
            let cnt = bucket.stalls[r];
            if cnt != 0 && written < stall_cap && (stall_mask >> r) & 1 != 0 {
                unsafe {
                    sr_ptr.add(written).write(PcSamplingStallReason {
                        index: (r + 1) as u32,
                        samples: cnt,
                    });
                }
                written += 1;
            }
        }
    }
    unsafe {
        addr_of_mut!((*dst).cubin_crc).write(bucket.cubin_crc);
        addr_of_mut!((*dst).pc_offset).write(bucket.pc);
        addr_of_mut!((*dst).function_index).write(bucket.func_idx);
        addr_of_mut!((*dst).pad).write(0);
        addr_of_mut!((*dst).function_name).write(DEFAULT_FN_NAME.as_ptr().cast_mut());
        addr_of_mut!((*dst).stall_reason_count).write(written);
        addr_of_mut!((*dst).correlation_id).write(0);
    }
}

unsafe fn fill_sampling_data(s: &mut SessionState, out: *mut PcSamplingData) -> c_int {
    if !common::valid(out, 1) {
        return 1;
    }
    let sz = unsafe { addr_of!((*out).size).read() };
    if sz < 73 {
        return 1;
    }
    let collect_cap = unsafe { addr_of!((*out).collect_num_pcs).read() };
    let pc_arr = unsafe { addr_of!((*out).p_pc_data).read() };
    if collect_cap > 0 && !common::valid(pc_arr, collect_cap) {
        return 1;
    }
    if s.hw_overflow {
        unsafe {
            addr_of_mut!((*out).total_samples).write(s.total_samples);
            addr_of_mut!((*out).dropped_samples).write(s.dropped_samples);
            addr_of_mut!((*out).total_num_pcs).write(0);
            addr_of_mut!((*out).remaining_num_pcs).write(0);
            addr_of_mut!((*out).range_id).write(s.range_id);
            addr_of_mut!((*out).non_usr_kernels_total_samples).write(0);
            addr_of_mut!((*out).hardware_buffer_full).write(1);
        }
        unsafe { reset_buckets(s) };
        return 8;
    }
    let (emit, _planned_remaining) = pc::pc_drain_plan(s.unique_pcs, s.drain_cursor, collect_cap);
    // CUPTI pagination semantics: `total_num_pcs` is the number of PC
    // records populated in `p_pc_data` by THIS call (`emitted`, never
    // more than `collect_cap`), and `remaining_num_pcs` is what follows
    // this page. Clients loop over `0..total_num_pcs`, so reporting a
    // session total here would make them read past `p_pc_data`.
    let total_unique = s.unique_pcs;
    // Capture before any reset: if the hardware ring still holds an
    // unread batch, the caller must see a non-zero `remaining`
    // (synthetic 1 below) and call `GetData` again. The reset at
    // the end of this function clears `hw_pending`; it is restored
    // afterwards so that re-entry (cursor back at 0) drains the tail.
    let more_hw = s.hw_pending;
    let mut emitted = 0usize;
    let mut seen = 0usize;
    if !s.buckets.is_null() && emit > 0 {
        let buckets = unsafe { core::slice::from_raw_parts(s.buckets, PC_BUCKET_CAP) };
        for b in buckets {
            if b.pc == 0 {
                continue;
            }
            if seen >= s.drain_cursor && emitted < emit {
                unsafe {
                    write_pc_bucket(pc_arr.add(emitted), b, s.stall_selected_count, s.stall_mask);
                }
                emitted += 1;
            }
            seen += 1;
            if emitted >= emit {
                break;
            }
        }
    }
    s.drain_cursor = s.drain_cursor.saturating_add(emitted);
    let remaining = total_unique.saturating_sub(s.drain_cursor);
    // All bucketed PCs emitted but the hardware ring may still hold
    // unread samples: report a synthetic remaining of 1 so a client
    // looping on `remaining_num_pcs > 0` drains the tail instead of
    // silently losing it.
    let reported_remaining = if remaining == 0 && more_hw {
        1
    } else {
        remaining
    };
    unsafe {
        addr_of_mut!((*out).total_samples).write(s.total_samples);
        addr_of_mut!((*out).dropped_samples).write(s.dropped_samples);
        addr_of_mut!((*out).total_num_pcs).write(emitted);
        addr_of_mut!((*out).remaining_num_pcs).write(reported_remaining);
        addr_of_mut!((*out).range_id).write(s.range_id);
        addr_of_mut!((*out).non_usr_kernels_total_samples).write(0);
        addr_of_mut!((*out).hardware_buffer_full).write(0);
    }
    if remaining == 0 {
        unsafe { reset_buckets(s) };
        // `reset_buckets` clears `hw_pending`; restore it so the
        // next `GetData` (cursor back at 0) drains the next batch.
        s.hw_pending = more_hw;
    }
    0
}

unsafe fn check_hdr(p: *const c_void, align: usize, full: usize, min: usize) -> bool {
    if ffi::in_fork_child() || !rupti::ring::valid_span(p as usize, align, full, 1) {
        return false;
    }
    let sz = unsafe { p.cast::<usize>().read() };
    let priv_ptr = unsafe { p.cast::<u8>().add(8).cast::<*mut c_void>().read() };
    sz >= min && priv_ptr.is_null()
}

unsafe fn read_attr_u32(info: *const PcSamplingConfigInfo) -> u32 {
    unsafe { addr_of!((*info).data).cast::<u32>().read() }
}

unsafe fn write_attr_u32(info: *mut PcSamplingConfigInfo, v: u32) {
    unsafe { addr_of_mut!((*info).data).cast::<u32>().write(v) };
}

/// Validate one attribute against a scratch copy of the session state
/// only; no field of `s` is touched, so a later invalid attribute in
/// the same batch rolls back the whole `SetConfig`.
unsafe fn validate_one_attr(_s: &SessionState, info: *mut PcSamplingConfigInfo) -> c_int {
    let ty = unsafe { addr_of!((*info).attribute_type).read() };
    let (val, ptr_ok) = match ty {
        1 | 5 | 6 | 7 | 9 => (unsafe { read_attr_u32(info) } as u64, true),
        2 => {
            let cnt = unsafe { addr_of!((*info).data).cast::<usize>().read() };
            let ptr = unsafe { addr_of!((*info).data).cast::<usize>().add(1).read() };
            (cnt as u64, ptr != 0)
        }
        3 | 4 => (
            unsafe { addr_of!((*info).data).cast::<usize>().read() } as u64,
            true,
        ),
        8 => {
            let ptr = unsafe { addr_of!((*info).data).cast::<usize>().read() };
            (0, ptr != 0)
        }
        _ => (0, false),
    };
    let rc = pc::pc_validate_attr_set(ty, val, ptr_ok);
    if rc != 0 {
        return rc;
    }
    // Deep-check attr 2's index list and attr 8's buffer without
    // committing: mirror the checks `commit_one_attr` performs.
    match ty {
        2 => {
            let cnt = val as usize;
            let ptr = unsafe { addr_of!((*info).data).cast::<*const u32>().add(1).read() };
            if cnt > 64 || !common::valid(ptr, cnt) {
                return 1;
            }
            let slice = unsafe { core::slice::from_raw_parts(ptr, cnt) };
            if pc::pc_build_stall_mask(slice).is_none() {
                return 1;
            }
        }
        8 => {
            let buf = unsafe { addr_of!((*info).data).cast::<*mut PcSamplingData>().read() };
            if !common::valid(buf, 1) {
                return 1;
            }
        }
        _ => {}
    }
    0
}

unsafe fn query_one_attr(s: &SessionState, info: *mut PcSamplingConfigInfo) -> c_int {
    let ty = unsafe { addr_of!((*info).attribute_type).read() };
    let rc = pc::pc_validate_attr_get(ty);
    if rc == 0 {
        unsafe {
            match ty {
                1 => write_attr_u32(info, s.period),
                3 => addr_of_mut!((*info).data)
                    .cast::<usize>()
                    .write(s.scratch_size),
                4 => addr_of_mut!((*info).data)
                    .cast::<usize>()
                    .write(s.hw_buf_size),
                5 => write_attr_u32(info, s.mode),
                6 => write_attr_u32(info, u32::from(s.start_stop)),
                9 => write_attr_u32(info, s.sleep_span),
                _ => {}
            }
        }
    }
    unsafe { addr_of_mut!((*info).attribute_status).write(rc) };
    rc
}

unsafe fn ensure_stream_open(s: &mut SessionState) -> c_int {
    if s.stream_open {
        return 0;
    }
    let Some(open_fn) = s.backend.open else {
        return 27;
    };
    let rc = unsafe { open_fn(s.ordinal, s.hw_buf_size) };
    if rc != 0 {
        return pc::pc_status_from_errno(rc);
    }
    s.stream_open = true;
    0
}

unsafe fn ensure_continuous_started(s: &mut SessionState) -> c_int {
    if s.start_stop || s.started {
        return 0;
    }
    let orc = unsafe { ensure_stream_open(s) };
    if orc != 0 {
        return orc;
    }
    let Some(start_fn) = s.backend.start else {
        return 27;
    };
    let rc = unsafe { start_fn(s.ordinal) };
    if rc != 0 {
        return pc::pc_status_from_errno(rc);
    }
    s.started = true;
    s.running = true;
    0
}

unsafe fn teardown_slot_locked(slot: &PcSessionSlot, flush_user_buf: bool) -> c_int {
    let s = unsafe { &mut *slot.state.get() };
    let mut rc = 0;
    if s.enabled {
        if s.running {
            if let Some(stop_fn) = s.backend.stop {
                let st = unsafe { stop_fn(s.ordinal) };
                if st != 0 && rc == 0 {
                    rc = pc::pc_status_from_errno(st);
                }
            }
            s.running = false;
        }
        if s.stream_open {
            if flush_user_buf && !s.data_buf.is_null() {
                // Never drain into an open-addressed hash table while
                // pagination is mid-flight: new inserts would shift
                // bucket positions and skip/duplicate PCs.
                if s.drain_cursor == 0 {
                    let _ = unsafe { drain_hw_into_buckets(s) };
                }
                let _ = unsafe { fill_sampling_data(s, s.data_buf) };
            }
            if let Some(close_fn) = s.backend.close {
                let cl = unsafe { close_fn(s.ordinal) };
                if cl != 0 && rc == 0 {
                    rc = pc::pc_status_from_errno(cl);
                }
            }
            s.stream_open = false;
        }
        unsafe { free_session_mem(s) };
        *s = SessionState::empty();
        slot.ctx.store(null_mut(), Ordering::Release);
    }
    rc
}

pub(crate) fn pc_sampling_cleanup() -> c_int {
    if ffi::in_fork_child() {
        // Inherited sessions belong to the parent: never stop or close
        // their backend streams from the child.
        return 0;
    }
    let mut rc = 0;
    for slot in &PC_SESSIONS {
        if slot.ctx.load(Ordering::Acquire).is_null() {
            continue;
        }
        if slot.busy.swap(true, Ordering::AcqRel) {
            if rc == 0 {
                rc = 12;
            }
            continue;
        }
        // Never write into a caller-registered samplingDataBuffer here:
        // the caller may already have freed it before cuptiFinalize.
        let status = unsafe { teardown_slot_locked(slot, false) };
        slot.busy.store(false, Ordering::Release);
        if rc == 0 {
            rc = status;
        }
    }
    CRC_CALLBACK.store(null_mut(), Ordering::Release);
    LEGACY_PC_PERIOD.store(PC_PERIOD_DEFAULT, Ordering::Release);
    rc
}

#[no_mangle]
unsafe extern "C" fn rs_pc_enable(p: *mut PcSamplingCtxParams) -> c_int {
    if !unsafe { check_hdr(p.cast(), align_of::<PcSamplingCtxParams>(), 24, 24) } {
        return state::set_last_error(1);
    }
    if !ffi::begin() {
        return state::set_last_error(12);
    }
    let _saved = SavedErrno::new();
    let ctx_raw = unsafe { addr_of!((*p).ctx).read() };
    let ctx_key = resolve_ctx_key(ctx_raw);
    // Load the backend FIRST: a failure must return before any slot
    // is claimed, so no slot's `busy` flag can leak.
    let backend = match load_backend() {
        Ok(b) => b,
        Err(e) => {
            unsafe { ffi::finish() };
            return state::set_last_error(e);
        }
    };
    let rc = match claim_new(ctx_key) {
        Err(e) => e,
        Ok(slot) => {
            let s = unsafe { &mut *slot.state.get() };
            let r = pc::pc_lifecycle_op(0, s.enabled, s.start_stop, s.running);
            let res = if r != 0 {
                r
            } else {
                let buckets: *mut PcBucket =
                    ffi::mmap_anon(PC_BUCKET_CAP * size_of::<PcBucket>()).cast();
                let drain_buf: *mut Sample =
                    ffi::mmap_anon(DRAIN_BATCH * size_of::<Sample>()).cast();
                if buckets.is_null() || drain_buf.is_null() {
                    s.buckets = buckets;
                    s.drain_buf = drain_buf;
                    unsafe { free_session_mem(s) };
                    8
                } else {
                    *s = SessionState::empty();
                    s.enabled = true;
                    s.ordinal = resolve_ordinal(ctx_key);
                    s.buckets = buckets;
                    s.drain_buf = drain_buf;
                    s.backend = backend;
                    let orc = unsafe { ensure_stream_open(s) };
                    if orc != 0 {
                        unsafe { free_session_mem(s) };
                        *s = SessionState::empty();
                        slot.ctx.store(null_mut(), Ordering::Release);
                        orc
                    } else {
                        0
                    }
                }
            };
            if res != 0 {
                slot.ctx.store(null_mut(), Ordering::Release);
            }
            slot.busy.store(false, Ordering::Release);
            res
        }
    };
    unsafe { ffi::finish() };
    state::set_last_error(rc)
}
export_cupti!(cuptiPCSamplingEnable => rs_pc_enable);

#[no_mangle]
unsafe extern "C" fn rs_pc_disable(p: *mut PcSamplingCtxParams) -> c_int {
    if !unsafe { check_hdr(p.cast(), align_of::<PcSamplingCtxParams>(), 24, 24) } {
        return state::set_last_error(1);
    }
    if !ffi::begin() {
        return state::set_last_error(12);
    }
    let _saved = SavedErrno::new();
    let ctx_key = resolve_ctx_key(unsafe { addr_of!((*p).ctx).read() });
    let rc = match claim_existing(ctx_key) {
        Err(e) => e,
        Ok(slot) => {
            let res = unsafe { teardown_slot_locked(slot, true) };
            slot.busy.store(false, Ordering::Release);
            res
        }
    };
    unsafe { ffi::finish() };
    state::set_last_error(rc)
}
export_cupti!(cuptiPCSamplingDisable => rs_pc_disable);

struct SetConfigCandidates {
    period: u32,
    mode: u32,
    start_stop: bool,
    output_fmt: u32,
    sleep_span: u32,
    scratch_size: usize,
    hw_buf_size: usize,
    stall_mask: Option<u32>,
    data_buf: Option<*mut PcSamplingData>,
}

/// Validate EVERY attribute into local candidates, writing each
/// attribute's `attribute_status`. Returns 0 only when all
/// attributes validate; the first failing attribute's error is
/// returned and no state is touched.
unsafe fn stage_set_config(
    s: &SessionState,
    arr: *mut PcSamplingConfigInfo,
    num: usize,
) -> (c_int, SetConfigCandidates) {
    let mut cand = SetConfigCandidates {
        period: s.period,
        mode: s.mode,
        start_stop: s.start_stop,
        output_fmt: s.output_fmt,
        sleep_span: s.sleep_span,
        scratch_size: s.scratch_size,
        hw_buf_size: s.hw_buf_size,
        stall_mask: None,
        data_buf: None,
    };
    for i in 0..num {
        let info = unsafe { arr.add(i) };
        let vr = unsafe { validate_one_attr(s, info) };
        unsafe { addr_of_mut!((*info).attribute_status).write(vr as c_int) };
        if vr != 0 {
            return (vr, cand);
        }
        let ty = unsafe { addr_of!((*info).attribute_type).read() };
        let val = match ty {
            1 | 5 | 6 | 7 | 9 => (unsafe { read_attr_u32(info) }) as u64,
            2..=4 => (unsafe { addr_of!((*info).data).cast::<usize>().read() }) as u64,
            8 => 0,
            _ => return (1, cand),
        };
        match ty {
            1 => cand.period = val as u32,
            2 => {
                let ptr = unsafe { addr_of!((*info).data).cast::<*const u32>().add(1).read() };
                let slice = unsafe { core::slice::from_raw_parts(ptr, val as usize) };
                cand.stall_mask = pc::pc_build_stall_mask(slice);
            }
            3 => cand.scratch_size = val as usize,
            4 => cand.hw_buf_size = val as usize,
            5 => cand.mode = val as u32,
            6 => cand.start_stop = val != 0,
            7 => cand.output_fmt = val as u32,
            8 => {
                cand.data_buf =
                    Some(unsafe { addr_of!((*info).data).cast::<*mut PcSamplingData>().read() });
            }
            9 => cand.sleep_span = val as u32,
            _ => return (1, cand),
        }
    }
    (0, cand)
}

/// Commit fully validated candidates: stop a continuous stream,
/// apply the fields, reopen the hardware buffer if its size changed,
/// then restart continuous collection.
unsafe fn commit_set_config(s: &mut SessionState, cand: SetConfigCandidates) -> c_int {
    if s.running && !s.start_stop {
        if let Some(stop_fn) = s.backend.stop {
            let _ = unsafe { stop_fn(s.ordinal) };
        }
        s.running = false;
        s.started = false;
    }
    let prev_hw = s.hw_buf_size;
    s.period = cand.period;
    s.mode = cand.mode;
    s.start_stop = cand.start_stop;
    s.output_fmt = cand.output_fmt;
    s.sleep_span = cand.sleep_span;
    s.scratch_size = cand.scratch_size;
    s.hw_buf_size = cand.hw_buf_size;
    if let Some(mask) = cand.stall_mask {
        s.stall_mask = mask;
        s.stall_selected_count = (mask.count_ones() as usize).min(PC_STALL_REASON_COUNT);
        // Changing the stall mask invalidates previously collected
        // counts; clear the totals together with the buckets so
        // they stay coherent with the cleared table.
        unsafe { reset_buckets(s) };
    }
    if let Some(buf) = cand.data_buf {
        s.data_buf = buf;
    }
    let mut res = 0;
    if s.hw_buf_size != prev_hw && s.stream_open {
        if let Some(close_fn) = s.backend.close {
            let _ = unsafe { close_fn(s.ordinal) };
            s.stream_open = false;
        }
        res = unsafe { ensure_stream_open(s) };
    }
    if res == 0 && !s.start_stop {
        res = unsafe { ensure_continuous_started(s) };
    }
    res
}

#[no_mangle]
unsafe extern "C" fn rs_pc_set_config(p: *mut PcSamplingConfigParams) -> c_int {
    if !unsafe { check_hdr(p.cast(), align_of::<PcSamplingConfigParams>(), 40, 40) } {
        return state::set_last_error(1);
    }
    let num = unsafe { addr_of!((*p).num_attributes).read() };
    let arr = unsafe { addr_of!((*p).p_info).read() };
    if num == 0 || !common::valid(arr, num) {
        return state::set_last_error(1);
    }
    if !ffi::begin() {
        return state::set_last_error(12);
    }
    let _saved = SavedErrno::new();
    let ctx_key = resolve_ctx_key(unsafe { addr_of!((*p).ctx).read() });
    let rc = match claim_existing(ctx_key) {
        Err(e) => e,
        Ok(slot) => {
            let s = unsafe { &mut *slot.state.get() };
            let mut res = pc::pc_lifecycle_op(2, s.enabled, s.start_stop, s.running);
            if res == 0 {
                // Atomic SetConfig: validate every attribute into
                // local candidates first; commit only if all pass.
                let (stage_rc, cand) = unsafe { stage_set_config(s, arr, num) };
                res = if stage_rc == 0 {
                    unsafe { commit_set_config(s, cand) }
                } else {
                    stage_rc
                };
            }
            slot.busy.store(false, Ordering::Release);
            res
        }
    };
    unsafe { ffi::finish() };
    state::set_last_error(rc)
}
export_cupti!(cuptiPCSamplingSetConfigurationAttribute => rs_pc_set_config);

#[no_mangle]
unsafe extern "C" fn rs_pc_get_config(p: *mut PcSamplingConfigParams) -> c_int {
    if !unsafe { check_hdr(p.cast(), align_of::<PcSamplingConfigParams>(), 40, 40) } {
        return state::set_last_error(1);
    }
    let num = unsafe { addr_of!((*p).num_attributes).read() };
    let arr = unsafe { addr_of!((*p).p_info).read() };
    if num == 0 || !common::valid(arr, num) {
        return state::set_last_error(1);
    }
    if !ffi::begin() {
        return state::set_last_error(12);
    }
    let _saved = SavedErrno::new();
    let ctx_key = resolve_ctx_key(unsafe { addr_of!((*p).ctx).read() });
    let rc = match claim_existing(ctx_key) {
        Err(e) => e,
        Ok(slot) => {
            let s = unsafe { &*slot.state.get() };
            let mut res = pc::pc_lifecycle_op(3, s.enabled, s.start_stop, s.running);
            if res == 0 {
                for i in 0..num {
                    let qr = unsafe { query_one_attr(s, arr.add(i)) };
                    if qr != 0 && res == 0 {
                        res = qr;
                    }
                }
            }
            slot.busy.store(false, Ordering::Release);
            res
        }
    };
    unsafe { ffi::finish() };
    state::set_last_error(rc)
}
export_cupti!(cuptiPCSamplingGetConfigurationAttribute => rs_pc_get_config);

#[no_mangle]
unsafe extern "C" fn rs_pc_start(p: *mut PcSamplingCtxParams) -> c_int {
    if !unsafe { check_hdr(p.cast(), align_of::<PcSamplingCtxParams>(), 24, 24) } {
        return state::set_last_error(1);
    }
    if !ffi::begin() {
        return state::set_last_error(12);
    }
    let _saved = SavedErrno::new();
    let ctx_key = resolve_ctx_key(unsafe { addr_of!((*p).ctx).read() });
    let rc = match claim_existing(ctx_key) {
        Err(e) => e,
        Ok(slot) => {
            let s = unsafe { &mut *slot.state.get() };
            let mut res = pc::pc_lifecycle_op(4, s.enabled, s.start_stop, s.running);
            if res == 0 {
                res = unsafe { ensure_stream_open(s) };
            }
            if res == 0 {
                unsafe { reset_buckets(s) };
                if let Some(start_fn) = s.backend.start {
                    let st = unsafe { start_fn(s.ordinal) };
                    res = pc::pc_status_from_errno(st);
                    if res == 0 {
                        s.range_id = s.range_id.wrapping_add(1);
                        s.started = true;
                        s.running = true;
                    }
                } else {
                    res = 27;
                }
            }
            slot.busy.store(false, Ordering::Release);
            res
        }
    };
    unsafe { ffi::finish() };
    state::set_last_error(rc)
}
export_cupti!(cuptiPCSamplingStart => rs_pc_start);

#[no_mangle]
unsafe extern "C" fn rs_pc_stop(p: *mut PcSamplingCtxParams) -> c_int {
    if !unsafe { check_hdr(p.cast(), align_of::<PcSamplingCtxParams>(), 24, 24) } {
        return state::set_last_error(1);
    }
    if !ffi::begin() {
        return state::set_last_error(12);
    }
    let _saved = SavedErrno::new();
    let ctx_key = resolve_ctx_key(unsafe { addr_of!((*p).ctx).read() });
    let rc = match claim_existing(ctx_key) {
        Err(e) => e,
        Ok(slot) => {
            let s = unsafe { &mut *slot.state.get() };
            let mut res = pc::pc_lifecycle_op(5, s.enabled, s.start_stop, s.running);
            if res == 0 {
                if let Some(stop_fn) = s.backend.stop {
                    let st = unsafe { stop_fn(s.ordinal) };
                    res = pc::pc_status_from_errno(st);
                } else {
                    res = 27;
                }
                if res == 0 {
                    s.running = false;
                    // Never drain into an open-addressed hash table
                    // while pagination is mid-flight: new inserts
                    // would shift bucket positions and skip or
                    // duplicate PCs (same guard as GetData).
                    if s.drain_cursor == 0 {
                        res = unsafe { drain_hw_into_buckets(s) };
                    }
                }
            }
            slot.busy.store(false, Ordering::Release);
            res
        }
    };
    unsafe { ffi::finish() };
    state::set_last_error(rc)
}
export_cupti!(cuptiPCSamplingStop => rs_pc_stop);

#[no_mangle]
unsafe extern "C" fn rs_pc_get_data(p: *mut PcSamplingGetDataParams) -> c_int {
    if !unsafe { check_hdr(p.cast(), align_of::<PcSamplingGetDataParams>(), 32, 32) } {
        return state::set_last_error(1);
    }
    let out = unsafe { addr_of!((*p).pc_sampling_data).read() };
    // Validate the output struct fully BEFORE any draining: a bad
    // `size`, `collectNumPcs` or `pPcData` must not consume hardware
    // samples that a later, valid GetData would need.
    if out.is_null() || !common::valid(out, 1) || unsafe { addr_of!((*out).size).read() } < 73 {
        return state::set_last_error(1);
    }
    let collect_cap = unsafe { addr_of!((*out).collect_num_pcs).read() };
    let pc_arr = unsafe { addr_of!((*out).p_pc_data).read() };
    if collect_cap > 0 && !common::valid(pc_arr, collect_cap) {
        return state::set_last_error(1);
    }
    if !ffi::begin() {
        return state::set_last_error(12);
    }
    let _saved = SavedErrno::new();
    let ctx_key = resolve_ctx_key(unsafe { addr_of!((*p).ctx).read() });
    let rc = match claim_existing(ctx_key) {
        Err(e) => e,
        Ok(slot) => {
            let s = unsafe { &mut *slot.state.get() };
            let mut res = pc::pc_lifecycle_op(6, s.enabled, s.start_stop, s.running);
            if res == 0 && !s.start_stop {
                res = unsafe { ensure_continuous_started(s) };
            }
            // Only drain when pagination is not mid-flight: draining
            // into an open-addressed hash table while `drain_cursor
            // > 0` shifts bucket positions, silently skipping new PCs
            // below the cursor and re-emitting ones already emitted.
            if res == 0 && s.drain_cursor == 0 {
                res = unsafe { drain_hw_into_buckets(s) };
            }
            if res == 0 {
                res = unsafe { fill_sampling_data(s, out) };
            }
            slot.busy.store(false, Ordering::Release);
            res
        }
    };
    unsafe { ffi::finish() };
    state::set_last_error(rc)
}
export_cupti!(cuptiPCSamplingGetData => rs_pc_get_data);

#[no_mangle]
unsafe extern "C" fn rs_pc_get_num_stalls(p: *mut PcSamplingGetNumStallReasonsParams) -> c_int {
    if !unsafe {
        check_hdr(
            p.cast(),
            align_of::<PcSamplingGetNumStallReasonsParams>(),
            32,
            32,
        )
    } {
        return state::set_last_error(1);
    }
    let out = unsafe { addr_of!((*p).num_stall_reasons).read() };
    if !common::valid(out, 1) {
        return state::set_last_error(1);
    }
    unsafe { out.write(PC_STALL_REASON_COUNT) };
    state::set_last_error(0)
}
export_cupti!(cuptiPCSamplingGetNumStallReasons => rs_pc_get_num_stalls);

#[no_mangle]
unsafe extern "C" fn rs_pc_get_stalls(p: *mut PcSamplingGetStallReasonsParams) -> c_int {
    if !unsafe {
        check_hdr(
            p.cast(),
            align_of::<PcSamplingGetStallReasonsParams>(),
            48,
            48,
        )
    } {
        return state::set_last_error(1);
    }
    let n = unsafe { addr_of!((*p).num_stall_reasons).read() };
    let idxs = unsafe { addr_of!((*p).stall_reason_index).read() };
    let names = unsafe { addr_of!((*p).stall_reasons).read() };
    if n < PC_STALL_REASON_COUNT
        || !common::valid(idxs, PC_STALL_REASON_COUNT)
        || !common::valid(names, PC_STALL_REASON_COUNT)
    {
        return state::set_last_error(1);
    }
    // Pre-validate ALL destination strings before writing any index
    // or name, so a bad pointer never leaves partial output behind.
    let mut dsts = [null_mut::<c_char>(); PC_STALL_REASON_COUNT];
    for (dst_slot, name_slot) in dsts.iter_mut().zip(0..PC_STALL_REASON_COUNT) {
        let dst = unsafe { names.add(name_slot).read() };
        if !common::valid(dst, STALL_STRING_SIZE) {
            return state::set_last_error(1);
        }
        *dst_slot = dst;
    }
    for (i, label) in STALL_REASON_NAMES.iter().enumerate() {
        let bytes = label.to_bytes_with_nul();
        let copy_len = bytes.len().min(STALL_STRING_SIZE);
        unsafe {
            idxs.add(i).write((i + 1) as u32);
            copy_nonoverlapping(bytes.as_ptr().cast::<c_char>(), dsts[i], copy_len);
            if copy_len == STALL_STRING_SIZE {
                dsts[i].add(STALL_STRING_SIZE - 1).write(0);
            }
        }
    }
    state::set_last_error(0)
}
export_cupti!(cuptiPCSamplingGetStallReasons => rs_pc_get_stalls);

#[no_mangle]
unsafe extern "C" fn rs_get_cubin_crc(p: *mut GetCubinCrcParams) -> c_int {
    if ffi::in_fork_child() || !common::valid(p, 1) {
        return state::set_last_error(1);
    }
    let sz = unsafe { addr_of!((*p).size).read() };
    let cubin_sz = unsafe { addr_of!((*p).cubin_size).read() };
    let cubin = unsafe { addr_of!((*p).cubin).read() };
    if sz < size_of::<GetCubinCrcParams>()
        || cubin_sz == 0
        || !common::valid(cubin.cast::<u8>(), cubin_sz)
    {
        return state::set_last_error(1);
    }
    let mut crc = 0u64;
    let cb: Option<ComputeCrcFn> = unsafe { fn_from_ptr(CRC_CALLBACK.load(Ordering::Acquire)) };
    if let Some(func) = cb {
        // The registered compute function runs on the caller's stack
        // (not under activity-callback dispatch), so preserve errno
        // across it but do not take the SUBSCRIBED callback guard.
        let _saved = SavedErrno::new();
        unsafe { func(cubin, cubin_sz, &mut crc) };
    } else {
        let slice = unsafe { core::slice::from_raw_parts(cubin.cast::<u8>(), cubin_sz) };
        crc = pc::pc_cubin_crc(slice);
    }
    unsafe { addr_of_mut!((*p).cubin_crc).write(crc) };
    state::set_last_error(0)
}
export_cupti!(cuptiGetCubinCrc => rs_get_cubin_crc);

#[no_mangle]
unsafe extern "C" fn rs_register_crc_cb(cb: *mut c_void) -> c_int {
    if ffi::in_fork_child() || cb.is_null() {
        return state::set_last_error(1);
    }
    CRC_CALLBACK.store(cb, Ordering::Release);
    state::set_last_error(0)
}
export_cupti!(cuptiRegisterComputeCrcCallback => rs_register_crc_cb);

#[no_mangle]
unsafe extern "C" fn rs_activity_configure_pc(
    _ctx: *mut c_void,
    cfg: *mut ActivityPcSamplingConfig,
) -> c_int {
    if ffi::in_fork_child() || !common::valid(cfg, 1) {
        return state::set_last_error(1);
    }
    let sz = unsafe { addr_of!((*cfg).size).read() };
    let p1 = unsafe { addr_of!((*cfg).sampling_period).read() };
    let p2 = unsafe { addr_of!((*cfg).sampling_period2).read() };
    let Some(exp) = pc::pc_activity_period_exp(sz, p1, p2) else {
        return state::set_last_error(1);
    };
    if crate::PROFILE >= 13 {
        return state::set_last_error(38);
    }
    LEGACY_PC_PERIOD.store(exp, Ordering::Release);
    state::set_last_error(0)
}
export_cupti!(cuptiActivityConfigurePCSampling => rs_activity_configure_pc);
