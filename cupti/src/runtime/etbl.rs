//! CUPTI-identical NVIDIA driver export-table & hardware pushbuffer timestamp backend.
//!
//! Uses `ToolsCallback` (`2c8e0ad8`), `PushbufTs` (`a6b1ff99`), and `DevPtimer` (`b10541e1`)
//! via `cuGetExportTable` with lock-free, allocation-free, per-context pinned ring buffers.

use core::cell::UnsafeCell;
use core::ffi::{c_char, c_int, c_void};
use core::mem::{offset_of, size_of};
use core::ptr::{null, null_mut};
use core::sync::atomic::{
    AtomicBool, AtomicI32, AtomicPtr, AtomicU32, AtomicU64, AtomicU8, AtomicUsize, Ordering,
};

use rupti::activity::{self, Work};
use rupti::hw_stamp::{self, HwCursor};

use crate::common::SavedErrno;
use crate::dyn_graph::{
    load_fn, DynStamps, FreeHostFn, HostDevPtrFn, PinHostFn, UnloadModFn, SYM_HOST_DEV_PTR,
    SYM_PIN_HOST,
};
use crate::ffi;
use crate::graphs::{self, EtblGraphLaunchInfo, GraphEntry};
use crate::qmd::{self, QmdNodeMatch, QmdTlsArgs};
use crate::scopes;
use crate::timing;

pub(crate) const HW_RING_CAP: usize = 65536;
const HW_MAX_CTXS: usize = hw_stamp::HW_MAX_CTXS;
const HW_ST_FREE: u8 = 0;
const HW_ST_LIVE: u8 = 1;
const HW_ST_ABORT: u8 = 2;
const HW_ST_DONE: u8 = 3;
pub(crate) const HW_ST_QMD: u8 = 4;

const CAP_STREAM_SLOTS: usize = 64;
const ETBL_CTX_DEFERRED: usize = 2;
const ETBL_RETIRE_WAIT_NS: u64 = 100_000_000;
const CLOCK_MONOTONIC: c_int = 1;
const CLOCK_MONOTONIC_RAW: c_int = 4;
const GRAPH_MAX_NODES: usize = rupti::graph::MAX_GRAPH_NODES;

use crate::state::{TLS_OFF_DISPATCH, TLS_OFF_ETBL};

const ACT_1: u64 = 1u64 << 1;
const ACT_2: u64 = 1u64 << 2;
const ACT_3: u64 = 1u64 << 3;
const ACT_10: u64 = 1u64 << 10;
const ACT_22: u64 = 1u64 << 22;
const ACT_36: u64 = 1u64 << 36;
const ACT_38: u64 = 1u64 << 38;
const ACT_39: u64 = 1u64 << 39;
const ACT_GPU_ALL: u64 = ACT_1 | ACT_2 | ACT_3 | ACT_10 | ACT_22;

#[repr(C)]
struct EtblUuid {
    bytes: [u8; 16],
}

#[repr(C)]
struct HwGpuReport {
    payload: AtomicU32,
    pad: u32,
    timestamp: AtomicU64,
}

#[repr(C)]
struct HwStampSlot {
    begin: HwGpuReport,
    end: HwGpuReport,
}

const _: () = assert!(size_of::<HwStampSlot>() == 32 && offset_of!(HwStampSlot, end) == 16);
const _: () = assert!((HW_RING_CAP & (HW_RING_CAP - 1)) == 0);

// Verified against NVIDIA driver ToolsCallback dom 6 (size=0x68) and dom 7 (size=0x78).
#[repr(C)]
pub(crate) struct EtblApiCbData {
    size: u32,
    pad0: u32,
    context_uid: u64,
    res0: u64,
    res1: u64,
    correlation_data: *mut u64,
    pub(crate) function_return_value: *mut c_void,
    function_name: *const c_char,
    pub(crate) function_params: *const c_void,
    pub(crate) context: *mut c_void,
    res2: u64,
    cbid: u32,
    pub(crate) callback_site: u32,
    symbol_name: *const c_char,
    res3: u64,
}

const _: () = assert!(
    offset_of!(EtblApiCbData, context_uid) == 0x08
        && offset_of!(EtblApiCbData, correlation_data) == 0x20
        && offset_of!(EtblApiCbData, function_return_value) == 0x28
        && offset_of!(EtblApiCbData, function_name) == 0x30
        && offset_of!(EtblApiCbData, function_params) == 0x38
        && offset_of!(EtblApiCbData, context) == 0x40
        && offset_of!(EtblApiCbData, cbid) == 0x50
        && offset_of!(EtblApiCbData, callback_site) == 0x54
        && offset_of!(EtblApiCbData, symbol_name) == 0x58
        && size_of::<EtblApiCbData>() == 0x68
);

pub(crate) use crate::state::CallbackInfo;

const _: () = assert!(
    size_of::<CallbackInfo>() == 72
        && offset_of!(CallbackInfo, data) == 56
        && offset_of!(CallbackInfo, id) == 64
);

#[repr(C)]
struct RuntimeLaunchConfig {
    grid: [u32; 3],
    block: [u32; 3],
    shared_bytes: usize,
    stream: *mut c_void,
    attributes: *mut c_void,
    count: u32,
}

#[repr(C)]
struct DriverLaunchConfig {
    grid: [u32; 3],
    block: [u32; 3],
    shared_bytes: u32,
    stream: *mut c_void,
    attributes: *mut c_void,
    count: u32,
}

const _: () = assert!(
    offset_of!(RuntimeLaunchConfig, stream) == 32 && offset_of!(DriverLaunchConfig, stream) == 32
);

type EtblGetFn = unsafe extern "C" fn(*mut *const c_void, *const EtblUuid) -> c_int;
type EtblSubscribeFn = unsafe extern "C" fn(*mut u32, *const c_void, *mut c_void) -> c_int;
type EtblUnsubscribeFn = unsafe extern "C" fn(u32) -> c_int;
type EtblEnableCbFn = unsafe extern "C" fn(u32, u32, u32, u32) -> c_int;
type EtblEnableDomFn = unsafe extern "C" fn(u32, u32, u32) -> c_int;
type EtblEnableAllFn = unsafe extern "C" fn(u32, u32) -> c_int;
type EtblEnableFeatFn = unsafe extern "C" fn(u32, u32, u32) -> c_int;
type EtblPbWfiFn = unsafe extern "C" fn(*mut *mut c_void, *mut c_void) -> c_int;
type EtblPbRelTsFn = unsafe extern "C" fn(*mut c_void, u32, *mut *mut c_void, u64) -> c_int;
type EtblPtimerFn = unsafe extern "C" fn(c_int, *mut u64) -> c_int;
type EtblT304InitFn = unsafe extern "C" fn(u32) -> c_int;
type GetDevFn = unsafe extern "C" fn(*mut c_int) -> c_int;
type GetPrioFn = unsafe extern "C" fn(*mut c_void, *mut c_int) -> c_int;
type CaptureInfoFn = unsafe extern "C" fn(
    *mut c_void,
    *mut c_int,
    *mut u64,
    *mut *mut c_void,
    *mut *const u64,
    *mut usize,
) -> c_int;

#[derive(Clone, Copy)]
struct RingStorage {
    host: *mut HwStampSlot,
    gpu_va: u64,
    meta: *mut Work,
    state: *mut AtomicU8,
}

impl RingStorage {
    const fn empty() -> Self {
        Self {
            host: null_mut(),
            gpu_va: 0,
            meta: null_mut(),
            state: null_mut(),
        }
    }
}

struct HwCtxRing {
    ctx: AtomicUsize,
    active: AtomicU32,
    dev: AtomicI32,
    ctx_uid: AtomicU32,
    default_stream_ptr: AtomicUsize,
    head: AtomicU64,
    tail: AtomicU64,
    cached_head: AtomicU64,
    drain_busy: AtomicBool,
    cal_clock: AtomicPtr<c_void>,
    last_cal_ns: AtomicU64,
    // Mutated exclusively while `ctx == 1 && active == 0`; read while `active > 0` or retiring.
    storage: UnsafeCell<RingStorage>,
}

unsafe impl Sync for HwCtxRing {}

impl HwCtxRing {
    const fn new() -> Self {
        Self {
            ctx: AtomicUsize::new(0),
            active: AtomicU32::new(0),
            dev: AtomicI32::new(0),
            ctx_uid: AtomicU32::new(0),
            default_stream_ptr: AtomicUsize::new(0),
            head: AtomicU64::new(0),
            tail: AtomicU64::new(0),
            cached_head: AtomicU64::new(0),
            drain_busy: AtomicBool::new(false),
            cal_clock: AtomicPtr::new(null_mut()),
            last_cal_ns: AtomicU64::new(0),
            storage: UnsafeCell::new(RingStorage::empty()),
        }
    }
}

struct AppliedState {
    api: [[u64; 16]; 2],
    dom_all: [bool; 2],
    fixed: u32,
}

impl AppliedState {
    const fn zeroed() -> Self {
        Self {
            api: [[0; 16]; 2],
            dom_all: [false; 2],
            fixed: 0,
        }
    }

    fn reset(&mut self) {
        self.api = [[0; 16]; 2];
        self.dom_all = [false; 2];
        self.fixed = 0;
    }
}

#[repr(transparent)]
struct SyncApplied(UnsafeCell<AppliedState>);
unsafe impl Sync for SyncApplied {}

#[repr(C)]
struct EtblTls {
    last_ctx: *mut c_void,
    last_ring: c_int,
    depth: u32,
    corr_id: u32,
    api_start: [u64; 4],
    api_dom: [u32; 4],
    api_cbid: [u32; 4],
    api_sync: [u32; 4],
    api_ctx_uid: [u32; 4],
    api_flags: [u8; 4],
    api_tid: [u32; 4],
    frame_stream: [*mut c_void; 4],
    api_stream: [*mut c_void; 4],
    api_event: [*mut c_void; 4],
    k_func: *mut c_void,
    k_stream: *mut c_void,
    k_grid: [u32; 3],
    k_block: [u32; 3],
    k_smem: u32,
    mc_stream: *mut c_void,
    mc_bytes: u64,
    mc_dir: u32,
    ms_stream: *mut c_void,
    ms_bytes: u64,
    ms_val: u32,
    k_ring: c_int,
    mc_ring: c_int,
    ms_ring: c_int,
    k_ring_held: bool,
    mc_ring_held: bool,
    ms_ring_held: bool,
    k_slot: u32,
    mc_slot: u32,
    ms_slot: u32,
    in_alloc: bool,
    in_sync: bool,
    in_hw_cb: bool,
    api_stream_handle: *mut c_void,
    api_stream_known: bool,
    api_capturing: bool,
    api_capturing_known: bool,
    in_graph_replay: bool,
    capture_driver: bool,
    update_driver: bool,
    outer_reported: bool,
    in_memcpy: bool,
    api_mc_bytes: u64,
    api_mc_detail: u32,
    g_inst_slot: *mut GraphEntry,
    g_inst_out: *mut *mut c_void,
    g_inst_dyn: *mut DynStamps,
    g_launch_depth: u32,
    g_launch_slot: *mut GraphEntry,
    updating: *mut GraphEntry,
    replacement: *mut DynStamps,
    matched: [u64; GRAPH_MAX_NODES / 64],
    whole_ticket: usize,
    g_launch_work: Work,
    g_launch_mask: u64,
    in_graph_qmd: bool,
    g_node_seq: u32,
    g_qmd_ring: c_int,
    g_qmd_kind: u32,
    qmd_cache: *mut c_void,
}

const _: () = assert!(size_of::<EtblTls>() <= TLS_OFF_DISPATCH - TLS_OFF_ETBL);

static HW_RINGS: [HwCtxRing; HW_MAX_CTXS] = [const { HwCtxRing::new() }; HW_MAX_CTXS];
static ETBL_DOM3_LAYOUT: AtomicU8 = AtomicU8::new(0);
static GRAPH_WHOLE: AtomicBool = AtomicBool::new(false);
static ETBL_STATE: AtomicI32 = AtomicI32::new(0);
static ETBL_TC: AtomicPtr<*const c_void> = AtomicPtr::new(null_mut());
static ETBL_PB: AtomicPtr<*const c_void> = AtomicPtr::new(null_mut());
static ETBL_PT: AtomicPtr<*const c_void> = AtomicPtr::new(null_mut());
static ETBL_HANDLE: AtomicU32 = AtomicU32::new(0);
static ETBL_SIG_A: AtomicU64 = AtomicU64::new(0);
static ETBL_SIG_B: AtomicU64 = AtomicU64::new(0);
static ETBL_BITS_GEN: AtomicU64 = AtomicU64::new(0);
static ETBL_SYNC_LOCK: AtomicBool = AtomicBool::new(false);
static ETBL_API_BITS: [[AtomicU64; 16]; 2] = [const { [const { AtomicU64::new(0) }; 16] }; 2];
static ETBL_CB_BITS: [[AtomicU64; 16]; 2] = [const { [const { AtomicU64::new(0) }; 16] }; 2];
static ETBL_CB_NAMES: [[AtomicPtr<c_char>; 1024]; 2] =
    [const { [const { AtomicPtr::new(null_mut()) }; 1024] }; 2];
static CAP_STREAMS: [AtomicUsize; CAP_STREAM_SLOTS] =
    [const { AtomicUsize::new(0) }; CAP_STREAM_SLOTS];
static APPLIED: SyncApplied = SyncApplied(UnsafeCell::new(AppliedState::zeroed()));

static SYM_ETBL: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_CTX_DEV: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_FREE_HOST: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_UNLOAD_MOD: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_STREAM_PRIO: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_CAP_INFO: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

#[inline]
fn tls_ptr() -> Option<*mut EtblTls> {
    Some(unsafe { ffi::etbl_tls_page()?.add(TLS_OFF_ETBL).cast() })
}

#[inline]
fn ring_at(idx: c_int) -> Option<&'static HwCtxRing> {
    if idx < 0 {
        None
    } else {
        HW_RINGS.get(idx as usize)
    }
}

unsafe fn table_fn<F: Copy>(tbl: &AtomicPtr<*const c_void>, idx: usize) -> Option<F> {
    let base = tbl.load(Ordering::Acquire);
    if base.is_null() {
        return None;
    }
    let ptr = unsafe { (*base.add(idx)).cast_mut() };
    unsafe { crate::fn_from_ptr::<F>(ptr) }
}

fn lock_sync() -> bool {
    crate::state::acquire(&ETBL_SYNC_LOCK)
}

fn unlock_sync() {
    ETBL_SYNC_LOCK.store(false, Ordering::Release);
}

// ---------------------------------------------------------------------------
// Bitset & cached callback name helpers
// ---------------------------------------------------------------------------
fn test_bit(bits: &[[AtomicU64; 16]; 2], pub_dom: u32, id: u32) -> bool {
    let Some((d, w, mask)) = hw_stamp::etbl_bit_pos(pub_dom, id) else {
        return false;
    };
    let Some(row) = bits.get(d) else {
        return false;
    };
    let Some(slot) = row.get(w) else {
        return false;
    };
    (slot.load(Ordering::Acquire) & mask) != 0
}

fn set_bit_raw(bits: &[[AtomicU64; 16]; 2], pub_dom: u32, id: u32, on: bool) {
    let Some((d, w, mask)) = hw_stamp::etbl_bit_pos(pub_dom, id) else {
        return;
    };
    let Some(row) = bits.get(d) else {
        return;
    };
    let Some(slot) = row.get(w) else {
        return;
    };
    if on {
        slot.fetch_or(mask, Ordering::AcqRel);
    } else {
        slot.fetch_and(!mask, Ordering::AcqRel);
    }
}

fn set_bit_with_alias(bits: &[[AtomicU64; 16]; 2], pub_dom: u32, id: u32, on: bool) {
    set_bit_raw(bits, pub_dom, id, on);
    if let Some(alias) = hw_stamp::etbl_cbid_alias(pub_dom, id) {
        set_bit_raw(bits, 2, alias, on);
    }
    ETBL_BITS_GEN.fetch_add(1, Ordering::Release);
}

pub(crate) fn want_bit(bits: &mut [[u64; 16]; 2], pub_dom: u32, id: u32) {
    if id == 0 {
        return;
    }
    if let Some((d, w, mask)) = hw_stamp::etbl_bit_pos(pub_dom, id) {
        if let Some(row) = bits.get_mut(d) {
            if let Some(slot) = row.get_mut(w) {
                *slot |= mask;
            }
        }
    }
}

pub(crate) fn want_bits_slice(bits: &mut [[u64; 16]; 2], pub_dom: u32, ids: &[u32]) {
    for &id in ids {
        want_bit(bits, pub_dom, id);
    }
}

pub(crate) fn etbl_set_api_bit(pub_dom: u32, id: u32, on: bool) {
    set_bit_with_alias(&ETBL_API_BITS, pub_dom, id, on);
}

pub(crate) fn etbl_set_api_all(pub_dom: u32, on: bool) {
    if !(1..=2).contains(&pub_dom) {
        return;
    }
    let val = if on { u64::MAX } else { 0 };
    for word in &ETBL_API_BITS[(pub_dom - 1) as usize] {
        word.store(val, Ordering::Release);
    }
    ETBL_BITS_GEN.fetch_add(1, Ordering::Release);
}

pub(crate) fn etbl_cb_bit(pub_dom: u32, id: u32) -> bool {
    test_bit(&ETBL_CB_BITS, pub_dom, id)
}

pub(crate) fn etbl_set_cb_bit(pub_dom: u32, id: u32, on: bool) {
    set_bit_with_alias(&ETBL_CB_BITS, pub_dom, id, on);
}

pub(crate) fn etbl_set_cb_all(pub_dom: u32, on: bool) {
    let val = if on { u64::MAX } else { 0 };
    for d in 1u32..=2 {
        if pub_dom != 0 && pub_dom != d {
            continue;
        }
        for word in &ETBL_CB_BITS[(d - 1) as usize] {
            word.store(val, Ordering::Release);
        }
    }
    ETBL_BITS_GEN.fetch_add(1, Ordering::Release);
}

pub(crate) fn etbl_reset_bits() {
    etbl_set_api_all(1, false);
    etbl_set_api_all(2, false);
    etbl_set_cb_all(0, false);
}

pub(crate) fn etbl_cached_cb_name(domain: u32, id: u32) -> *const c_char {
    if !(1..=2).contains(&domain) || id >= 1024 {
        return null();
    }
    ETBL_CB_NAMES[(domain - 1) as usize][id as usize].load(Ordering::Acquire)
}

fn remember_cb_name(pub_dom: u32, cbid: u32, name: *const c_char) {
    if !(1..=2).contains(&pub_dom) || cbid >= 1024 || name.is_null() {
        return;
    }
    if unsafe { *name } == 0 {
        return;
    }
    let slot = &ETBL_CB_NAMES[(pub_dom - 1) as usize][cbid as usize];
    if slot.load(Ordering::Relaxed).is_null() {
        slot.store(name.cast_mut(), Ordering::Release);
    }
}

#[no_mangle]
pub(crate) extern "C" fn etbl_active() -> bool {
    ETBL_STATE.load(Ordering::Acquire) == 2
}

pub(crate) fn etbl_in_internal_cb() -> bool {
    let Some(tls) = tls_ptr() else { return true };
    unsafe { (*tls).in_alloc }
}

pub(crate) fn etbl_set_in_alloc(v: bool) -> bool {
    let Some(tls) = tls_ptr() else { return true };
    let prev = unsafe { (*tls).in_alloc };
    unsafe { (*tls).in_alloc = v };
    prev
}

pub(crate) struct InAllocGuard {
    prev: bool,
}

impl InAllocGuard {
    #[inline]
    pub(crate) fn enter() -> Self {
        Self {
            prev: etbl_set_in_alloc(true),
        }
    }

    #[inline]
    pub(crate) fn leave(self) {
        drop(self);
    }
}

impl Drop for InAllocGuard {
    #[inline]
    fn drop(&mut self) {
        let _ = etbl_set_in_alloc(self.prev);
    }
}

pub(crate) fn etbl_in_hw_cb() -> bool {
    let Some(tls) = tls_ptr() else { return false };
    unsafe { (*tls).in_hw_cb }
}

pub(crate) fn etbl_tls_depth() -> u32 {
    let Some(tls) = tls_ptr() else { return 0 };
    unsafe { (*tls).depth }
}

pub(crate) fn etbl_tls_corr_id() -> u32 {
    let Some(tls) = tls_ptr() else { return 0 };
    unsafe { (*tls).corr_id }
}

pub(crate) fn etbl_tls_reset_epoch() {
    let Some(tls) = tls_ptr() else { return };
    unsafe {
        abort_held_rings(tls);
        (*tls).depth = 0;
        (*tls).g_launch_depth = 0;
        (*tls).outer_reported = false;
    }
}

pub(crate) fn etbl_tls_reset_qmd_cache() {
    let Some(tls) = tls_ptr() else { return };
    let cache = unsafe { (*tls).qmd_cache };
    unsafe { qmd::qmd_reset_cache(cache) };
}

// ---------------------------------------------------------------------------
// Clock calibration & ring lookup / capture-stream tracking
// ---------------------------------------------------------------------------
fn calibrate_ring(idx: usize, dev: c_int) -> bool {
    let Some(r) = HW_RINGS.get(idx) else {
        return false;
    };
    let Some(read_pt) = (unsafe { table_fn::<EtblPtimerFn>(&ETBL_PT, 6) }) else {
        return false;
    };
    let (mut g0, mut g1) = (0u64, 0u64);
    let c0a = ffi::timestamp();
    if unsafe { read_pt(dev, &mut g0) } != 0 {
        return false;
    }
    let c0b = ffi::timestamp();
    let c0 = c0a.wrapping_add(c0b.saturating_sub(c0a) / 2);
    let raw0 = ffi::clock_ns(CLOCK_MONOTONIC_RAW);
    for _ in 0..40_000u32 {
        if ffi::clock_ns(CLOCK_MONOTONIC_RAW).wrapping_sub(raw0) >= 200_000 {
            break;
        }
    }
    let c1a = ffi::timestamp();
    if unsafe { read_pt(dev, &mut g1) } != 0 {
        return false;
    }
    let c1b = ffi::timestamp();
    let c1 = c1a.wrapping_add(c1b.saturating_sub(c1a) / 2);
    if !timing::hw_clock_calibrate(idx, g0, c0, g1, c1) {
        return false;
    }
    r.cal_clock
        .store(ffi::dyn_clock_fn().cast_mut(), Ordering::Release);
    r.last_cal_ns
        .store(ffi::clock_ns(CLOCK_MONOTONIC_RAW), Ordering::Release);
    true
}

fn find_ring(ctx: *mut c_void) -> c_int {
    if ctx.is_null() {
        return -1;
    }
    let Some(tls) = tls_ptr() else { return -1 };
    let last_ctx = unsafe { (*tls).last_ctx };
    let last_ring = unsafe { (*tls).last_ring };
    if last_ctx == ctx {
        if let Some(r) = ring_at(last_ring) {
            if r.ctx.load(Ordering::Acquire) == ctx as usize {
                return last_ring;
            }
        }
        unsafe {
            (*tls).last_ctx = null_mut();
            (*tls).last_ring = -1;
        }
    }
    for (i, r) in HW_RINGS.iter().enumerate() {
        if r.ctx.load(Ordering::Acquire) == ctx as usize {
            unsafe {
                (*tls).last_ctx = ctx;
                (*tls).last_ring = i as c_int;
            }
            return i as c_int;
        }
    }
    -1
}

pub(crate) fn etbl_is_default_stream(ctx: *mut c_void, stream: *mut c_void) -> bool {
    if ctx.is_null() || (stream as usize) <= 2 {
        return false;
    }
    let Some(r) = ring_at(find_ring(ctx)) else {
        return false;
    };
    r.default_stream_ptr.load(Ordering::Acquire) == stream as usize
}

fn ensure_stream_prio(strm: *mut c_void, sid: u32) {
    let mut dummy: c_int = 0;
    if (strm as usize) <= 2
        || sid == 0
        || unsafe { ffi::lookup_stream_prio(sid, &mut dummy) }
        || ffi::in_fork_child()
    {
        return;
    }
    let mut prio: c_int = 0;
    if let Some(get_prio) =
        unsafe { load_fn::<GetPrioFn>(&SYM_STREAM_PRIO, c"cuStreamGetPriority") }
    {
        let prev = etbl_set_in_alloc(true);
        if unsafe { get_prio(strm, &mut prio) } != 0 {
            prio = 0;
        }
        let _ = etbl_set_in_alloc(prev);
    }
    ffi::remember_stream_prio(sid, prio);
}

fn resolve_stream(
    ctx: *mut c_void,
    r: Option<&HwCtxRing>,
    api_known: bool,
    api_s: *mut c_void,
    drv_s: *mut c_void,
    tid: u32,
) -> u32 {
    if let Some(ring) = r {
        if api_known && (api_s as usize) <= 1 && (drv_s as usize) > 2 {
            let _ = ring.default_stream_ptr.compare_exchange(
                0,
                drv_s as usize,
                Ordering::Release,
                Ordering::Relaxed,
            );
        }
    }
    let def_drv = r.map_or(0, |ring| {
        ring.default_stream_ptr.load(Ordering::Acquire) as u64
    });
    let def_id = ffi::ctx_default_stream_id(ctx);
    let eff = if api_known { api_s } else { drv_s };
    let mapped = if (eff as usize) > 2 && (eff as usize as u64) != def_drv {
        ffi::uid(eff)
    } else {
        0
    };
    activity::resolve_stream_id(
        api_known,
        api_s as usize as u64,
        drv_s as usize as u64,
        def_drv,
        def_id,
        tid,
        mapped,
    )
}

#[inline]
fn cap_key(stream: *mut c_void) -> usize {
    let v = stream as usize;
    if v == 0 {
        1
    } else {
        v
    }
}

fn cap_stream_add(stream: *mut c_void) {
    let v = cap_key(stream);
    for slot in &CAP_STREAMS {
        let cur = slot.load(Ordering::Acquire);
        if cur == v {
            return;
        }
        if cur == 0
            && slot
                .compare_exchange(0, v, Ordering::AcqRel, Ordering::Relaxed)
                .is_ok()
        {
            return;
        }
    }
}

fn cap_stream_del(stream: *mut c_void) {
    let v = cap_key(stream);
    for slot in &CAP_STREAMS {
        let cur = slot.load(Ordering::Acquire);
        if cur == v {
            let _ = slot.compare_exchange(v, 0, Ordering::Release, Ordering::Relaxed);
            return;
        }
    }
}

fn cap_stream_clear() {
    for slot in &CAP_STREAMS {
        slot.store(0, Ordering::Release);
    }
}

fn cap_stream_has(stream: *mut c_void) -> bool {
    let v = cap_key(stream);
    for slot in &CAP_STREAMS {
        if slot.load(Ordering::Acquire) == v {
            return true;
        }
    }
    false
}

pub(crate) fn etbl_stream_capturing(stream: *mut c_void) -> bool {
    if ffi::capture_depth() == 0 {
        return false;
    }
    let Some(tls) = tls_ptr() else { return true };
    if unsafe { (*tls).api_capturing_known } {
        return unsafe { (*tls).api_capturing };
    }
    cap_stream_has(stream)
}

pub(crate) fn acquire_ring(ctx: *mut c_void) -> c_int {
    let idx = find_ring(ctx);
    let Some(r) = ring_at(idx) else {
        return -1;
    };
    r.active.fetch_add(1, Ordering::SeqCst);
    if r.ctx.load(Ordering::SeqCst) != ctx as usize {
        r.active.fetch_sub(1, Ordering::Release);
        let Some(tls) = tls_ptr() else { return -1 };
        if unsafe { (*tls).last_ring } == idx {
            unsafe {
                (*tls).last_ctx = null_mut();
                (*tls).last_ring = -1;
            }
        }
        return -1;
    }
    idx
}

pub(crate) fn release_ring(idx: c_int) {
    if let Some(r) = ring_at(idx) {
        r.active.fetch_sub(1, Ordering::Release);
    }
}

unsafe fn abort_held_ring(ring_out: *mut c_int, held_out: *mut bool, slot: u32) {
    if !unsafe { *held_out } {
        return;
    }
    let ridx = unsafe { *ring_out };
    unsafe {
        *held_out = false;
        *ring_out = -1;
    }
    if let Some(r) = ring_at(ridx) {
        let st = unsafe { (*r.storage.get()).state };
        if !st.is_null() && (slot as usize) < HW_RING_CAP {
            unsafe { (*st.add(slot as usize)).store(HW_ST_ABORT, Ordering::Release) };
        }
        release_ring(ridx);
    }
}

unsafe fn abort_held_rings(tls: *mut EtblTls) {
    unsafe {
        abort_held_ring(
            core::ptr::addr_of_mut!((*tls).k_ring),
            core::ptr::addr_of_mut!((*tls).k_ring_held),
            (*tls).k_slot,
        );
        abort_held_ring(
            core::ptr::addr_of_mut!((*tls).mc_ring),
            core::ptr::addr_of_mut!((*tls).mc_ring_held),
            (*tls).mc_slot,
        );
        abort_held_ring(
            core::ptr::addr_of_mut!((*tls).ms_ring),
            core::ptr::addr_of_mut!((*tls).ms_ring_held),
            (*tls).ms_slot,
        );
    }
}

// ---------------------------------------------------------------------------
// Ring allocation, draining, and context retirement
// ---------------------------------------------------------------------------
fn init_claimed_ring(claimed: usize, ctx: *mut c_void) -> c_int {
    let Some(r) = HW_RINGS.get(claimed) else {
        return -1;
    };
    let (Some(alloc_host), Some(get_devptr)) = (unsafe {
        (
            load_fn::<PinHostFn>(&SYM_PIN_HOST, c"cuMemHostAlloc"),
            load_fn::<HostDevPtrFn>(&SYM_HOST_DEV_PTR, c"cuMemHostGetDevicePointer_v2"),
        )
    }) else {
        r.ctx.store(0, Ordering::Release);
        return -1;
    };
    let free_h = unsafe { load_fn::<FreeHostFn>(&SYM_FREE_HOST, c"cuMemFreeHost") };
    let get_dev = unsafe { load_fn::<GetDevFn>(&SYM_CTX_DEV, c"cuCtxGetDevice") };
    let mut dev_ord: c_int = 0;
    if let Some(gd) = get_dev {
        let _ = unsafe { gd(&mut dev_ord) };
    }
    ffi::refresh_ctx_cache_cfg();
    if dev_ord >= 0 {
        ffi::get_dev_props(dev_ord as u32);
    }
    let mut hp: *mut c_void = null_mut();
    let mut dp: u64 = 0;
    let ring_bytes = HW_RING_CAP * size_of::<HwStampSlot>();
    if unsafe { alloc_host(&mut hp, ring_bytes, 2) } != 0
        || hp.is_null()
        || unsafe { get_devptr(&mut dp, hp, 0) } != 0
    {
        if !hp.is_null() {
            if let Some(fh) = free_h {
                let _ = unsafe { fh(hp) };
            }
        }
        r.ctx.store(0, Ordering::Release);
        return -1;
    }
    unsafe { core::ptr::write_bytes(hp.cast::<u8>(), 0, ring_bytes) };
    let meta = ffi::mmap_anon(HW_RING_CAP * size_of::<Work>()).cast::<Work>();
    let st = ffi::mmap_anon(HW_RING_CAP).cast::<AtomicU8>();
    if meta.is_null() || st.is_null() || !calibrate_ring(claimed, dev_ord) {
        if !meta.is_null() {
            unsafe { ffi::munmap_anon(meta.cast(), HW_RING_CAP * size_of::<Work>()) };
        }
        if !st.is_null() {
            unsafe { ffi::munmap_anon(st.cast(), HW_RING_CAP) };
        }
        if let Some(fh) = free_h {
            let _ = unsafe { fh(hp) };
        }
        r.ctx.store(0, Ordering::Release);
        return -1;
    }
    ffi::remember_context(ctx, dev_ord as u32);
    r.dev.store(dev_ord, Ordering::Release);
    r.ctx_uid
        .store(crate::registries::context_id(ctx), Ordering::Release);
    r.default_stream_ptr.store(0, Ordering::Relaxed);
    unsafe {
        *r.storage.get() = RingStorage {
            host: hp.cast::<HwStampSlot>(),
            gpu_va: dp,
            meta,
            state: st,
        };
    }
    unsafe { qmd::qmd_init_ring(claimed as c_int, ctx, dev_ord, dp) };
    r.head.store(0, Ordering::Relaxed);
    r.cached_head.store(0, Ordering::Relaxed);
    r.tail.store(0, Ordering::Relaxed);
    r.ctx.store(ctx as usize, Ordering::Release);
    let Some(tls) = tls_ptr() else {
        return claimed as c_int;
    };
    unsafe {
        (*tls).last_ctx = ctx;
        (*tls).last_ring = claimed as c_int;
    }
    claimed as c_int
}

fn ensure_ring_stream(ctx: *mut c_void, strm: *mut c_void) -> c_int {
    let Some(tls) = tls_ptr() else { return -1 };
    let idx = find_ring(ctx);
    if let Some(r) = ring_at(idx) {
        if r.cal_clock.load(Ordering::Acquire) != ffi::dyn_clock_fn().cast_mut()
            && !unsafe { (*tls).in_alloc }
        {
            unsafe { (*tls).in_alloc = true };
            let _ = calibrate_ring(idx as usize, r.dev.load(Ordering::Acquire));
            unsafe { (*tls).in_alloc = false };
        }
        return idx;
    }
    if ctx.is_null()
        || unsafe { (*tls).in_alloc }
        || ffi::in_fork_child()
        || ffi::users_exiting()
        || etbl_stream_capturing(strm)
    {
        return -1;
    }
    unsafe { (*tls).in_alloc = true };
    let _saved = SavedErrno::new();
    for (i, r) in HW_RINGS.iter().enumerate() {
        let cur = r.ctx.load(Ordering::Acquire);
        if cur == ctx as usize {
            unsafe {
                (*tls).last_ctx = ctx;
                (*tls).last_ring = i as c_int;
                (*tls).in_alloc = false;
            }
            return i as c_int;
        }
        if cur == 0
            && r.ctx
                .compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
        {
            let out = init_claimed_ring(i, ctx);
            unsafe { (*tls).in_alloc = false };
            return out;
        }
    }
    unsafe { (*tls).in_alloc = false };
    -1
}

fn ensure_ring(ctx: *mut c_void) -> c_int {
    ensure_ring_stream(ctx, null_mut())
}

unsafe fn zero_host_slot(host: *mut HwStampSlot, slot: usize) {
    let s = unsafe { &*host.add(slot) };
    s.begin.payload.store(0, Ordering::Relaxed);
    s.end.payload.store(0, Ordering::Relaxed);
    s.begin.timestamp.store(0, Ordering::Relaxed);
    s.end.timestamp.store(0, Ordering::Relaxed);
}

// Returns: 0 = break scan, 1 = skip (not ready, set advancing=false), 2 = done/retire slot,
// 3 = slot was already HW_ST_DONE.
unsafe fn drain_one_slot(
    idx: usize,
    storage: RingStorage,
    slot: usize,
    flush: bool,
    force: bool,
) -> u8 {
    let st = unsafe { (*storage.state.add(slot)).load(Ordering::Acquire) };
    if st == HW_ST_FREE {
        return if flush { 1 } else { 0 };
    }
    if st == HW_ST_DONE {
        return 3;
    }
    if st == HW_ST_ABORT {
        ffi::lost_etbl();
        unsafe { zero_host_slot(storage.host, slot) };
        return 2;
    }
    let rep = unsafe { &*storage.host.add(slot) };
    let meta = unsafe { &*storage.meta.add(slot) };
    // A forced record still owns its hardware slot until DMA completes.
    const REPORTED: u8 = 128;
    let reported = st & REPORTED != 0;
    if !reported
        && !crate::buffers::selected(crate::state::drain_filter(), (meta.context, meta.stream))
    {
        return 1;
    }
    let incomplete = || {
        if force && !reported {
            crate::emit_work_rs(meta, 0, 0, 0);
            unsafe { (*storage.state.add(slot)).store(st | REPORTED, Ordering::Release) };
        }
        u8::from(flush)
    };
    if st & !REPORTED == HW_ST_QMD {
        let bt = rep.begin.timestamp.load(Ordering::Acquire);
        let et = rep.end.timestamp.load(Ordering::Acquire);
        if bt == 0 || et == 0 {
            return incomplete();
        }
        if !reported && !unsafe { timing::hw_emit_qmd_pair(idx, bt, et, meta) } {
            ffi::lost_etbl();
        }
    } else {
        let bp = rep.begin.payload.load(Ordering::Acquire);
        let ep = rep.end.payload.load(Ordering::Acquire);
        if bp == 0 || ep == 0 {
            return incomplete();
        }
        let bt = rep.begin.timestamp.load(Ordering::Relaxed);
        let et = rep.end.timestamp.load(Ordering::Relaxed);
        if !reported && !unsafe { timing::hw_emit_pair(idx, bp, bt, ep, et, meta) } {
            ffi::lost_etbl();
        }
    }
    unsafe { zero_host_slot(storage.host, slot) };
    2
}

fn acquire_drain_lock(r: &HwCtxRing, retiring: bool) -> bool {
    if !retiring {
        return !r.drain_busy.swap(true, Ordering::Acquire);
    }
    crate::state::acquire(&r.drain_busy)
}

fn maybe_recalibrate(idx: usize, r: &HwCtxRing) {
    let elapsed =
        ffi::clock_ns(CLOCK_MONOTONIC_RAW).wrapping_sub(r.last_cal_ns.load(Ordering::Acquire));
    if elapsed >= 2_000_000_000 {
        let _ = calibrate_ring(idx, r.dev.load(Ordering::Acquire));
    }
}

fn drain_ring_inner(idx: usize, flush: bool, retiring: bool, force: bool) {
    let Some(r) = HW_RINGS.get(idx) else {
        return;
    };
    if !retiring && r.ctx.load(Ordering::Acquire) <= 2 {
        return;
    }
    let storage = unsafe { *r.storage.get() };
    if storage.host.is_null() || storage.meta.is_null() || storage.state.is_null() {
        return;
    }
    if !acquire_drain_lock(r, retiring) {
        return;
    }
    let head = r.head.load(Ordering::Relaxed);
    let tail = r.tail.load(Ordering::Acquire);
    let limit = HwCursor {
        head,
        tail,
        dropped: 0,
    }
    .scan_limit(flush);
    if limit == 0 {
        if !retiring && flush {
            maybe_recalibrate(idx, r);
        }
        r.drain_busy.store(false, Ordering::Release);
        return;
    }
    let mut advancing = true;
    let mut new_head = head;
    for i in 0..limit {
        let seq = head.wrapping_add(i as u64);
        let slot = (seq as usize) & (HW_RING_CAP - 1);
        match unsafe { drain_one_slot(idx, storage, slot, flush, force) } {
            0 => break,
            1 => advancing = false,
            3 => {
                if advancing {
                    unsafe { (*storage.state.add(slot)).store(HW_ST_FREE, Ordering::Relaxed) };
                    new_head = seq.wrapping_add(1);
                }
            }
            _ => {
                let next_st = hw_stamp::etbl_ring_next_state(advancing);
                unsafe { (*storage.state.add(slot)).store(next_st, Ordering::Relaxed) };
                if advancing {
                    new_head = seq.wrapping_add(1);
                }
            }
        }
    }
    if new_head != head {
        r.head.store(new_head, Ordering::Release);
    }
    if !retiring && flush && new_head == tail {
        maybe_recalibrate(idx, r);
    }
    r.drain_busy.store(false, Ordering::Release);
}

fn drain_ring(idx: usize, flush: bool, force: bool) {
    let Some(r) = HW_RINGS.get(idx) else {
        return;
    };
    r.active.fetch_add(1, Ordering::SeqCst);
    if r.ctx.load(Ordering::SeqCst) > 2 {
        drain_ring_inner(idx, flush, false, force);
    }
    r.active.fetch_sub(1, Ordering::Release);
}

pub(crate) fn etbl_drain(force: bool) {
    if !etbl_active() || ffi::in_fork_child() {
        return;
    }
    for (i, r) in HW_RINGS.iter().enumerate() {
        if r.ctx.load(Ordering::Acquire) > 2 {
            drain_ring(i, true, force);
        }
    }
}

pub(crate) fn etbl_recalibrate_all() {
    if !etbl_active() || ffi::in_fork_child() {
        return;
    }
    let prev = etbl_set_in_alloc(true);
    for (i, r) in HW_RINGS.iter().enumerate() {
        if r.ctx.load(Ordering::Acquire) > 2 {
            let _ = calibrate_ring(i, r.dev.load(Ordering::Acquire));
        }
    }
    let _ = etbl_set_in_alloc(prev);
}

fn clear_tls_ring_cache(idx: usize) {
    let Some(tls) = tls_ptr() else { return };
    if unsafe { (*tls).last_ring } == idx as c_int {
        unsafe {
            (*tls).last_ctx = null_mut();
            (*tls).last_ring = -1;
        }
    }
}

fn reclaim_deferred() {
    for (i, r) in HW_RINGS.iter().enumerate() {
        let c = r.ctx.load(Ordering::Acquire);
        if c != ETBL_CTX_DEFERRED || r.active.load(Ordering::Acquire) != 0 {
            continue;
        }
        if r.ctx
            .compare_exchange(c, 1, Ordering::SeqCst, Ordering::Acquire)
            .is_err()
        {
            continue;
        }
        if r.active.load(Ordering::SeqCst) != 0 {
            r.ctx.store(ETBL_CTX_DEFERRED, Ordering::Release);
            continue;
        }
        let _ = unsafe { qmd::qmd_teardown_ring(i as c_int) };
        let old = unsafe { *r.storage.get() };
        unsafe { *r.storage.get() = RingStorage::empty() };
        r.head.store(0, Ordering::Relaxed);
        r.cached_head.store(0, Ordering::Relaxed);
        r.tail.store(0, Ordering::Relaxed);
        if !old.meta.is_null() {
            unsafe { ffi::munmap_anon(old.meta.cast(), HW_RING_CAP * size_of::<Work>()) };
        }
        if !old.state.is_null() {
            unsafe { ffi::munmap_anon(old.state.cast(), HW_RING_CAP) };
        }
        r.ctx.store(0, Ordering::Release);
        clear_tls_ring_cache(i);
    }
}

fn wait_ring_quiescent(r: &HwCtxRing) -> bool {
    let mut wait_start: u64 = 0;
    for _ in 0..1_000_000 {
        let act = r.active.load(Ordering::SeqCst);
        let elapsed = if act != 0 {
            let now = ffi::clock_ns(CLOCK_MONOTONIC);
            if wait_start == 0 {
                wait_start = now;
            }
            now.saturating_sub(wait_start)
        } else {
            0
        };
        let action = hw_stamp::retire_wait_action(act, elapsed, ETBL_RETIRE_WAIT_NS);
        if action == 0 {
            return false;
        }
        if action == 2 {
            return true;
        }
        ffi::yield_now();
    }
    false
}

fn retire_one_ring(
    i: usize,
    r: &HwCtxRing,
    c: usize,
    free_h: Option<FreeHostFn>,
    unload_mod: Option<UnloadModFn>,
) {
    if wait_ring_quiescent(r) {
        r.ctx.store(ETBL_CTX_DEFERRED, Ordering::Release);
        clear_tls_ring_cache(i);
        return;
    }
    drain_ring_inner(i, true, true, false);
    let tmod = unsafe { qmd::qmd_teardown_ring(i as c_int) };
    let old = unsafe { *r.storage.get() };
    unsafe { *r.storage.get() = RingStorage::empty() };
    r.head.store(0, Ordering::Relaxed);
    r.cached_head.store(0, Ordering::Relaxed);
    r.tail.store(0, Ordering::Relaxed);
    let prev = etbl_set_in_alloc(true);
    if !tmod.is_null() {
        if let Some(um) = unload_mod {
            if ffi::dyn_current_context() == c as *mut c_void {
                let _ = unsafe { um(tmod) };
            }
        }
    }
    if !old.host.is_null() {
        if let Some(fh) = free_h {
            let _ = unsafe { fh(old.host.cast()) };
        }
    }
    if !old.meta.is_null() {
        unsafe { ffi::munmap_anon(old.meta.cast(), HW_RING_CAP * size_of::<Work>()) };
    }
    if !old.state.is_null() {
        unsafe { ffi::munmap_anon(old.state.cast(), HW_RING_CAP) };
    }
    let _ = etbl_set_in_alloc(prev);
    r.ctx.store(0, Ordering::Release);
    clear_tls_ring_cache(i);
}

pub(crate) fn etbl_retire_ctx(ctx: *mut c_void, dev_ord: c_int) {
    if !ctx.is_null() {
        scopes::retire_context(ctx);
    }
    if !etbl_active() || ffi::in_fork_child() {
        return;
    }
    reclaim_deferred();
    let free_h = unsafe { load_fn::<FreeHostFn>(&SYM_FREE_HOST, c"cuMemFreeHost") };
    let unload_mod = unsafe { load_fn::<UnloadModFn>(&SYM_UNLOAD_MOD, c"cuModuleUnload") };
    for (i, r) in HW_RINGS.iter().enumerate() {
        let c = r.ctx.load(Ordering::Acquire);
        if c <= ETBL_CTX_DEFERRED {
            continue;
        }
        let matches = (!ctx.is_null() && c == ctx as usize)
            || (ctx.is_null() && dev_ord >= 0 && r.dev.load(Ordering::Acquire) == dev_ord);
        if !matches {
            continue;
        }
        if r.ctx
            .compare_exchange(c, 1, Ordering::SeqCst, Ordering::Acquire)
            .is_err()
        {
            continue;
        }
        retire_one_ring(i, r, c, free_h, unload_mod);
    }
}

// ---------------------------------------------------------------------------
// Pushbuffer validation, slot reservation, and QMD crate-internal bridge
// ---------------------------------------------------------------------------
pub(crate) unsafe fn valid_pb(pb: *mut *mut c_void) -> bool {
    !pb.is_null() && (pb as usize) >= 0x10000 && pb.is_aligned() && !unsafe { *pb }.is_null()
}

fn reserve_slot_inner(r: &HwCtxRing, ring_idx: usize, out_slot: &mut u32) -> c_int {
    let mut tail = r.tail.load(Ordering::Relaxed);
    let mut head = r.cached_head.load(Ordering::Acquire);
    for _ in 0..1024 {
        if tail.wrapping_sub(head) >= (HW_RING_CAP - 64) as u64 {
            head = r.head.load(Ordering::Acquire);
            if tail.wrapping_sub(head) >= (HW_RING_CAP - 64) as u64 {
                drain_ring(ring_idx, false, false);
                head = r.head.load(Ordering::Acquire);
            }
            r.cached_head.store(head, Ordering::Release);
            if head > tail {
                tail = r.tail.load(Ordering::Relaxed);
                continue;
            }
            if tail - head >= HW_RING_CAP as u64 {
                ffi::lost_etbl();
                return -1;
            }
        }
        if tail == u64::MAX {
            ffi::lost_etbl();
            return -1;
        }
        match r
            .tail
            .compare_exchange_weak(tail, tail + 1, Ordering::Relaxed, Ordering::Relaxed)
        {
            Ok(_) => {
                *out_slot = (tail as usize & (HW_RING_CAP - 1)) as u32;
                return 0;
            }
            Err(cur) => tail = cur,
        }
    }
    ffi::lost_etbl();
    -1
}

pub(crate) fn ring_info(ridx: c_int) -> Option<(u64, c_int, u32)> {
    let r = ring_at(ridx)?;
    let gpu_va = unsafe { (*r.storage.get()).gpu_va };
    Some((
        gpu_va,
        r.dev.load(Ordering::Acquire),
        r.ctx_uid.load(Ordering::Acquire),
    ))
}

pub(crate) fn reserve_slot(ridx: c_int, out_slot: &mut u32) -> c_int {
    let Some(r) = ring_at(ridx) else {
        return -1;
    };
    reserve_slot_inner(r, ridx as usize, out_slot)
}

pub(crate) unsafe fn commit_slot(ridx: c_int, slot: u32, work: *const Work, state: u8) {
    let Some(r) = ring_at(ridx) else {
        return;
    };
    if (slot as usize) >= HW_RING_CAP {
        return;
    }
    let storage = unsafe { *r.storage.get() };
    if !work.is_null() && !storage.meta.is_null() {
        unsafe { *storage.meta.add(slot as usize) = *work };
    }
    if !storage.state.is_null() {
        unsafe { (*storage.state.add(slot as usize)).store(state, Ordering::Release) };
    }
}

pub(crate) unsafe fn match_graph_node(
    tpl: *mut Work,
    fn_va: u64,
    ordinal: u32,
    m: *mut QmdNodeMatch,
) -> bool {
    let Some(tls) = tls_ptr() else { return false };
    unsafe {
        graphs::etbl_graph_qmd_match(
            (*tls).g_launch_slot,
            core::ptr::addr_of_mut!((*tls).matched).cast::<u64>(),
            (*tls).g_node_seq,
            tpl,
            fn_va,
            ordinal,
            m,
        )
    }
}

pub(crate) fn etbl_fast_mask(ctx: *mut c_void) -> u64 {
    let k = ffi::kinds();
    if !scopes::scope_is_scoped() {
        k
    } else {
        scopes::scoped_mask(ctx, k)
    }
}

// ---------------------------------------------------------------------------
// Graph instantiate / launch / update hooks
// ---------------------------------------------------------------------------
fn extract_sync_args(
    action: u32,
    params: *const c_void,
    out_stream: &mut *mut c_void,
    out_event: &mut *mut c_void,
) {
    *out_stream = null_mut();
    *out_event = null_mut();
    if params.is_null() {
        return;
    }
    let p = params.cast::<*mut c_void>();
    unsafe {
        if action == 5 {
            *out_event = *p;
            *out_stream = *p.add(1);
        } else if action == 1 {
            *out_event = *p;
        } else if action == 2 {
            *out_stream = *p;
            *out_event = *p.add(1);
        } else if action == 3 {
            *out_stream = *p;
        }
    }
}

#[inline]
fn site_cb_enabled(pub_dom: u32, cbid: u32) -> bool {
    test_bit(&ETBL_CB_BITS, pub_dom, cbid)
}

#[inline]
fn api_enabled(pub_dom: u32, cbid: u32, mask: u64) -> bool {
    if test_bit(&ETBL_API_BITS, pub_dom, cbid) {
        return true;
    }
    scopes::scope_is_scoped() && (mask & (1u64 << (pub_dom + 3))) != 0
}

fn graph_begin_inst(ctx: *mut c_void, params: *const c_void, mask: u64) {
    let Some(tls) = tls_ptr() else { return };
    unsafe {
        (*tls).g_inst_slot = null_mut();
        (*tls).g_inst_out = null_mut();
        (*tls).g_inst_dyn = null_mut();
    }
    if params.is_null()
        || ctx.is_null()
        || (mask & ACT_GPU_ALL) == 0
        || graphs::graph_budget_val() == 0
    {
        return;
    }
    let p = params.cast::<*mut c_void>();
    let ph_exec = unsafe { *p }.cast::<*mut c_void>();
    let h_graph = unsafe { *p.add(1) };
    if ph_exec.is_null() || h_graph.is_null() {
        return;
    }
    let ridx = ensure_ring(ctx);
    let has_tramp = ridx >= 0 && qmd::qmd_has_tramp(ridx);
    let mut ds: *mut DynStamps = null_mut();
    let slot =
        unsafe { graphs::etbl_graph_inst_begin(ctx, h_graph, mask, ridx, has_tramp, &mut ds) };
    if slot.is_null() {
        return;
    }
    unsafe {
        (*tls).g_inst_slot = slot;
        (*tls).g_inst_out = ph_exec;
        (*tls).g_inst_dyn = ds;
    }
}

fn graph_end_inst(rc: c_int) {
    let Some(tls) = tls_ptr() else { return };
    let (slot, ph_exec, ds) = unsafe {
        let s = (*tls).g_inst_slot;
        let o = (*tls).g_inst_out;
        let d = (*tls).g_inst_dyn;
        (*tls).g_inst_slot = null_mut();
        (*tls).g_inst_out = null_mut();
        (*tls).g_inst_dyn = null_mut();
        (s, o, d)
    };
    if !slot.is_null() {
        unsafe { graphs::etbl_graph_inst_end(slot, ph_exec, ds, rc) };
    }
}

#[inline]
fn kernel_kind_from_mask(mask: u64) -> u32 {
    if (mask & ACT_10) != 0 {
        10
    } else if (mask & ACT_3) != 0 {
        3
    } else {
        0
    }
}

fn graph_launch_whole(
    tls: *mut EtblTls,
    ctx: *mut c_void,
    exec: *mut c_void,
    strm: *mut c_void,
    corr_id: u32,
) {
    let mut whole = crate::empty_work();
    let g_id = ffi::uid(exec);
    whole.kind = kernel_kind_from_mask(etbl_fast_mask(ctx));
    whole.id = corr_id;
    whole.name = c"<graph>".as_ptr() as usize;
    whole.grid = [1, 1, 1];
    whole.block = [1, 1, 1];
    let dev =
        ring_at(find_ring(ctx)).map_or_else(ffi::tls_device, |r| r.dev.load(Ordering::Acquire));
    whole.device = dev.max(0) as u32;
    whole.context = crate::registries::context_id(ctx);
    whole.stream = resolve_stream(
        ctx,
        ring_at(find_ring(ctx)),
        true,
        strm,
        strm,
        ffi::gettid(),
    );
    whole.graph = g_id.max(1);
    if whole.kind != 0 && !ffi::dyn_capturing(strm) {
        let prev = etbl_set_in_alloc(true);
        let ticket = unsafe {
            let lane = &mut *ffi::lane_ptr();
            timing::gpu_begin(ctx as usize, strm as usize as u64, &whole, lane)
        };
        unsafe { (*tls).whole_ticket = ticket };
        let _ = etbl_set_in_alloc(prev);
    }
    unsafe { (*tls).in_graph_replay = true };
}

fn graph_launch_qmd(
    tls: *mut EtblTls,
    ctx: *mut c_void,
    exec: *mut c_void,
    strm: *mut c_void,
    corr_id: u32,
    slot: *mut GraphEntry,
    node_count: u32,
) -> bool {
    let mut qidx = find_ring(ctx);
    if qidx < 0 {
        qidx = ensure_ring(ctx);
    }
    let Some(qr) = ring_at(qidx) else {
        return false;
    };
    if !qmd::qmd_has_tramp(qidx) {
        return false;
    }
    let mut w = crate::empty_work();
    w.id = corr_id;
    w.device = qr.dev.load(Ordering::Acquire) as u32;
    w.context = qr.ctx_uid.load(Ordering::Acquire);
    w.stream = resolve_stream(
        ctx,
        ring_at(find_ring(ctx)),
        true,
        strm,
        strm,
        ffi::gettid(),
    );
    w.graph = ffi::uid(exec).max(1);
    unsafe {
        (*tls).g_launch_work = w;
        (*tls).g_qmd_ring = qidx;
        (*tls).g_qmd_kind = kernel_kind_from_mask(etbl_fast_mask(ctx));
        (*tls).g_launch_slot = slot;
        if !slot.is_null() {
            let words = ((node_count as usize).saturating_add(63) / 64).min(GRAPH_MAX_NODES / 64);
            core::ptr::write_bytes(
                core::ptr::addr_of_mut!((*tls).matched).cast::<u64>(),
                0,
                words,
            );
        }
        (*tls).in_graph_qmd = true;
    }
    true
}

fn graph_begin_launch(domain: u32, cbid: u32, cb: &EtblApiCbData, tls: *mut EtblTls, tid: u32) {
    // Runtime and driver launches share the exec/stream ABI. Only the frame
    // that starts timing may use the TLS ticket or lock the graph entry.
    if unsafe { (*tls).g_launch_depth } != 0 {
        return;
    }
    let ctx = cb.context;
    let params = cb.function_params;
    let mut strm = null_mut();
    if !api_stream(domain, cbid, params, &mut strm) {
        return;
    }
    let exec = unsafe { *params.cast::<*mut c_void>() };
    if exec.is_null() {
        return;
    }
    let corr_id = unsafe { (*tls).corr_id };
    unsafe {
        (*tls).g_launch_depth = (*tls).depth;
        (*tls).g_launch_slot = null_mut();
        (*tls).in_graph_replay = false;
        (*tls).in_graph_qmd = false;
        (*tls).g_node_seq = 0;
    }
    let mut info = EtblGraphLaunchInfo::zeroed();
    let slot = unsafe { graphs::etbl_graph_launch_lock(exec, &mut info) };
    if GRAPH_WHOLE.load(Ordering::Acquire) || (!slot.is_null() && info.whole) {
        if !slot.is_null() {
            unsafe { graphs::etbl_graph_unlock(slot) };
        }
        graph_launch_whole(tls, ctx, exec, strm, corr_id);
        return;
    }
    if !ctx.is_null()
        && qmd::qmd_is_ready()
        && (slot.is_null() || info.hardware)
        && graph_launch_qmd(tls, ctx, exec, strm, corr_id, slot, info.count)
    {
        return;
    }
    if slot.is_null() || !info.has_dyn {
        if !slot.is_null() {
            unsafe { graphs::etbl_graph_unlock(slot) };
        }
        return;
    }
    unsafe { graphs::etbl_graph_launch_begin_dyn(slot) };
    let mask = scopes::scoped_mask(ctx, ffi::kinds());
    let r_ref = ring_at(find_ring(ctx));
    let mut w = crate::empty_work();
    w.kind = kernel_kind_from_mask(mask);
    w.id = corr_id;
    w.device = r_ref.map_or(0, |r| r.dev.load(Ordering::Acquire) as u32);
    w.context = if ctx.is_null() {
        1
    } else {
        crate::registries::context_id(ctx)
    };
    w.stream = resolve_stream(ctx, r_ref, true, strm, strm, tid);
    w.graph = ffi::uid(exec).max(1);
    unsafe {
        (*tls).g_launch_work = w;
        (*tls).g_launch_mask = mask;
        (*tls).g_launch_slot = slot;
        (*tls).in_graph_replay = true;
    }
}

fn graph_end_launch(rc: c_int) {
    let Some(tls) = tls_ptr() else { return };
    if unsafe { (*tls).g_launch_depth != (*tls).depth } {
        return;
    }
    unsafe { (*tls).g_launch_depth = 0 };
    let ticket = unsafe { (*tls).whole_ticket };
    if ticket != 0 {
        let prev = etbl_set_in_alloc(true);
        unsafe { timing::gpu_end_rs(ticket, rc == 0, 0, 0) };
        unsafe { (*tls).whole_ticket = 0 };
        let _ = etbl_set_in_alloc(prev);
    }
    let slot = unsafe { (*tls).g_launch_slot };
    unsafe {
        (*tls).g_launch_slot = null_mut();
        (*tls).in_graph_replay = false;
        (*tls).in_graph_qmd = false;
    }
    if !slot.is_null() {
        let work = unsafe { (*tls).g_launch_work };
        let mask = unsafe { (*tls).g_launch_mask };
        unsafe { graphs::etbl_graph_launch_end(slot, &work, mask, rc) };
    }
}

fn graph_destroy(params: *const c_void) {
    if !params.is_null() {
        let exec = unsafe { *params.cast::<*mut c_void>() };
        unsafe { graphs::etbl_graph_destroy_exec(exec) };
    }
}

unsafe fn attribute_node(tls: *mut EtblTls, work: *mut Work, fn_va: u64) {
    unsafe {
        graphs::etbl_graph_attribute_node(
            (*tls).g_launch_slot,
            core::ptr::addr_of_mut!((*tls).matched).cast::<u64>(),
            (*tls).g_node_seq,
            work,
            fn_va,
        );
    }
}

fn ctx_uid(tls: *mut EtblTls, ctx: *mut c_void) -> u32 {
    if ctx.is_null() {
        return 1;
    }
    let last_ctx = unsafe { (*tls).last_ctx };
    let last_ring = unsafe { (*tls).last_ring };
    if last_ctx == ctx {
        if let Some(r) = ring_at(last_ring) {
            if r.ctx.load(Ordering::Acquire) == ctx as usize {
                return r.ctx_uid.load(Ordering::Acquire);
            }
        }
    }
    crate::registries::context_id(ctx)
}

fn update_begin(id: u32, params: *const c_void, tls: *mut EtblTls) {
    if params.is_null() || (id != 561 && id != 696) {
        return;
    }
    let p = params.cast::<*mut c_void>();
    let mut g: *mut GraphEntry = null_mut();
    let rep = unsafe { graphs::etbl_graph_update_begin(*p, *p.add(1), &mut g) };
    if !g.is_null() {
        unsafe {
            (*tls).updating = g;
            (*tls).replacement = rep;
        }
    }
}

fn update_end(id: u32, params: *const c_void, mut rc: c_int, tls: *mut EtblTls) {
    let full = id == 561 || id == 696;
    let p = params.cast::<*mut c_void>();
    if rc == 0 && full && !p.is_null() {
        let res_ptr = unsafe { *p.add(if id == 561 { 3 } else { 2 }) }.cast::<c_int>();
        if !res_ptr.is_null() {
            rc = unsafe { *res_ptr };
        }
    }
    let updating = unsafe { (*tls).updating };
    if full && !updating.is_null() {
        let candidate = unsafe { (*tls).replacement };
        unsafe {
            (*tls).updating = null_mut();
            (*tls).replacement = null_mut();
        }
        let new_graph = if p.is_null() {
            null_mut()
        } else {
            unsafe { *p.add(1) }
        };
        unsafe { graphs::etbl_graph_update_commit(updating, new_graph, candidate, rc) };
    } else if rc == 0 && !p.is_null() {
        let mut eff_id = id;
        let mut value = unsafe { *p.add(2) }.cast_const();
        if eff_id == 714 && !value.is_null() {
            let node_type = unsafe { value.cast::<c_int>().read_unaligned() };
            if let Some((mapped_id, byte_off, deref)) = hw_stamp::etbl_update_v2_dispatch(node_type)
            {
                eff_id = mapped_id;
                value = unsafe { value.cast::<u8>().add(byte_off).cast() };
                if deref {
                    value = unsafe { value.cast::<*const c_void>().read_unaligned() };
                }
            } else {
                value = unsafe { value.cast::<u8>().add(16).cast() };
            }
        }
        unsafe { graphs::etbl_graph_update_node(*p, *p.add(1), value, eff_id, full) };
    }
}

// ---------------------------------------------------------------------------
// API stream extraction, capture tracking, and driver/runtime hooks
// ---------------------------------------------------------------------------
fn api_stream(domain: u32, id: u32, params: *const c_void, out: &mut *mut c_void) -> bool {
    if params.is_null() {
        return false;
    }
    let args = params.cast::<*mut c_void>();
    let slot = activity::etbl_stream_arg_slot(domain, id);
    if slot >= 0 {
        let raw = unsafe { *args.add(slot as usize) };
        *out = if raw.is_null() && hw_stamp::etbl_is_ptsz_api(domain, id) {
            2usize as *mut c_void
        } else {
            raw
        };
        return true;
    }
    if slot == -2 {
        let cfg = unsafe { *args };
        if cfg.is_null() {
            return false;
        }
        let s = if domain == 7 {
            unsafe { (*cfg.cast::<RuntimeLaunchConfig>()).stream }
        } else {
            unsafe { (*cfg.cast::<DriverLaunchConfig>()).stream }
        };
        *out = if s.is_null() && hw_stamp::etbl_is_ptsz_api(domain, id) {
            2usize as *mut c_void
        } else {
            s
        };
        return true;
    }
    false
}

fn capture_leaf(domain: u32, id: u32, params: *const c_void) {
    if params.is_null()
        || ffi::capture_depth() == 0
        || activity::etbl_sync_stream_arg_slot(domain, id) >= 0
    {
        return;
    }
    let mut stream = null_mut();
    if !api_stream(domain, id, params, &mut stream) {
        return;
    }
    let Some(info) =
        (unsafe { load_fn::<CaptureInfoFn>(&SYM_CAP_INFO, c"cuStreamGetCaptureInfo_v2") })
    else {
        return;
    };
    let mut status: c_int = 0;
    let mut seq: u64 = 0;
    let mut graph = null_mut();
    let mut deps: *const u64 = null();
    let mut n: usize = 0;
    let prev_alloc = etbl_set_in_alloc(true);
    if unsafe { info(stream, &mut status, &mut seq, &mut graph, &mut deps, &mut n) } == 0
        && status == 1
        && !graph.is_null()
        && n == 1
        && !deps.is_null()
    {
        let _ = graphs::capture_stream(graph, unsafe { *deps }, stream);
    }
    let _ = etbl_set_in_alloc(prev_alloc);
}

fn driver_enter_hooks(cbid: u32, cb: &EtblApiCbData, tls: *mut EtblTls, mask: u64, tid: u32) {
    if hw_stamp::etbl_is_graph_inst(cbid) {
        graph_begin_inst(cb.context, cb.function_params, mask);
    } else if cbid == 514 || cbid == 515 {
        graph_begin_launch(6, cbid, cb, tls, tid);
    } else if hw_stamp::etbl_is_graph_update(cbid) {
        unsafe { (*tls).update_driver = true };
        update_begin(cbid, cb.function_params, tls);
    } else if cbid == 11 || cbid == 322 {
        if !cb.function_params.is_null() {
            let ctx = unsafe { *cb.function_params.cast::<*mut c_void>() };
            if !ctx.is_null() {
                etbl_retire_ctx(ctx, -1);
            }
        }
    } else if (cbid == 389 || cbid == 545) && !cb.function_params.is_null() {
        let dev = unsafe { *cb.function_params.cast::<c_int>() };
        etbl_retire_ctx(null_mut(), dev);
    }
}

fn check_stream_capture_add(s: *mut c_void) {
    let prev = etbl_set_in_alloc(true);
    let cap = ffi::dyn_capturing(s);
    let _ = etbl_set_in_alloc(prev);
    if cap {
        cap_stream_add(s);
    }
}

fn driver_exit_capture(cbid: u32, rc: c_int, params: *const c_void) {
    let Some(tls) = tls_ptr() else { return };
    if matches!(cbid, 495 | 496 | 539 | 540 | 720 | 721) {
        unsafe { (*tls).capture_driver = true };
        if rc == 0 && !params.is_null() {
            cap_stream_add(unsafe { *params.cast::<*mut c_void>() });
        }
        ffi::capture_change(rc, true);
        etbl_sync_domains();
    } else if cbid == 497 || cbid == 498 {
        unsafe { (*tls).capture_driver = true };
        if activity::capture_should_remove_stream(rc) && !params.is_null() {
            cap_stream_del(unsafe { *params.cast::<*mut c_void>() });
        }
        ffi::capture_change(rc, false);
        if ffi::capture_depth() == 0 {
            cap_stream_clear();
        }
        etbl_sync_domains();
    } else if rc == 0
        && ffi::capture_depth() != 0
        && (cbid == 295 || cbid == 436)
        && !params.is_null()
    {
        check_stream_capture_add(unsafe { *params.cast::<*mut c_void>() });
    }
}

fn driver_exit_hooks(cbid: u32, rc: c_int, params: *const c_void) {
    if rc == 0 && ffi::capture_depth() != 0 {
        capture_leaf(6, cbid, params);
    }
    if hw_stamp::etbl_is_graph_inst(cbid) {
        graph_end_inst(rc);
    } else if cbid == 514 || cbid == 515 {
        graph_end_launch(rc);
    } else if hw_stamp::etbl_is_graph_update(cbid) {
        if let Some(tls) = tls_ptr() {
            update_end(cbid, params, rc, tls);
        }
    } else if rc == 0 && cbid == 516 {
        qmd::qmd_bump_cache_gen();
        graph_destroy(params);
    } else if rc == 0 && cbid == 517 && !params.is_null() {
        graphs::capture_forget(unsafe { *params.cast::<*mut c_void>() });
    } else {
        driver_exit_capture(cbid, rc, params);
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_sync(
    tls: *mut EtblTls,
    d: usize,
    act: u32,
    ctx: *mut c_void,
    ctx_uid_val: u32,
    mask: u64,
    start: u64,
    end: u64,
    rc: c_int,
    tid: u32,
) {
    let st = unsafe { (*tls).api_stream[d] };
    let ev = unsafe { (*tls).api_event[d] };
    let ev_id = if ev.is_null() { u32::MAX } else { ffi::uid(ev) };
    let id = unsafe { (*tls).api_cbid[d] };
    let dom = unsafe { (*tls).api_dom[d] };
    let corr_id = unsafe { (*tls).corr_id };
    let ptsz = hw_stamp::etbl_is_ptsz_api(if dom == 2 { 7 } else { 6 }, id);
    let mut stream_id = 0u32;
    if matches!(act, 2 | 3 | 5) {
        if (st.is_null() && ptsz) || (st as usize) == 2 {
            stream_id = tid;
        } else {
            let r = ring_at(find_ring(ctx));
            stream_id = resolve_stream(ctx, r, true, st, st, tid);
        }
    }
    if !crate::dispatch::report_sync(dom, id, rc) {
        return;
    }
    if act == 5 {
        if rc == 0 && (mask & (ACT_36 | ACT_38)) != 0 {
            ffi::event_seq_store(ev_id, corr_id as u64);
        }
        if rc == 0 && (mask & ACT_36) != 0 {
            let mut w = crate::empty_work();
            w.kind = 36;
            w.id = corr_id;
            w.context = ctx_uid_val;
            w.stream = stream_id;
            w.event = ev_id;
            w.sequence = corr_id as u64;
            emit_event(
                ctx,
                if ptsz && st.is_null() {
                    2usize as *mut c_void
                } else {
                    st
                },
                &w,
            );
        }
    } else if (mask & ACT_38) != 0 {
        let seq = if ev.is_null() {
            0
        } else {
            ffi::event_seq_load(ev_id)
        };
        let mut w = crate::empty_work();
        w.kind = 38;
        w.id = corr_id;
        w.context = ctx_uid_val;
        w.stream = if act == 1 || act == 4 {
            u32::MAX
        } else {
            stream_id
        };
        w.detail = act;
        w.event = ev_id;
        w.sequence = seq;
        crate::emit_work_rs(&w, start, end, rc);
    }
}

fn emit_event(ctx: *mut c_void, stream: *mut c_void, work: &Work) {
    if crate::state::EVENT_TIME.load(Ordering::Acquire) && !etbl_stream_capturing(stream) {
        let ticket = unsafe {
            timing::gpu_begin(
                ctx as usize,
                stream as u64,
                work,
                &mut *crate::state::lane_ptr(),
            )
        };
        if ticket != 0 {
            unsafe { timing::gpu_end_rs(ticket, true, 0, 0) };
            return;
        }
    }
    crate::emit_work_rs(work, 0, 0, 0);
}

#[allow(clippy::too_many_arguments)]
fn invoke_sub(
    sub: *const c_void,
    site: u32,
    pub_dom: u32,
    norm_cbid: u32,
    cb: &EtblApiCbData,
    result: *mut c_int,
    ctx_uid_val: u32,
    corr_id: u32,
) {
    let info = CallbackInfo {
        site,
        name: cb.function_name,
        params: cb.function_params,
        result,
        kernel_name: cb.symbol_name,
        context: cb.context,
        uid: ctx_uid_val,
        data: cb.correlation_data,
        id: corr_id,
    };
    if ffi::callback_enter() {
        unsafe { ffi::invoke_subscriber(sub, pub_dom, norm_cbid, &info) };
        unsafe { ffi::callback_leave() };
    }
}

fn on_nested_driver(cbid: u32, cb: &EtblApiCbData, site: u32, tls: *mut EtblTls, tid: u32) -> bool {
    let depth = unsafe { (*tls).depth };
    if site == 0 && depth > 0 {
        unsafe { (*tls).depth = depth + 1 };
        if cbid >= 495 || cbid == 11 || cbid == 322 || cbid == 389 {
            let mask = etbl_fast_mask(cb.context);
            driver_enter_hooks(cbid, cb, tls, mask, tid);
        }
        if !cb.context.is_null() && find_ring(cb.context) < 0 {
            let mask = etbl_fast_mask(cb.context);
            if (mask & ACT_GPU_ALL) != 0 {
                let _ = ensure_ring(cb.context);
            }
        }
        return true;
    }
    if site != 0 && depth > 1 {
        if cbid >= 495 || ffi::capture_depth() != 0 {
            let rc = if cb.function_return_value.is_null() {
                0
            } else {
                unsafe { *cb.function_return_value.cast::<c_int>() }
            };
            driver_exit_hooks(cbid, rc, cb.function_params);
        }
        unsafe { (*tls).depth = depth - 1 };
        return true;
    }
    false
}

fn init_outer_stream(domain: u32, norm_cbid: u32, cb: &EtblApiCbData, tls: *mut EtblTls) {
    let mut api_s = null_mut();
    if api_stream(domain, norm_cbid, cb.function_params, &mut api_s) {
        unsafe {
            (*tls).api_stream_handle = api_s;
            (*tls).api_stream_known = true;
        }
        if (api_s as usize) > 2 && !etbl_is_default_stream(cb.context, api_s) {
            ensure_stream_prio(api_s, ffi::uid(api_s));
        }
        if ffi::capture_depth() != 0 {
            let prev = etbl_set_in_alloc(true);
            let cap = ffi::dyn_capturing(api_s);
            let _ = etbl_set_in_alloc(prev);
            unsafe {
                (*tls).api_capturing = cap;
                (*tls).api_capturing_known = true;
            }
            if cap {
                cap_stream_add(api_s);
            }
        }
        return;
    }
    if domain == 7 && (norm_cbid == 31 || norm_cbid == 49) {
        unsafe {
            (*tls).api_stream_handle = null_mut();
            (*tls).api_stream_known = true;
        }
    } else if domain == 7 && (norm_cbid == 215 || norm_cbid == 233) {
        unsafe {
            (*tls).api_stream_handle = 2usize as *mut c_void;
            (*tls).api_stream_known = true;
        }
    }
}

fn on_api_enter_outer(
    domain: u32,
    norm_cbid: u32,
    cb: &EtblApiCbData,
    tls: *mut EtblTls,
    cb_on: bool,
    api_on: bool,
) {
    unsafe {
        (*tls).corr_id = ffi::qmd_next_corr_id();
        (*tls).capture_driver = false;
        (*tls).outer_reported = domain == 7 && (cb_on || api_on);
        (*tls).in_memcpy = false;
        (*tls).api_stream_handle = null_mut();
        (*tls).api_stream_known = false;
        (*tls).api_capturing = false;
        (*tls).api_capturing_known = false;
        (*tls).update_driver = false;
    }
    init_outer_stream(domain, norm_cbid, cb, tls);
    if domain == 7 && hw_stamp::etbl_is_runtime_memcpy(norm_cbid) && !cb.function_params.is_null() {
        let p = cb.function_params.cast::<usize>();
        let td = ffi::dispatch_transfer_detail();
        let detail = if (td & 0xff) != 0 {
            td
        } else {
            unsafe {
                ffi::resolve_rt_memcpy_detail(
                    (*p) as *const c_void,
                    (*p.add(1)) as *const c_void,
                    (*p.add(3)) as u32,
                )
            }
        };
        unsafe {
            (*tls).in_memcpy = true;
            (*tls).api_mc_bytes = (*p.add(2)) as u64;
            (*tls).api_mc_detail = detail;
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn record_api_frame(
    tls: *mut EtblTls,
    d: u32,
    pub_dom: u32,
    norm_cbid: u32,
    api_on: bool,
    cb_on: bool,
    cb: &EtblApiCbData,
) -> u32 {
    let mut ctx_uid_val = if cb_on || api_on {
        ctx_uid(tls, cb.context)
    } else {
        1
    };
    if d >= 4 {
        return ctx_uid_val;
    }
    let di = d as usize;
    let act = if d == 0 {
        if crate::dispatch::implicit(etbl_fast_mask(cb.context), pub_dom, norm_cbid) {
            4
        } else {
            hw_stamp::sync_action(pub_dom, norm_cbid)
                .max(crate::dispatch::query_action(pub_dom, norm_cbid))
        }
    } else {
        0
    };
    if act != 0 && !cb_on {
        ctx_uid_val = ctx_uid(tls, cb.context);
    }
    unsafe {
        (*tls).api_start[di] = if api_on
            || act != 0
            || (crate::api::LATENCY_TIMESTAMPS.load(Ordering::Relaxed)
                && rupti::cupti_ops::launch_dims_kind(pub_dom + 5, norm_cbid) != 0)
        {
            ffi::timestamp()
        } else {
            0
        };
        (*tls).api_dom[di] = pub_dom;
        (*tls).api_cbid[di] = norm_cbid;
        (*tls).api_sync[di] = act;
        (*tls).api_ctx_uid[di] = ctx_uid_val;
        (*tls).api_tid[di] = crate::state::current_record_tid();
        let mut frame_stream = (*tls).api_stream_handle;
        if di != 0 {
            api_stream(
                pub_dom + 5,
                norm_cbid,
                cb.function_params,
                &mut frame_stream,
            );
        }
        (*tls).frame_stream[di] = frame_stream;
        (*tls).api_flags[di] = u8::from(api_on) | (u8::from(cb_on) << 1);
        if act != 0 {
            let mut st = null_mut();
            let mut ev = null_mut();
            extract_sync_args(act, cb.function_params, &mut st, &mut ev);
            (*tls).api_stream[di] = st;
            (*tls).api_event[di] = ev;
        }
    }
    ctx_uid_val
}

#[allow(clippy::too_many_arguments)]
fn on_api_enter(
    domain: u32,
    cbid: u32,
    pub_dom: u32,
    norm_cbid: u32,
    mask: u64,
    cb: &EtblApiCbData,
    tls: *mut EtblTls,
    tid: u32,
) {
    remember_cb_name(pub_dom, norm_cbid, cb.function_name);
    let d = unsafe { (*tls).depth };
    let sub = ffi::subscriber_ptr();
    let cb_on = !sub.is_null() && site_cb_enabled(pub_dom, norm_cbid);
    let api_on = api_enabled(pub_dom, norm_cbid, mask);
    if d == 0 {
        on_api_enter_outer(domain, norm_cbid, cb, tls, cb_on, api_on);
    }
    if !cb.context.is_null() && find_ring(cb.context) < 0 && (mask & ACT_GPU_ALL) != 0 {
        let _ = ensure_ring(cb.context);
    }
    let ctx_uid_val = record_api_frame(tls, d, pub_dom, norm_cbid, api_on, cb_on, cb);
    unsafe { (*tls).depth = d + 1 };
    if domain == 6 && (cbid >= 495 || cbid == 11 || cbid == 322 || cbid == 389) {
        driver_enter_hooks(cbid, cb, tls, mask, tid);
    } else if domain == 7 && matches!(norm_cbid, 311 | 312) {
        graph_begin_launch(domain, norm_cbid, cb, tls, tid);
    } else if domain == 7 && hw_stamp::etbl_runtime_graph_update_to_driver(norm_cbid).is_some() {
        unsafe { (*tls).update_driver = false };
    }
    if cb_on && ffi::can_call() {
        invoke_sub(
            sub,
            0,
            pub_dom,
            norm_cbid,
            cb,
            cb.function_return_value.cast::<c_int>(),
            ctx_uid_val,
            unsafe { (*tls).corr_id },
        );
    }
}

fn maybe_runtime_graph_update(
    norm_cbid: u32,
    rc: c_int,
    params: *const c_void,
    tls: *mut EtblTls,
) -> bool {
    let Some(drv_id) = hw_stamp::etbl_runtime_graph_update_to_driver(norm_cbid) else {
        return false;
    };
    if !unsafe { (*tls).update_driver } {
        update_end(drv_id, params, rc, tls);
    }
    unsafe { (*tls).update_driver = false };
    true
}

fn runtime_exit_hooks(
    cbid: u32,
    norm_cbid: u32,
    rc: c_int,
    params: *const c_void,
    tls: *mut EtblTls,
) {
    if matches!(norm_cbid, 311 | 312) {
        graph_end_launch(rc);
        return;
    }
    if maybe_runtime_graph_update(norm_cbid, rc, params, tls) {
        return;
    }
    if unsafe { (*tls).depth } != 1 {
        return;
    }
    let begin = matches!(cbid, 315 | 316 | 452 | 453);
    let end = cbid == 319 || cbid == 320;
    if !unsafe { (*tls).capture_driver }
        && ((begin && rc == 0) || (end && activity::capture_should_remove_stream(rc)))
    {
        if !params.is_null() {
            let s = unsafe { *params.cast::<*mut c_void>() };
            if begin {
                cap_stream_add(s);
            } else {
                cap_stream_del(s);
            }
        }
        ffi::capture_change(rc, begin);
        if ffi::capture_depth() == 0 {
            cap_stream_clear();
        }
        etbl_sync_domains();
    }
    if rc == 0 && ffi::capture_depth() != 0 && (cbid == 147 || cbid == 247) && !params.is_null() {
        check_stream_capture_add(unsafe { *params.cast::<*mut c_void>() });
    }
    if rc == 0 && matches!(norm_cbid, 211 | 214 | 269 | 270 | 430 | 431) {
        capture_leaf(7, norm_cbid, params);
    }
}

fn reset_outer_tls(tls: *mut EtblTls) {
    unsafe {
        abort_held_rings(tls);
        (*tls).outer_reported = false;
        (*tls).in_memcpy = false;
        (*tls).api_mc_detail = 0;
        (*tls).api_stream_handle = null_mut();
        (*tls).api_stream_known = false;
        (*tls).api_capturing = false;
        (*tls).api_capturing_known = false;
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_api_record(
    pub_dom: u32,
    norm_cbid: u32,
    start: u64,
    end: u64,
    pid: u32,
    tid: u32,
    corr_id: u32,
    rc: c_int,
    mask: u64,
    scope: (u32, u32),
) {
    let rec: [u64; 5] = [
        ((pub_dom + 3) as u64) | ((norm_cbid as u64) << 32),
        start,
        end,
        (pid as u64) | ((tid as u64) << 32),
        (corr_id as u64) | (((rc as u32) as u64) << 32),
    ];
    let ext = ffi::ext_stack_reset_and_get((mask & ACT_39) != 0);
    unsafe { crate::emit_api_rs(&rec, ext.as_ref(), scope) };
}

#[allow(clippy::too_many_arguments)]
fn on_api_exit(
    domain: u32,
    cbid: u32,
    pub_dom: u32,
    norm_cbid: u32,
    mask: u64,
    cb: &EtblApiCbData,
    tls: *mut EtblTls,
    pid: u32,
    tid: u32,
) {
    let mut rc = if cb.function_return_value.is_null() {
        0
    } else {
        unsafe { *cb.function_return_value.cast::<c_int>() }
    };
    if domain == 6 && (cbid >= 495 || ffi::capture_depth() != 0) {
        driver_exit_hooks(cbid, rc, cb.function_params);
    }
    if domain == 7 {
        runtime_exit_hooks(cbid, norm_cbid, rc, cb.function_params, tls);
    }
    let d = unsafe { (*tls).depth }.saturating_sub(1);
    unsafe { (*tls).depth = d };
    let api_stream_handle = unsafe {
        (*tls)
            .frame_stream
            .as_slice()
            .get(d as usize)
            .copied()
            .unwrap_or((*tls).api_stream_handle)
    };
    if d == 0 {
        reset_outer_tls(tls);
    }
    let di = d as usize;
    let (api_on, cb_on, act) = if d < 4 {
        let flags = unsafe { (*tls).api_flags[di] };
        ((flags & 1) != 0, (flags & 2) != 0, unsafe {
            (*tls).api_sync[di]
        })
    } else {
        (
            api_enabled(pub_dom, norm_cbid, mask),
            site_cb_enabled(pub_dom, norm_cbid),
            0,
        )
    };
    let end_raw = if api_on || act != 0 {
        ffi::timestamp()
    } else {
        0
    };
    let start = if d < 4 {
        unsafe { (*tls).api_start[di] }
    } else {
        end_raw
    };
    let end = end_raw.max(start);
    let corr_id = unsafe { (*tls).corr_id };
    if api_on {
        let stream = resolve_stream(
            cb.context,
            ring_at(find_ring(cb.context)),
            true,
            api_stream_handle,
            api_stream_handle,
            tid,
        );
        emit_api_record(
            pub_dom,
            norm_cbid,
            start,
            end,
            pid,
            if d < 4 {
                unsafe { (*tls).api_tid[di] }
            } else {
                crate::state::record_tid(tid)
            },
            corr_id,
            rc,
            mask,
            (ctx_uid(tls, cb.context), stream),
        );
    }
    let ctx_uid_val = if d < 4 {
        unsafe { (*tls).api_ctx_uid[di] }
    } else {
        ctx_uid(tls, cb.context)
    };
    if act != 0 && d < 4 {
        emit_sync(
            tls,
            di,
            act,
            cb.context,
            ctx_uid_val,
            mask,
            start,
            end,
            rc,
            tid,
        );
    }
    if cb_on {
        let sub = ffi::subscriber_ptr();
        if !sub.is_null() && ffi::can_call() {
            invoke_sub(
                sub,
                1,
                pub_dom,
                norm_cbid,
                cb,
                &mut rc,
                ctx_uid_val,
                corr_id,
            );
        }
    }
}

fn on_api(domain: u32, cbid: u32, cb: &EtblApiCbData, tls: *mut EtblTls, pid: u32, tid: u32) {
    let site = cb.callback_site;
    if domain == 6
        && unsafe { (*tls).outer_reported && (*tls).api_dom[0] == 2 }
        && on_nested_driver(cbid, cb, site, tls, tid)
    {
        return;
    }
    let pub_dom = hw_stamp::map_driver_domain(domain);
    let norm_cbid = if pub_dom == 2 {
        hw_stamp::normalize_runtime_cbid(cbid)
    } else {
        cbid
    };
    let mask = etbl_fast_mask(cb.context);
    if site == 0 {
        on_api_enter(domain, cbid, pub_dom, norm_cbid, mask, cb, tls, tid);
    } else {
        on_api_exit(domain, cbid, pub_dom, norm_cbid, mask, cb, tls, pid, tid);
    }
}

// ---------------------------------------------------------------------------
// Hardware pushbuffer timestamp callbacks (kernel, memcpy, memset)
// ---------------------------------------------------------------------------
#[allow(clippy::too_many_arguments)]
unsafe fn finish_hw_stamp(
    ring_out: *mut c_int,
    held_out: *mut bool,
    slot: u32,
    ctx: *mut c_void,
    pb: *mut *mut c_void,
    engine: u32,
    fn_wfi: Option<EtblPbWfiFn>,
    fn_rel: EtblPbRelTsFn,
) {
    if !unsafe { *held_out } {
        return;
    }
    let ridx = unsafe { *ring_out };
    unsafe {
        *held_out = false;
        *ring_out = -1;
    }
    let Some(r) = ring_at(ridx) else {
        return;
    };
    let storage = unsafe { *r.storage.get() };
    let va = hw_stamp::slot_va(storage.gpu_va, slot as usize, true);
    let next_st = if !ctx.is_null()
        && unsafe { valid_pb(pb) }
        && match fn_wfi {
            Some(wfi) => unsafe { wfi(pb, ctx) == 0 },
            None => true,
        }
        && unsafe { fn_rel(ctx, engine, pb, va) == 0 }
    {
        HW_ST_LIVE
    } else {
        HW_ST_ABORT
    };
    if !storage.state.is_null() && (slot as usize) < HW_RING_CAP {
        unsafe { (*storage.state.add(slot as usize)).store(next_st, Ordering::Release) };
    }
    release_ring(ridx);
}

unsafe fn on_kernel_enter(w: *const u64, tls: *mut EtblTls) {
    unsafe {
        (*tls).k_stream = (*w.add(2)) as usize as *mut c_void;
        (*tls).k_func = (*w.add(4)) as usize as *mut c_void;
    }
    let mut grid = [0u32; 3];
    let mut block = [0u32; 3];
    let mut smem = 0u32;
    let depth = unsafe { (*tls).depth };
    if depth != 0 && unsafe { ffi::dispatch_launch_dims(&mut grid, &mut block, &mut smem) } {
        unsafe {
            (*tls).k_grid = grid;
            (*tls).k_block = block;
            (*tls).k_smem = smem;
        }
        if ETBL_DOM3_LAYOUT.load(Ordering::Relaxed) == 0 {
            let cal =
                unsafe { hw_stamp::dom3_calibrate(*w.add(5), *w.add(6), *w.add(7), grid, block) };
            if cal != 0 {
                ETBL_DOM3_LAYOUT.store(cal, Ordering::Release);
            }
        }
    } else {
        let layout = ETBL_DOM3_LAYOUT.load(Ordering::Acquire);
        let dims = unsafe { hw_stamp::dom3_decode_dims(layout, *w.add(5), *w.add(6), *w.add(7)) };
        unsafe {
            (*tls).k_grid = [dims[0], dims[1], dims[2]];
            (*tls).k_block = [dims[3], dims[4], dims[5]];
            (*tls).k_smem = if depth != 0 {
                ffi::dispatch_shared_bytes()
            } else {
                0
            };
        }
    }
}

struct HwBeginSlot {
    ridx: c_int,
    ring: &'static HwCtxRing,
    slot: u32,
    mask: u64,
    cid: u32,
}

fn prepare_hw_slot(
    ctx: *mut c_void,
    pb: *mut *mut c_void,
    want: u64,
    tls: *mut EtblTls,
) -> Option<HwBeginSlot> {
    let mask = etbl_fast_mask(ctx);
    if (mask & want) == 0 || ctx.is_null() || !unsafe { valid_pb(pb) } {
        return None;
    }
    let ridx = acquire_ring(ctx);
    let ring = ring_at(ridx)?;
    let mut slot = 0u32;
    if reserve_slot_inner(ring, ridx as usize, &mut slot) != 0 {
        release_ring(ridx);
        return None;
    }
    let cid = if unsafe { (*tls).depth } != 0 {
        unsafe { (*tls).corr_id }
    } else {
        ffi::qmd_next_corr_id()
    };
    Some(HwBeginSlot {
        ridx,
        ring,
        slot,
        mask,
        cid,
    })
}

fn resolve_hw_stream(
    ctx: *mut c_void,
    r: &HwCtxRing,
    in_qmd: bool,
    tls: *mut EtblTls,
    strm: *mut c_void,
    tid: u32,
) -> u32 {
    let g_stream = unsafe { (*tls).g_launch_work.stream };
    if in_qmd && g_stream != 0 {
        return g_stream;
    }
    resolve_stream(
        ctx,
        Some(r),
        unsafe { (*tls).api_stream_known },
        unsafe { (*tls).api_stream_handle },
        strm,
        tid,
    )
}

#[allow(clippy::too_many_arguments)]
unsafe fn commit_hw_begin(
    hs: &HwBeginSlot,
    mut work: Work,
    ctx: *mut c_void,
    pb: *mut *mut c_void,
    engine: u32,
    fn_wfi: Option<EtblPbWfiFn>,
    fn_rel: EtblPbRelTsFn,
    in_qmd_attr: bool,
    tls: *mut EtblTls,
    ring_out: *mut c_int,
    held_out: *mut bool,
    slot_out: *mut u32,
) {
    unsafe { ffi::stamp_metadata(&mut work) };
    if in_qmd_attr {
        unsafe { attribute_node(tls, &mut work, 0) };
    }
    let storage = unsafe { *hs.ring.storage.get() };
    unsafe { *storage.meta.add(hs.slot as usize) = work };
    let va = hw_stamp::slot_va(storage.gpu_va, hs.slot as usize, false);
    let wfi_ok = match fn_wfi {
        Some(wfi) => unsafe { wfi(pb, ctx) == 0 },
        None => true,
    };
    if wfi_ok && unsafe { fn_rel(ctx, engine, pb, va) == 0 } {
        unsafe {
            *ring_out = hs.ridx;
            *held_out = true;
            *slot_out = hs.slot;
        }
    } else {
        unsafe { (*storage.state.add(hs.slot as usize)).store(HW_ST_ABORT, Ordering::Release) };
        release_ring(hs.ridx);
    }
}

unsafe fn on_kernel_begin(
    w: *const u64,
    fn_wfi: EtblPbWfiFn,
    fn_rel: EtblPbRelTsFn,
    tls: *mut EtblTls,
    tid: u32,
) {
    unsafe {
        abort_held_ring(
            core::ptr::addr_of_mut!((*tls).k_ring),
            core::ptr::addr_of_mut!((*tls).k_ring_held),
            (*tls).k_slot,
        );
    }
    let w2 = unsafe { (*w.add(2)) as usize as *mut c_void };
    let drv_strm = if !w2.is_null() {
        w2
    } else {
        unsafe { (*tls).k_stream }
    };
    let strm = if unsafe { (*tls).api_stream_known } {
        unsafe { (*tls).api_stream_handle }
    } else {
        drv_strm
    };
    if unsafe { (*tls).in_graph_replay || (*tls).in_graph_qmd } || etbl_stream_capturing(strm) {
        return;
    }
    let ctx = unsafe { (*w.add(1)) as usize as *mut c_void };
    let pb = unsafe { (*w.add(6)) as usize as *mut *mut c_void };
    let as_memcpy = unsafe { (*tls).in_memcpy };
    let want = if as_memcpy {
        ACT_1 | ACT_22
    } else {
        ACT_3 | ACT_10
    };
    let Some(hs) = prepare_hw_slot(ctx, pb, want, tls) else {
        return;
    };
    let mut work = crate::empty_work();
    work.id = hs.cid;
    work.device = hs.ring.dev.load(Ordering::Acquire) as u32;
    work.context = hs.ring.ctx_uid.load(Ordering::Acquire);
    work.stream = resolve_hw_stream(ctx, hs.ring, false, tls, drv_strm, tid);
    if as_memcpy {
        work.kind = 1;
        work.detail = unsafe { (*tls).api_mc_detail };
        work.bytes = unsafe { (*tls).api_mc_bytes };
        work.event = 1;
    } else {
        let w4 = unsafe { (*w.add(4)) as usize as *mut c_void };
        let func = if !w4.is_null() {
            w4
        } else {
            unsafe { (*tls).k_func }
        };
        let prev = etbl_set_in_alloc(true);
        let kname = ffi::dyn_kernel_name(func);
        let _ = etbl_set_in_alloc(prev);
        work.kind = kernel_kind_from_mask(hs.mask);
        work.name = kname as usize;
        work.grid = unsafe { (*tls).k_grid };
        work.block = unsafe { (*tls).k_block };
        work.dynamic = unsafe { (*tls).k_smem };
        if crate::api::LATENCY_TIMESTAMPS.load(Ordering::Relaxed) && unsafe { (*tls).depth } != 0 {
            work.bytes = unsafe { (*tls).api_start[0] };
            work.node = ffi::timestamp();
        }
    }
    unsafe {
        commit_hw_begin(
            &hs,
            work,
            ctx,
            pb,
            hw_stamp::pushbuf_engine(10, 0),
            Some(fn_wfi),
            fn_rel,
            false,
            tls,
            core::ptr::addr_of_mut!((*tls).k_ring),
            core::ptr::addr_of_mut!((*tls).k_ring_held),
            core::ptr::addr_of_mut!((*tls).k_slot),
        );
    }
}

unsafe fn on_kernel(
    cbid: u32,
    w: *const u64,
    fn_wfi: EtblPbWfiFn,
    fn_rel: EtblPbRelTsFn,
    tls: *mut EtblTls,
    tid: u32,
) {
    if unsafe { (*tls).in_graph_qmd } {
        return;
    }
    if cbid == 1 {
        unsafe { on_kernel_enter(w, tls) };
    } else if cbid == 4 {
        unsafe { on_kernel_begin(w, fn_wfi, fn_rel, tls, tid) };
    } else if cbid == 5 {
        let ctx = unsafe { (*w.add(1)) as usize as *mut c_void };
        let pb = unsafe { (*w.add(6)) as usize as *mut *mut c_void };
        unsafe {
            finish_hw_stamp(
                core::ptr::addr_of_mut!((*tls).k_ring),
                core::ptr::addr_of_mut!((*tls).k_ring_held),
                (*tls).k_slot,
                ctx,
                pb,
                hw_stamp::pushbuf_engine(10, 0),
                Some(fn_wfi),
                fn_rel,
            );
        }
    }
}

unsafe fn on_memcpy_begin(w: *const u64, fn_rel: EtblPbRelTsFn, tls: *mut EtblTls, tid: u32) {
    unsafe {
        abort_held_ring(
            core::ptr::addr_of_mut!((*tls).mc_ring),
            core::ptr::addr_of_mut!((*tls).mc_ring_held),
            (*tls).mc_slot,
        );
    }
    let w2 = unsafe { (*w.add(2)) as usize as *mut c_void };
    let strm = if !w2.is_null() {
        w2
    } else {
        unsafe { (*tls).mc_stream }
    };
    let in_qmd = unsafe { (*tls).in_graph_qmd };
    if unsafe { (*tls).in_graph_replay } || (!in_qmd && etbl_stream_capturing(strm)) {
        return;
    }
    let ctx = unsafe { (*w.add(1)) as usize as *mut c_void };
    let pb = unsafe { (*w.add(5)) as usize as *mut *mut c_void };
    let Some(hs) = prepare_hw_slot(ctx, pb, ACT_1 | ACT_22, tls) else {
        return;
    };
    let w3 = unsafe { *w.add(3) };
    let api_mc_det = unsafe { (*tls).api_mc_detail };
    let mut work = crate::empty_work();
    work.kind = 1;
    work.id = hs.cid;
    work.device = hs.ring.dev.load(Ordering::Acquire) as u32;
    work.context = hs.ring.ctx_uid.load(Ordering::Acquire);
    work.stream = resolve_hw_stream(ctx, hs.ring, in_qmd, tls, strm, tid);
    work.detail = if unsafe { (*tls).in_memcpy } && (api_mc_det & 0xff) != 0 {
        api_mc_det
    } else {
        activity::copy_detail(unsafe { (*tls).mc_dir })
    };
    work.bytes = if w3 != 0 {
        w3
    } else {
        unsafe { (*tls).mc_bytes }
    };
    work.event = 2;
    if in_qmd {
        let next = unsafe { (*tls).g_node_seq.wrapping_add(1) };
        unsafe { (*tls).g_node_seq = next };
        work.graph = unsafe { (*tls).g_launch_work.graph };
        work.node = next as u64;
    }
    unsafe {
        commit_hw_begin(
            &hs,
            work,
            ctx,
            pb,
            hw_stamp::pushbuf_engine(1, 2),
            None,
            fn_rel,
            in_qmd,
            tls,
            core::ptr::addr_of_mut!((*tls).mc_ring),
            core::ptr::addr_of_mut!((*tls).mc_ring_held),
            core::ptr::addr_of_mut!((*tls).mc_slot),
        );
    }
}

unsafe fn on_memcpy(cbid: u32, w: *const u64, fn_rel: EtblPbRelTsFn, tls: *mut EtblTls, tid: u32) {
    if cbid == 1 {
        unsafe {
            (*tls).mc_stream = (*w.add(2)) as usize as *mut c_void;
            (*tls).mc_bytes = *w.add(3);
            (*tls).mc_dir = (*w.add(4)) as u32;
        }
    } else if cbid == 2 {
        unsafe { on_memcpy_begin(w, fn_rel, tls, tid) };
    } else if cbid == 3 {
        let ctx = unsafe { (*w.add(1)) as usize as *mut c_void };
        let pb = unsafe { (*w.add(4)) as usize as *mut *mut c_void };
        unsafe {
            finish_hw_stamp(
                core::ptr::addr_of_mut!((*tls).mc_ring),
                core::ptr::addr_of_mut!((*tls).mc_ring_held),
                (*tls).mc_slot,
                ctx,
                pb,
                hw_stamp::pushbuf_engine(1, 2),
                None,
                fn_rel,
            );
        }
    }
}

unsafe fn on_memset_begin(w: *const u64, fn_rel: EtblPbRelTsFn, tls: *mut EtblTls, tid: u32) {
    unsafe {
        abort_held_ring(
            core::ptr::addr_of_mut!((*tls).ms_ring),
            core::ptr::addr_of_mut!((*tls).ms_ring_held),
            (*tls).ms_slot,
        );
    }
    let w2 = unsafe { (*w.add(2)) as usize as *mut c_void };
    let strm = if !w2.is_null() {
        w2
    } else {
        unsafe { (*tls).ms_stream }
    };
    let in_qmd = unsafe { (*tls).in_graph_qmd };
    if unsafe { (*tls).in_graph_replay } || (!in_qmd && etbl_stream_capturing(strm)) {
        return;
    }
    let ctx = unsafe { (*w.add(1)) as usize as *mut c_void };
    let pb = unsafe { (*w.add(9)) as usize as *mut *mut c_void };
    let Some(hs) = prepare_hw_slot(ctx, pb, ACT_2, tls) else {
        return;
    };
    let mut ms_bytes = unsafe { (*tls).ms_bytes };
    let mut ms_val = unsafe { (*tls).ms_val };
    unsafe {
        (*tls).ms_bytes = 0;
        (*tls).ms_val = 0;
    }
    if ms_bytes == 0 {
        ms_bytes = unsafe { *w.add(6) };
        ms_val = unsafe { (*w.add(7)) as u32 };
    }
    let mut work = crate::empty_work();
    work.kind = 2;
    work.id = hs.cid;
    work.device = hs.ring.dev.load(Ordering::Acquire) as u32;
    work.context = hs.ring.ctx_uid.load(Ordering::Acquire);
    work.stream = resolve_hw_stream(ctx, hs.ring, in_qmd, tls, strm, tid);
    work.detail = ms_val;
    work.bytes = ms_bytes;
    if in_qmd {
        let next = unsafe { (*tls).g_node_seq.wrapping_add(1) };
        unsafe { (*tls).g_node_seq = next };
        work.graph = unsafe { (*tls).g_launch_work.graph };
        work.node = next as u64;
    }
    let ms_eng = hw_stamp::pushbuf_engine(2, if in_qmd { 0 } else { 6 });
    unsafe {
        commit_hw_begin(
            &hs,
            work,
            ctx,
            pb,
            ms_eng,
            None,
            fn_rel,
            in_qmd,
            tls,
            core::ptr::addr_of_mut!((*tls).ms_ring),
            core::ptr::addr_of_mut!((*tls).ms_ring_held),
            core::ptr::addr_of_mut!((*tls).ms_slot),
        );
    }
}

unsafe fn on_memset(cbid: u32, w: *const u64, fn_rel: EtblPbRelTsFn, tls: *mut EtblTls, tid: u32) {
    if cbid == 3 {
        let (w5, w6, w7) = unsafe { (*w.add(5), *w.add(6), *w.add(7)) };
        let esz = (w5 as u32) as u64;
        unsafe {
            (*tls).ms_stream = (*w.add(2)) as usize as *mut c_void;
            (*tls).ms_bytes = esz.wrapping_mul(w6.max(1)).wrapping_mul(w7.max(1));
            (*tls).ms_val = (w5 >> 32) as u32;
        }
    } else if cbid == 1 {
        unsafe { on_memset_begin(w, fn_rel, tls, tid) };
    } else if cbid == 2 {
        let ctx = unsafe { (*w.add(1)) as usize as *mut c_void };
        let pb = unsafe { (*w.add(5)) as usize as *mut *mut c_void };
        let ms_eng =
            hw_stamp::pushbuf_engine(2, if unsafe { (*tls).in_graph_qmd } { 0 } else { 6 });
        unsafe {
            finish_hw_stamp(
                core::ptr::addr_of_mut!((*tls).ms_ring),
                core::ptr::addr_of_mut!((*tls).ms_ring_held),
                (*tls).ms_slot,
                ctx,
                pb,
                ms_eng,
                None,
                fn_rel,
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Primary ToolsCallback dispatcher
// ---------------------------------------------------------------------------
unsafe fn on_hw_domain(domain: u32, cbid: u32, cbdata: *const c_void, tls: *mut EtblTls, tid: u32) {
    if domain == 11 && cbid == 3 {
        let mut qa = QmdTlsArgs {
            in_graph_replay: unsafe { (*tls).in_graph_replay },
            in_graph_qmd: unsafe { (*tls).in_graph_qmd },
            g_qmd_ring: unsafe { (*tls).g_qmd_ring },
            g_qmd_kind: unsafe { (*tls).g_qmd_kind },
            depth: unsafe { (*tls).depth },
            corr_id: unsafe { (*tls).corr_id },
            g_launch_stream: unsafe { (*tls).g_launch_work.stream },
            g_launch_graph: unsafe { (*tls).g_launch_work.graph },
            g_node_seq: unsafe { core::ptr::addr_of_mut!((*tls).g_node_seq) },
            qmd_cache: unsafe { core::ptr::addr_of_mut!((*tls).qmd_cache) },
        };
        unsafe { qmd::qmd_on_graph_kernel(cbdata.cast::<u64>(), &mut qa) };
    } else if domain == 3 && !unsafe { (*tls).in_graph_qmd } {
        if let (Some(fn_wfi), Some(fn_rel)) = unsafe {
            (
                table_fn::<EtblPbWfiFn>(&ETBL_PB, 5),
                table_fn::<EtblPbRelTsFn>(&ETBL_PB, 29),
            )
        } {
            let prev = unsafe { (*tls).in_hw_cb };
            unsafe { (*tls).in_hw_cb = true };
            unsafe { on_kernel(cbid, cbdata.cast::<u64>(), fn_wfi, fn_rel, tls, tid) };
            unsafe { (*tls).in_hw_cb = prev };
        }
    } else if domain == 8 || domain == 9 {
        if let Some(fn_rel) = unsafe { table_fn::<EtblPbRelTsFn>(&ETBL_PB, 29) } {
            let prev = unsafe { (*tls).in_hw_cb };
            unsafe { (*tls).in_hw_cb = true };
            if domain == 8 {
                unsafe { on_memcpy(cbid, cbdata.cast::<u64>(), fn_rel, tls, tid) };
            } else {
                unsafe { on_memset(cbid, cbdata.cast::<u64>(), fn_rel, tls, tid) };
            }
            unsafe { (*tls).in_hw_cb = prev };
        }
    }
}

unsafe fn on_aux_domain(domain: u32, cbid: u32, cbdata: *const c_void) {
    if domain == 24 && cbid == 8 {
        let out = unsafe { *cbdata.cast::<u8>().add(0x30).cast::<*mut u32>() };
        if !out.is_null() {
            unsafe { *out = 1 };
        }
    } else if domain == 2 || domain == 5 {
        if domain == 2 && cbid == 1 && qmd::qmd_is_ready() {
            let c = unsafe { (*cbdata.cast::<u64>().add(1)) as usize as *mut c_void };
            if !c.is_null() {
                let _ = ensure_ring(c);
            }
        }
        let pub_dom = hw_stamp::map_driver_domain(domain);
        if (3..=4).contains(&pub_dom) {
            unsafe { scopes::emit_callback(pub_dom, cbid, cbdata) };
        }
    }
}

pub(crate) unsafe fn etbl_on_callback(
    _ud: *mut c_void,
    domain: u32,
    cbid: u32,
    cbdata: *const c_void,
) {
    if ffi::in_fork_child() || ffi::users_exiting() || cbdata.is_null() {
        return;
    }
    let Some(tls) = tls_ptr() else { return };
    if unsafe { (*tls).in_alloc } {
        return;
    }
    let (mut pid, mut tid) = (0u32, 0u32);
    unsafe { ffi::ensure_tid_pid(&mut pid, &mut tid) };
    if domain == 6 || domain == 7 {
        let cb = unsafe { &*cbdata.cast::<EtblApiCbData>() };
        on_api(domain, cbid, cb, tls, pid, tid);
    } else if matches!(domain, 3 | 8 | 9 | 11) {
        unsafe { on_hw_domain(domain, cbid, cbdata, tls, tid) };
    } else {
        unsafe { on_aux_domain(domain, cbid, cbdata) };
    }
}

// ---------------------------------------------------------------------------
// Export-table initialization, domain diffing, and finalization
// ---------------------------------------------------------------------------
fn probe_ptimer(pt: *const c_void) -> bool {
    let pt_arr = pt.cast::<*const c_void>();
    let Some(read_pt) =
        (unsafe { crate::fn_from_ptr::<EtblPtimerFn>((*pt_arr.add(6)).cast_mut()) })
    else {
        return false;
    };
    let probe_dev_fn = unsafe { load_fn::<GetDevFn>(&SYM_CTX_DEV, c"cuCtxGetDevice") };
    let mut pt_test = 0u64;
    let mut probe_dev: c_int = -1;
    if let Some(f) = probe_dev_fn {
        if unsafe { f(&mut probe_dev) == 0 }
            && probe_dev >= 0
            && unsafe { read_pt(probe_dev, &mut pt_test) == 0 }
        {
            return true;
        }
    }
    for d in 0..8i32 {
        if d != probe_dev && unsafe { read_pt(d, &mut pt_test) == 0 } {
            return true;
        }
    }
    false
}

fn init_qmd_tables(get_et: EtblGetFn, tc: *const *const c_void, h: u32) {
    const UUID_CBL: EtblUuid = EtblUuid {
        bytes: [
            0x21, 0x31, 0x8c, 0x60, 0x97, 0x14, 0x32, 0x48, 0x8c, 0xa6, 0x41, 0xff, 0x73, 0x24,
            0xc8, 0xf2,
        ],
    };
    const UUID_MOD: EtblUuid = EtblUuid {
        bytes: [
            0x6e, 0x16, 0x3f, 0xbe, 0xb9, 0x58, 0x44, 0x4d, 0x83, 0x5c, 0xe1, 0x82, 0xaf, 0xf1,
            0x99, 0x1e,
        ],
    };
    const UUID_304: EtblUuid = EtblUuid {
        bytes: [
            0x35, 0x77, 0x0f, 0x1b, 0x09, 0x2e, 0x03, 0x48, 0xa4, 0x8e, 0x05, 0x6f, 0xc4, 0x23,
            0x96, 0x8d,
        ],
    };
    let (Some(cbl), Some(mod_t), Some(t304)) = (
        fetch_table(get_et, &UUID_CBL, 0x248),
        fetch_table(get_et, &UUID_MOD, 0x140),
        fetch_table(get_et, &UUID_304, 0x50),
    ) else {
        return;
    };
    let t304_arr = t304.cast::<*const c_void>();
    if let Some(init_fn) =
        unsafe { crate::fn_from_ptr::<EtblT304InitFn>((*t304_arr.add(9)).cast_mut()) }
    {
        let _ = unsafe { init_fn(1) };
    }
    if let Some(en_feat) =
        unsafe { crate::fn_from_ptr::<EtblEnableFeatFn>((*tc.add(9)).cast_mut()) }
    {
        for feat in [0u32, 1, 2, 3, 5, 7] {
            let _ = unsafe { en_feat(1, h, feat) };
        }
    }
    qmd::qmd_configure_tables(cbl.cast(), mod_t.cast(), t304_arr);
}

fn fetch_table(get_et: EtblGetFn, uuid: &EtblUuid, min_bytes: usize) -> Option<*const c_void> {
    let mut tbl: *const c_void = null();
    if unsafe { get_et(&mut tbl, uuid) == 0 && !tbl.is_null() && *tbl.cast::<usize>() >= min_bytes }
    {
        Some(tbl)
    } else {
        None
    }
}

fn fetch_core_tables(
    get_et: EtblGetFn,
) -> Option<(
    *const *const c_void,
    *const *const c_void,
    *const *const c_void,
)> {
    const UUID_TC: EtblUuid = EtblUuid {
        bytes: [
            0x2c, 0x8e, 0x0a, 0xd8, 0x07, 0x10, 0xab, 0x4e, 0x90, 0xdd, 0x54, 0x71, 0x9f, 0xe5,
            0xf7, 0x4b,
        ],
    };
    const UUID_PB: EtblUuid = EtblUuid {
        bytes: [
            0xa6, 0xb1, 0xff, 0x99, 0xec, 0xc4, 0xc9, 0x4f, 0x92, 0xf9, 0x19, 0x28, 0x66, 0x3d,
            0x55, 0x85,
        ],
    };
    const UUID_PT: EtblUuid = EtblUuid {
        bytes: [
            0xb1, 0x05, 0x41, 0xe1, 0xf7, 0xc7, 0xc7, 0x4a, 0x9f, 0x64, 0xf2, 0x23, 0xbe, 0x99,
            0xf1, 0xe2,
        ],
    };
    let tc = fetch_table(get_et, &UUID_TC, 80)?;
    let pb = fetch_table(get_et, &UUID_PB, 240)?;
    let pt = fetch_table(get_et, &UUID_PT, 56)?;
    if !probe_ptimer(pt) {
        return None;
    }
    Some((
        tc.cast::<*const c_void>(),
        pb.cast::<*const c_void>(),
        pt.cast::<*const c_void>(),
    ))
}

pub(crate) fn etbl_ensure_init() -> bool {
    let st = ETBL_STATE.load(Ordering::Acquire);
    if st == 2 {
        return true;
    }
    if st == -1 || ffi::in_fork_child() || ffi::users_exiting() {
        return false;
    }
    let force = ffi::getenv_raw(c"RUPTI_FORCE_EVENTS");
    if !force.is_null() && unsafe { *force as u8 } == b'1' {
        ETBL_STATE.store(-1, Ordering::Release);
        return false;
    }
    if ETBL_STATE
        .compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire)
        .is_err()
    {
        for _ in 0..65536 {
            if ETBL_STATE.load(Ordering::Acquire) != 1 || ffi::in_fork_child() {
                break;
            }
            ffi::yield_now();
        }
        return ETBL_STATE.load(Ordering::Acquire) == 2;
    }
    let Some(get_et) = (unsafe { load_fn::<EtblGetFn>(&SYM_ETBL, c"cuGetExportTable") }) else {
        ETBL_STATE.store(0, Ordering::Release);
        return false;
    };
    let Some((tc_arr, pb_arr, pt_arr)) = fetch_core_tables(get_et) else {
        ETBL_STATE.store(0, Ordering::Release);
        return false;
    };
    let Some(sub_fn) =
        (unsafe { crate::fn_from_ptr::<EtblSubscribeFn>((*tc_arr.add(3)).cast_mut()) })
    else {
        ETBL_STATE.store(0, Ordering::Release);
        return false;
    };
    let mut h = 0u32;
    if unsafe { sub_fn(&mut h, ffi::etbl_dispatch_fn(), null_mut()) } != 0 || h == 0 {
        ETBL_STATE.store(-1, Ordering::Release);
        return false;
    }
    ETBL_TC.store(tc_arr.cast_mut(), Ordering::Release);
    ETBL_PB.store(pb_arr.cast_mut(), Ordering::Release);
    ETBL_PT.store(pt_arr.cast_mut(), Ordering::Release);
    ETBL_HANDLE.store(h, Ordering::Release);
    if !lock_sync() {
        let _ = etbl_unsubscribe_driver();
        return false;
    }
    unsafe { (*APPLIED.0.get()).reset() };
    unlock_sync();
    let force_ptx = ffi::getenv_raw(c"RUPTI_FORCE_PTX_GRAPH");
    let budget = graphs::graph_node_budget();
    graphs::graph_set_budget(budget);
    let whole = budget == 0;
    GRAPH_WHOLE.store(whole, Ordering::Release);
    if !whole && (force_ptx.is_null() || unsafe { *force_ptx as u8 } != b'1') {
        init_qmd_tables(get_et, tc_arr, h);
    }
    ETBL_STATE.store(2, Ordering::Release);
    let ctx = ffi::dyn_current_context();
    if !ctx.is_null() {
        let _ = ensure_ring(ctx);
    }
    true
}

fn apply_fixed_group(
    en_dom: EtblEnableDomFn,
    en_cb: EtblEnableCbFn,
    handle: u32,
    bit: u32,
    on: u32,
    want_qmd_ctx: bool,
) {
    unsafe {
        match bit {
            0 => {
                let _ = en_cb(on, handle, 2, 1);
                let _ = en_cb(on, handle, 24, 1);
                let _ = en_cb(on, handle, 24, 8);
            }
            1 => {
                let _ = en_cb(on, handle, 3, 1);
                let _ = en_cb(on, handle, 3, 4);
                let _ = en_cb(on, handle, 3, 5);
            }
            2 => {
                let _ = en_cb(on, handle, 11, 3);
            }
            3 => {
                let _ = en_cb(on, handle, 8, 1);
                let _ = en_cb(on, handle, 8, 2);
                let _ = en_cb(on, handle, 8, 3);
            }
            4 => {
                let _ = en_cb(on, handle, 9, 1);
                let _ = en_cb(on, handle, 9, 2);
                let _ = en_cb(on, handle, 9, 3);
            }
            5 => {
                let _ = en_dom(on, handle, 2);
                if on == 0 && want_qmd_ctx {
                    let _ = en_cb(1, handle, 2, 1);
                }
            }
            6 => {
                let _ = en_dom(on, handle, 5);
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn diff_api_domain(
    en_dom: EtblEnableDomFn,
    en_cb: EtblEnableCbFn,
    handle: u32,
    drv_dom: u32,
    idx: usize,
    want: &[u64; 16],
    want_all: bool,
    applied: &mut AppliedState,
) {
    if want_all {
        if !applied.dom_all[idx] {
            let _ = unsafe { en_dom(1, handle, drv_dom) };
            applied.dom_all[idx] = true;
            applied.api[idx] = [u64::MAX; 16];
            applied.api[idx][0] &= !1u64;
        }
        return;
    }
    applied.dom_all[idx] = false;
    for (w, &want_w) in want.iter().enumerate() {
        let mut add = want_w & !applied.api[idx][w];
        while add != 0 {
            let b = add.trailing_zeros();
            let id = (w as u32) * 64 + b;
            if id > 0 {
                let _ = unsafe { en_cb(1, handle, drv_dom, id) };
            }
            add &= add - 1;
        }
    }
    for (w, &want_w) in want.iter().enumerate() {
        let mut del = applied.api[idx][w] & !want_w;
        while del != 0 {
            let b = del.trailing_zeros();
            let id = (w as u32) * 64 + b;
            if id > 0 {
                let _ = unsafe { en_cb(0, handle, drv_dom, id) };
            }
            del &= del - 1;
        }
        applied.api[idx][w] = want_w;
    }
}

fn compute_sigs() -> (u64, u64, u64) {
    let k = ffi::kinds();
    let sig_a =
        k | if qmd::qmd_patched_live_count() != 0 {
            1u64 << 61
        } else {
            0
        } | if scopes::scope_is_scoped() {
            1u64 << 62
        } else {
            0
        } | if graphs::graph_has_live() {
            1u64 << 63
        } else {
            0
        };
    let sig_b = if ffi::capture_depth() != 0 { 16u64 } else { 0 }
        | (ETBL_BITS_GEN.load(Ordering::Acquire) << 8)
        | if !ffi::subscriber_ptr().is_null() {
            1u64
        } else {
            0
        }
        | if scopes::domain_bits(3) != 0 { 4u64 } else { 0 }
        | if scopes::domain_bits(4) != 0 { 8u64 } else { 0 };
    (sig_a, sig_b, k)
}

fn build_want_api(
    k: u64,
    need_gpu: bool,
    qmd_disarm: bool,
    force_all: bool,
    sub: bool,
    cap_active: bool,
) -> ([[u64; 16]; 2], [bool; 2]) {
    let mut want_api = [[0u64; 16]; 2];
    let mut want_all = [force_all, force_all];
    for idx in 0..2 {
        let mut all_and = u64::MAX;
        for w in 0..16 {
            let bits = ETBL_API_BITS[idx][w].load(Ordering::Relaxed)
                | if sub {
                    ETBL_CB_BITS[idx][w].load(Ordering::Relaxed)
                } else {
                    0
                };
            want_api[idx][w] = bits;
            all_and &= bits;
        }
        want_api[idx][0] &= !1u64;
        if all_and == u64::MAX {
            want_all[idx] = true;
        }
    }
    if need_gpu {
        want_bits_slice(
            &mut want_api,
            2,
            &[
                311, 312, 315, 316, 319, 320, 326, 333, 335, 361, 447, 452, 453,
            ],
        );
        if cap_active {
            want_bits_slice(
                &mut want_api,
                2,
                &[
                    41, 44, 51, 52, 143, 145, 147, 161, 163, 211, 214, 225, 228, 235, 236, 244,
                    246, 247, 250, 269, 270, 430, 431, 505, 506,
                ],
            );
        }
    }
    if (k & (ACT_36 | ACT_38)) != 0 {
        want_bits_slice(
            &mut want_api,
            2,
            &[
                126, 131, 132, 135, 137, 138, 147, 165, 239, 240, 242, 247, 370, 371, 31, 49, 215,
                233, 20, 22,
            ],
        );
    }
    unsafe { ffi::collect_metadata_bits(&mut want_api, k) };
    if need_gpu || qmd_disarm || graphs::graph_has_live() || (k & (ACT_36 | ACT_38)) != 0 {
        if cap_active {
            want_bits_slice(
                &mut want_api,
                1,
                &[
                    60, 62, 64, 66, 67, 68, 69, 70, 119, 216, 218, 220, 234, 277, 279, 281, 283,
                    289, 291, 293, 295, 306, 307, 319, 321, 418, 419, 420, 421, 422, 423, 424, 425,
                    426, 427, 428, 429, 430, 436, 441, 442, 477, 478, 587, 588, 652, 653, 776, 777,
                    778, 779, 796, 797, 798, 799,
                ],
            );
        }
        want_bits_slice(
            &mut want_api,
            1,
            &[
                11, 322, 389, 495, 496, 497, 498, 513, 514, 515, 516, 517, 538, 539, 540, 545, 561,
                562, 563, 578, 586, 643, 656, 657, 692, 696, 714, 720, 721,
            ],
        );
        if (k & (ACT_36 | ACT_38)) != 0 {
            want_bits_slice(
                &mut want_api,
                1,
                &[
                    17, 119, 120, 121, 125, 126, 295, 436, 439, 440, 441, 587, 588, 800, 15, 303,
                    324, 243, 245, 248, 305, 408, 276, 278, 280, 397, 398, 399, 249, 250, 251, 411,
                    412, 413,
                ],
            );
        }
    }
    (want_api, want_all)
}

fn sync_domains_once(en_dom: EtblEnableDomFn, en_cb: EtblEnableCbFn, handle: u32) -> bool {
    if !etbl_active() || ffi::in_fork_child() || ffi::users_exiting() {
        return false;
    }
    let (sig_a, sig_b, k) = compute_sigs();
    if sig_a == ETBL_SIG_A.load(Ordering::Acquire) && sig_b == ETBL_SIG_B.load(Ordering::Acquire) {
        return false;
    }
    let qmd_disarm = qmd::qmd_patched_live_count() != 0;
    let force_all = scopes::scope_is_scoped();
    let need_gpu = (k & ACT_GPU_ALL) != 0 || force_all;
    let sub = !ffi::subscriber_ptr().is_null();
    let cap_active = ffi::capture_depth() != 0;
    let want_fixed = hw_stamp::etbl_want_fixed_mask(
        k,
        qmd::qmd_is_ready(),
        qmd_disarm,
        force_all,
        scopes::domain_bits(3) != 0,
        scopes::domain_bits(4) != 0,
    );
    let (want_api, want_all) = build_want_api(k, need_gpu, qmd_disarm, force_all, sub, cap_active);
    let cur_fixed = unsafe { (*APPLIED.0.get()).fixed };
    let add_fixed = want_fixed & !cur_fixed;
    let del_fixed = cur_fixed & !want_fixed;
    let want_qmd_ctx = (want_fixed & 1) != 0;
    for bit in 0..7u32 {
        if (add_fixed & (1u32 << bit)) != 0 {
            apply_fixed_group(en_dom, en_cb, handle, bit, 1, want_qmd_ctx);
        }
    }
    {
        let applied = unsafe { &mut *APPLIED.0.get() };
        diff_api_domain(
            en_dom,
            en_cb,
            handle,
            7,
            1,
            &want_api[1],
            want_all[1],
            applied,
        );
        diff_api_domain(
            en_dom,
            en_cb,
            handle,
            6,
            0,
            &want_api[0],
            want_all[0],
            applied,
        );
    }
    for bit in 0..7u32 {
        if (del_fixed & (1u32 << bit)) != 0 {
            apply_fixed_group(en_dom, en_cb, handle, bit, 0, want_qmd_ctx);
        }
    }
    unsafe { (*APPLIED.0.get()).fixed = want_fixed };
    if need_gpu {
        let ctx = ffi::dyn_current_context();
        if !ctx.is_null() {
            let _ = ensure_ring(ctx);
        }
    }
    ETBL_SIG_A.store(sig_a, Ordering::Release);
    ETBL_SIG_B.store(sig_b, Ordering::Release);
    true
}

pub(crate) fn etbl_sync_domains() {
    let Some(tls) = tls_ptr() else { return };
    if !etbl_active() || ffi::in_fork_child() || ffi::users_exiting() || unsafe { (*tls).in_sync } {
        return;
    }
    let (sig_a, sig_b, _) = compute_sigs();
    if sig_a == ETBL_SIG_A.load(Ordering::Acquire) && sig_b == ETBL_SIG_B.load(Ordering::Acquire) {
        return;
    }
    unsafe { (*tls).in_sync = true };
    if !lock_sync() {
        unsafe { (*tls).in_sync = false };
        return;
    }
    if let (Some(en_dom), Some(en_cb)) = unsafe {
        (
            table_fn::<EtblEnableDomFn>(&ETBL_TC, 7),
            table_fn::<EtblEnableCbFn>(&ETBL_TC, 6),
        )
    } {
        let handle = ETBL_HANDLE.load(Ordering::Acquire);
        for _ in 0..256 {
            if !sync_domains_once(en_dom, en_cb, handle) {
                break;
            }
        }
    }
    unlock_sync();
    unsafe { (*tls).in_sync = false };
}

pub(crate) fn etbl_finalize() -> bool {
    cap_stream_clear();
    ETBL_DOM3_LAYOUT.store(0, Ordering::Release);
    if !etbl_active() || ffi::in_fork_child() {
        return true;
    }
    if !lock_sync() {
        return false;
    }
    if let Some(en_all) = unsafe { table_fn::<EtblEnableAllFn>(&ETBL_TC, 8) } {
        let _ = unsafe { en_all(0, ETBL_HANDLE.load(Ordering::Acquire)) };
    }
    unsafe { (*APPLIED.0.get()).reset() };
    ETBL_SIG_A.store(0, Ordering::Release);
    ETBL_SIG_B.store(0, Ordering::Release);
    unlock_sync();
    etbl_drain(false);
    reclaim_deferred();
    ffi::detach_driver()
}

pub(crate) fn etbl_unsubscribe_driver() -> bool {
    if let Some(drop_fn) = unsafe { table_fn::<EtblUnsubscribeFn>(&ETBL_TC, 4) } {
        if unsafe { drop_fn(ETBL_HANDLE.load(Ordering::Acquire)) } == 0 {
            ETBL_STATE.store(0, Ordering::Release);
            qmd::qmd_set_ready(false);
            return true;
        }
    }
    false
}
