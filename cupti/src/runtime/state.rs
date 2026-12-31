use core::cell::UnsafeCell;
use core::ffi::{c_char, c_int, c_void, CStr};
use core::mem::{offset_of, size_of};
use core::ptr::{null, null_mut};
use core::sync::atomic::{
    AtomicBool, AtomicI32, AtomicPtr, AtomicU32, AtomicU64, AtomicUsize, Ordering,
};

use rupti::activity::Work;
use rupti::correlation::Stack;
use rupti::cupti_ops::{self, NvtxFrame};
use rupti::ring;

use crate::common::{self, SavedErrno};
use crate::{activities, buffers, etbl, graphs, loader, nvtx, profiler, timing};

pub(crate) const CLOCK_MONOTONIC: c_int = 1;
pub(crate) const CLOCK_MONOTONIC_RAW: c_int = 4;

pub(crate) const RTLD_LAZY: c_int = 1;
pub(crate) const RTLD_NOLOAD: c_int = 4;
const RTLD_DI_LINKMAP: c_int = 2;

pub(crate) const ACTIVITY_BIT_CALLBACK: u64 = 1u64 << 63;
pub(crate) const ACTIVITY_BIT_EXTRA: u64 = 1u64 << 61;

pub(crate) const FINISH: u32 = 0;
pub(crate) const REOPEN: u32 = 1;
pub(crate) const SHUTDOWN: u32 = 2;
pub(crate) const EXITING: u32 = 1u32 << 31;

pub(crate) const TLS_PAGE_BYTES: usize = 8192;
pub(crate) const TLS_POOL_SLOTS: usize = 256;
pub(crate) const TLS_OFF_STACK: usize = 0;
const TLS_OFF_LAST_ERROR: usize = 600;
const TLS_OFF_DRAIN: usize = 608;
pub(crate) const TLS_OFF_ETBL: usize = 1664;
pub(crate) const TLS_OFF_NVTX: usize = 640;
pub(crate) const TLS_OFF_DISPATCH: usize = 7680;

const _: () = {
    assert!(TLS_OFF_STACK + size_of::<Stack>() <= TLS_OFF_LAST_ERROR);
    assert!(TLS_OFF_LAST_ERROR.is_multiple_of(core::mem::align_of::<AtomicU32>()));
    assert!(TLS_OFF_LAST_ERROR + size_of::<AtomicU32>() <= TLS_OFF_DRAIN);
    assert!(TLS_OFF_DRAIN.is_multiple_of(core::mem::align_of::<(u32, u32)>()));
    assert!(TLS_OFF_DRAIN + size_of::<(u32, u32)>() <= TLS_OFF_NVTX);
    assert!(TLS_OFF_NVTX + size_of::<NvtxFrame>() * cupti_ops::NVTX_STACK_CAP <= TLS_OFF_ETBL);
    assert!(TLS_OFF_ETBL < TLS_OFF_DISPATCH && TLS_OFF_DISPATCH < TLS_PAGE_BYTES);
};

pub(crate) type BufferRequest = unsafe extern "C" fn(*mut *mut u8, *mut usize, *mut usize);
pub(crate) type BufferComplete = unsafe extern "C" fn(*mut c_void, u32, *mut u8, usize, usize);
pub(crate) type TimestampCallback = unsafe extern "C" fn() -> u64;
pub(crate) type ApiCallback = unsafe extern "C" fn(*mut c_void, u32, u32, *const c_void);

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub(crate) struct Dimensions {
    pub(crate) x: u32,
    pub(crate) y: u32,
    pub(crate) z: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct RuntimeLaunchConfig {
    pub(crate) grid: Dimensions,
    pub(crate) block: Dimensions,
    pub(crate) shared_bytes: usize,
    pub(crate) stream: *mut c_void,
    pub(crate) attributes: *mut c_void,
    pub(crate) count: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct DriverLaunchConfig {
    pub(crate) grid: Dimensions,
    pub(crate) block: Dimensions,
    pub(crate) shared_bytes: u32,
    pub(crate) stream: *mut c_void,
    pub(crate) attributes: *mut c_void,
    pub(crate) count: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct CallbackInfo {
    pub(crate) site: u32,
    pub(crate) name: *const c_char,
    pub(crate) params: *const c_void,
    pub(crate) result: *mut c_int,
    pub(crate) kernel_name: *const c_char,
    pub(crate) context: *mut c_void,
    pub(crate) uid: u32,
    pub(crate) data: *mut u64,
    pub(crate) id: u32,
}

const _: () = assert!(
    size_of::<CallbackInfo>() == 72
        && offset_of!(CallbackInfo, id) == 64
        && offset_of!(CallbackInfo, data) == 56
);

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct ApiRecord {
    pub(crate) kind: u32,
    pub(crate) cbid: u32,
    pub(crate) start: u64,
    pub(crate) end: u64,
    pub(crate) pid: u32,
    pub(crate) tid: u32,
    pub(crate) id: u32,
    pub(crate) result: c_int,
}

const _: () = assert!(size_of::<ApiRecord>() == 40);

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct Operation {
    pub(crate) work: Work,
    pub(crate) stream: *mut c_void,
    pub(crate) function: *mut c_void,
    pub(crate) cluster: Dimensions,
}

const _: () = assert!(size_of::<Operation>() == 128);

#[repr(C)]
pub(crate) struct Site {
    pub(crate) domain: u32,
    pub(crate) id: u32,
    pub(crate) name: *const c_char,
    pub(crate) mask: AtomicU64,
    pub(crate) callback: AtomicBool,
    pub(crate) activity_enabled: AtomicBool,
    pub(crate) bypass: AtomicPtr<c_void>,
    pub(crate) dispatch: AtomicPtr<c_void>,
    pub(crate) target: AtomicPtr<c_void>,
    pub(crate) cleanup: bool,
    pub(crate) ptsz: bool,
}

const _: () = assert!(size_of::<Site>() == 64 && offset_of!(Site, target) == 48);

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct DriverHook {
    pub(crate) site: *mut Site,
    pub(crate) wrapper: *mut c_void,
    pub(crate) thunk: *mut c_void,
}

const _: () = assert!(size_of::<DriverHook>() == 24);

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct Call {
    pub(crate) site: *mut Site,
    pub(crate) callback: Option<ApiCallback>,
    pub(crate) data: *mut c_void,
    pub(crate) context: *mut c_void,
    pub(crate) stream: *mut c_void,
    pub(crate) info: CallbackInfo,
    pub(crate) correlation: u64,
    pub(crate) mask: u64,
    pub(crate) api: ApiRecord,
    pub(crate) work: Work,
    pub(crate) ticket: usize,
    pub(crate) event_record: bool,
}

const _: () = assert!(
    size_of::<Call>() == 280
        && offset_of!(Call, info) == 40
        && offset_of!(Call, api) == 128
        && offset_of!(Call, work) == 168
        && offset_of!(Call, ticket) == 264
        && offset_of!(Call, event_record) == 272
);

#[repr(C)]
pub(crate) struct ShimTlsCore {
    pub(crate) tls_page_ptr: *mut u8,
    pub(crate) cached_ctx: *mut c_void,
    pub(crate) lane: usize,
    pub(crate) callback_depth: u32,
    pub(crate) epoch: u32,
    pub(crate) pid: u32,
    pub(crate) tid: u32,
    pub(crate) ctx_epoch: u32,
    pub(crate) device: u32,
    pub(crate) nvtx_depth: u32,
    pub(crate) nvtx_range_gen: u32,
    pub(crate) nvtx_range_ep: u32,
    pub(crate) scoped_drain: u32,
}

const _: () = assert!(size_of::<ShimTlsCore>() == 64 && offset_of!(ShimTlsCore, device) == 44);

#[repr(C)]
struct DlInfo {
    dli_fname: *const c_char,
    dli_fbase: *mut c_void,
    dli_sname: *const c_char,
    dli_saddr: *mut c_void,
}

#[repr(C)]
struct LinkMap {
    l_addr: usize,
}

extern "C" {
    fn getpid() -> c_int;
    fn gettid() -> c_int;
    fn pthread_self() -> usize;
    fn pthread_atfork(
        prepare: Option<unsafe extern "C" fn()>,
        parent: Option<unsafe extern "C" fn()>,
        child: Option<unsafe extern "C" fn()>,
    ) -> c_int;
    fn madvise(addr: *mut c_void, length: usize, advice: c_int) -> c_int;
    fn dladdr(addr: *const c_void, info: *mut DlInfo) -> c_int;
    fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
    fn dlinfo(handle: *mut c_void, request: c_int, info: *mut c_void) -> c_int;
    fn dlclose(handle: *mut c_void) -> c_int;
    fn setenv(name: *const c_char, value: *const c_char, overwrite: c_int) -> c_int;

    fn shim_tls_core_ptr() -> *mut ShimTlsCore;
    fn shim_tls_inside_ptr() -> *mut AtomicBool;
    fn shim_tls_in_resolve_ptr() -> *mut AtomicBool;
    fn shim_sites_ptr() -> *mut Site;
    fn shim_hooks_ptr() -> *const DriverHook;
}

#[repr(align(64))]
struct SyncTlsPool(UnsafeCell<[[u8; TLS_PAGE_BYTES]; TLS_POOL_SLOTS]>);
unsafe impl Sync for SyncTlsPool {}

static TLS_POOL: SyncTlsPool =
    SyncTlsPool(UnsafeCell::new([[0u8; TLS_PAGE_BYTES]; TLS_POOL_SLOTS]));
static TLS_POOL_USED: [AtomicU32; TLS_POOL_SLOTS] = [const { AtomicU32::new(0) }; TLS_POOL_SLOTS];
static TLS_KEY_STATE: AtomicI32 = AtomicI32::new(0);
static TLS_KEY: AtomicU32 = AtomicU32::new(0);
static TLS_HINT: AtomicU32 = AtomicU32::new(0);

pub(crate) static OWNER: AtomicU32 = AtomicU32::new(0);
pub(crate) static USERS: AtomicU32 = AtomicU32::new(0);
pub(crate) static GENERATION: AtomicU32 = AtomicU32::new(0);
pub(crate) static KINDS: AtomicU64 = AtomicU64::new(0);
pub(crate) static NEXT_ID: AtomicU32 = AtomicU32::new(0);
pub(crate) static EVENT_TIME: AtomicBool = AtomicBool::new(false);
pub(crate) static PER_THREAD: AtomicBool = AtomicBool::new(crate::PROFILE != 12);

pub(crate) static SUBSCRIBED: AtomicBool = AtomicBool::new(false);
pub(crate) static ACTIVE_CALLBACKS: AtomicU32 = AtomicU32::new(0);
pub(crate) static HANDLE: AtomicUsize = AtomicUsize::new(0);
pub(crate) static SERIAL: AtomicUsize = AtomicUsize::new(0);
pub(crate) static SUBSCRIBER: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
pub(crate) static USER_DATA: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

#[derive(Clone, Copy)]
pub(crate) struct Callbacks {
    pub(crate) request: BufferRequest,
    pub(crate) complete: BufferComplete,
}

// Only copy the pair while held. No foreign code runs in this section.
struct CallbackSlot(UnsafeCell<Option<Callbacks>>);
unsafe impl Sync for CallbackSlot {}
static CALLBACKS: CallbackSlot = CallbackSlot(UnsafeCell::new(None));
static PAIR_BUSY: AtomicBool = AtomicBool::new(false);

pub(crate) fn acquire(lock: &AtomicBool) -> bool {
    for _ in 0..65536 {
        if !lock.swap(true, Ordering::Acquire) {
            return true;
        }
        if in_fork_child() {
            break;
        }
        crate::ffi::yield_now();
    }
    false
}

pub(crate) fn callbacks() -> Result<Option<Callbacks>, c_int> {
    if !acquire(&PAIR_BUSY) {
        return Err(12);
    }
    let pair = unsafe { *CALLBACKS.0.get() };
    PAIR_BUSY.store(false, Ordering::Release);
    Ok(pair)
}

pub(crate) fn publish_callbacks(pair: Option<Callbacks>) -> c_int {
    if !acquire(&PAIR_BUSY) {
        return 12;
    }
    unsafe { *CALLBACKS.0.get() = pair };
    PAIR_BUSY.store(false, Ordering::Release);
    0
}

pub(crate) static CLOCK_FN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
pub(crate) static TICKS_PER_NS: AtomicU64 = AtomicU64::new(1.0f64.to_bits());

#[inline]
pub(crate) fn tls_core() -> *mut ShimTlsCore {
    unsafe { shim_tls_core_ptr() }
}

#[inline]
pub(crate) fn inside_load(ord: Ordering) -> bool {
    unsafe { (*shim_tls_inside_ptr()).load(ord) }
}

#[inline]
pub(crate) fn inside_store(v: bool, ord: Ordering) {
    unsafe { (*shim_tls_inside_ptr()).store(v, ord) };
}

#[inline]
pub(crate) fn in_resolve_load(ord: Ordering) -> bool {
    unsafe { (*shim_tls_in_resolve_ptr()).load(ord) }
}

#[inline]
pub(crate) fn in_resolve_store(v: bool, ord: Ordering) {
    unsafe { (*shim_tls_in_resolve_ptr()).store(v, ord) };
}

#[inline]
pub(crate) fn sites_ptr() -> *mut Site {
    unsafe { shim_sites_ptr() }
}

#[inline]
pub(crate) fn hooks_ptr() -> *const DriverHook {
    unsafe { shim_hooks_ptr() }
}

#[inline]
pub(crate) fn record_tid(system: u32) -> u32 {
    cupti_ops::activity_thread_id(
        crate::api::THREAD_ID_TYPE.load(Ordering::Relaxed),
        unsafe { pthread_self() } as u32,
        system,
    )
}

pub(crate) fn current_record_tid() -> u32 {
    let (mut pid, mut tid) = (0, 0);
    ensure_tid_pid(&mut pid, &mut tid);
    record_tid(tid)
}

#[inline]
pub(crate) fn gettid_u32() -> u32 {
    unsafe { gettid() as u32 }
}

#[inline]
pub(crate) fn owner_pid() -> u32 {
    OWNER.load(Ordering::Relaxed)
}

#[inline]
pub(crate) fn tls_pid() -> u32 {
    unsafe { (*tls_core()).pid }
}

#[inline]
pub(crate) fn tls_device() -> c_int {
    unsafe { (*tls_core()).device as c_int }
}

#[inline]
pub(crate) fn clear_cached_ctx() {
    unsafe { (*tls_core()).cached_ctx = null_mut() };
}

#[inline]
pub(crate) fn lane_ptr() -> *mut usize {
    unsafe { core::ptr::addr_of_mut!((*tls_core()).lane) }
}

#[inline]
pub(crate) fn generation() -> u32 {
    GENERATION.load(Ordering::Relaxed)
}

#[inline]
pub(crate) fn kinds() -> u64 {
    KINDS.load(Ordering::Relaxed)
}

#[inline]
pub(crate) fn next_serial() -> usize {
    SERIAL.fetch_add(1, Ordering::SeqCst).wrapping_add(1)
}

#[inline]
pub(crate) fn next_corr_id() -> u32 {
    NEXT_ID.fetch_add(1, Ordering::Relaxed).wrapping_add(1)
}

#[inline]
pub(crate) fn users_exiting() -> bool {
    (USERS.load(Ordering::Relaxed) & EXITING) != 0
}

#[inline]
pub(crate) fn in_fork_child() -> bool {
    let marker = FORK_MARKER.load(Ordering::Acquire);
    if !marker.is_null() && unsafe { marker.read_volatile() } == 0 {
        unsafe { on_fork() };
    }
    GENERATION.load(Ordering::Relaxed) == u32::MAX
}

#[inline]
pub(crate) fn inside_or_resolve() -> bool {
    inside_load(Ordering::Relaxed) || in_resolve_load(Ordering::Relaxed)
}

#[inline]
pub(crate) fn ticks_per_ns() -> f64 {
    f64::from_bits(TICKS_PER_NS.load(Ordering::Relaxed))
}

#[inline]
pub(crate) fn clock_fn_ptr() -> *const c_void {
    CLOCK_FN.load(Ordering::Relaxed) as *const c_void
}

#[inline]
pub(crate) fn subscriber_ptr() -> *const c_void {
    SUBSCRIBER.load(Ordering::Acquire) as *const c_void
}

#[inline]
pub(crate) unsafe fn invoke_subscriber(
    sub: *const c_void,
    domain: u32,
    id: u32,
    info: *const CallbackInfo,
) {
    if core::ptr::eq(SUBSCRIBER.load(Ordering::Acquire), sub) {
        if let Some(cb) = unsafe { crate::fn_from_ptr::<ApiCallback>(sub.cast_mut()) } {
            unsafe { cb(USER_DATA.load(Ordering::Acquire), domain, id, info.cast()) };
        }
    }
}

#[inline]
pub(crate) unsafe fn dispatch_cb(domain: u32, id: u32, data: *const c_void) {
    if can_call() {
        if let Some(cb) =
            unsafe { crate::fn_from_ptr::<ApiCallback>(SUBSCRIBER.load(Ordering::Acquire)) }
        {
            unsafe { cb(USER_DATA.load(Ordering::Acquire), domain, id, data) };
        }
    }
}

pub(crate) fn foreign_pid() -> bool {
    let cur = unsafe { getpid() as u32 };
    if OWNER.load(Ordering::Relaxed) == 0 {
        let _ = OWNER.compare_exchange(0, cur, Ordering::SeqCst, Ordering::Relaxed);
    }
    OWNER.load(Ordering::Relaxed) != cur
}

// Where supported, Linux wipes this page before even the first child handler.
// Dispatch checks the marker and generation without a syscall.
static FORK_MARKER: AtomicPtr<u8> = AtomicPtr::new(null_mut());

fn install_fork_marker() -> bool {
    const MADV_WIPEONFORK: c_int = 18;
    let page = crate::ffi::mmap_anon(TLS_PAGE_BYTES);
    if page.is_null() {
        return false;
    }
    if unsafe { madvise(page, TLS_PAGE_BYTES, MADV_WIPEONFORK) } != 0 {
        unsafe { crate::ffi::munmap_anon(page, TLS_PAGE_BYTES) };
        return false;
    }
    unsafe { page.cast::<u8>().write(1) };
    FORK_MARKER.store(page.cast(), Ordering::Release);
    true
}

unsafe extern "C" fn on_fork() {
    let g = ring::fork_event(GENERATION.load(Ordering::Relaxed), true, true);
    GENERATION.store(g, Ordering::SeqCst);
}

pub(crate) fn claim_user(close: bool) -> bool {
    let mut old = USERS.load(Ordering::Relaxed);
    for _ in 0..256 {
        let next = ring::gate(old, close, GENERATION.load(Ordering::Relaxed));
        if next == old {
            return false;
        }
        match USERS.compare_exchange_weak(old, next, Ordering::AcqRel, Ordering::Relaxed) {
            Ok(_) => return true,
            Err(cur) => old = cur,
        }
    }
    false
}

pub(crate) fn can_call() -> bool {
    !in_fork_child()
        && ring::callback_open(
            USERS.load(Ordering::Acquire),
            GENERATION.load(Ordering::Relaxed),
        )
}

#[no_mangle]
pub(crate) extern "C" fn begin() -> bool {
    if inside_or_resolve() || in_fork_child() {
        return false;
    }
    inside_store(true, Ordering::Relaxed);
    if claim_user(false) {
        return true;
    }
    inside_store(false, Ordering::Relaxed);
    false
}

#[no_mangle]
pub(crate) extern "C" fn finish() {
    USERS.fetch_sub(ring::gate_operand(FINISH), Ordering::Release);
    inside_store(false, Ordering::Release);
}

pub(crate) fn callback_enter() -> bool {
    if !SUBSCRIBED.load(Ordering::SeqCst) {
        return false;
    }
    ACTIVE_CALLBACKS.fetch_add(1, Ordering::SeqCst);
    if !SUBSCRIBED.load(Ordering::SeqCst) {
        ACTIVE_CALLBACKS.fetch_sub(1, Ordering::Release);
        return false;
    }
    unsafe { (*tls_core()).callback_depth = (*tls_core()).callback_depth.wrapping_add(1) };
    true
}

pub(crate) fn callback_leave() {
    unsafe { (*tls_core()).callback_depth = (*tls_core()).callback_depth.wrapping_sub(1) };
    ACTIVE_CALLBACKS.fetch_sub(1, Ordering::Release);
}

pub(crate) fn ensure_tid_pid(out_pid: &mut u32, out_tid: &mut u32) -> bool {
    let core = tls_core();
    unsafe {
        if (*core).tid == 0 {
            (*core).tid = gettid_u32();
            (*core).pid = owner_pid();
        }
        *out_pid = (*core).pid;
        *out_tid = (*core).tid;
        (*core).scoped_drain != 0
    }
}

unsafe extern "C" fn tls_page_dtor(ptr: *mut c_void) {
    if ptr.is_null() {
        return;
    }
    // Another pthread destructor may reenter us after this slot is recycled.
    unsafe { (*tls_core()).tls_page_ptr = null_mut() };
    let p = ptr as usize;
    let base = TLS_POOL.0.get() as usize;
    let total = TLS_POOL_SLOTS * TLS_PAGE_BYTES;
    if p >= base && p < base + total {
        let idx = (p - base) / TLS_PAGE_BYTES;
        unsafe { core::ptr::write_bytes(ptr.cast::<u8>(), 0, TLS_PAGE_BYTES) };
        if let Some(used) = TLS_POOL_USED.get(idx) {
            used.store(0, Ordering::Release);
        }
    } else {
        unsafe { crate::ffi::munmap_anon(ptr, TLS_PAGE_BYTES) };
    }
}

#[inline(never)]
fn tls_page_alloc() -> Option<*mut u8> {
    if TLS_KEY_STATE.load(Ordering::Acquire) == 0
        && TLS_KEY_STATE
            .compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
    {
        let mut key: u32 = 0;
        let rc = unsafe { crate::ffi::tls_key_create(&mut key, tls_page_dtor) };
        TLS_KEY.store(key, Ordering::Release);
        TLS_KEY_STATE.store(if rc == 0 { 2 } else { -1 }, Ordering::Release);
    }
    for _ in 0..4096 {
        if in_fork_child() {
            return None;
        }
        if TLS_KEY_STATE.load(Ordering::Acquire) != 1 {
            break;
        }
        crate::ffi::yield_now();
    }
    if TLS_KEY_STATE.load(Ordering::Acquire) != 2 {
        return None;
    }
    let mut slot: *mut u8 = null_mut();
    let start = TLS_HINT.fetch_add(1, Ordering::Relaxed);
    for i in 0..TLS_POOL_SLOTS {
        let idx = (start as usize).wrapping_add(i) & (TLS_POOL_SLOTS - 1);
        if let Some(used) = TLS_POOL_USED.get(idx) {
            if used.load(Ordering::Relaxed) == 0 && used.swap(1, Ordering::AcqRel) == 0 {
                slot = unsafe {
                    TLS_POOL
                        .0
                        .get()
                        .cast::<[u8; TLS_PAGE_BYTES]>()
                        .add(idx)
                        .cast::<u8>()
                };
                break;
            }
        }
    }
    if slot.is_null() {
        slot = crate::ffi::mmap_anon(TLS_PAGE_BYTES).cast();
        if slot.is_null() {
            return None;
        }
    }
    let core = tls_core();
    if unsafe { crate::ffi::tls_set_specific(TLS_KEY.load(Ordering::Acquire), slot.cast()) } != 0 {
        unsafe { tls_page_dtor(slot.cast()) };
        return None;
    }
    unsafe { (*core).tls_page_ptr = slot };
    Some(slot)
}

// An unavailable page is retryable. Never publish shared mutable fallback state.
#[inline]
pub(crate) fn tls_page() -> Option<*mut u8> {
    let p = unsafe { (*tls_core()).tls_page_ptr };
    if p.is_null() {
        tls_page_alloc()
    } else {
        Some(p)
    }
}

#[inline]
fn last_error_slot() -> Option<*mut AtomicU32> {
    Some(unsafe { tls_page()?.add(TLS_OFF_LAST_ERROR).cast() })
}

#[inline]
pub(crate) fn set_last_error(rc: c_int) -> c_int {
    if in_fork_child() {
        return rc;
    }
    if rc != 0 {
        if let Some(slot) = last_error_slot() {
            unsafe { (*slot).store(rc as u32, Ordering::Relaxed) };
        }
    }
    rc
}

pub(crate) fn take_last_error() -> c_int {
    if in_fork_child() {
        return 0;
    }
    let Some(slot) = last_error_slot() else {
        return 0;
    };
    unsafe { (*slot).swap(0, Ordering::Relaxed) as c_int }
}

fn ext_stack() -> Option<*mut Stack> {
    let stack = unsafe { tls_page()?.add(TLS_OFF_STACK).cast::<Stack>() };
    let cur_epoch = generation();
    let core = tls_core();
    if unsafe { (*core).epoch } != cur_epoch {
        unsafe {
            (*stack).reset();
            (*core).epoch = cur_epoch;
        }
    }
    Some(stack)
}

pub(crate) fn ext_stack_reset_and_get(want_stack: bool) -> *const Stack {
    if want_stack {
        ext_stack().unwrap_or(null_mut())
    } else {
        null()
    }
}

pub(crate) unsafe fn nvtx_tls(
    depth: *mut *mut u32,
    rgen: *mut *mut u32,
    repoch: *mut *mut u32,
) -> *mut NvtxFrame {
    let core = tls_core();
    unsafe {
        *depth = core::ptr::addr_of_mut!((*core).nvtx_depth);
        *rgen = core::ptr::addr_of_mut!((*core).nvtx_range_gen);
        *repoch = core::ptr::addr_of_mut!((*core).nvtx_range_ep);
        let Some(page) = tls_page() else {
            return null_mut();
        };
        page.add(TLS_OFF_NVTX).cast::<NvtxFrame>()
    }
}

pub(crate) fn timestamp() -> u64 {
    if can_call() {
        if let Some(f) =
            unsafe { crate::fn_from_ptr::<TimestampCallback>(CLOCK_FN.load(Ordering::Acquire)) }
        {
            return unsafe { f() };
        }
    }
    {
        crate::ffi::clock_ns(CLOCK_MONOTONIC)
    }
}

fn measure_clock_rate(read_ticks: TimestampCallback) -> f64 {
    let before = crate::ffi::clock_ns(CLOCK_MONOTONIC_RAW);
    let first_ticks = if can_call() {
        unsafe { read_ticks() }
    } else {
        0
    };
    let after = crate::ffi::clock_ns(CLOCK_MONOTONIC_RAW);
    let begin_ns = before + (after.saturating_sub(before)) / 2;
    for _ in 0..50_000u32 {
        if crate::ffi::clock_ns(CLOCK_MONOTONIC_RAW).wrapping_sub(begin_ns) >= 250_000 {
            break;
        }
    }
    let before2 = crate::ffi::clock_ns(CLOCK_MONOTONIC_RAW);
    let last_ticks = if can_call() {
        unsafe { read_ticks() }
    } else {
        0
    };
    let after2 = crate::ffi::clock_ns(CLOCK_MONOTONIC_RAW);
    let end_ns = before2 + (after2.saturating_sub(before2)) / 2;
    if end_ns <= begin_ns || last_ticks <= first_ticks.saturating_add(1) {
        return 1.0;
    }
    let ratio = (last_ticks - first_ticks) as f64 / (end_ns - begin_ns) as f64;
    if ratio > 0.99 && ratio < 1.01 {
        1.0
    } else {
        ratio
    }
}

fn env_bytes(name: &'static CStr) -> Option<&'static [u8]> {
    let p = crate::ffi::getenv_raw(name);
    if p.is_null() {
        return None;
    }
    Some(unsafe { CStr::from_ptr(p).to_bytes() })
}

fn parse_capacity_env(name: &'static CStr) -> usize {
    let Some(bytes) = env_bytes(name) else {
        return 0;
    };
    cupti_ops::parse_env_u32(bytes, 256, 0).unwrap_or(0) as usize
}

fn configure_nvtx_injection_env() {
    if !crate::ffi::getenv_raw(c"NVTX_INJECTION64_PATH").is_null() {
        return;
    }
    let mut info = DlInfo {
        dli_fname: null(),
        dli_fbase: null_mut(),
        dli_sname: null(),
        dli_saddr: null_mut(),
    };
    if unsafe { dladdr(rust_cupti_init as *const c_void, &mut info) } == 0
        || info.dli_fname.is_null()
        || unsafe { *info.dli_fname } == 0
    {
        return;
    }
    let soname = if crate::PROFILE == 12 {
        c"libcupti.so.12"
    } else {
        c"libcupti.so.13"
    };
    let mut chosen = info.dli_fname;
    let h = unsafe { dlopen(soname.as_ptr(), RTLD_NOLOAD | RTLD_LAZY) };
    if !h.is_null() {
        let mut map: *mut LinkMap = null_mut();
        if unsafe { dlinfo(h, RTLD_DI_LINKMAP, core::ptr::addr_of_mut!(map).cast()) } == 0
            && !map.is_null()
            && unsafe { (*map).l_addr } == info.dli_fbase as usize
        {
            chosen = soname.as_ptr();
        }
        let _ = unsafe { dlclose(h) };
    }
    let _ = unsafe { setenv(c"NVTX_INJECTION64_PATH".as_ptr(), chosen, 0) };
}

#[no_mangle]
pub(crate) extern "C" fn rust_cupti_init() {
    // Older QEMU can report madvise success without wiping the page.
    // Always install the wipe marker as the primary pre-userspace signal,
    // and require child-only pthread_atfork registration to succeed.
    let _ = install_fork_marker();
    let atfork_ok = unsafe { pthread_atfork(None, None, Some(on_fork)) } == 0;
    let registered = !foreign_pid() && atfork_ok;
    if !registered {
        let g = ring::fork_event(GENERATION.load(Ordering::Relaxed), false, false);
        GENERATION.store(g, Ordering::SeqCst);
    }
    let limit = timing::configure_limits(
        parse_capacity_env(c"RUPTI_GRAPH_CAPACITY"),
        parse_capacity_env(c"RUPTI_TIMELINES"),
    );
    let mut banks = parse_capacity_env(c"RUPTI_GRAPH_BANKS");
    if banks == 0 || banks > 8 {
        banks = 1;
    }
    let mut budget = 0u32;
    if let Some(bytes) = env_bytes(c"RUPTI_GRAPH_NODE_BUDGET") {
        if let Some(val) = cupti_ops::parse_env_u32(bytes, 0, rupti::graph::MAX_GRAPH_NODES as u32)
        {
            budget = val;
        }
    }
    graphs::graph_configure(limit, banks, budget);
    configure_nvtx_injection_env();
}

#[no_mangle]
pub(crate) extern "C" fn rust_cupti_shutdown() {
    let prev = USERS.fetch_or(ring::gate_operand(SHUTDOWN), Ordering::AcqRel);
    if (prev & 0x3fff_ffff) == 0 {
        nvtx::nvtx_shutdown();
    }
    if !in_fork_child() {
        profiler::profiler_shutdown();
    }
    if prev == 0 {
        let marker = FORK_MARKER.swap(null_mut(), Ordering::AcqRel);
        if !marker.is_null() {
            unsafe { crate::ffi::munmap_anon(marker.cast(), TLS_PAGE_BYTES) };
        }
    }
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_push_ext_corr(kind: u32, id: u64) -> c_int {
    if in_fork_child() || users_exiting() || inside_or_resolve() {
        return set_last_error(12);
    }
    let Some(stack) = ext_stack() else { return 12 };
    set_last_error(unsafe { (*stack).push(kind as usize, id) })
}
export_cupti!(cuptiActivityPushExternalCorrelationId => rs_cupti_activity_push_ext_corr);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_pop_ext_corr(kind: u32, out: *mut u64) -> c_int {
    if (!out.is_null() && !common::valid(out, 1))
        || in_fork_child()
        || users_exiting()
        || inside_or_resolve()
    {
        return set_last_error(1);
    }
    let Some(stack) = ext_stack() else { return 12 };
    let (rc, val) = unsafe { (*stack).pop(kind as usize) };
    if rc == 0 && !out.is_null() {
        unsafe { *out = val };
    }
    set_last_error(rc)
}
export_cupti!(cuptiActivityPopExternalCorrelationId => rs_cupti_activity_pop_ext_corr);

pub(crate) fn activity_flush_all_rs(flags: u32) -> c_int {
    flush_scope(null_mut(), 0, flags)
}

// Only the outer flush under begin() writes this thread's filter. Never
// allocate a page for ordinary refills.
pub(crate) fn drain_filter() -> (u32, u32) {
    let page = unsafe { (*tls_core()).tls_page_ptr };
    if page.is_null() {
        (0, 0)
    } else {
        unsafe { page.add(TLS_OFF_DRAIN).cast::<(u32, u32)>().read() }
    }
}

fn set_drain_filter(filter: (u32, u32)) -> bool {
    let Some(page) = tls_page() else { return false };
    unsafe {
        page.add(TLS_OFF_DRAIN).cast::<(u32, u32)>().write(filter);
        (*tls_core()).scoped_drain = u32::from(filter != (0, 0));
    }
    true
}

fn flush_scope(ctx: *mut c_void, stream: u32, flags: u32) -> c_int {
    if flags & !1 != 0 {
        return 1;
    }
    if !begin() {
        return 12;
    }
    let _errno = SavedErrno::new();
    match callbacks() {
        Ok(Some(_)) => {}
        other => {
            finish();
            return other.err().unwrap_or(7);
        }
    }
    let context = crate::registries::context_id(ctx);
    let scoped = !ctx.is_null() || stream != 0;
    if (!ctx.is_null() && context == 0) || (scoped && !set_drain_filter((context, stream))) {
        finish();
        return 12;
    }
    let start = if !scoped && (loader::current_mask() & (1u64 << 17)) != 0 {
        timestamp()
    } else {
        0
    };
    etbl::etbl_drain(flags & 1 != 0);
    unsafe { timing::gpu_flush(false, (context, stream), flags & 1 != 0) };
    unsafe { graphs::poll_graphs(false, (context, stream), flags & 1 != 0) };
    if start != 0 {
        activities::flush_overhead(start);
    }
    if scoped {
        set_drain_filter((0, 0));
    }
    let flushed = buffers::flush_buffers((context, stream));
    finish();
    if flushed {
        0
    } else {
        12
    }
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_flush_all(flags: u32) -> c_int {
    set_last_error(activity_flush_all_rs(flags))
}
export_cupti!(cuptiActivityFlushAll => rs_cupti_activity_flush_all);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_flush(ctx: *mut c_void, stream: u32, flags: u32) -> c_int {
    set_last_error(flush_scope(ctx, stream, flags))
}
export_cupti!(cuptiActivityFlush => rs_cupti_activity_flush);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_reg_timestamp_cb(read_ticks: *mut c_void) -> c_int {
    let Some(cb) = (unsafe { crate::fn_from_ptr::<TimestampCallback>(read_ticks) }) else {
        return set_last_error(1);
    };
    if !begin() {
        return set_last_error(1);
    }
    let _errno = SavedErrno::new();
    let changed = CLOCK_FN.load(Ordering::Acquire) != read_ticks;
    if changed {
        etbl::etbl_drain(false);
        unsafe { graphs::poll_graphs(true, (0, 0), false) };
        unsafe { timing::gpu_flush(true, (0, 0), false) };
        TICKS_PER_NS.store(measure_clock_rate(cb).to_bits(), Ordering::Release);
    }
    CLOCK_FN.store(read_ticks, Ordering::Release);
    if changed {
        etbl::etbl_recalibrate_all();
    }
    finish();
    0
}
export_cupti!(cuptiActivityRegisterTimestampCallback => rs_cupti_activity_reg_timestamp_cb);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_reg_callbacks(
    request_buffer: *mut c_void,
    complete_buffer: *mut c_void,
) -> c_int {
    let (Some(request), Some(complete)) = (
        unsafe { crate::fn_from_ptr::<BufferRequest>(request_buffer) },
        unsafe { crate::fn_from_ptr::<BufferComplete>(complete_buffer) },
    ) else {
        return set_last_error(1);
    };
    if !begin() {
        return set_last_error(12);
    }
    let rc = publish_callbacks(Some(Callbacks { request, complete }));
    finish();
    set_last_error(rc)
}
export_cupti!(cuptiActivityRegisterCallbacks => rs_cupti_activity_reg_callbacks);
