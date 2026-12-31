use core::ffi::{c_char, c_int, c_void, CStr};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU8, AtomicUsize, Ordering};

use rupti::{activity, cupti_ops, ring};

use crate::common::{self, SavedErrno};
use crate::state::{
    self, ACTIVE_CALLBACKS, ACTIVITY_BIT_EXTRA, CLOCK_FN, COMPLETE_FN, EVENT_TIME, GENERATION,
    HANDLE, KINDS, NEXT_ID, PER_THREAD, REOPEN, REQUEST_FN, SUBSCRIBED, SUBSCRIBER, TICKS_PER_NS,
    USERS, USER_DATA,
};
use crate::{
    activities, buffers, cbid_names, etbl, graphs, nvtx, profiler, registries, scopes, symbols,
    timing,
};

pub(crate) static THREAD_ID_TYPE: AtomicU32 = AtomicU32::new(0);
pub(crate) static LATENCY_TIMESTAMPS: AtomicBool = AtomicBool::new(false);
pub(crate) static LAUNCH_ATTRIBUTES: AtomicBool = AtomicBool::new(false);
pub(crate) static ALL_SYNC_RECORDS: AtomicBool = AtomicBool::new(false);
static ZEROED: AtomicBool = AtomicBool::new(false);
static PINNED: AtomicBool = AtomicBool::new(false);
static CDP: AtomicUsize = AtomicUsize::new(8 << 20);
static GRAPH_SIZE: AtomicUsize = AtomicUsize::new(16 << 20);
static SEM_SIZE: AtomicUsize = AtomicUsize::new(25000);
static SEM_LIMIT: AtomicUsize = AtomicUsize::new(250);
static DEVICE_PREALLOC: AtomicUsize = AtomicUsize::new(3);
static SEM_PREALLOC: AtomicUsize = AtomicUsize::new(3);

fn attr_flag(id: u32) -> &'static AtomicBool {
    match id {
        5 => &ZEROED,
        8 => &PINNED,
        9 => &PER_THREAD,
        15 => &LATENCY_TIMESTAMPS,
        16 => &ALL_SYNC_RECORDS,
        17 => &EVENT_TIME,
        _ => &LAUNCH_ATTRIBUTES,
    }
}

fn attr_word(id: u32) -> &'static AtomicUsize {
    match id {
        0 => &buffers::BUFFER_SIZE,
        1 => &CDP,
        2 => &buffers::POOL_LIMIT,
        3 => &SEM_SIZE,
        4 => &SEM_LIMIT,
        6 => &DEVICE_PREALLOC,
        7 => &SEM_PREALLOC,
        _ => &GRAPH_SIZE,
    }
}

static SUPPORTED_DOMAINS: [u32; 5] = [1, 2, 3, 4, 5];

static RESULT_NAMES: [&CStr; 18] = [
    c"CUPTI_SUCCESS",
    c"CUPTI_ERROR_INVALID_PARAMETER",
    c"CUPTI_ERROR_INVALID_CONTEXT",
    c"CUPTI_ERROR_MAX_LIMIT_REACHED",
    c"CUPTI_ERROR_QUEUE_EMPTY",
    c"CUPTI_ERROR_INVALID_HANDLE",
    c"CUPTI_ERROR_INVALID_KIND",
    c"CUPTI_ERROR_NOT_SUPPORTED",
    c"CUPTI_ERROR_INSUFFICIENT_PRIVILEGES",
    c"CUPTI_ERROR_MULTIPLE_SUBSCRIBERS_NOT_SUPPORTED",
    c"CUPTI_ERROR_INVALID_DEVICE",
    c"CUPTI_ERROR_INVALID_OPERATION",
    c"CUPTI_ERROR_PARAMETER_SIZE_NOT_SUFFICIENT",
    c"CUPTI_ERROR_NOT_READY",
    c"CUPTI_ERROR_NOT_INITIALIZED",
    c"CUPTI_ERROR_INVALID_METRIC_NAME",
    c"CUPTI_ERROR_INVALID_CHIP_NAME",
    c"CUPTI_ERROR_OUT_OF_MEMORY",
];

static ERROR_MESSAGES: [&CStr; RESULT_NAMES.len()] = [
    c"Success",
    c"Invalid parameter",
    c"Invalid context",
    c"Maximum limit reached",
    c"Queue is empty",
    c"Invalid handle",
    c"Invalid activity kind",
    c"Operation not supported",
    c"Insufficient privileges",
    c"Multiple subscribers are not supported",
    c"Invalid device",
    c"Invalid operation",
    c"Parameter size is not sufficient",
    c"Not ready",
    c"CUPTI is not initialized",
    c"Invalid metric name",
    c"Invalid chip name",
    c"Out of memory",
];

pub(crate) fn refresh() {
    let k = KINDS.load(Ordering::Relaxed);
    let has_extra =
        scopes::scope_is_scoped() || scopes::domain_bits(3) != 0 || scopes::domain_bits(4) != 0;
    if k != 0 || SUBSCRIBED.load(Ordering::Acquire) || has_extra {
        let _ = etbl::etbl_ensure_init();
    }
    let mut site = state::sites_ptr();
    if etbl::etbl_active() {
        etbl::etbl_sync_domains();
        while !site.is_null() && unsafe { !(*site).name.is_null() } {
            unsafe { (*site).mask.store(0, Ordering::Relaxed) };
            site = unsafe { site.add(1) };
        }
        return;
    }
    let has_live_graphs = graphs::graph_has_live();
    while !site.is_null() && unsafe { !(*site).name.is_null() } {
        let mut mask = activity::site_mask(
            k,
            unsafe { (*site).domain == 1 },
            unsafe { (*site).activity_enabled.load(Ordering::Relaxed) },
            unsafe { (*site).callback.load(Ordering::Relaxed) },
            unsafe { (*site).cleanup } && has_live_graphs,
        );
        if has_extra {
            mask |= ACTIVITY_BIT_EXTRA;
        }
        unsafe { (*site).mask.store(mask, Ordering::Release) };
        if mask != 0 {
            unsafe { (*site).bypass.store(null_mut(), Ordering::Release) };
        }
        site = unsafe { site.add(1) };
    }
}

fn set_activity(kind: u32, on: bool) -> c_int {
    if state::in_fork_child() {
        return 12;
    }
    if kind >= 61 || activity::size(kind, crate::PROFILE) == 0 {
        return 21;
    }
    let bit = 1u64 << kind;
    if on {
        KINDS.fetch_or(bit, Ordering::SeqCst);
    } else {
        KINDS.fetch_and(!bit, Ordering::SeqCst);
    }
    if !on && (kind == 1 || kind == 2 || kind == 3 || kind == 10) {
        timing::gpu_break_chain(0);
    }
    if !on && (kind == 3 || kind == 10) {
        NEXT_ID.fetch_add(1, Ordering::Relaxed);
    }
    if !on && kind == 12 {
        nvtx::nvtx_advance_start_epoch();
    }
    if kind == 4 || kind == 5 {
        let dom = kind - 3;
        etbl::etbl_set_api_all(dom, on);
        let mut site = state::sites_ptr();
        while !site.is_null() && unsafe { !(*site).name.is_null() } {
            if unsafe { (*site).domain } == dom {
                unsafe { (*site).activity_enabled.store(on, Ordering::Release) };
            }
            site = unsafe { site.add(1) };
        }
    }
    refresh();
    0
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_enable(kind: u32) -> c_int {
    state::set_last_error(set_activity(kind, true))
}
export_cupti!(cuptiActivityEnable => rs_cupti_activity_enable);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_disable(kind: u32) -> c_int {
    state::set_last_error(set_activity(kind, false))
}
export_cupti!(cuptiActivityDisable => rs_cupti_activity_disable);

fn set_api_activity(domain: u32, id: u32, enable: u8) -> c_int {
    if id == 0 || id >= 1024 || enable > 1 {
        return 1;
    }
    let on = enable != 0;
    etbl::etbl_set_api_bit(domain, id, on);
    let mut site = state::sites_ptr();
    while !site.is_null() && unsafe { !(*site).name.is_null() } {
        if unsafe { (*site).domain == domain && (*site).id == id } {
            unsafe { (*site).activity_enabled.store(on, Ordering::Release) };
        }
        site = unsafe { site.add(1) };
    }
    refresh();
    0
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_enable_rt_api(id: u32, enable: u8) -> c_int {
    state::set_last_error(set_api_activity(2, id, enable))
}
export_cupti!(cuptiActivityEnableRuntimeApi => rs_cupti_activity_enable_rt_api);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_enable_drv_api(id: u32, enable: u8) -> c_int {
    state::set_last_error(set_api_activity(1, id, enable))
}
export_cupti!(cuptiActivityEnableDriverApi => rs_cupti_activity_enable_drv_api);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_enable_ev_dev_ts(enable: u8) -> c_int {
    if enable > 1 {
        return state::set_last_error(1);
    }
    EVENT_TIME.store(enable != 0, Ordering::Release);
    0
}
export_cupti!(cuptiActivityEnableCudaEventDeviceTimestamps => rs_cupti_activity_enable_ev_dev_ts);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_set_attribute(
    attribute: u32,
    size: *mut usize,
    value: *mut c_void,
) -> c_int {
    if !common::valid(size, 1) || unsafe { *size } == 0 || value.is_null() {
        return state::set_last_error(1);
    }
    if state::in_fork_child() {
        return state::set_last_error(12);
    }
    let Some(width) = cupti_ops::activity_attr_size(attribute) else {
        return state::set_last_error(27);
    };
    if unsafe { *size } != width || !rupti::ring::valid_span(value as usize, width, width, 1) {
        return state::set_last_error(1);
    }
    let raw = unsafe {
        match width {
            1 => value.cast::<u8>().read() as usize,
            4 => value.cast::<u32>().read() as usize,
            _ => value.cast::<usize>().read(),
        }
    };
    let limit = if attribute == 7 {
        &SEM_LIMIT
    } else {
        &buffers::POOL_LIMIT
    };
    if !cupti_ops::activity_attr_valid(attribute, raw, limit.load(Ordering::Acquire)) {
        return state::set_last_error(1);
    }
    match width {
        1 => attr_flag(attribute).store(raw != 0, Ordering::Release),
        4 => THREAD_ID_TYPE.store(raw as u32, Ordering::Release),
        _ => {
            let n = if attribute == 2 {
                activity::buffer_bound(true, raw)
            } else {
                raw
            };
            attr_word(attribute).store(n, Ordering::Release);
            if attribute == 2 || attribute == 4 {
                let pre = if attribute == 2 {
                    &DEVICE_PREALLOC
                } else {
                    &SEM_PREALLOC
                };
                pre.fetch_min(n.saturating_sub(1), Ordering::AcqRel);
            }
        }
    }
    0
}
export_cupti!(cuptiActivitySetAttribute => rs_cupti_activity_set_attribute);

#[repr(C)]
struct SubscriberParams {
    struct_size: usize,
    subscriber_name: *const c_char,
    old_subscriber_name: *mut c_char,
    old_subscriber_size: usize,
}
const _: () = assert!(size_of::<SubscriberParams>() == 32);
const CUPTI_SUBSCRIBER_NAME_MAX_LEN: usize = 53;
static SUBSCRIBER_NAME: [AtomicU8; 64] = [const { AtomicU8::new(0) }; 64];

fn clear_subscriber_name() {
    for byte in &SUBSCRIBER_NAME {
        byte.store(0, Ordering::Release);
    }
}

unsafe fn store_subscriber_name(name: *const c_char) {
    let prefix = if name.is_null() {
        &b"CUPTI"[..]
    } else {
        &b"CUPTI for "[..]
    };
    let mut bytes = [0u8; 64];
    for (dst, src) in bytes.iter_mut().zip(prefix) {
        *dst = *src;
    }
    if !name.is_null() {
        for (i, dst) in bytes
            .iter_mut()
            .skip(prefix.len())
            .take(CUPTI_SUBSCRIBER_NAME_MAX_LEN)
            .enumerate()
        {
            if !common::valid(name, i + 1) {
                break;
            }
            let ch = unsafe { *name.add(i) } as u8;
            if ch == 0 {
                break;
            }
            *dst = ch;
        }
    }
    for (dst, byte) in SUBSCRIBER_NAME
        .iter()
        .rev()
        .zip(bytes.iter().rev().copied())
    {
        dst.store(byte, Ordering::Release);
    }
}

unsafe fn copy_subscriber_name(out: *mut c_char, size: usize) {
    let n = size.min(SUBSCRIBER_NAME.len());
    if n == 0 || !common::valid(out, n) {
        return;
    }
    for (i, byte) in SUBSCRIBER_NAME.iter().take(n).enumerate() {
        let ch = if i + 1 == n {
            0
        } else {
            byte.load(Ordering::Acquire)
        };
        unsafe { *out.add(i) = ch as c_char };
        if ch == 0 {
            break;
        }
    }
}

unsafe fn subscribe(
    out: *mut *mut c_void,
    callback: *mut c_void,
    data: *mut c_void,
    params: *const SubscriberParams,
) -> c_int {
    if state::in_fork_child() || !common::valid(out, 1) || callback.is_null() {
        return 1;
    }
    if !params.is_null()
        && (!common::valid(params, 1)
            || unsafe { (*params).struct_size } < size_of::<SubscriberParams>())
    {
        return 1;
    }
    let token = state::next_serial();
    if HANDLE
        .compare_exchange(0, token, Ordering::SeqCst, Ordering::Acquire)
        .is_err()
    {
        if !params.is_null() {
            unsafe {
                copy_subscriber_name((*params).old_subscriber_name, (*params).old_subscriber_size)
            };
        }
        return 39;
    }
    let name = if params.is_null() {
        core::ptr::null()
    } else {
        unsafe { (*params).subscriber_name }
    };
    unsafe { store_subscriber_name(name) };
    USER_DATA.store(data, Ordering::Release);
    SUBSCRIBER.store(callback, Ordering::Release);
    SUBSCRIBED.store(true, Ordering::SeqCst);
    refresh();
    unsafe { *out = token as *mut c_void };
    0
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_subscribe(
    out: *mut *mut c_void,
    callback: *mut c_void,
    data: *mut c_void,
) -> c_int {
    state::set_last_error(unsafe { subscribe(out, callback, data, core::ptr::null()) })
}
export_cupti!(cuptiSubscribe => rs_cupti_subscribe);

#[no_mangle]
unsafe extern "C" fn rs_cupti_subscribe_v2(
    out: *mut *mut c_void,
    callback: *mut c_void,
    data: *mut c_void,
    params: *mut SubscriberParams,
) -> c_int {
    state::set_last_error(unsafe { subscribe(out, callback, data, params) })
}
export_cupti!(cuptiSubscribe_v2 => rs_cupti_subscribe_v2);

fn set_callbacks(on: u32, subscription: *mut c_void, domain: u32, id: u32) -> c_int {
    if state::in_fork_child()
        || subscription.is_null()
        || subscription as usize != HANDLE.load(Ordering::Acquire)
    {
        return 19;
    }
    if on > 1 || domain > 5 || id >= 1024 || (domain >= 3 && id >= 64) {
        return 1;
    }
    let enable = on != 0;
    for d in 3..=5u32 {
        if domain == 0 || domain == d {
            scopes::scope_domain_update(d, id, enable);
        }
    }
    if domain <= 2 {
        if id == 0 {
            etbl::etbl_set_cb_all(domain, enable);
        } else {
            etbl::etbl_set_cb_bit(domain, id, enable);
        }
    }
    let mut site = state::sites_ptr();
    while !site.is_null() && unsafe { !(*site).name.is_null() } {
        let s_dom = unsafe { (*site).domain };
        let s_id = unsafe { (*site).id };
        if (domain == 0 || s_dom == domain) && (id == 0 || s_id == id) {
            unsafe { (*site).callback.store(enable, Ordering::Release) };
        }
        site = unsafe { site.add(1) };
    }
    refresh();
    0
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_enable_callback(
    on: u32,
    subscription: *mut c_void,
    domain: u32,
    id: u32,
) -> c_int {
    if domain != 0 && id != 0 {
        state::set_last_error(set_callbacks(on, subscription, domain, id))
    } else {
        state::set_last_error(1)
    }
}
export_cupti!(cuptiEnableCallback => rs_cupti_enable_callback);

#[no_mangle]
unsafe extern "C" fn rs_cupti_enable_domain(
    on: u32,
    subscription: *mut c_void,
    domain: u32,
) -> c_int {
    if domain != 0 {
        state::set_last_error(set_callbacks(on, subscription, domain, 0))
    } else {
        state::set_last_error(1)
    }
}
export_cupti!(cuptiEnableDomain => rs_cupti_enable_domain);

#[no_mangle]
unsafe extern "C" fn rs_cupti_unsubscribe(subscription: *mut c_void) -> c_int {
    if unsafe { (*state::tls_core()).callback_depth } != 0 || state::inside_load(Ordering::Relaxed)
    {
        return state::set_last_error(12);
    }
    if state::in_fork_child()
        || subscription.is_null()
        || subscription as usize != HANDLE.load(Ordering::Acquire)
        || !SUBSCRIBED.swap(false, Ordering::SeqCst)
    {
        return state::set_last_error(19);
    }
    let _ = set_callbacks(0, subscription, 0, 0);
    while ACTIVE_CALLBACKS.load(Ordering::SeqCst) != 0 {
        crate::ffi::yield_now();
    }
    SUBSCRIBER.store(null_mut(), Ordering::Release);
    USER_DATA.store(null_mut(), Ordering::Release);
    etbl::etbl_finalize();
    clear_subscriber_name();
    HANDLE.store(0, Ordering::Release);
    0
}
export_cupti!(cuptiUnsubscribe => rs_cupti_unsubscribe);

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_callback_name(
    domain: u32,
    id: u32,
    out: *mut *const c_char,
) -> c_int {
    if !common::valid(out, 1) {
        return state::set_last_error(1);
    }
    let mut site = state::sites_ptr();
    while !site.is_null() && unsafe { !(*site).name.is_null() } {
        if unsafe { (*site).domain == domain && (*site).id == id } {
            unsafe { *out = (*site).name };
            return 0;
        }
        site = unsafe { site.add(1) };
    }
    let cached = etbl::etbl_cached_cb_name(domain, id);
    if !cached.is_null() {
        unsafe { *out = cached };
        return 0;
    }
    let static_name = cbid_names::cbid_static_name(domain, id);
    if !static_name.is_null() {
        unsafe { *out = static_name };
        return 0;
    }
    state::set_last_error(1)
}
export_cupti!(cuptiGetCallbackName => rs_cupti_get_callback_name);

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_version(out: *mut u32) -> c_int {
    if !common::valid(out, 1) {
        return state::set_last_error(1);
    }
    unsafe { *out = if crate::PROFILE == 12 { 24 } else { 130001 } };
    0
}
export_cupti!(cuptiGetVersion => rs_cupti_get_version);

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_result_string(rc: c_int, out: *mut *const c_char) -> c_int {
    if !common::valid(out, 1) {
        return state::set_last_error(1);
    }
    if let Some(idx) = cupti_ops::cupti_result_index(rc) {
        if let Some(name) = RESULT_NAMES.get(idx) {
            unsafe { *out = name.as_ptr() };
            return 0;
        }
    }
    unsafe { *out = c"CUPTI_ERROR_UNKNOWN".as_ptr() };
    state::set_last_error(1)
}
export_cupti!(cuptiGetResultString => rs_cupti_get_result_string);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_get_next_record(
    base: *mut u8,
    len: usize,
    out: *mut *mut u8,
) -> c_int {
    state::set_last_error(unsafe { crate::next_record(base, len, out) })
}
export_cupti!(cuptiActivityGetNextRecord => rs_cupti_activity_get_next_record);

fn clear_all_sites() {
    let mut site = state::sites_ptr();
    while !site.is_null() && unsafe { !(*site).name.is_null() } {
        unsafe {
            (*site).callback.store(false, Ordering::Release);
            (*site).activity_enabled.store(false, Ordering::Release);
        }
        site = unsafe { site.add(1) };
    }
}

fn reset_finalize_state() {
    clear_subscriber_name();
    crate::periodic::stop();
    ZEROED.store(false, Ordering::Release);
    PINNED.store(false, Ordering::Release);
    CDP.store(8 << 20, Ordering::Release);
    GRAPH_SIZE.store(16 << 20, Ordering::Release);
    SEM_SIZE.store(25000, Ordering::Release);
    SEM_LIMIT.store(250, Ordering::Release);
    DEVICE_PREALLOC.store(3, Ordering::Release);
    SEM_PREALLOC.store(3, Ordering::Release);
    THREAD_ID_TYPE.store(0, Ordering::Release);
    LATENCY_TIMESTAMPS.store(false, Ordering::Release);
    LAUNCH_ATTRIBUTES.store(false, Ordering::Release);
    ALL_SYNC_RECORDS.store(false, Ordering::Release);
    REQUEST_FN.store(null_mut(), Ordering::Release);
    COMPLETE_FN.store(null_mut(), Ordering::Release);
    CLOCK_FN.store(null_mut(), Ordering::Release);
    TICKS_PER_NS.store(1.0f64.to_bits(), Ordering::Release);
    EVENT_TIME.store(false, Ordering::Release);
    PER_THREAD.store(false, Ordering::Release);
    buffers::POOL_LIMIT.store(buffers::BUFFER_COUNT, Ordering::Release);
    buffers::BUFFER_SIZE.store(usize::MAX, Ordering::Release);
    nvtx::reset_markers();
    symbols::invalidate_symbols(null_mut());
    symbols::reset_snapshots_if_no_live_graphs();
    registries::CONTEXT_EPOCH.fetch_add(1, Ordering::SeqCst);
    buffers::reset_drops();
    let g = ring::fork_gen(GENERATION.load(Ordering::Relaxed), false);
    GENERATION.store(g, Ordering::SeqCst);
    state::clear_cached_ctx();
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_finalize() -> c_int {
    if state::inside_or_resolve()
        || state::foreign_pid()
        || state::in_fork_child()
        || !state::claim_user(true)
    {
        return state::set_last_error(12);
    }
    let _errno = SavedErrno::new();
    state::inside_store(true, Ordering::Relaxed);
    let rc = profiler::profiler_cleanup();
    if rc != 0 {
        USERS.fetch_and(ring::gate_operand(REOPEN), Ordering::AcqRel);
        state::inside_store(false, Ordering::Release);
        return state::set_last_error(rc);
    }
    KINDS.store(0, Ordering::SeqCst);
    scopes::reset_scopes();
    activities::reset_allocations();
    etbl::etbl_reset_bits();
    clear_all_sites();
    refresh();
    SUBSCRIBED.store(false, Ordering::SeqCst);
    while ACTIVE_CALLBACKS.load(Ordering::SeqCst) != 0 {
        crate::ffi::yield_now();
    }
    SUBSCRIBER.store(null_mut(), Ordering::Release);
    USER_DATA.store(null_mut(), Ordering::Release);
    HANDLE.store(0, Ordering::Release);
    etbl::etbl_finalize();
    unsafe { graphs::poll_graphs(true) };
    unsafe { graphs::retire_modules() };
    unsafe { timing::gpu_flush(true) };

    let _ = buffers::flush_buffers((0, 0));
    reset_finalize_state();
    USERS.fetch_and(ring::gate_operand(REOPEN), Ordering::AcqRel);
    state::inside_store(false, Ordering::Release);
    0
}
export_cupti!(cuptiFinalize => rs_cupti_finalize);

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_error_message(rc: c_int, out: *mut *const c_char) -> c_int {
    if !common::valid(out, 1) {
        return state::set_last_error(1);
    }
    if let Some(msg) = cupti_ops::cupti_result_index(rc).and_then(|i| ERROR_MESSAGES.get(i)) {
        unsafe { *out = msg.as_ptr() };
        return 0;
    }
    unsafe { *out = c"Unknown CUPTI error".as_ptr() };
    state::set_last_error(1)
}
export_cupti!(cuptiGetErrorMessage => rs_cupti_get_error_message);

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_last_error() -> c_int {
    state::take_last_error()
}
export_cupti!(cuptiGetLastError => rs_cupti_get_last_error);

#[no_mangle]
unsafe extern "C" fn rs_cupti_supported_domains(
    count: *mut usize,
    table: *mut *const u32,
) -> c_int {
    if !common::valid(count, 1) || !common::valid(table, 1) {
        return state::set_last_error(1);
    }
    unsafe {
        count.write(SUPPORTED_DOMAINS.len());
        table.write(SUPPORTED_DOMAINS.as_ptr());
    }
    0
}
export_cupti!(cuptiSupportedDomains => rs_cupti_supported_domains);

#[no_mangle]
unsafe extern "C" fn rs_cupti_enable_all_domains(enable: u32, subscriber: *mut c_void) -> c_int {
    state::set_last_error(set_callbacks(enable, subscriber, 0, 0))
}
export_cupti!(cuptiEnableAllDomains => rs_cupti_enable_all_domains);

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_callback_state(
    enable: *mut u32,
    subscriber: *mut c_void,
    domain: u32,
    id: u32,
) -> c_int {
    if !common::valid(enable, 1) {
        return state::set_last_error(1);
    }
    if state::in_fork_child()
        || subscriber.is_null()
        || subscriber as usize != HANDLE.load(Ordering::Acquire)
    {
        return state::set_last_error(19);
    }
    if !cupti_ops::callback_query_valid(domain, id) {
        return state::set_last_error(1);
    }
    let active = if domain <= 2 {
        etbl::etbl_cb_bit(domain, id)
    } else {
        cupti_ops::domain_callback_active(scopes::domain_bits(domain), id)
    };
    unsafe { enable.write(active as u32) };
    0
}
export_cupti!(cuptiGetCallbackState => rs_cupti_get_callback_state);

const _: () = assert!(size_of::<usize>() == 8);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_get_attribute(
    attr: u32,
    size: *mut usize,
    value: *mut c_void,
) -> c_int {
    if !common::valid(size, 1) || value.is_null() {
        return state::set_last_error(1);
    }
    if state::in_fork_child() {
        return state::set_last_error(12);
    }
    let Some(needed) = cupti_ops::activity_attr_size(attr) else {
        return state::set_last_error(27);
    };
    if unsafe { *size } < needed {
        unsafe { size.write(needed) };
        return state::set_last_error(10);
    }
    if !ring::valid_span(value as usize, needed, needed, 1) {
        return state::set_last_error(1);
    }
    unsafe {
        match needed {
            1 => value
                .cast::<u8>()
                .write(attr_flag(attr).load(Ordering::Acquire) as u8),
            4 => value
                .cast::<u32>()
                .write(THREAD_ID_TYPE.load(Ordering::Acquire)),
            _ => value
                .cast::<usize>()
                .write(attr_word(attr).load(Ordering::Acquire)),
        }
    }
    unsafe { size.write(needed) };
    0
}
export_cupti!(cuptiActivityGetAttribute => rs_cupti_activity_get_attribute);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_flush_period(ms: u32) -> c_int {
    if state::in_fork_child() {
        return state::set_last_error(12);
    }
    state::set_last_error(crate::periodic::configure(ms))
}
export_cupti!(cuptiActivityFlushPeriod => rs_cupti_activity_flush_period);

#[no_mangle]
unsafe extern "C" fn rs_cupti_set_thread_id_type(kind: u32) -> c_int {
    if state::in_fork_child() {
        return state::set_last_error(12);
    }
    if !cupti_ops::thread_id_type_valid(kind) {
        return state::set_last_error(1);
    }
    THREAD_ID_TYPE.store(kind, Ordering::Release);
    0
}
export_cupti!(cuptiSetThreadIdType => rs_cupti_set_thread_id_type);

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_thread_id_type(out: *mut u32) -> c_int {
    if !common::valid(out, 1) {
        return state::set_last_error(1);
    }
    unsafe { out.write(THREAD_ID_TYPE.load(Ordering::Acquire)) };
    0
}
export_cupti!(cuptiGetThreadIdType => rs_cupti_get_thread_id_type);

fn set_activity_flag(flag: &AtomicBool, enable: u8) -> c_int {
    if state::in_fork_child() {
        return 12;
    }
    if !cupti_ops::activity_flag_valid(enable) {
        return 1;
    }
    flag.store(enable != 0, Ordering::Release);
    0
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_enable_latency_timestamps(enable: u8) -> c_int {
    state::set_last_error(set_activity_flag(&LATENCY_TIMESTAMPS, enable))
}
export_cupti!(cuptiActivityEnableLatencyTimestamps => rs_cupti_enable_latency_timestamps);

#[no_mangle]
unsafe extern "C" fn rs_cupti_enable_launch_attributes(enable: u8) -> c_int {
    state::set_last_error(set_activity_flag(&LAUNCH_ATTRIBUTES, enable))
}
export_cupti!(cuptiActivityEnableLaunchAttributes => rs_cupti_enable_launch_attributes);

#[no_mangle]
unsafe extern "C" fn rs_cupti_enable_all_sync_records(enable: u8) -> c_int {
    state::set_last_error(set_activity_flag(&ALL_SYNC_RECORDS, enable))
}
export_cupti!(cuptiActivityEnableAllSyncRecords => rs_cupti_enable_all_sync_records);
