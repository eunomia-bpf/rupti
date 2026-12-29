use core::ffi::{c_char, c_int, c_void, CStr};
use core::ptr::null_mut;
use core::sync::atomic::Ordering;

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

static RESULT_NAMES: [&CStr; 12] = [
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
    c"CUPTI_ERROR_OUT_OF_MEMORY",
    c"CUPTI_ERROR_NOT_READY",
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
    set_activity(kind, true)
}
export_cupti!(cuptiActivityEnable => rs_cupti_activity_enable);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_disable(kind: u32) -> c_int {
    set_activity(kind, false)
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
    set_api_activity(2, id, enable)
}
export_cupti!(cuptiActivityEnableRuntimeApi => rs_cupti_activity_enable_rt_api);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_enable_drv_api(id: u32, enable: u8) -> c_int {
    set_api_activity(1, id, enable)
}
export_cupti!(cuptiActivityEnableDriverApi => rs_cupti_activity_enable_drv_api);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_enable_ev_dev_ts(enable: u8) -> c_int {
    if enable > 1 {
        return 1;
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
        return 1;
    }
    if state::in_fork_child() {
        return 12;
    }
    if attribute == 9 || attribute == 17 {
        let on = unsafe { *value.cast::<u8>() };
        if on > 1 {
            return 1;
        }
        if attribute == 9 {
            PER_THREAD.store(on != 0, Ordering::Release);
        } else {
            EVENT_TIME.store(on != 0, Ordering::Release);
        }
        return 0;
    }
    if attribute != 0 && attribute != 2 {
        return 27;
    }
    let val_ptr = value.cast::<usize>();
    if unsafe { *size } != core::mem::size_of::<usize>() || !common::valid(val_ptr, 1) {
        return 1;
    }
    let n = activity::buffer_bound(attribute == 2, unsafe { *val_ptr });
    if n == 0 {
        return 1;
    }
    if attribute == 2 {
        buffers::POOL_LIMIT.store(n, Ordering::Release);
    } else {
        buffers::BUFFER_SIZE.store(n, Ordering::Release);
    }
    0
}
export_cupti!(cuptiActivitySetAttribute => rs_cupti_activity_set_attribute);

#[no_mangle]
unsafe extern "C" fn rs_cupti_subscribe(
    out: *mut *mut c_void,
    callback: *mut c_void,
    data: *mut c_void,
) -> c_int {
    if state::in_fork_child() || !common::valid(out, 1) || callback.is_null() {
        return 1;
    }
    let token = state::next_serial();
    if HANDLE
        .compare_exchange(0, token, Ordering::SeqCst, Ordering::Acquire)
        .is_err()
    {
        return 39;
    }
    USER_DATA.store(data, Ordering::Release);
    SUBSCRIBER.store(callback, Ordering::Release);
    SUBSCRIBED.store(true, Ordering::SeqCst);
    refresh();
    unsafe { *out = token as *mut c_void };
    0
}
export_cupti!(cuptiSubscribe => rs_cupti_subscribe);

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
        set_callbacks(on, subscription, domain, id)
    } else {
        1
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
        set_callbacks(on, subscription, domain, 0)
    } else {
        1
    }
}
export_cupti!(cuptiEnableDomain => rs_cupti_enable_domain);

#[no_mangle]
unsafe extern "C" fn rs_cupti_unsubscribe(subscription: *mut c_void) -> c_int {
    if unsafe { (*state::tls_core()).callback_depth } != 0 || state::inside_load(Ordering::Relaxed)
    {
        return 12;
    }
    if state::in_fork_child()
        || subscription.is_null()
        || subscription as usize != HANDLE.load(Ordering::Acquire)
        || !SUBSCRIBED.swap(false, Ordering::SeqCst)
    {
        return 19;
    }
    let _ = set_callbacks(0, subscription, 0, 0);
    while ACTIVE_CALLBACKS.load(Ordering::SeqCst) != 0 {
        crate::ffi::yield_now();
    }
    SUBSCRIBER.store(null_mut(), Ordering::Release);
    USER_DATA.store(null_mut(), Ordering::Release);
    etbl::etbl_finalize();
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
        return 1;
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
    1
}
export_cupti!(cuptiGetCallbackName => rs_cupti_get_callback_name);

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_version(out: *mut u32) -> c_int {
    if !common::valid(out, 1) {
        return 1;
    }
    unsafe { *out = if crate::PROFILE == 12 { 24 } else { 130001 } };
    0
}
export_cupti!(cuptiGetVersion => rs_cupti_get_version);

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_result_string(rc: c_int, out: *mut *const c_char) -> c_int {
    if !common::valid(out, 1) {
        return 1;
    }
    if let Some(idx) = cupti_ops::cupti_result_index(rc) {
        if let Some(name) = RESULT_NAMES.get(idx) {
            unsafe { *out = name.as_ptr() };
            return 0;
        }
    }
    unsafe { *out = c"CUPTI_ERROR_UNKNOWN".as_ptr() };
    1
}
export_cupti!(cuptiGetResultString => rs_cupti_get_result_string);

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_get_next_record(
    base: *mut u8,
    len: usize,
    out: *mut *mut u8,
) -> c_int {
    unsafe { crate::next_record(base, len, out) }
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
        return 12;
    }
    let _errno = SavedErrno::new();
    state::inside_store(true, Ordering::Relaxed);
    let rc = profiler::profiler_cleanup();
    if rc != 0 {
        USERS.fetch_and(ring::gate_operand(REOPEN), Ordering::AcqRel);
        state::inside_store(false, Ordering::Release);
        return rc;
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
    let etbl_was = etbl::etbl_active();
    etbl::etbl_finalize();
    unsafe { graphs::poll_graphs(true) };
    unsafe { graphs::retire_modules() };
    unsafe { timing::gpu_flush(true) };
    buffers::debug_log_finalize(etbl_was);
    let _ = buffers::flush_buffers();
    reset_finalize_state();
    USERS.fetch_and(ring::gate_operand(REOPEN), Ordering::AcqRel);
    state::inside_store(false, Ordering::Release);
    0
}
export_cupti!(cuptiFinalize => rs_cupti_finalize);
