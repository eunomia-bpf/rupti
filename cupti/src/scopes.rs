//! Per-context activity scopes and resource/sync/NVTX callback domain dispatch.

use crate::ffi;
use core::ffi::c_void;
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, Ordering};
use rupti::cupti_ops::{
    apply_scope_mask, domain_callback_active, domain_mask_index, domain_update_bits, scope_slot,
    validate_scope_kind, SCOPE_CAP,
};

struct ScopeSlot {
    context: AtomicPtr<c_void>,
    enabled: AtomicU64,
    disabled: AtomicU64,
}

impl ScopeSlot {
    const fn empty() -> Self {
        Self {
            context: AtomicPtr::new(null_mut()),
            enabled: AtomicU64::new(0),
            disabled: AtomicU64::new(0),
        }
    }
}

static SCOPES: [ScopeSlot; SCOPE_CAP] = [const { ScopeSlot::empty() }; SCOPE_CAP];
static SCOPED: AtomicBool = AtomicBool::new(false);
static DOMAINS: [AtomicU64; 3] = [const { AtomicU64::new(0) }; 3];

#[no_mangle]
pub(crate) extern "C" fn scope_is_scoped() -> bool {
    SCOPED.load(Ordering::Relaxed)
}

#[no_mangle]
extern "C" fn scope_domain_bits(domain: u32) -> u64 {
    domain_bits(domain)
}

pub(crate) fn domain_bits(domain: u32) -> u64 {
    match domain_mask_index(domain) {
        Some(idx) => DOMAINS.get(idx).map_or(0, |d| d.load(Ordering::Relaxed)),
        None => 0,
    }
}

#[no_mangle]
extern "C" fn scope_domain_update(domain: u32, id: u32, on: bool) {
    let Some(slot) = domain_mask_index(domain).and_then(|idx| DOMAINS.get(idx)) else {
        return;
    };
    let bits = domain_update_bits(id);
    if on {
        slot.fetch_or(bits, Ordering::SeqCst);
    } else {
        slot.fetch_and(!bits, Ordering::SeqCst);
    }
}

#[no_mangle]
pub(crate) extern "C" fn scoped_mask(context: *mut c_void, mask: u64) -> u64 {
    if !SCOPED.load(Ordering::Acquire) || context.is_null() {
        return mask;
    }
    let base = ffi::uid(context);
    for step in 0..SCOPE_CAP {
        let Some(slot) = SCOPES.get(scope_slot(base, step)) else {
            break;
        };
        let key = slot.context.load(Ordering::SeqCst);
        if key.is_null() {
            break;
        }
        if key == context {
            return apply_scope_mask(
                mask,
                slot.enabled.load(Ordering::SeqCst),
                slot.disabled.load(Ordering::SeqCst),
            );
        }
    }
    mask
}

fn set_context(context: *mut c_void, kind: u32, on: bool) -> i32 {
    let rc = validate_scope_kind(
        ffi::in_fork_child(),
        context.is_null(),
        kind,
        rupti::activity::size(kind, crate::PROFILE),
    );
    if rc != 0 {
        return rc;
    }
    let base = ffi::uid(context);
    let bit = 1u64.wrapping_shl(kind);
    for step in 0..SCOPE_CAP {
        let Some(slot) = SCOPES.get(scope_slot(base, step)) else {
            break;
        };
        let prev =
            slot.context
                .compare_exchange(null_mut(), context, Ordering::SeqCst, Ordering::SeqCst);
        if matches!(prev, Err(cur) if cur != context) {
            continue;
        }
        if on {
            slot.disabled.fetch_and(!bit, Ordering::SeqCst);
            slot.enabled.fetch_or(bit, Ordering::SeqCst);
        } else {
            slot.enabled.fetch_and(!bit, Ordering::SeqCst);
            slot.disabled.fetch_or(bit, Ordering::SeqCst);
        }
        SCOPED.store(true, Ordering::SeqCst);
        ffi::refresh();
        return 0;
    }
    12
}

#[no_mangle]
extern "C" fn rs_cupti_enable_ctx(context: *mut c_void, kind: u32) -> i32 {
    set_context(context, kind, true)
}

#[no_mangle]
extern "C" fn rs_cupti_disable_ctx(context: *mut c_void, kind: u32) -> i32 {
    set_context(context, kind, false)
}

#[no_mangle]
unsafe extern "C" fn report_callback(domain: u32, id: u32, data: *const c_void) {
    unsafe { emit_callback(domain, id, data) };
}

pub(crate) unsafe fn emit_callback(domain: u32, id: u32, data: *const c_void) {
    let Some(slot) = domain_mask_index(domain).and_then(|idx| DOMAINS.get(idx)) else {
        return;
    };
    if !domain_callback_active(slot.load(Ordering::Relaxed), id) {
        return;
    }
    if ffi::callback_enter() {
        unsafe {
            ffi::dispatch_cb(domain, id, data);
            ffi::callback_leave();
        }
    }
}

#[no_mangle]
extern "C" fn reset_scopes() {
    for slot in &SCOPES {
        slot.enabled.store(0, Ordering::SeqCst);
        slot.disabled.store(0, Ordering::SeqCst);
        slot.context.store(null_mut(), Ordering::SeqCst);
    }
    SCOPED.store(false, Ordering::SeqCst);
    for d in &DOMAINS {
        d.store(0, Ordering::SeqCst);
    }
}

export_cupti!(cuptiActivityEnableContext => rs_cupti_enable_ctx);
export_cupti!(cuptiActivityDisableContext => rs_cupti_disable_ctx);
