//! Per-context activity scopes and resource/sync/NVTX callback domain dispatch.

use crate::ffi;
use core::ffi::c_void;
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, Ordering};
use rupti::cupti_ops::{
    apply_scope_mask, domain_callback_active, domain_mask_index, domain_update_bits,
    scope_probe_action, scope_slot, validate_scope_kind, SCOPE_CAP, SCOPE_TOMBSTONE,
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

pub(crate) fn scope_is_scoped() -> bool {
    SCOPED.load(Ordering::Relaxed)
}

pub(crate) fn domain_bits(domain: u32) -> u64 {
    match domain_mask_index(domain) {
        Some(idx) => DOMAINS.get(idx).map_or(0, |d| d.load(Ordering::Relaxed)),
        None => 0,
    }
}

pub(crate) fn scope_domain_update(domain: u32, id: u32, on: bool) {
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

pub(crate) fn scoped_mask(context: *mut c_void, mask: u64) -> u64 {
    if !SCOPED.load(Ordering::Acquire) || context.is_null() {
        return mask;
    }
    let target = context as usize;
    let base = crate::registries::context_id(context);
    for step in 0..SCOPE_CAP {
        let Some(slot) = SCOPES.get(scope_slot(base, step)) else {
            break;
        };
        let action = scope_probe_action(slot.context.load(Ordering::SeqCst) as usize, target);
        if action == 0 {
            break;
        }
        if action == 1 {
            return apply_scope_mask(
                mask,
                slot.enabled.load(Ordering::SeqCst),
                slot.disabled.load(Ordering::SeqCst),
            );
        }
    }
    mask
}

fn update_slot_bits(slot: &ScopeSlot, bit: u64, on: bool) {
    if on {
        slot.disabled.fetch_and(!bit, Ordering::SeqCst);
        slot.enabled.fetch_or(bit, Ordering::SeqCst);
    } else {
        slot.enabled.fetch_and(!bit, Ordering::SeqCst);
        slot.disabled.fetch_or(bit, Ordering::SeqCst);
    }
    SCOPED.store(true, Ordering::SeqCst);
    ffi::refresh();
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
    let target = context as usize;
    if target == 0 || target == SCOPE_TOMBSTONE {
        return 1;
    }
    let tomb = SCOPE_TOMBSTONE as *mut c_void;
    let base = crate::registries::context_id(context);
    let bit = 1u64.wrapping_shl(kind);
    for _ in 0..SCOPE_CAP {
        let mut first_free: Option<(usize, *mut c_void)> = None;
        for step in 0..SCOPE_CAP {
            let idx = scope_slot(base, step);
            let Some(slot) = SCOPES.get(idx) else {
                break;
            };
            let cur = slot.context.load(Ordering::SeqCst);
            match scope_probe_action(cur as usize, target) {
                1 => {
                    update_slot_bits(slot, bit, on);
                    return 0;
                }
                0 => {
                    if first_free.is_none() {
                        first_free = Some((idx, null_mut()));
                    }
                    break;
                }
                2 if first_free.is_none() => {
                    first_free = Some((idx, tomb));
                }
                _ => {}
            }
        }
        let Some((idx, expected)) = first_free else {
            return 12;
        };
        let Some(slot) = SCOPES.get(idx) else {
            return 12;
        };
        if slot
            .context
            .compare_exchange(expected, context, Ordering::SeqCst, Ordering::SeqCst)
            .is_ok()
        {
            slot.enabled.store(0, Ordering::SeqCst);
            slot.disabled.store(0, Ordering::SeqCst);
            update_slot_bits(slot, bit, on);
            return 0;
        }
    }
    12
}

pub(crate) fn retire_context(context: *mut c_void) {
    let target = context as usize;
    if !SCOPED.load(Ordering::Acquire) || target == 0 || target == SCOPE_TOMBSTONE {
        return;
    }
    let tomb = SCOPE_TOMBSTONE as *mut c_void;
    let base = crate::registries::context_id(context);
    for step in 0..SCOPE_CAP {
        let Some(slot) = SCOPES.get(scope_slot(base, step)) else {
            break;
        };
        let action = scope_probe_action(slot.context.load(Ordering::SeqCst) as usize, target);
        if action == 0 {
            break;
        }
        if action == 1 {
            slot.enabled.store(0, Ordering::SeqCst);
            slot.disabled.store(0, Ordering::SeqCst);
            let _ =
                slot.context
                    .compare_exchange(context, tomb, Ordering::SeqCst, Ordering::SeqCst);
            break;
        }
    }
}

#[no_mangle]
extern "C" fn rs_cupti_enable_ctx(context: *mut c_void, kind: u32) -> i32 {
    crate::state::set_last_error(set_context(context, kind, true))
}

#[no_mangle]
extern "C" fn rs_cupti_disable_ctx(context: *mut c_void, kind: u32) -> i32 {
    crate::state::set_last_error(set_context(context, kind, false))
}

pub(crate) unsafe fn report_callback(domain: u32, id: u32, data: *const c_void) {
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

pub(crate) fn reset_scopes() {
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
