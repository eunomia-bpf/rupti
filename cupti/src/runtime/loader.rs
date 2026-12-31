use core::ffi::{c_char, c_int, c_void, CStr};
use core::ptr::{null, null_mut};
use core::sync::atomic::{AtomicPtr, Ordering};

use rupti::cupti_ops;

use crate::common::{self, SavedErrno};
use crate::state::{self, DriverHook, Site, KINDS, RTLD_LAZY, RTLD_NOLOAD};
use crate::{registries, scopes};

const RTLD_NEXT: *mut c_void = (-1isize) as *mut c_void;
const RTLD_NOW: c_int = 2;
const RTLD_NODELETE: c_int = 0x1000;

pub(crate) const DRIVER_LIB: &CStr = c"libcuda.so.1";
pub(crate) const RUNTIME_LIB: &CStr = if crate::PROFILE == 12 {
    c"libcudart.so.12"
} else {
    c"libcudart.so.13"
};

type DlsymFn = unsafe extern "C" fn(*mut c_void, *const c_char) -> *mut c_void;

#[repr(C)]
struct DlInfo {
    dli_fname: *const c_char,
    dli_fbase: *mut c_void,
    dli_sname: *const c_char,
    dli_saddr: *mut c_void,
}

extern "C" {
    fn dlvsym(handle: *mut c_void, symbol: *const c_char, version: *const c_char) -> *mut c_void;
    fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> c_int;
    fn dladdr(addr: *const c_void, info: *mut DlInfo) -> c_int;
}

static REAL_DLSYM: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_GET_CTX: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_GET_DEV: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_EV_CREATE: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_EV_DESTROY_V2: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_EV_DESTROY: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_EV_RECORD: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_EV_QUERY: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SYM_EV_ELAPSED: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

fn real_dlsym_fn() -> Option<DlsymFn> {
    if let Some(f) = unsafe { crate::fn_from_ptr::<DlsymFn>(REAL_DLSYM.load(Ordering::Acquire)) } {
        return Some(f);
    }
    #[cfg(target_arch = "aarch64")]
    let vers: [&CStr; 2] = [c"GLIBC_2.34", c"GLIBC_2.17"];
    #[cfg(not(target_arch = "aarch64"))]
    let vers: [&CStr; 2] = [c"GLIBC_2.34", c"GLIBC_2.2.5"];
    for v in vers {
        let p = unsafe { dlvsym(RTLD_NEXT, c"dlsym".as_ptr(), v.as_ptr()) };
        if !p.is_null() {
            let _ = REAL_DLSYM.compare_exchange(null_mut(), p, Ordering::AcqRel, Ordering::Acquire);
            return unsafe { crate::fn_from_ptr::<DlsymFn>(REAL_DLSYM.load(Ordering::Acquire)) };
        }
    }
    None
}

unsafe fn cstr_eq(a: *const c_char, b: &[u8]) -> bool {
    if a.is_null() {
        return false;
    }
    unsafe { CStr::from_ptr(a).to_bytes() == b }
}

unsafe fn cstr_len_bounded(s: *const c_char, max: usize) -> usize {
    let mut n = 0usize;
    while n < max && unsafe { *s.add(n) } != 0 {
        n += 1;
    }
    n
}

#[no_mangle]
pub(crate) unsafe extern "C" fn resolve(
    cache: *mut AtomicPtr<c_void>,
    name: *const c_char,
    library: *const c_char,
) -> *mut c_void {
    if cache.is_null() || name.is_null() || state::in_resolve_load(Ordering::Relaxed) {
        return null_mut();
    }
    let Some(real_dlsym) = real_dlsym_fn() else {
        return null_mut();
    };
    state::in_resolve_store(true, Ordering::Relaxed);
    let _errno = SavedErrno::new();
    let mut addr = unsafe { real_dlsym(RTLD_NEXT, name) };
    if addr.is_null() {
        if !library.is_null() {
            let mut h = unsafe { dlopen(library, RTLD_NOLOAD | RTLD_LAZY | RTLD_NODELETE) };
            if h.is_null() && unsafe { cstr_eq(library, RUNTIME_LIB.to_bytes()) } {
                h = unsafe {
                    dlopen(
                        c"libcudart.so".as_ptr(),
                        RTLD_NOLOAD | RTLD_LAZY | RTLD_NODELETE,
                    )
                };
            }
            if h.is_null() && unsafe { cstr_eq(library, b"librupti.so") } {
                h = unsafe { dlopen_sibling(library, RTLD_NOLOAD | RTLD_LAZY | RTLD_NODELETE) };
            }
            if !h.is_null() {
                addr = unsafe { real_dlsym(h, name) };
                let _ = unsafe { dlclose(h) };
            }
        }
    } else {
        let mut info = DlInfo {
            dli_fname: null(),
            dli_fbase: null_mut(),
            dli_sname: null(),
            dli_saddr: null_mut(),
        };
        let h = if unsafe { dladdr(addr, &mut info) } != 0 && !info.dli_fname.is_null() {
            unsafe { dlopen(info.dli_fname, RTLD_NOLOAD | RTLD_LAZY | RTLD_NODELETE) }
        } else {
            null_mut()
        };
        if !h.is_null() {
            let _ = unsafe { dlclose(h) };
        } else {
            addr = null_mut();
        }
    }
    if !addr.is_null() {
        let _ = unsafe {
            (*cache).compare_exchange(null_mut(), addr, Ordering::AcqRel, Ordering::Acquire)
        };
    }
    state::in_resolve_store(false, Ordering::Relaxed);
    unsafe { (*cache).load(Ordering::Acquire) }
}

#[inline]
pub(crate) fn load_symbol(
    cache: &'static AtomicPtr<c_void>,
    name: &'static CStr,
    library: &'static CStr,
) -> *mut c_void {
    let addr = cache.load(Ordering::Acquire);
    if !addr.is_null() {
        addr
    } else {
        unsafe {
            resolve(
                (cache as *const AtomicPtr<c_void>).cast_mut(),
                name.as_ptr(),
                library.as_ptr(),
            )
        }
    }
}

#[inline]
pub(crate) fn load_driver_sym(
    cache: &'static AtomicPtr<c_void>,
    name: &'static CStr,
) -> *mut c_void {
    load_symbol(cache, name, DRIVER_LIB)
}

#[inline]
pub(crate) fn load_runtime_sym(
    cache: &'static AtomicPtr<c_void>,
    name: &'static CStr,
) -> *mut c_void {
    load_symbol(cache, name, RUNTIME_LIB)
}

unsafe fn dlopen_sibling(name: *const c_char, flags: c_int) -> *mut c_void {
    if name.is_null() {
        return null_mut();
    }
    let mut info = DlInfo {
        dli_fname: null(),
        dli_fbase: null_mut(),
        dli_sname: null(),
        dli_saddr: null_mut(),
    };
    if unsafe { dladdr(dlopen_sibling as *const c_void, &mut info) } == 0
        || info.dli_fname.is_null()
    {
        return null_mut();
    }
    let self_len = unsafe { cstr_len_bounded(info.dli_fname, 512) };
    let sib_len = unsafe { cstr_len_bounded(name, 128) };
    if self_len == 512 || sib_len == 128 {
        return null_mut();
    }
    let self_bytes = unsafe { core::slice::from_raw_parts(info.dli_fname.cast::<u8>(), self_len) };
    let sib_bytes = unsafe { core::slice::from_raw_parts(name.cast::<u8>(), sib_len) };
    let mut path = [0u8; 640];
    if cupti_ops::format_sibling_path(self_bytes, sib_bytes, &mut path).is_none() {
        return null_mut();
    }
    unsafe { dlopen(path.as_ptr().cast(), flags) }
}

// Hold a normal loader reference until the polling worker has joined.
pub(crate) fn pin_self_noload() -> *mut c_void {
    let mut info = DlInfo {
        dli_fname: null(),
        dli_fbase: null_mut(),
        dli_sname: null(),
        dli_saddr: null_mut(),
    };
    if unsafe { dladdr(pin_self_noload as *const c_void, &mut info) } == 0
        || info.dli_fname.is_null()
    {
        return null_mut();
    }
    unsafe { dlopen(info.dli_fname, RTLD_NOW | RTLD_NOLOAD) }
}

pub(crate) fn dlopen_local_nodelete(name: &'static CStr) -> *mut c_void {
    let h = unsafe { dlopen(name.as_ptr(), 0x1002) };
    if !h.is_null() {
        h
    } else {
        unsafe { dlopen_sibling(name.as_ptr(), 0x1002) }
    }
}

#[inline]
pub(crate) fn load_rupti_sym(
    cache: &'static AtomicPtr<c_void>,
    name: &'static CStr,
) -> *mut c_void {
    load_symbol(cache, name, c"librupti.so")
}

#[inline]
pub(crate) fn resolve_nvtx(cache: &'static AtomicPtr<c_void>, name: &'static CStr) -> *mut c_void {
    // resolve returns the winning cache entry, including a concurrent miss.
    let sym = unsafe {
        resolve(
            (cache as *const AtomicPtr<c_void>).cast_mut(),
            name.as_ptr(),
            c"libnvToolsExt.so.1".as_ptr(),
        )
    };
    if sym == core::ptr::dangling_mut() {
        null_mut()
    } else {
        sym
    }
}

fn query_ctx_device(ctx: *mut c_void, cur_epoch: u32, core: *mut state::ShimTlsCore) {
    type GetDevFn = unsafe extern "C" fn(*mut c_int) -> c_int;
    let Some(get_dev) = (unsafe {
        crate::fn_from_ptr::<GetDevFn>(load_driver_sym(&SYM_GET_DEV, c"cuCtxGetDevice"))
    }) else {
        return;
    };
    let mut ordinal: c_int = 0;
    if unsafe { get_dev(&mut ordinal) } != 0 {
        return;
    }
    registries::remember_context(ctx, ordinal as u32);
    unsafe {
        (*core).device = ordinal as u32;
        (*core).ctx_epoch = cur_epoch;
        (*core).cached_ctx = ctx;
    }
}

#[no_mangle]
pub(crate) extern "C" fn current_context() -> *mut c_void {
    if state::in_fork_child() {
        return null_mut();
    }
    let cur_epoch = registries::CONTEXT_EPOCH.load(Ordering::Acquire);
    let core = state::tls_core();
    unsafe {
        if !(*core).cached_ctx.is_null() && (*core).ctx_epoch == cur_epoch {
            return (*core).cached_ctx;
        }
        (*core).cached_ctx = null_mut();
        (*core).device = 0;
    }
    type GetCtxFn = unsafe extern "C" fn(*mut *mut c_void) -> c_int;
    let Some(get_ctx) = (unsafe {
        crate::fn_from_ptr::<GetCtxFn>(load_driver_sym(&SYM_GET_CTX, c"cuCtxGetCurrent"))
    }) else {
        return null_mut();
    };
    let mut ctx: *mut c_void = null_mut();
    if unsafe { get_ctx(&mut ctx) } != 0 || ctx.is_null() {
        return ctx;
    }
    query_ctx_device(ctx, cur_epoch, core);
    ctx
}

pub(crate) fn query_current_device(ctx: *mut c_void, out: &mut u32) -> bool {
    state::clear_cached_ctx();
    let cur = current_context();
    let core = state::tls_core();
    let cached = unsafe { (*core).cached_ctx };
    if !cur.is_null() && !cached.is_null() && (ctx.is_null() || cur == ctx) {
        *out = unsafe { (*core).device };
        true
    } else {
        false
    }
}

pub(crate) fn current_mask() -> u64 {
    let mask = KINDS.load(Ordering::Relaxed);
    if scopes::scope_is_scoped() {
        scopes::scoped_mask(current_context(), mask)
    } else {
        mask
    }
}

pub(crate) fn make_event_rs(out: &mut u64) -> c_int {
    type EvCreateFn = unsafe extern "C" fn(*mut *mut c_void, u32) -> c_int;
    let Some(f) = (unsafe {
        crate::fn_from_ptr::<EvCreateFn>(load_driver_sym(&SYM_EV_CREATE, c"cuEventCreate"))
    }) else {
        return 3;
    };
    let mut ev: *mut c_void = null_mut();
    let rc = unsafe { f(&mut ev, 0) };
    if rc == 0 {
        *out = ev as usize as u64;
    }
    rc
}

pub(crate) fn drop_event_rs(event: u64) -> c_int {
    let mut fptr = load_driver_sym(&SYM_EV_DESTROY_V2, c"cuEventDestroy_v2");
    if fptr.is_null() {
        fptr = load_driver_sym(&SYM_EV_DESTROY, c"cuEventDestroy");
    }
    type EvDestroyFn = unsafe extern "C" fn(*mut c_void) -> c_int;
    let Some(f) = (unsafe { crate::fn_from_ptr::<EvDestroyFn>(fptr) }) else {
        return 3;
    };
    unsafe { f(event as usize as *mut c_void) }
}

pub(crate) fn put_event_rs(event: u64, stream: u64) -> c_int {
    type EvRecordFn = unsafe extern "C" fn(*mut c_void, *mut c_void) -> c_int;
    let Some(f) = (unsafe {
        crate::fn_from_ptr::<EvRecordFn>(load_driver_sym(&SYM_EV_RECORD, c"cuEventRecord"))
    }) else {
        return 3;
    };
    unsafe {
        f(
            event as usize as *mut c_void,
            stream as usize as *mut c_void,
        )
    }
}

pub(crate) fn ready_event_rs(event: u64) -> c_int {
    type EvQueryFn = unsafe extern "C" fn(*mut c_void) -> c_int;
    let Some(f) = (unsafe {
        crate::fn_from_ptr::<EvQueryFn>(load_driver_sym(&SYM_EV_QUERY, c"cuEventQuery"))
    }) else {
        return 3;
    };
    unsafe { f(event as usize as *mut c_void) }
}

pub(crate) fn elapsed_rs(ms: &mut f32, start: u64, end: u64) -> c_int {
    type EvElapsedFn = unsafe extern "C" fn(*mut f32, *mut c_void, *mut c_void) -> c_int;
    let Some(f) = (unsafe {
        crate::fn_from_ptr::<EvElapsedFn>(load_driver_sym(&SYM_EV_ELAPSED, c"cuEventElapsedTime"))
    }) else {
        return 3;
    };
    let rc = unsafe {
        f(
            ms,
            start as usize as *mut c_void,
            end as usize as *mut c_void,
        )
    };
    if rc == 0 {
        *ms = ((*ms as f64) * state::ticks_per_ns()) as f32;
    }
    rc
}

unsafe fn resolve_site_target(site: *mut Site) -> *mut c_void {
    let t = unsafe { (*site).target.load(Ordering::Relaxed) };
    if !t.is_null() {
        t
    } else {
        unsafe {
            resolve(
                core::ptr::addr_of_mut!((*site).target),
                (*site).name,
                DRIVER_LIB.as_ptr(),
            )
        }
    }
}

enum HookMatch {
    None,
    ReturnNow,
    Replace(*mut c_void),
    Launch(*const DriverHook),
}

unsafe fn redirect_admissible(
    rc: c_int,
    name: *const c_char,
    out: *mut *mut c_void,
    status: *const c_int,
) -> bool {
    if rc != 0 || name.is_null() || !common::valid(out, 1) {
        return false;
    }
    if !status.is_null() && (!common::valid(status, 1) || unsafe { *status } != 0) {
        return false;
    }
    (unsafe { !(*out).is_null() })
        && !state::foreign_pid()
        && !state::in_fork_child()
        && !state::users_exiting()
}

unsafe fn match_driver_hook(
    hook: *const DriverHook,
    name_bytes: &[u8],
    cur_out: *mut c_void,
    want_ptsz: bool,
) -> HookMatch {
    let site = unsafe { (*hook).site };
    let sbytes = unsafe { CStr::from_ptr((*site).name).to_bytes() };
    let length = name_bytes.len();
    if sbytes.get(..length) != Some(name_bytes) {
        return HookMatch::None;
    }
    let Some(suffix) = sbytes.get(length..) else {
        return HookMatch::None;
    };
    if !cupti_ops::hook_suffix_valid(suffix) {
        return HookMatch::None;
    }
    if cur_out == unsafe { (*hook).wrapper } || cur_out == unsafe { (*hook).thunk } {
        return HookMatch::ReturnNow;
    }
    let target = unsafe { resolve_site_target(site) };
    if cur_out == target {
        return HookMatch::Replace(unsafe { (*hook).wrapper });
    }
    let site_ptsz = unsafe { (*site).ptsz };
    if unsafe { !(*hook).thunk.is_null() }
        && (site_ptsz == want_ptsz || (suffix.is_empty() && site_ptsz))
    {
        return HookMatch::Launch(hook);
    }
    HookMatch::None
}

#[no_mangle]
pub(crate) unsafe extern "C" fn redirect(
    rc: c_int,
    name: *const c_char,
    out: *mut *mut c_void,
    flags: u64,
    status: *const c_int,
    ptsz: bool,
) {
    if !unsafe { redirect_admissible(rc, name, out, status) } {
        return;
    }
    let length = unsafe { cstr_len_bounded(name, 128) };
    if length == 128 {
        return;
    }
    let name_bytes = unsafe { core::slice::from_raw_parts(name.cast::<u8>(), length) };
    let cur_out = unsafe { *out };
    let want_ptsz = flags == 2 || (flags == 0 && ptsz);
    let mut launch: *const DriverHook = null();
    let mut hook = state::hooks_ptr();
    while !hook.is_null() && unsafe { !(*hook).site.is_null() } {
        match unsafe { match_driver_hook(hook, name_bytes, cur_out, want_ptsz) } {
            HookMatch::None => {}
            HookMatch::ReturnNow => return,
            HookMatch::Replace(w) => {
                unsafe { *out = w };
                return;
            }
            HookMatch::Launch(h) => launch = h,
        }
        hook = unsafe { hook.add(1) };
    }
    if !launch.is_null() {
        let site = unsafe { (*launch).site };
        let res = unsafe {
            (*site).dispatch.compare_exchange(
                null_mut(),
                cur_out,
                Ordering::SeqCst,
                Ordering::Acquire,
            )
        };
        if res.is_ok() || res == Err(cur_out) {
            unsafe { *out = (*launch).thunk };
        }
    }
}

unsafe fn dlsym_redirect(symbol: *const c_char, addr: *mut c_void) -> *mut c_void {
    let sym_bytes = unsafe { CStr::from_ptr(symbol).to_bytes() };
    let mut hook = state::hooks_ptr();
    while !hook.is_null() && unsafe { !(*hook).site.is_null() } {
        let site = unsafe { (*hook).site };
        if unsafe { CStr::from_ptr((*site).name).to_bytes() } == sym_bytes {
            if addr == unsafe { (*hook).wrapper } || addr == unsafe { (*hook).thunk } {
                return addr;
            }
            let target = unsafe { resolve_site_target(site) };
            return if addr == target {
                unsafe { (*hook).wrapper }
            } else {
                addr
            };
        }
        hook = unsafe { hook.add(1) };
    }
    addr
}

#[no_mangle]
pub(crate) unsafe extern "C" fn rust_intercept_dlsym(
    h: *mut c_void,
    symbol: *const c_char,
) -> *mut c_void {
    let Some(real) = real_dlsym_fn() else {
        return null_mut();
    };
    let addr = unsafe { real(h, symbol) };
    if addr.is_null()
        || symbol.is_null()
        || state::inside_or_resolve()
        || h == RTLD_NEXT
        || state::foreign_pid()
        || state::in_fork_child()
        || state::users_exiting()
        || unsafe { *symbol != b'c' as c_char || *symbol.add(1) != b'u' as c_char }
    {
        return addr;
    }
    unsafe { dlsym_redirect(symbol, addr) }
}
