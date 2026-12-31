//! NVTX2/NVTX3 range stack, sharded range-start table, string interning, and injection table.

use crate::common::{valid, SavedErrno};
use crate::scopes::emit_callback;
use crate::{ffi, fn_from_ptr};
use core::cell::UnsafeCell;
use core::ffi::{c_char, c_int, c_uint, c_void, CStr};
use core::ptr::{null, null_mut};
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicUsize, Ordering};
use rupti::activity::{self, intern_action, intern_slot, Work};
use rupti::cupti_ops::{
    fnv1a_bytes, nvtx_intern_fits, nvtx_live_tag, nvtx_narrow_ascii, nvtx_range_shard_home,
    nvtx_reg_handle_index, nvtx_stack_pop, nvtx_stack_push, nvtx_start_consume_shard,
    nvtx_start_gen, nvtx_start_record_shard, NvtxStartSlot, NVTX_ARENA_BYTES, NVTX_DOM_CAP,
    NVTX_INTERN_CAP, NVTX_REG_CAP, NVTX_STACK_CAP, NVTX_START_SHARDS, NVTX_START_SHARD_CAP,
};

const NVTX_START_CAP: usize = NVTX_START_SHARDS * NVTX_START_SHARD_CAP;
const FALLBACK_MARKER: *const c_char = c"<marker>".as_ptr();

#[repr(C)]
pub struct NvtxEventAttributes {
    version: u16,
    size: u16,
    category: u32,
    color_type: i32,
    color: u32,
    payload_type: i32,
    reserved0: i32,
    payload: u64,
    message_type: i32,
    _pad: u32,
    message: *const c_void,
}

const _: () = assert!(
    core::mem::size_of::<NvtxEventAttributes>() == 48
        && core::mem::offset_of!(NvtxEventAttributes, message) == 40
);

type NvtxFnPtr = *mut c_void;
type NvtxFnTable = *mut *mut NvtxFnPtr;
type GetTableFn = unsafe extern "C" fn(u32, *mut NvtxFnTable, *mut c_uint) -> c_int;
type SetVerFn = unsafe extern "C" fn(u32);
type GetExportFn = unsafe extern "C" fn(u32) -> *const c_void;

#[repr(C)]
struct NvtxExportCallbacks {
    struct_size: usize,
    get_module_function_table: Option<GetTableFn>,
}

#[repr(C)]
struct NvtxExportVersionInfo {
    struct_size: usize,
    version: u32,
    reserved0: u32,
    set_injection_nvtx_version: Option<SetVerFn>,
}

#[repr(C)]
struct Marker {
    state: AtomicU32,
    hash: UnsafeCell<u32>,
    text: UnsafeCell<*const c_char>,
}
unsafe impl Sync for Marker {}

struct SlotBytes<const M: usize> {
    ready: AtomicBool,
    buf: UnsafeCell<[u8; M]>,
}
unsafe impl<const M: usize> Sync for SlotBytes<M> {}

impl<const M: usize> SlotBytes<M> {
    const fn empty() -> Self {
        Self {
            ready: AtomicBool::new(false),
            buf: UnsafeCell::new([0; M]),
        }
    }
}

static REG_STRINGS: [SlotBytes<128>; NVTX_REG_CAP] = [const { SlotBytes::empty() }; NVTX_REG_CAP];
static REG_USED: AtomicU32 = AtomicU32::new(0);
static DOMAINS: [SlotBytes<64>; NVTX_DOM_CAP] = [const { SlotBytes::empty() }; NVTX_DOM_CAP];
static DOM_USED: AtomicU32 = AtomicU32::new(0);

static MARKER_ID: AtomicU32 = AtomicU32::new(0);
static MARKERS_PTR: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static ARENA_PTR: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static STARTS_PTR: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static SHARD_LOCKS: [AtomicBool; NVTX_START_SHARDS] =
    [const { AtomicBool::new(false) }; NVTX_START_SHARDS];
static INTERN_GEN: AtomicU32 = AtomicU32::new(1);
static START_EPOCH: AtomicU32 = AtomicU32::new(1);
static MARKER_USED: AtomicUsize = AtomicUsize::new(0);

static CACHE_MARK: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static CACHE_PUSH: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static CACHE_POP: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static CACHE_START: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static CACHE_END: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

fn ensure_mmap(slot: &AtomicPtr<c_void>, bytes: usize) -> *mut c_void {
    let cur = slot.load(Ordering::Acquire);
    if !cur.is_null() {
        return cur;
    }
    let mem = ffi::mmap_anon(bytes);
    if mem.is_null() {
        return null_mut();
    }
    match slot.compare_exchange(null_mut(), mem, Ordering::AcqRel, Ordering::Acquire) {
        Ok(_) => mem,
        Err(existing) => {
            unsafe { ffi::munmap_anon(mem, bytes) };
            existing
        }
    }
}

pub(crate) fn nvtx_advance_start_epoch() {
    let next_ep = START_EPOCH.fetch_add(1, Ordering::AcqRel).wrapping_add(1);
    if next_ep == 0 {
        START_EPOCH.store(1, Ordering::Release);
    }
}

pub(crate) fn reset_markers() {
    let next = INTERN_GEN.fetch_add(1, Ordering::AcqRel).wrapping_add(1);
    if (next & 0x3fff_ffff) == 0 {
        INTERN_GEN.store(1, Ordering::Release);
    }
    nvtx_advance_start_epoch();
    MARKER_USED.store(0, Ordering::Release);
    MARKER_ID.store(0, Ordering::Release);
}

pub(crate) fn nvtx_shutdown() {
    for (slot, bytes) in [
        (
            &MARKERS_PTR,
            NVTX_INTERN_CAP * core::mem::size_of::<Marker>(),
        ),
        (&ARENA_PTR, NVTX_ARENA_BYTES),
        (
            &STARTS_PTR,
            NVTX_START_CAP * core::mem::size_of::<NvtxStartSlot>(),
        ),
    ] {
        let p = slot.swap(null_mut(), Ordering::AcqRel);
        if !p.is_null() {
            unsafe { ffi::munmap_anon(p, bytes) };
        }
    }
}

fn with_start_shard<R>(
    range_id: u64,
    alloc: bool,
    f: impl FnOnce(&mut [NvtxStartSlot], u32) -> R,
) -> Option<R> {
    if range_id == 0 {
        return None;
    }
    let bytes = NVTX_START_CAP * core::mem::size_of::<NvtxStartSlot>();
    let tbl = if alloc {
        ensure_mmap(&STARTS_PTR, bytes)
    } else {
        STARTS_PTR.load(Ordering::Acquire)
    };
    if tbl.is_null() {
        return None;
    }
    let (shard, _) = nvtx_range_shard_home(range_id);
    let lock = SHARD_LOCKS.get(shard)?;
    while lock.swap(true, Ordering::Acquire) {
        ffi::yield_now();
    }
    let gen = nvtx_start_gen(START_EPOCH.load(Ordering::Acquire));
    let slice = unsafe {
        let base = tbl
            .cast::<NvtxStartSlot>()
            .add(shard.wrapping_mul(NVTX_START_SHARD_CAP));
        core::slice::from_raw_parts_mut(base, NVTX_START_SHARD_CAP)
    };
    let out = f(slice, gen);
    lock.store(false, Ordering::Release);
    Some(out)
}

unsafe fn cstr_len_bounded(s: *const c_char, max: usize) -> usize {
    let mut n = 0usize;
    while n < max && unsafe { *s.add(n) } != 0 {
        n += 1;
    }
    n
}

/// Compare a NUL-terminated C string `p` against non-NUL byte slice `src`.
/// Stops immediately at the first differing byte (including `p`'s NUL terminator),
/// never reading past `p`'s allocation on hash collisions.
unsafe fn cstr_eq_bytes(p: *const c_char, src: &[u8]) -> bool {
    let p = p.cast::<u8>();
    for (i, &b) in src.iter().enumerate() {
        if unsafe { *p.add(i) } != b {
            return false;
        }
    }
    unsafe { *p.add(src.len()) == 0 }
}

fn alloc_arena(len: usize) -> Option<usize> {
    let mut off = MARKER_USED.load(Ordering::Relaxed);
    loop {
        if !nvtx_intern_fits(off, len) {
            return None;
        }
        match MARKER_USED.compare_exchange_weak(
            off,
            off.wrapping_add(len).wrapping_add(1),
            Ordering::SeqCst,
            Ordering::SeqCst,
        ) {
            Ok(_) => return Some(off),
            Err(cur) => off = cur,
        }
    }
}

unsafe fn intern_slot_probe(
    slot: &Marker,
    arena: *mut u8,
    src: &[u8],
    hash: u32,
    live: u32,
) -> Option<*const c_char> {
    loop {
        let state = slot.state.load(Ordering::Acquire);
        if state == 1 {
            continue;
        }
        let occupied = state == live;
        let same = occupied && unsafe { *slot.hash.get() } == hash;
        let existing = if same {
            unsafe { *slot.text.get() }
        } else {
            null()
        };
        let equal = same && !existing.is_null() && unsafe { cstr_eq_bytes(existing, src) };
        match intern_action(occupied, same, equal) {
            0 => return None,
            2 => return Some(existing),
            _ => {}
        }
        if slot
            .state
            .compare_exchange(state, 1, Ordering::SeqCst, Ordering::SeqCst)
            .is_err()
        {
            continue;
        }
        let Some(off) = alloc_arena(src.len()) else {
            slot.state.store(0, Ordering::Release);
            return Some(FALLBACK_MARKER);
        };
        let dst = unsafe {
            let dst = arena.add(off);
            core::ptr::copy_nonoverlapping(src.as_ptr(), dst, src.len());
            *dst.add(src.len()) = 0;
            *slot.hash.get() = hash;
            *slot.text.get() = dst.cast();
            dst.cast::<c_char>()
        };
        slot.state.store(live, Ordering::Release);
        return Some(dst);
    }
}

unsafe fn marker_name(text: *const c_char) -> *const c_char {
    if text.is_null() {
        return null();
    }
    let markers = ensure_mmap(
        &MARKERS_PTR,
        NVTX_INTERN_CAP * core::mem::size_of::<Marker>(),
    )
    .cast::<Marker>();
    let arena = ensure_mmap(&ARENA_PTR, NVTX_ARENA_BYTES).cast::<u8>();
    if markers.is_null() || arena.is_null() {
        return FALLBACK_MARKER;
    }
    let len = unsafe { cstr_len_bounded(text, NVTX_ARENA_BYTES) };
    if len == NVTX_ARENA_BYTES {
        return FALLBACK_MARKER;
    }
    let src = unsafe { core::slice::from_raw_parts(text.cast::<u8>(), len) };
    let hash = fnv1a_bytes(src);
    let live = nvtx_live_tag(INTERN_GEN.load(Ordering::Acquire));
    for step in 0..NVTX_INTERN_CAP as u32 {
        let slot = unsafe { &*markers.add(intern_slot(hash, step) as usize) };
        if let Some(found) = unsafe { intern_slot_probe(slot, arena, src, hash, live) } {
            return found;
        }
    }
    FALLBACK_MARKER
}

unsafe fn attr_text(attr: *const NvtxEventAttributes, narrow: &mut [u8; 128]) -> *const c_char {
    if !valid(attr, 1) {
        return null();
    }
    let a = unsafe { &*attr };
    match a.message_type {
        1 => a.message.cast(),
        3 => match nvtx_reg_handle_index(a.message as usize, REG_USED.load(Ordering::Acquire)) {
            Some(i) => REG_STRINGS
                .get(i)
                .filter(|s| s.ready.load(Ordering::Acquire))
                .map_or(null(), |s| s.buf.get().cast()),
            None => null(),
        },
        2 => {
            let w = a.message.cast::<u32>();
            if !valid(w, 1) {
                return null();
            }
            let mut i = 0usize;
            while i < 127 {
                let ch = unsafe { *w.add(i) };
                if ch == 0 {
                    break;
                }
                if let Some(dst) = narrow.get_mut(i) {
                    *dst = nvtx_narrow_ascii(ch);
                }
                i += 1;
            }
            if let Some(dst) = narrow.get_mut(i) {
                *dst = 0;
            }
            narrow.as_ptr().cast()
        }
        _ => null(),
    }
}

fn tls_depth() -> u32 {
    let (mut d, mut g, mut e) = (null_mut(), null_mut(), null_mut());
    unsafe {
        ffi::nvtx_tls(&mut d, &mut g, &mut e);
        *d
    }
}

unsafe fn emit_nvtx_activity(id: u32, domain: *mut c_void, text: *const c_char, range: u64) {
    let (mut dp, mut gp, mut ep) = (null_mut(), null_mut(), null_mut());
    let (frames, depth, rgen, repoch) = unsafe {
        let fp = ffi::nvtx_tls(&mut dp, &mut gp, &mut ep);
        if fp.is_null() {
            return;
        }
        (
            core::slice::from_raw_parts_mut(fp, NVTX_STACK_CAP),
            &mut *dp,
            &mut *gp,
            &mut *ep,
        )
    };
    let (cur_gen, cur_ep) = (
        ffi::generation(),
        nvtx_start_gen(START_EPOCH.load(Ordering::Acquire)),
    );
    if *rgen != cur_gen || *repoch != cur_ep {
        (*rgen, *repoch, *depth) = (cur_gen, cur_ep, 0);
    }
    let mut key = if id == 1 || id == 8 {
        MARKER_ID.fetch_add(1, Ordering::SeqCst).wrapping_add(1)
    } else {
        range as u32
    };
    let mut drop_overflow = false;
    match id {
        4 if key != 0 => {
            let _ = with_start_shard(range, true, |s, g| nvtx_start_record_shard(s, g, range));
        }
        7 => {
            let ok = with_start_shard(range, false, |s, g| nvtx_start_consume_shard(s, g, range));
            if !ok.unwrap_or(false) {
                key = 0;
            }
        }
        8 => {
            (*depth, key, drop_overflow) =
                nvtx_stack_push(frames, *depth, domain as usize as u64, key);
        }
        11 => {
            (*depth, key) = nvtx_stack_pop(frames, *depth, domain as usize as u64);
        }
        _ => {}
    }
    if key != 0 {
        let work = Work {
            kind: 12,
            detail: activity::nvtx_marker_detail(id),
            id: key,
            dynamic: ffi::owner_pid(),
            stream: crate::state::current_record_tid(),
            name: unsafe { marker_name(text) } as usize,
            ..crate::empty_work()
        };
        let now = ffi::timestamp();
        crate::emit_work_rs(&work, now, now, 0);
    } else if drop_overflow {
        ffi::lost();
    }
}

unsafe fn marker_in_domain(
    id: u32,
    name: &'static CStr,
    domain: *mut c_void,
    text: *const c_char,
    range: u64,
    result: *const c_void,
) {
    if !ffi::begin() {
        return;
    }
    let _errno = SavedErrno::new();
    let payload: *const c_void = match id {
        7 => (&raw const range).cast(),
        11 => null(),
        _ => (&raw const text).cast(),
    };
    let info: [*const c_void; 3] = [name.as_ptr().cast(), payload, result];
    unsafe { emit_callback(5, id, info.as_ptr().cast()) };
    if (ffi::current_mask() & (1u64 << 12)) != 0 {
        unsafe { emit_nvtx_activity(id, domain, text, range) };
    }
    unsafe { ffi::finish() };
}

unsafe fn next_nvtx_sym<F: Copy>(
    cache: &'static AtomicPtr<c_void>,
    name: &'static CStr,
) -> Option<F> {
    let p = cache.load(Ordering::Acquire);
    if !p.is_null() {
        return (p as usize != 1)
            .then(|| unsafe { fn_from_ptr(p) })
            .flatten();
    }
    let sym = ffi::resolve_nvtx(cache, name);
    if sym.is_null() || sym == core::ptr::dangling_mut() {
        let _ = cache.compare_exchange(
            null_mut(),
            core::ptr::dangling_mut::<c_void>(),
            Ordering::Release,
            Ordering::Relaxed,
        );
        None
    } else {
        unsafe { fn_from_ptr(sym) }
    }
}

unsafe fn nvtx_start_local(name: &'static CStr, domain: *mut c_void, text: *const c_char) -> u64 {
    let key = u64::from(MARKER_ID.fetch_add(1, Ordering::SeqCst).wrapping_add(1));
    unsafe { marker_in_domain(4, name, domain, text, key, (&raw const key).cast()) };
    key
}

unsafe fn nvtx_push_local(name: &'static CStr, domain: *mut c_void, text: *const c_char) -> c_int {
    let rc = tls_depth() as c_int;
    unsafe { marker_in_domain(8, name, domain, text, 0, (&raw const rc).cast()) };
    rc
}

unsafe fn nvtx_pop_local(name: &'static CStr, domain: *mut c_void) -> c_int {
    let rc = tls_depth().wrapping_sub(1) as c_int;
    unsafe { marker_in_domain(11, name, domain, null(), 0, (&raw const rc).cast()) };
    rc
}

#[no_mangle]
unsafe extern "C" fn rs_nvtx_mark_a(message: *const c_char) {
    if let Some(real) =
        unsafe { next_nvtx_sym::<unsafe extern "C" fn(*const c_char)>(&CACHE_MARK, c"nvtxMarkA") }
    {
        unsafe { real(message) };
    }
    unsafe { marker_in_domain(1, c"nvtxMarkA", null_mut(), message, 0, null()) };
}

#[no_mangle]
unsafe extern "C" fn rs_nvtx_range_push_a(message: *const c_char) -> c_int {
    let rc = match unsafe {
        next_nvtx_sym::<unsafe extern "C" fn(*const c_char) -> c_int>(
            &CACHE_PUSH,
            c"nvtxRangePushA",
        )
    } {
        Some(real) => unsafe { real(message) },
        None => tls_depth() as c_int,
    };
    unsafe {
        marker_in_domain(
            8,
            c"nvtxRangePushA",
            null_mut(),
            message,
            0,
            (&raw const rc).cast(),
        )
    };
    rc
}

#[no_mangle]
unsafe extern "C" fn rs_nvtx_range_pop() -> c_int {
    let rc = match unsafe {
        next_nvtx_sym::<unsafe extern "C" fn() -> c_int>(&CACHE_POP, c"nvtxRangePop")
    } {
        Some(real) => unsafe { real() },
        None => tls_depth().wrapping_sub(1) as c_int,
    };
    unsafe {
        marker_in_domain(
            11,
            c"nvtxRangePop",
            null_mut(),
            null(),
            0,
            (&raw const rc).cast(),
        )
    };
    rc
}

#[no_mangle]
unsafe extern "C" fn rs_nvtx_range_start_a(message: *const c_char) -> u64 {
    let key = match unsafe {
        next_nvtx_sym::<unsafe extern "C" fn(*const c_char) -> u64>(
            &CACHE_START,
            c"nvtxRangeStartA",
        )
    } {
        Some(real) => unsafe { real(message) },
        None => u64::from(MARKER_ID.fetch_add(1, Ordering::SeqCst).wrapping_add(1)),
    };
    unsafe {
        marker_in_domain(
            4,
            c"nvtxRangeStartA",
            null_mut(),
            message,
            key,
            (&raw const key).cast(),
        )
    };
    key
}

#[no_mangle]
unsafe extern "C" fn rs_nvtx_range_end(range: u64) {
    if let Some(real) =
        unsafe { next_nvtx_sym::<unsafe extern "C" fn(u64)>(&CACHE_END, c"nvtxRangeEnd") }
    {
        unsafe { real(range) };
    }
    unsafe { marker_in_domain(7, c"nvtxRangeEnd", null_mut(), null(), range, null()) };
}

unsafe extern "C" fn nvtx3_mark_ex(attr: *const NvtxEventAttributes) {
    let mut b = [0u8; 128];
    let text = unsafe { attr_text(attr, &mut b) };
    unsafe { marker_in_domain(1, c"nvtxMarkEx", null_mut(), text, 0, null()) };
}
unsafe extern "C" fn nvtx3_mark_a(msg: *const c_char) {
    unsafe { marker_in_domain(1, c"nvtxMarkA", null_mut(), msg, 0, null()) };
}
unsafe extern "C" fn nvtx3_range_start_ex(attr: *const NvtxEventAttributes) -> u64 {
    let mut b = [0u8; 128];
    let text = unsafe { attr_text(attr, &mut b) };
    unsafe { nvtx_start_local(c"nvtxRangeStartEx", null_mut(), text) }
}
unsafe extern "C" fn nvtx3_range_start_a(msg: *const c_char) -> u64 {
    unsafe { nvtx_start_local(c"nvtxRangeStartA", null_mut(), msg) }
}
unsafe extern "C" fn nvtx3_range_end(range: u64) {
    unsafe { marker_in_domain(7, c"nvtxRangeEnd", null_mut(), null(), range, null()) };
}
unsafe extern "C" fn nvtx3_range_push_ex(attr: *const NvtxEventAttributes) -> c_int {
    let mut b = [0u8; 128];
    let text = unsafe { attr_text(attr, &mut b) };
    unsafe { nvtx_push_local(c"nvtxRangePushEx", null_mut(), text) }
}
unsafe extern "C" fn nvtx3_range_push_a(msg: *const c_char) -> c_int {
    unsafe { nvtx_push_local(c"nvtxRangePushA", null_mut(), msg) }
}
unsafe extern "C" fn nvtx3_range_pop() -> c_int {
    unsafe { nvtx_pop_local(c"nvtxRangePop", null_mut()) }
}

unsafe fn copy_cstr_slot<const N: usize, const M: usize>(
    table: &[SlotBytes<M>; N],
    counter: &AtomicU32,
    src: *const c_char,
    allow_null: bool,
) -> *mut c_void {
    if ffi::in_fork_child() || ffi::foreign_pid() || (!allow_null && !valid(src, 1)) {
        return null_mut();
    }
    let mut idx = counter.load(Ordering::Relaxed);
    while (idx as usize) < N {
        if counter
            .compare_exchange_weak(idx, idx + 1, Ordering::SeqCst, Ordering::SeqCst)
            .is_err()
        {
            idx = counter.load(Ordering::Relaxed);
            continue;
        }
        let Some(slot) = table.get(idx as usize) else {
            return null_mut();
        };
        let dst = slot.buf.get().cast::<u8>();
        if valid(src, 1) {
            unsafe {
                let len = cstr_len_bounded(src, M.saturating_sub(1));
                core::ptr::copy_nonoverlapping(src.cast::<u8>(), dst, len);
                *dst.add(len) = 0;
            }
        } else if M > 0 {
            unsafe { *dst = 0 };
        }
        slot.ready.store(true, Ordering::Release);
        return (idx as usize + 1) as *mut c_void;
    }
    null_mut()
}

unsafe extern "C" fn nvtx3_domain_create_a(name: *const c_char) -> *mut c_void {
    unsafe { copy_cstr_slot(&DOMAINS, &DOM_USED, name, true) }
}
unsafe extern "C" fn nvtx3_domain_destroy(_domain: *mut c_void) {}
unsafe extern "C" fn nvtx3_domain_register_string_a(
    _d: *mut c_void,
    s: *const c_char,
) -> *mut c_void {
    unsafe { copy_cstr_slot(&REG_STRINGS, &REG_USED, s, false) }
}
unsafe extern "C" fn nvtx3_domain_mark_ex(dom: *mut c_void, attr: *const NvtxEventAttributes) {
    let mut b = [0u8; 128];
    let text = unsafe { attr_text(attr, &mut b) };
    unsafe { marker_in_domain(1, c"nvtxDomainMarkEx", dom, text, 0, null()) };
}
unsafe extern "C" fn nvtx3_domain_range_start_ex(
    dom: *mut c_void,
    attr: *const NvtxEventAttributes,
) -> u64 {
    let mut b = [0u8; 128];
    let text = unsafe { attr_text(attr, &mut b) };
    unsafe { nvtx_start_local(c"nvtxDomainRangeStartEx", dom, text) }
}
unsafe extern "C" fn nvtx3_domain_range_end(dom: *mut c_void, range: u64) {
    unsafe { marker_in_domain(7, c"nvtxDomainRangeEnd", dom, null(), range, null()) };
}
unsafe extern "C" fn nvtx3_domain_range_push_ex(
    dom: *mut c_void,
    attr: *const NvtxEventAttributes,
) -> c_int {
    let mut b = [0u8; 128];
    let text = unsafe { attr_text(attr, &mut b) };
    unsafe { nvtx_push_local(c"nvtxDomainRangePushEx", dom, text) }
}
unsafe extern "C" fn nvtx3_domain_range_pop(dom: *mut c_void) -> c_int {
    unsafe { nvtx_pop_local(c"nvtxDomainRangePop", dom) }
}

unsafe fn set_slots(table: NvtxFnTable, size: c_uint, entries: &[(c_uint, NvtxFnPtr)]) {
    if table.is_null() {
        return;
    }
    for &(slot, func) in entries {
        if slot < size {
            unsafe {
                let cell = *table.add(slot as usize);
                if !cell.is_null() {
                    *cell = func;
                }
            }
        }
    }
}

unsafe fn set_nvtx3_version(get_export: GetExportFn) {
    let ver = unsafe { get_export(3) }.cast::<NvtxExportVersionInfo>();
    if !valid(ver, 1) {
        return;
    }
    if unsafe { (*ver).struct_size } >= core::mem::size_of::<NvtxExportVersionInfo>() {
        if let Some(set_ver) = unsafe { (*ver).set_injection_nvtx_version } {
            unsafe { set_ver(3) };
        }
    }
}

#[no_mangle]
unsafe extern "C" fn rs_init_injection_nvtx2(get_export_table: *mut c_void) -> c_int {
    if ffi::in_fork_child() || ffi::foreign_pid() || !valid(get_export_table, 1) {
        return 0;
    }
    let Some(get_export) = (unsafe { fn_from_ptr::<GetExportFn>(get_export_table) }) else {
        return 0;
    };
    unsafe { set_nvtx3_version(get_export) };
    let cb = unsafe { get_export(1) }.cast::<NvtxExportCallbacks>();
    if !valid(cb, 1) || unsafe { (*cb).struct_size } < core::mem::size_of::<NvtxExportCallbacks>() {
        return 0;
    }
    let Some(get_table) = (unsafe { (*cb).get_module_function_table }) else {
        return 0;
    };
    let (mut table, mut size) = (null_mut(), 0u32);
    if unsafe { get_table(1, &mut table, &mut size) } != 0 {
        unsafe {
            set_slots(
                table,
                size,
                &[
                    (1, nvtx3_mark_ex as *const () as NvtxFnPtr),
                    (2, nvtx3_mark_a as *const () as NvtxFnPtr),
                    (4, nvtx3_range_start_ex as *const () as NvtxFnPtr),
                    (5, nvtx3_range_start_a as *const () as NvtxFnPtr),
                    (7, nvtx3_range_end as *const () as NvtxFnPtr),
                    (8, nvtx3_range_push_ex as *const () as NvtxFnPtr),
                    (9, nvtx3_range_push_a as *const () as NvtxFnPtr),
                    (11, nvtx3_range_pop as *const () as NvtxFnPtr),
                ],
            );
        }
    }
    let (mut table, mut size) = (null_mut(), 0u32);
    if unsafe { get_table(5, &mut table, &mut size) } != 0 {
        unsafe {
            set_slots(
                table,
                size,
                &[
                    (1, nvtx3_domain_mark_ex as *const () as NvtxFnPtr),
                    (2, nvtx3_domain_range_start_ex as *const () as NvtxFnPtr),
                    (3, nvtx3_domain_range_end as *const () as NvtxFnPtr),
                    (4, nvtx3_domain_range_push_ex as *const () as NvtxFnPtr),
                    (5, nvtx3_domain_range_pop as *const () as NvtxFnPtr),
                    (10, nvtx3_domain_register_string_a as *const () as NvtxFnPtr),
                    (12, nvtx3_domain_create_a as *const () as NvtxFnPtr),
                    (14, nvtx3_domain_destroy as *const () as NvtxFnPtr),
                ],
            );
        }
    }
    1
}

export_cupti!(nvtxMarkA => rs_nvtx_mark_a);
export_cupti!(nvtxRangePushA => rs_nvtx_range_push_a);
export_cupti!(nvtxRangePop => rs_nvtx_range_pop);
export_cupti!(nvtxRangeStartA => rs_nvtx_range_start_a);
export_cupti!(nvtxRangeEnd => rs_nvtx_range_end);
export_cupti!(InitializeInjectionNvtx2 => rs_init_injection_nvtx2);
