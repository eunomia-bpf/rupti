use core::cell::UnsafeCell;
use core::ffi::{c_char, c_int, c_void, CStr};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicU32, AtomicUsize, Ordering};

use rupti::activity::{self, Buffer as BufferWindow};

use crate::common;
use crate::state::{
    self, BufferComplete, BufferRequest, CLOCK_MONOTONIC, COMPLETE_FN, KINDS, PER_THREAD,
    REQUEST_FN,
};

pub(crate) const BUFFER_COUNT: usize = 64;
const EXTERNAL_RECORD_BYTES: usize = 24;

static DROPS: AtomicUsize = AtomicUsize::new(0);
static DROPS_POOL: AtomicUsize = AtomicUsize::new(0);
static DROPS_ETBL: AtomicUsize = AtomicUsize::new(0);
static DROPS_GRAPH: AtomicUsize = AtomicUsize::new(0);
static DROPS_OTHER: AtomicUsize = AtomicUsize::new(0);

static DEBUG_ENV_STATE: AtomicI32 = AtomicI32::new(0);
static DEBUG_BACKEND_LOGGED: AtomicBool = AtomicBool::new(false);

pub(crate) static POOL_LIMIT: AtomicUsize = AtomicUsize::new(BUFFER_COUNT);
pub(crate) static BUFFER_SIZE: AtomicUsize = AtomicUsize::new(usize::MAX);
static ORDERED_OWNER: AtomicU32 = AtomicU32::new(0);

struct BufferData {
    data: *mut u8,
    window: BufferWindow,
    done: *mut c_void,
}

impl BufferData {
    const fn empty() -> Self {
        Self {
            data: null_mut(),
            window: BufferWindow {
                capacity: 0,
                limit: 0,
                count: 0,
                used: 0,
            },
            done: null_mut(),
        }
    }
}

struct BufferSlot {
    busy: AtomicBool,
    inner: UnsafeCell<BufferData>,
}
unsafe impl Sync for BufferSlot {}

impl BufferSlot {
    const fn new() -> Self {
        Self {
            busy: AtomicBool::new(false),
            inner: UnsafeCell::new(BufferData::empty()),
        }
    }
}

static BUFFERS: [BufferSlot; BUFFER_COUNT] = [const { BufferSlot::new() }; BUFFER_COUNT];

pub(crate) fn count_drops(count: usize) {
    if count == 0 {
        return;
    }
    let mut prev = DROPS.load(Ordering::Relaxed);
    loop {
        let next = prev.saturating_add(count);
        match DROPS.compare_exchange_weak(prev, next, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(_) => return,
            Err(cur) => prev = cur,
        }
    }
}

pub(crate) fn reset_drops() {
    DROPS.store(0, Ordering::Release);
}

pub(crate) fn lost_pool() {
    DROPS_POOL.fetch_add(1, Ordering::Relaxed);
    count_drops(1);
}

pub(crate) fn lost_etbl() {
    DROPS_ETBL.fetch_add(1, Ordering::Relaxed);
    count_drops(1);
}

pub(crate) fn lost_graph() {
    DROPS_GRAPH.fetch_add(1, Ordering::Relaxed);
    count_drops(1);
}

pub(crate) fn lost() {
    DROPS_OTHER.fetch_add(1, Ordering::Relaxed);
    count_drops(1);
}

fn rupti_debug_enabled() -> bool {
    let mut st = DEBUG_ENV_STATE.load(Ordering::Acquire);
    if st == 0 {
        let v = crate::ffi::getenv_raw(c"RUPTI_DEBUG");
        st = if !v.is_null() && unsafe { *v != 0 && *v != b'0' as c_char } {
            2
        } else {
            1
        };
        DEBUG_ENV_STATE.store(st, Ordering::Release);
    }
    st == 2
}

fn dbg_append_bytes(buf: &mut [u8], mut pos: usize, src: &[u8]) -> usize {
    for &b in src {
        let Some(dst) = buf.get_mut(pos) else {
            break;
        };
        *dst = b;
        pos += 1;
    }
    pos
}

fn dbg_append_u64(buf: &mut [u8], mut pos: usize, mut v: u64) -> usize {
    let mut tmp = [0u8; 24];
    let mut n = 0usize;
    loop {
        if let Some(d) = tmp.get_mut(n) {
            *d = b'0' + (v % 10) as u8;
            n += 1;
        }
        v /= 10;
        if v == 0 || n >= tmp.len() {
            break;
        }
    }
    while n > 0 {
        n -= 1;
        let Some(&ch) = tmp.get(n) else {
            break;
        };
        let Some(dst) = buf.get_mut(pos) else {
            break;
        };
        *dst = ch;
        pos += 1;
    }
    pos
}

pub(crate) unsafe fn debug_log_backend(backend: *const c_char) {
    if !rupti_debug_enabled() || backend.is_null() {
        return;
    }
    if DEBUG_BACKEND_LOGGED.swap(true, Ordering::AcqRel) {
        return;
    }
    let mut buf = [0u8; 96];
    let mut n = dbg_append_bytes(&mut buf, 0, b"[rupti] backend=");
    let b_bytes = unsafe { CStr::from_ptr(backend).to_bytes() };
    n = dbg_append_bytes(&mut buf, n, b_bytes);
    n = dbg_append_bytes(&mut buf, n, b"\n");
    if let Some(slice) = buf.get(..n) {
        state::write_stderr(slice);
    }
}

pub(crate) fn debug_log_finalize(etbl_was_active: bool) {
    if !rupti_debug_enabled() {
        return;
    }
    let p = DROPS_POOL.swap(0, Ordering::AcqRel) as u64;
    let e = DROPS_ETBL.swap(0, Ordering::AcqRel) as u64;
    let g = DROPS_GRAPH.swap(0, Ordering::AcqRel) as u64;
    let o = DROPS_OTHER.swap(0, Ordering::AcqRel) as u64;
    let total = p.saturating_add(e).saturating_add(g).saturating_add(o);
    let mut buf = [0u8; 192];
    let mut n = dbg_append_bytes(&mut buf, 0, b"[rupti] finalize backend=");
    n = dbg_append_bytes(
        &mut buf,
        n,
        if etbl_was_active { b"etbl" } else { b"events" },
    );
    n = dbg_append_bytes(&mut buf, n, b" drops_total=");
    n = dbg_append_u64(&mut buf, n, total);
    n = dbg_append_bytes(&mut buf, n, b" pool=");
    n = dbg_append_u64(&mut buf, n, p);
    n = dbg_append_bytes(&mut buf, n, b" etbl=");
    n = dbg_append_u64(&mut buf, n, e);
    n = dbg_append_bytes(&mut buf, n, b" graph=");
    n = dbg_append_u64(&mut buf, n, g);
    n = dbg_append_bytes(&mut buf, n, b" other=");
    n = dbg_append_u64(&mut buf, n, o);
    n = dbg_append_bytes(&mut buf, n, b"\n");
    if let Some(slice) = buf.get(..n) {
        state::write_stderr(slice);
    }
    DEBUG_BACKEND_LOGGED.store(false, Ordering::Release);
}

unsafe fn deliver(buffer: *mut BufferData) {
    let data = unsafe { (*buffer).data };
    let done = unsafe { (*buffer).done };
    let cap = unsafe { (*buffer).window.capacity };
    let used = unsafe { (*buffer).window.used };
    if !data.is_null() && state::can_call() {
        if let Some(cb) = unsafe { crate::fn_from_ptr::<BufferComplete>(done) } {
            unsafe { cb(null_mut(), 0, data, cap, used) };
        }
    }
    unsafe {
        (*buffer).data = null_mut();
        (*buffer).window = BufferWindow {
            capacity: 0,
            limit: 0,
            count: 0,
            used: 0,
        };
    }
}

fn acquire_buffer_timed(slot: &BufferSlot) -> bool {
    let mut deadline: u64 = 0;
    while slot.busy.swap(true, Ordering::Acquire) {
        if deadline == 0 {
            deadline = crate::ffi::clock_ns(CLOCK_MONOTONIC).wrapping_add(1_000_000_000);
        }
        if crate::ffi::clock_ns(CLOCK_MONOTONIC) >= deadline {
            return false;
        }
        crate::ffi::yield_now();
    }
    true
}

pub(crate) fn flush_buffers() -> bool {
    let core = state::tls_core();
    let tid = unsafe {
        if (*core).tid == 0 {
            (*core).tid = state::gettid_u32();
        }
        (*core).tid
    };
    let mut flushed = true;
    for (idx, slot) in BUFFERS.iter().enumerate() {
        if !acquire_buffer_timed(slot) {
            flushed = false;
            continue;
        }
        if idx == 0 {
            ORDERED_OWNER.store(tid, Ordering::Relaxed);
        }
        unsafe { deliver(slot.inner.get()) };
        if idx == 0 {
            ORDERED_OWNER.store(0, Ordering::Relaxed);
        }
        slot.busy.store(false, Ordering::Release);
    }
    flushed
}

unsafe fn refill_buffer(buffer: *mut BufferData, req: BufferRequest, record_bytes: usize) {
    unsafe { deliver(buffer) };
    let done = COMPLETE_FN.load(Ordering::Acquire);
    unsafe { (*buffer).done = done };
    if !done.is_null() && state::can_call() {
        unsafe {
            req(
                core::ptr::addr_of_mut!((*buffer).data),
                core::ptr::addr_of_mut!((*buffer).window.capacity),
                core::ptr::addr_of_mut!((*buffer).window.limit),
            );
        }
        let cap = BUFFER_SIZE.load(Ordering::Relaxed);
        unsafe {
            if (*buffer).window.capacity > cap {
                (*buffer).window.capacity = cap;
            }
        }
    }
    let data = unsafe { (*buffer).data };
    let cap = unsafe { (*buffer).window.capacity };
    let ok = !data.is_null()
        && ((data as usize) & 7) == 0
        && cap <= isize::MAX as usize
        && (data as usize) <= usize::MAX - cap
        && unsafe { (*buffer).window.reserve(record_bytes) };
    if !ok {
        unsafe { deliver(buffer) };
        lost();
    }
}

unsafe fn append_to_buffer(
    buffer: *mut BufferData,
    req: BufferRequest,
    mut data: *const u8,
    mut bytes: usize,
    mut count: usize,
) {
    while count > 0 {
        let mut offset = unsafe { (*buffer).window.used };
        let limit = unsafe { (*buffer).window.limit };
        let cur_count = unsafe { (*buffer).window.count };
        let fits_group = count > 1
            && (limit == 0 || limit.saturating_sub(cur_count) >= count)
            && unsafe { (*buffer).window.reserve(bytes) };
        if fits_group {
            let dst = unsafe { (*buffer).data };
            if !dst.is_null() {
                unsafe { core::ptr::copy_nonoverlapping(data, dst.add(offset), bytes) };
            }
            unsafe { (*buffer).window.count += count - 1 };
            break;
        }
        let record_bytes = if count > 1 {
            EXTERNAL_RECORD_BYTES
        } else {
            bytes
        };
        if !unsafe { (*buffer).window.reserve(record_bytes) } {
            unsafe { refill_buffer(buffer, req, record_bytes) };
            offset = 0;
        }
        let dst = unsafe { (*buffer).data };
        if !dst.is_null() {
            unsafe { core::ptr::copy_nonoverlapping(data, dst.add(offset), record_bytes) };
        }
        data = unsafe { data.add(record_bytes) };
        bytes = bytes.saturating_sub(record_bytes);
        count -= 1;
    }
}

pub(crate) unsafe fn append_record_rs(data: *const u8, bytes: usize, count: usize, ordered: bool) {
    let Some(req) =
        (unsafe { crate::fn_from_ptr::<BufferRequest>(REQUEST_FN.load(Ordering::Acquire)) })
    else {
        count_drops(count);
        return;
    };
    let core = state::tls_core();
    let tid = unsafe {
        if (*core).tid == 0 {
            (*core).tid = state::gettid_u32();
        }
        (*core).tid
    };
    let pool = POOL_LIMIT.load(Ordering::Relaxed);
    let reserve_ordered = (KINDS.load(Ordering::Relaxed) & (1u64 << 12)) != 0;
    let tries = activity::buffer_probe_count(pool, ordered, reserve_ordered);
    if tries == 0 {
        count_drops(count);
        return;
    }
    let pt = PER_THREAD.load(Ordering::Relaxed);
    if ordered {
        if ORDERED_OWNER.load(Ordering::Relaxed) == tid {
            count_drops(count);
            return;
        }
        let idx = activity::buffer_probe_slot(pool, 0, tid as usize, pt, true, reserve_ordered);
        let Some(slot) = BUFFERS.get(idx) else {
            count_drops(count);
            return;
        };
        if !acquire_buffer_timed(slot) {
            count_drops(count);
            return;
        }
        ORDERED_OWNER.store(tid, Ordering::Relaxed);
        unsafe { append_to_buffer(slot.inner.get(), req, data, bytes, count) };
        ORDERED_OWNER.store(0, Ordering::Relaxed);
        slot.busy.store(false, Ordering::Release);
        return;
    }
    for i in 0..tries {
        let idx = activity::buffer_probe_slot(pool, i, tid as usize, pt, false, reserve_ordered);
        let Some(slot) = BUFFERS.get(idx) else {
            continue;
        };
        if slot.busy.swap(true, Ordering::Acquire) {
            continue;
        }
        if idx == 0 {
            ORDERED_OWNER.store(tid, Ordering::Relaxed);
        }
        unsafe { append_to_buffer(slot.inner.get(), req, data, bytes, count) };
        if idx == 0 {
            ORDERED_OWNER.store(0, Ordering::Relaxed);
        }
        slot.busy.store(false, Ordering::Release);
        return;
    }
    count_drops(count);
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_activity_get_num_dropped(
    _context: *mut c_void,
    _stream: u32,
    out: *mut usize,
) -> c_int {
    if !common::valid(out, 1) {
        return 1;
    }
    unsafe { *out = DROPS.swap(0, Ordering::SeqCst) };
    0
}
export_cupti!(cuptiActivityGetNumDroppedRecords => rs_cupti_activity_get_num_dropped);
