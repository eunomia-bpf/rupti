use core::cell::UnsafeCell;
use core::ffi::{c_int, c_void};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicU32, AtomicUsize, Ordering};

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

// The client ABI has no scope in API/correlation records. Keep a bounded
// parallel index under the same slot lock, including for split groups.
type Scope = (u32, u32);
const INDEX_SIZE: usize = 4096;
struct BufferSlot {
    scopes: UnsafeCell<[Scope; INDEX_SIZE]>,
    busy: AtomicBool,
    inner: UnsafeCell<BufferData>,
}
unsafe impl Sync for BufferSlot {}

impl BufferSlot {
    const fn new() -> Self {
        Self {
            scopes: UnsafeCell::new([(0, 0); INDEX_SIZE]),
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

fn acquire_buffer_timed(slot: &BufferSlot, deadline: &mut u64) -> bool {
    while slot.busy.swap(true, Ordering::Acquire) {
        let now = crate::ffi::clock_ns(CLOCK_MONOTONIC);
        if *deadline == 0 {
            *deadline = now.saturating_add(1_000_000_000);
        }
        if now >= *deadline {
            return false;
        }
        crate::ffi::yield_now();
    }
    true
}

fn selected(filter: Scope, key: Scope) -> bool {
    activity::flush_matches(filter.0, filter.1, key.0, key.1)
}

// Called under the slot lock. Keep the original allocation and compact
// unmatched records in order. The client owns each returned allocation.
unsafe fn flush_slot(slot: &BufferSlot, filter: Scope) -> bool {
    let buffer = unsafe { &mut *slot.inner.get() };
    let keys = unsafe { &mut *slot.scopes.get() };
    if filter == (0, 0)
        || keys
            .iter()
            .take(buffer.window.count)
            .all(|&k| selected(filter, k))
    {
        unsafe { deliver(buffer) };
        return true;
    }
    let Some(req) =
        (unsafe { crate::fn_from_ptr::<BufferRequest>(REQUEST_FN.load(Ordering::Acquire)) })
    else {
        return false;
    };
    let mut out = BufferData::empty();
    let mut read = 0usize;
    let mut kept = 0usize;
    let mut written = 0usize;
    let mut ok = true;
    for i in 0..buffer.window.count {
        let Some(&key) = keys.get(i) else { break };
        let src = unsafe { buffer.data.add(read) };
        let n = activity::size(unsafe { src.cast::<u32>().read() }, crate::PROFILE);
        if selected(filter, key) && ok {
            let mut offset = out.window.used;
            if !out.window.reserve(n) {
                unsafe { refill_buffer(&mut out, req, n, false) };
                offset = 0;
            }
            if !out.data.is_null() {
                unsafe { core::ptr::copy_nonoverlapping(src, out.data.add(offset), n) };
                read += n;
                continue;
            }
            ok = false;
        }
        if written != read {
            unsafe { core::ptr::copy(src, buffer.data.add(written), n) };
            if let Some(dst) = keys.get_mut(kept) {
                *dst = key;
            }
        }
        kept += 1;
        written += n;
        read += n;
    }
    buffer.window.used = written;
    buffer.window.count = kept;
    unsafe { deliver(&mut out) };
    ok
}

pub(crate) fn flush_buffers(filter: Scope) -> bool {
    let (mut _pid, mut tid) = (0u32, 0u32);
    state::ensure_tid_pid(&mut _pid, &mut tid);
    let mut flushed = true;
    let mut deadline: u64 = 0;
    for (idx, slot) in BUFFERS.iter().enumerate() {
        if !acquire_buffer_timed(slot, &mut deadline) {
            flushed = false;
            continue;
        }
        if idx == 0 {
            ORDERED_OWNER.store(tid, Ordering::Relaxed);
        }
        flushed &= unsafe { flush_slot(slot, filter) };
        if idx == 0 {
            ORDERED_OWNER.store(0, Ordering::Relaxed);
        }
        slot.busy.store(false, Ordering::Release);
    }
    flushed
}

unsafe fn refill_buffer(
    buffer: *mut BufferData,
    req: BufferRequest,
    record_bytes: usize,
    drop_on_failure: bool,
) {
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
            let limit = (*buffer).window.limit;
            if limit == 0 || limit > INDEX_SIZE {
                (*buffer).window.limit = INDEX_SIZE;
            }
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
        if drop_on_failure {
            lost();
        }
    }
}

unsafe fn append_to_buffer(
    slot: &BufferSlot,
    scope: Scope,
    req: BufferRequest,
    mut data: *const u8,
    mut bytes: usize,
    mut count: usize,
) {
    let buffer = slot.inner.get();
    let keys = unsafe { &mut *slot.scopes.get() };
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
            if let Some(span) = keys.get_mut(cur_count..cur_count + count) {
                span.fill(scope);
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
            unsafe { refill_buffer(buffer, req, record_bytes, true) };
            offset = 0;
        }
        let dst = unsafe { (*buffer).data };
        if !dst.is_null() {
            if let Some(key) = keys.get_mut(unsafe { (*buffer).window.count }.wrapping_sub(1)) {
                *key = scope;
            }
            unsafe { core::ptr::copy_nonoverlapping(data, dst.add(offset), record_bytes) };
        }
        data = unsafe { data.add(record_bytes) };
        bytes = bytes.saturating_sub(record_bytes);
        count -= 1;
    }
}

// Polling may emit completed work into an already full buffer. During
// a scoped drain, compact only eligible entries and probe another slot
// if the retained records still leave insufficient room.
unsafe fn can_stage(slot: &BufferSlot, bytes: usize, count: usize) -> bool {
    let fits = || {
        let w = unsafe { &(*slot.inner.get()).window };
        w.count == 0
            || (w.limit.saturating_sub(w.count) >= count
                && activity::append(w.used, w.capacity, w.count, w.limit, bytes) != 0)
    };
    if fits() {
        return true;
    }
    let filter = state::drain_filter();
    filter != (0, 0) && unsafe { flush_slot(slot, filter) } && fits()
}

pub(crate) unsafe fn append_record_rs(
    data: *const u8,
    bytes: usize,
    count: usize,
    ordered: bool,
    scope: Scope,
) {
    let Some(req) =
        (unsafe { crate::fn_from_ptr::<BufferRequest>(REQUEST_FN.load(Ordering::Acquire)) })
    else {
        count_drops(count);
        return;
    };
    let (mut _pid, mut tid) = (0u32, 0u32);
    let scoped = state::ensure_tid_pid(&mut _pid, &mut tid);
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
        let mut deadline: u64 = 0;
        if !acquire_buffer_timed(slot, &mut deadline) {
            count_drops(count);
            return;
        }
        ORDERED_OWNER.store(tid, Ordering::Relaxed);
        unsafe { append_to_buffer(slot, scope, req, data, bytes, count) };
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
        if scoped && !unsafe { can_stage(slot, bytes, count) } {
            slot.busy.store(false, Ordering::Release);
            continue;
        }
        if idx == 0 {
            ORDERED_OWNER.store(tid, Ordering::Relaxed);
        }
        unsafe { append_to_buffer(slot, scope, req, data, bytes, count) };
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
        return crate::state::set_last_error(1);
    }
    unsafe { *out = DROPS.swap(0, Ordering::SeqCst) };
    0
}
export_cupti!(cuptiActivityGetNumDroppedRecords => rs_cupti_activity_get_num_dropped);
