use core::cell::UnsafeCell;
use core::ffi::{c_int, c_void};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicBool, AtomicPtr, AtomicU32, AtomicU64, AtomicUsize, Ordering};

use rupti::{activity, cupti_ops};

use crate::state;

#[derive(Clone, Copy, PartialEq, Eq)]
enum HandleKind {
    Object,
    Context,
    DefaultStream,
}

const ID_SHARDS: usize = 256;
const ID_SLOTS: usize = 256;
const STREAM_PRIO_CAP: usize = 4096;
const CONTEXT_CAP: usize = 4096;
const EVENT_SLOTS: usize = 4096;

#[derive(Clone, Copy)]
struct HandleSlot {
    key: usize,
    id: u32,
    kind: HandleKind,
}

impl HandleSlot {
    const fn empty() -> Self {
        Self {
            key: 0,
            id: 0,
            kind: HandleKind::Object,
        }
    }
}

struct IdShard {
    busy: AtomicBool,
    slots: UnsafeCell<[HandleSlot; ID_SLOTS]>,
}
unsafe impl Sync for IdShard {}

impl IdShard {
    const fn new() -> Self {
        Self {
            busy: AtomicBool::new(false),
            slots: UnsafeCell::new([HandleSlot::empty(); ID_SLOTS]),
        }
    }
}

static IDENTIFIERS: [IdShard; ID_SHARDS] = [const { IdShard::new() }; ID_SHARDS];
static LAST_HANDLE: AtomicU32 = AtomicU32::new(0x7fff_ffff);

static STREAM_PRIOS: [AtomicU64; STREAM_PRIO_CAP] = [const { AtomicU64::new(0) }; STREAM_PRIO_CAP];

struct DeviceSlot {
    key: AtomicUsize,
    dev: AtomicU32,
}

impl DeviceSlot {
    const fn new() -> Self {
        Self {
            key: AtomicUsize::new(0),
            dev: AtomicU32::new(0),
        }
    }
}

static CONTEXTS: [DeviceSlot; CONTEXT_CAP] = [const { DeviceSlot::new() }; CONTEXT_CAP];
pub(crate) static CONTEXT_EPOCH: AtomicU32 = AtomicU32::new(0);
static PRIMARY_CONTEXT: [AtomicPtr<c_void>; 256] = [const { AtomicPtr::new(null_mut()) }; 256];

static SEQUENCES: [AtomicU64; EVENT_SLOTS] = [const { AtomicU64::new(0) }; EVENT_SLOTS];

#[inline]
pub(crate) fn handle_hash(key: usize) -> u32 {
    cupti_ops::handle_hash(key as u64)
}

fn alloc_handle_id() -> u32 {
    let mut last = LAST_HANDLE.load(Ordering::Relaxed);
    for _ in 0..256 {
        let id = activity::next_handle(last);
        if id == 0 {
            return 0;
        }
        match LAST_HANDLE.compare_exchange_weak(last, id, Ordering::AcqRel, Ordering::Relaxed) {
            Ok(_) => return id,
            Err(cur) => last = cur,
        }
    }
    0
}

fn mapped_id(object: *mut c_void, kind: HandleKind, remove: bool) -> u32 {
    let key = object as usize;
    if key == 0 || state::in_fork_child() {
        return 0;
    }
    let hash = handle_hash(key);
    let shard_idx = (hash as usize) % ID_SHARDS;
    let Some(shard) = IDENTIFIERS.get(shard_idx) else {
        return 0;
    };
    if !state::acquire(&shard.busy) {
        return 0;
    }
    let mut id = 0u32;
    let mut empty_pos: Option<usize> = None;
    let start = ((hash >> 8) as usize) % ID_SLOTS;
    let slots = unsafe { &mut *shard.slots.get() };
    for i in 0..ID_SLOTS {
        let pos = (start + i) % ID_SLOTS;
        let Some(slot) = slots.get_mut(pos) else {
            break;
        };
        if slot.id == 0 && empty_pos.is_none() {
            empty_pos = Some(pos);
        }
        if slot.key == 0 {
            break;
        }
        if slot.kind != kind {
            continue;
        }
        id = activity::lookup_handle(key as u64, slot.key as u64, slot.id);
        if id != 0 {
            if remove {
                slot.id = 0;
            }
            break;
        }
    }
    if !remove && id == 0 {
        if let Some(pos) = empty_pos {
            id = alloc_handle_id();
            if id != 0 {
                if let Some(slot) = slots.get_mut(pos) {
                    *slot = HandleSlot { key, id, kind };
                }
            }
        }
    }
    shard.busy.store(false, Ordering::Release);
    id
}

pub(crate) fn uid(object: *mut c_void) -> u32 {
    let raw = object as usize;
    if raw <= 1 {
        return raw as u32;
    }
    if raw == 2 {
        return state::gettid_u32();
    }
    mapped_id(object, HandleKind::Object, false)
}

#[no_mangle]
pub(crate) extern "C" fn forget_id(object: *mut c_void) {
    let _ = mapped_id(object, HandleKind::Object, true);
}

pub(crate) fn context_id(ctx: *mut c_void) -> u32 {
    mapped_id(ctx, HandleKind::Context, false)
}

pub(crate) fn ctx_default_stream_id(ctx: *mut c_void) -> u32 {
    // A context and an explicit handle can have any bit pattern in common.
    mapped_id(ctx, HandleKind::DefaultStream, false)
}

pub(crate) fn remember_stream_prio(sid: u32, prio: c_int) {
    if sid == 0 {
        return;
    }
    let packed = ((sid as u64) << 32) | (prio as u32 as u64);
    let base = (handle_hash(sid as usize) as usize) & (STREAM_PRIO_CAP - 1);
    for i in 0..8usize {
        let idx = (base + i) & (STREAM_PRIO_CAP - 1);
        let Some(slot) = STREAM_PRIOS.get(idx) else {
            continue;
        };
        let mut cur = slot.load(Ordering::Acquire);
        if cur == 0 || (cur >> 32) as u32 == sid {
            match slot.compare_exchange(cur, packed, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => return,
                Err(now) => cur = now,
            }
            if (cur >> 32) as u32 == sid {
                slot.store(packed, Ordering::Release);
                return;
            }
        }
    }
    if let Some(slot) = STREAM_PRIOS.get(base) {
        slot.store(packed, Ordering::Release);
    }
}

pub(crate) fn lookup_stream_prio(sid: u32, out: &mut c_int) -> bool {
    if sid == 0 {
        return false;
    }
    let base = (handle_hash(sid as usize) as usize) & (STREAM_PRIO_CAP - 1);
    for i in 0..8usize {
        let idx = (base + i) & (STREAM_PRIO_CAP - 1);
        let Some(slot) = STREAM_PRIOS.get(idx) else {
            continue;
        };
        let v = slot.load(Ordering::Acquire);
        if (v >> 32) as u32 == sid {
            *out = v as u32 as c_int;
            return true;
        }
    }
    false
}

pub(crate) fn context_device(ctx: *mut c_void, out: &mut u32, record: bool) -> bool {
    let key = ctx as usize;
    if key == 0 || key == usize::MAX || state::in_fork_child() {
        return false;
    }
    let hash = handle_hash(key) as usize;
    for _ in 0..256 {
        let mut free_idx: Option<(usize, usize)> = None;
        for i in 0..CONTEXT_CAP {
            let idx = (hash.wrapping_add(i)) % CONTEXT_CAP;
            let Some(s) = CONTEXTS.get(idx) else {
                break;
            };
            let k = s.key.load(Ordering::Acquire);
            if k == key {
                if record {
                    return true;
                }
                let d = s.dev.load(Ordering::Acquire);
                if d == 0 || s.key.load(Ordering::Acquire) != key {
                    return false;
                }
                *out = d - 1;
                return true;
            }
            if record && free_idx.is_none() && (k == 0 || k == usize::MAX) {
                free_idx = Some((idx, k));
            }
            if k == 0 {
                break;
            }
        }
        let Some((idx, expected)) = free_idx else {
            return false;
        };
        let Some(slot) = CONTEXTS.get(idx) else {
            return false;
        };
        if slot
            .key
            .compare_exchange(expected, key, Ordering::SeqCst, Ordering::Acquire)
            .is_ok()
        {
            slot.dev.store((*out).wrapping_add(1), Ordering::SeqCst);
            return true;
        }
    }
    false
}

#[no_mangle]
pub(crate) extern "C" fn remember_context(ctx: *mut c_void, ordinal: u32) {
    let mut ord = ordinal;
    let _ = context_device(ctx, &mut ord, true);
}

#[no_mangle]
pub(crate) extern "C" fn remember_primary(ctx: *mut c_void, ordinal: u32) {
    if let Some(slot) = PRIMARY_CONTEXT.get(ordinal as usize) {
        slot.store(ctx, Ordering::SeqCst);
    }
    remember_context(ctx, ordinal);
}

#[no_mangle]
pub(crate) extern "C" fn forget_context(ctx: *mut c_void) {
    if ctx.is_null() {
        return;
    }
    let key = ctx as usize;
    let hash = handle_hash(key) as usize;
    for i in 0..CONTEXT_CAP {
        let idx = (hash.wrapping_add(i)) % CONTEXT_CAP;
        let Some(s) = CONTEXTS.get(idx) else {
            break;
        };
        let k = s.key.load(Ordering::Acquire);
        if k == 0 {
            break;
        }
        if k == key {
            s.dev.store(0, Ordering::SeqCst);
            s.key.store(usize::MAX, Ordering::SeqCst);
        }
    }
    CONTEXT_EPOCH.fetch_add(1, Ordering::SeqCst);
    state::clear_cached_ctx();
    crate::scopes::retire_context(ctx);
    let _ = mapped_id(ctx, HandleKind::DefaultStream, true);
    let _ = mapped_id(ctx, HandleKind::Context, true);
}

#[no_mangle]
pub(crate) extern "C" fn forget_primary(ordinal: u32) {
    if let Some(slot) = PRIMARY_CONTEXT.get(ordinal as usize) {
        let ctx = slot.swap(null_mut(), Ordering::SeqCst);
        forget_context(ctx);
    }
}

#[inline]
pub(crate) fn event_seq_store(ev_id: u32, val: u64) {
    if let Some(slot) = SEQUENCES.get((ev_id as usize) % EVENT_SLOTS) {
        slot.store(val, Ordering::Release);
    }
}

#[inline]
pub(crate) fn event_seq_load(ev_id: u32) -> u64 {
    SEQUENCES
        .get((ev_id as usize) % EVENT_SLOTS)
        .map_or(0, |s| s.load(Ordering::Acquire))
}
