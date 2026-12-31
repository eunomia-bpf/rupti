//! Clean-room multi-architecture QMD hardware graph-kernel timestamping.
//!
//! Redirects graph kernel QMD entry PC to a minimal 6-register start-timestamp
//! trampoline and arms the QMD completion semaphore, avoiding PTX marker launches.

use core::cell::UnsafeCell;
use core::ffi::{c_char, c_int, c_void};
use core::mem::size_of;
use core::ptr::{addr_of, null, null_mut};
use core::sync::atomic::{AtomicBool, AtomicI32, AtomicPtr, AtomicU32, AtomicU64, Ordering};

use rupti::activity::Work;
use rupti::hw_stamp;

use crate::ffi;

const HW_RING_CAP: usize = 65536;
const HW_MAX_CTXS: usize = hw_stamp::HW_MAX_CTXS;
const HW_ST_ABORT: u8 = 2;
const HW_ST_QMD: u8 = 4;
const QMD_ORIG_CAP: usize = 32768;
const QMD_NODE_CACHE_CAP: usize = 2048;
const QMD_CUBIN_SIZE: usize = 1444;
const ACTIVITY_BIT_3: u64 = 1u64 << 3;
const ACTIVITY_BIT_10: u64 = 1u64 << 10;

type DevAttrFn = unsafe extern "C" fn(*mut c_int, c_int, c_int) -> c_int;
type EtblCbl72Fn = unsafe extern "C" fn(*mut c_void, u32) -> c_int;
type EtblT304WriteFn =
    unsafe extern "C" fn(*mut c_void, *mut *mut c_void, u64, *const c_void, u32, u32) -> c_int;
type EtblModLoadFn =
    unsafe extern "C" fn(*mut c_void, *mut *mut c_void, *const c_void, u32, u32, u32) -> c_int;
type EtblModGetFuncFn =
    unsafe extern "C" fn(*mut c_void, *mut c_void, *const c_char, *mut *mut c_void) -> c_int;
type EtblModGetCodeVaFn = unsafe extern "C" fn(*mut c_void, *mut u64) -> c_int;

#[repr(C)]
pub(crate) struct QmdTlsArgs {
    pub(crate) in_graph_replay: bool,
    pub(crate) in_graph_qmd: bool,
    pub(crate) g_qmd_ring: c_int,
    pub(crate) g_qmd_kind: u32,
    pub(crate) depth: u32,
    pub(crate) corr_id: u32,
    pub(crate) g_launch_stream: u32,
    pub(crate) g_launch_graph: u32,
    pub(crate) g_node_seq: *mut u32,
    pub(crate) qmd_cache: *mut *mut c_void,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct QmdNodeMatch {
    pub(crate) owner: *const c_void,
    pub(crate) ordinal: u32,
    pub(crate) index: u32,
}

#[derive(Clone, Copy)]
struct QmdOrig {
    qmd_cpu: *const u8,
    orig_plo: u32,
    orig_phi: u32,
    orig_rlo: u32,
    orig_rhi: u32,
    orig_ctrl: u32,
    seq: u32,
    prog_off: u16,
    rel_off: u16,
    ctrl_off: u16,
    active: bool,
    busy: bool,
}

#[derive(Clone, Copy)]
struct QmdNodeCache {
    qmd_cpu: *const u8,
    func: *const c_void,
    generation: u64,
    tramp_va: u64,
    cb0: u64,
    ts_ptr: u64,
    pc_ptr: u64,
    grid: [u32; 3],
    block: [u32; 2],
    ver: u16,
    prog_off: u16,
    rel_off: u16,
    ctrl_off: u16,
    p_lo: u32,
    p_hi: u32,
    source_hi: u32,
    node_match: QmdNodeMatch,
    tpl: Work,
}

const ZERO_WORK: Work = Work {
    kind: 0,
    id: 0,
    device: 0,
    context: 0,
    stream: 0,
    detail: 0,
    bytes: 0,
    name: 0,
    grid: [0; 3],
    block: [0; 3],
    dynamic: 0,
    graph: 0,
    node: 0,
    event: 0,
    runtime: 0,
    sequence: 0,
};

impl QmdNodeCache {
    const fn zeroed() -> Self {
        Self {
            qmd_cpu: null(),
            func: null(),
            generation: 0,
            tramp_va: 0,
            cb0: 0,
            ts_ptr: 0,
            pc_ptr: 0,
            grid: [0; 3],
            block: [0; 2],
            ver: 0,
            prog_off: 0,
            rel_off: 0,
            ctrl_off: 0,
            p_lo: 0,
            p_hi: 0,
            source_hi: 0,
            node_match: QmdNodeMatch {
                owner: null(),
                ordinal: 0,
                index: 0,
            },
            tpl: ZERO_WORK,
        }
    }
}

struct KernelEvent {
    ridx: c_int,
    gpu_va: u64,
    dev: u32,
    ctx_uid: u32,
    ctx: *mut c_void,
    pb: *mut *mut c_void,
    strm: *mut c_void,
    fn_va: u64,
    qmd_cpu: *mut u8,
    qmd_va: u64,
    ver: u16,
    tramp_va: u64,
    kkind: u32,
    in_place_only: bool,
    offsets: [u16; 6],
}

struct QmdPatchWords {
    begin: u64,
    orig_pc: u64,
    write_pc: bool,
    rel_words: [u32; 2],
    prog_words: [u32; 2],
    ctrl_val: u32,
    ctrl_dirty: bool,
    prog_dirty: bool,
}

struct QmdRingState {
    tramp_va: AtomicU64,
    tramp_mod: AtomicPtr<c_void>,
    tramp_tried: AtomicBool,
    orig_lock: AtomicBool,
    orig: UnsafeCell<*mut QmdOrig>,
    live: AtomicU32,
}

// Safety: `orig` is only accessed while holding `orig_lock`; all other fields are atomic.
unsafe impl Sync for QmdRingState {}

impl QmdRingState {
    const fn new() -> Self {
        Self {
            tramp_va: AtomicU64::new(0),
            tramp_mod: AtomicPtr::new(null_mut()),
            tramp_tried: AtomicBool::new(false),
            orig_lock: AtomicBool::new(false),
            orig: UnsafeCell::new(null_mut()),
            live: AtomicU32::new(0),
        }
    }
}

struct SyncOnce(UnsafeCell<i32>);
unsafe impl Sync for SyncOnce {}

static QMD_RINGS: [QmdRingState; HW_MAX_CTXS] = [const { QmdRingState::new() }; HW_MAX_CTXS];
static QMD_READY: AtomicBool = AtomicBool::new(false);
static QMD_PATCHED_LIVE: AtomicU32 = AtomicU32::new(0);
static QMD_CACHE_GEN: AtomicU64 = AtomicU64::new(0);
static QMD_CBL: AtomicPtr<*const c_void> = AtomicPtr::new(null_mut());
static QMD_MOD: AtomicPtr<*const c_void> = AtomicPtr::new(null_mut());
static QMD_T304: AtomicPtr<*const c_void> = AtomicPtr::new(null_mut());
static DEV_ATTR_CACHE: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

static QMD_KEY_ONCE: SyncOnce = SyncOnce(UnsafeCell::new(0));
static QMD_KEY: AtomicU32 = AtomicU32::new(0);
static QMD_KEY_ERROR: AtomicI32 = AtomicI32::new(0);

const SASS_NOP: [u64; 2] = [0x0000000000007918, 0x000fc00000000000];
const SASS_SM70_STG_HI: u64 = 0x0033e4000010eb00; // STG.E.64.SYS on sm_70/sm_75

// Active 15 instructions per trampoline ISA (padded to 24 instructions with SASS_NOP).
const QMD_CODE_SM100_120: [[u64; 2]; 15] = [
    [0x0000000000007805, 0x003fde0000015200],
    [0x00005300ff0077ac, 0x003e240008000a00],
    [0x0000000000027919, 0x0032240000002500],
    [0x0000000000037919, 0x0032240000002600],
    [0x0000000000047919, 0x0032240000002700],
    [0x0000000302057212, 0x003fde00078efcff],
    [0x0000000405057212, 0x003fde00078efcff],
    [0x000000000500780c, 0x003fde0003f04270],
    [0x0000000000000959, 0x003fea000b800000],
    [0x0000000000027919, 0x0032240000002000],
    [0x000000000200780c, 0x003fde0003f02270],
    [0x00005c00ff020b82, 0x0032240000000a00],
    [0x0000000002000386, 0x0033e40000100b00],
    [0x0000000000007959, 0x003fea000b800000],
    [0xfffffffc00fc7947, 0x000fc0000383ffff],
];

const QMD_CODE_SM90: [[u64; 2]; 14] = [
    [0x0000000000007805, 0x003fde0000015200],
    [0x0000000000027919, 0x0032240000002500],
    [0x0000000000037919, 0x0032240000002600],
    [0x0000000000047919, 0x0032240000002700],
    [0x0000000302057212, 0x003fde00078efcff],
    [0x0000000405057212, 0x003fde00078efcff],
    [0x000000000500780c, 0x003fde0003f04270],
    [0x0000460100000b4a, 0x003fe40003800000],
    [0x0000000000027919, 0x0032240000002000],
    [0x000000000200780c, 0x003fde0003f02270],
    [0x00004800ff020b82, 0x0032240000000a00],
    [0x0000000002000386, 0x0033e40000100b00],
    [0x0000460000007b4a, 0x003fe40003800000],
    [0xfffffffc00fc7947, 0x000fc0000383ffff],
];

// Shared by sm_80..89 and sm_70..75 (sm_70..75 patches instruction 11 hi word to SASS_SM70_STG_HI).
const QMD_CODE_SM70_89: [[u64; 2]; 14] = [
    [0x0000000000007805, 0x003fde0000015200],
    [0x0000000000027919, 0x0032240000002500],
    [0x0000000000037919, 0x0032240000002600],
    [0x0000000000047919, 0x0032240000002700],
    [0x0000000302057212, 0x003fde00078efcff],
    [0x0000000405057212, 0x003fde00078efcff],
    [0x000000000500780c, 0x003fde0003f04270],
    [0x0006180100000b4a, 0x003fe40003800000],
    [0x0000000000027919, 0x0032240000002000],
    [0x000000000200780c, 0x003fde0003f02270],
    [0x00062000ff020b82, 0x0032240000000a00],
    [0x0000000002000386, 0x0033e40000100b00],
    [0x0006180000007b4a, 0x003fe40003800000],
    [0xfffffff000007947, 0x000fc0000383ffff],
];

const SHSTR: &[u8; 94] =
    b"\0.symtab\0.shstrtab\0.strtab\0.text.rupti_start_stamp\0.nv.compat\0.note.nv.cuinfo\0.note.nv.tkinfo\0";
const STRT: &[u8; 66] = b"\0.rupti_start_stamp_end\0.text.rupti_start_stamp\0rupti_start_stamp\0";
const COMPAT: [u8; 4] = [2, 9, 0, 0];
const TKINFO: [u8; 64] = [
    0x0c, 0x00, 0x00, 0x00, 0x28, 0x00, 0x00, 0x00, 0xd0, 0x07, 0x00, 0x00, b'N', b'V', b'I', b'D',
    b'I', b'A', b' ', b'C', b'o', b'r', b'p', 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x01, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, 0x0b, 0x00, 0x00, 0x00, 0x0f, 0x00, 0x00, 0x00,
    0x00, b'r', b'u', b'p', b't', b'i', 0x00, b'1', b'.', b'0', 0x00, b'0', b'.', b'1', 0x00, 0x00,
];

fn put_bytes(buf: &mut [u8], off: usize, src: &[u8]) {
    if let Some(dst) = buf.get_mut(off..off + src.len()) {
        dst.copy_from_slice(src);
    }
}

fn put_u16(buf: &mut [u8], off: usize, v: u16) {
    put_bytes(buf, off, &v.to_le_bytes());
}

fn put_u32(buf: &mut [u8], off: usize, v: u32) {
    put_bytes(buf, off, &v.to_le_bytes());
}

fn put_u64(buf: &mut [u8], off: usize, v: u64) {
    put_bytes(buf, off, &v.to_le_bytes());
}

fn build_cubin(arch: u32) -> Option<[u8; QMD_CUBIN_SIZE]> {
    let (sm_code, e_flags, variant) = hw_stamp::qmd_cubin_params(arch)?;
    let code: &[[u64; 2]] = match variant {
        0 => &QMD_CODE_SM100_120,
        1 => &QMD_CODE_SM90,
        _ => &QMD_CODE_SM70_89,
    };
    const CODE_SZ: usize = 384;
    const OFF_SYM: usize = 64 + 8 * 64;
    const OFF_SHSTR: usize = OFF_SYM + 8 * 24;
    const OFF_STR: usize = (OFF_SHSTR + SHSTR.len() + 7) & !7;
    const OFF_TEXT: usize = (OFF_STR + STRT.len() + 63) & !63;
    const OFF_COMP: usize = OFF_TEXT + CODE_SZ;
    const OFF_CU: usize = OFF_COMP + COMPAT.len();
    const OFF_TK: usize = OFF_CU + 32;
    const _: () = assert!(OFF_TK + TKINFO.len() == QMD_CUBIN_SIZE);

    let mut out = [0u8; QMD_CUBIN_SIZE];
    put_bytes(&mut out, 0, &[0x7f, b'E', b'L', b'F', 2, 1, 1, 0x41, 8]);
    for (off, val) in [(16, 1u16), (18, 190), (52, 64), (58, 64), (60, 8), (62, 2)] {
        put_u16(&mut out, off, val);
    }
    put_u32(&mut out, 20, 1);
    put_u64(&mut out, 40, 64);
    put_u32(&mut out, 48, e_flags);

    type ShdrRow = (u32, u32, u64, u64, u64, u32, u32, u64, u64);
    let shdrs: [ShdrRow; 7] = [
        (1, 2, 0, OFF_SYM as u64, 8 * 24, 3, 8, 4, 24),
        (9, 3, 0, OFF_SHSTR as u64, SHSTR.len() as u64, 0, 0, 0, 1),
        (19, 3, 0, OFF_STR as u64, STRT.len() as u64, 0, 0, 0, 1),
        (
            27,
            1,
            6,
            OFF_TEXT as u64,
            CODE_SZ as u64,
            1,
            (6 << 24) | 7,
            64,
            0,
        ),
        (51, 0x7000_0086, 0, OFF_COMP as u64, 4, 0, 0, 4, 0),
        (62, 7, 0x0100_0000, OFF_CU as u64, 32, 7, 5, 4, 0),
        (78, 7, 0x0200_0000, OFF_TK as u64, 64, 0, 0, 4, 0),
    ];
    for (idx, (name, ty, flags, off, sz, link, info, align, entsz)) in shdrs.into_iter().enumerate()
    {
        let base = 64 + (idx + 1) * 64;
        put_u32(&mut out, base, name);
        put_u32(&mut out, base + 4, ty);
        put_u64(&mut out, base + 8, flags);
        put_u64(&mut out, base + 24, off);
        put_u64(&mut out, base + 32, sz);
        put_u32(&mut out, base + 40, link);
        put_u32(&mut out, base + 44, info);
        put_u64(&mut out, base + 48, align);
        put_u64(&mut out, base + 56, entsz);
    }

    let syms: [(u32, u8, u16, u64, u64); 7] = [
        (0, 0x03, 4, 0, 0),
        (0, 0x03, 5, 0, 0),
        (0, 0x03, 6, 0, 0),
        (0, 0x03, 7, 0, 0),
        (1, 0x00, 4, CODE_SZ as u64, 0),
        (24, 0x00, 4, 0, 0),
        (48, 0x02, 4, 0, CODE_SZ as u64),
    ];
    for (idx, (name, info, shndx, val, sz)) in syms.into_iter().enumerate() {
        let base = OFF_SYM + (idx + 1) * 24;
        put_u32(&mut out, base, name);
        if let Some(b) = out.get_mut(base + 4) {
            *b = info;
        }
        put_u16(&mut out, base + 6, shndx);
        put_u64(&mut out, base + 8, val);
        put_u64(&mut out, base + 16, sz);
    }

    put_bytes(&mut out, OFF_SHSTR, SHSTR);
    put_bytes(&mut out, OFF_STR, STRT);
    let mut i = 0usize;
    while i < 24 {
        let mut insn = code.get(i).copied().unwrap_or(SASS_NOP);
        if variant == 3 && i == 11 {
            insn[1] = SASS_SM70_STG_HI;
        }
        put_u64(&mut out, OFF_TEXT + i * 16, insn[0]);
        put_u64(&mut out, OFF_TEXT + i * 16 + 8, insn[1]);
        i += 1;
    }
    put_bytes(&mut out, OFF_COMP, &COMPAT);
    let cuinfo: [u8; 32] = [
        0x0c,
        0x00,
        0x00,
        0x00,
        0x08,
        0x00,
        0x00,
        0x00,
        0xe8,
        0x03,
        0x00,
        0x00,
        b'N',
        b'V',
        b'I',
        b'D',
        b'I',
        b'A',
        b' ',
        b'C',
        b'o',
        b'r',
        b'p',
        0x00,
        0x02,
        0x00,
        sm_code as u8,
        (sm_code >> 8) as u8,
        0x83,
        0x00,
        0x00,
        0x00,
    ];
    put_bytes(&mut out, OFF_CU, &cuinfo);
    put_bytes(&mut out, OFF_TK, &TKINFO);
    Some(out)
}

unsafe fn table_fn<F: Copy>(tbl: &AtomicPtr<*const c_void>, idx: usize) -> Option<F> {
    let base = tbl.load(Ordering::Acquire);
    if base.is_null() {
        return None;
    }
    let ptr = unsafe { (*base.add(idx)).cast_mut() };
    unsafe { crate::fn_from_ptr::<F>(ptr) }
}

unsafe extern "C" fn qmd_free_cache(p: *mut c_void) {
    if !p.is_null() {
        unsafe { ffi::munmap_anon(p, size_of::<QmdNodeCache>() * QMD_NODE_CACHE_CAP) };
    }
}

unsafe extern "C" fn qmd_make_key() {
    let mut key: u32 = 0;
    let err = unsafe { ffi::tls_key_create(&mut key, qmd_free_cache) };
    QMD_KEY.store(key, Ordering::Release);
    QMD_KEY_ERROR.store(err, Ordering::Release);
}

unsafe fn get_cache(cache_slot: *mut *mut c_void) -> *mut QmdNodeCache {
    let cur = unsafe { *cache_slot };
    if !cur.is_null() {
        return cur.cast::<QmdNodeCache>();
    }
    unsafe { ffi::call_once(QMD_KEY_ONCE.0.get(), qmd_make_key) };
    if QMD_KEY_ERROR.load(Ordering::Acquire) != 0 {
        return null_mut();
    }
    let bytes = size_of::<QmdNodeCache>() * QMD_NODE_CACHE_CAP;
    let mem = ffi::mmap_anon(bytes);
    if mem.is_null() {
        return null_mut();
    }
    if unsafe { ffi::tls_set_specific(QMD_KEY.load(Ordering::Acquire), mem) } != 0 {
        unsafe { ffi::munmap_anon(mem, bytes) };
        return null_mut();
    }
    unsafe { *cache_slot = mem };
    mem.cast::<QmdNodeCache>()
}

fn ring_slot(ridx: c_int) -> Option<&'static QmdRingState> {
    if ridx < 0 {
        None
    } else {
        QMD_RINGS.get(ridx as usize)
    }
}

fn lock_orig(ring: &QmdRingState) {
    while ring.orig_lock.swap(true, Ordering::Acquire) {
        ffi::yield_now();
    }
}

fn unlock_orig(ring: &QmdRingState) {
    ring.orig_lock.store(false, Ordering::Release);
}

unsafe fn find_orig_slot(
    table: *mut QmdOrig,
    qmd_cpu: *const u8,
) -> (Option<usize>, Option<usize>) {
    let start = hw_stamp::qmd_hash_slot(qmd_cpu as usize, 19, QMD_ORIG_CAP - 1);
    let mut free_idx = None;
    let mut step = 0usize;
    while step < QMD_ORIG_CAP {
        let i = (start + step) & (QMD_ORIG_CAP - 1);
        let e = unsafe { *table.add(i) };
        if e.qmd_cpu == qmd_cpu {
            return (Some(i), free_idx);
        }
        if !e.active && !e.busy && free_idx.is_none() {
            free_idx = Some(i);
        }
        if e.qmd_cpu.is_null() {
            break;
        }
        step += 1;
    }
    (None, free_idx)
}

unsafe fn read_qmd_words(
    qmd_cpu: *const u8,
    prog_off: u16,
    rel_off: u16,
    ctrl_off: u16,
) -> (u32, u32, u32, u32, u32) {
    unsafe {
        let plo = qmd_cpu
            .add(prog_off as usize)
            .cast::<u32>()
            .read_unaligned();
        let phi = qmd_cpu
            .add(prog_off as usize + 4)
            .cast::<u32>()
            .read_unaligned();
        let rlo = qmd_cpu.add(rel_off as usize).cast::<u32>().read_unaligned();
        let rhi = qmd_cpu
            .add(rel_off as usize + 4)
            .cast::<u32>()
            .read_unaligned();
        let ctrl = if ctrl_off != 0 {
            qmd_cpu
                .add(ctrl_off as usize)
                .cast::<u32>()
                .read_unaligned()
        } else {
            0
        };
        (plo, phi, rlo, rhi, ctrl)
    }
}

#[derive(Clone, Copy)]
struct BeginPatchOut {
    plo: u32,
    phi: u32,
    rhi: u32,
    ctrl: u32,
    was_active: bool,
}

unsafe fn orig_begin_patch(
    ring: &QmdRingState,
    ev: &KernelEvent,
    nc: &QmdNodeCache,
) -> Option<BeginPatchOut> {
    let qmd_cpu = ev.qmd_cpu.cast_const();
    loop {
        lock_orig(ring);
        let (plo, phi, rlo, rhi, ctrl) =
            unsafe { read_qmd_words(qmd_cpu, nc.prog_off, nc.rel_off, nc.ctrl_off) };
        let prog_dirty = plo != nc.p_lo || phi != nc.p_hi;
        let orig_pc = if prog_dirty {
            hw_stamp::qmd::qmd_decode_prog(ev.ver, plo, phi).unwrap_or(0)
        } else {
            0
        };
        let record_orig = hw_stamp::qmd_orig_need_record(prog_dirty, orig_pc, ev.tramp_va);
        let mut table = unsafe { *ring.orig.get() };
        if table.is_null() {
            if !record_orig {
                unlock_orig(ring);
                return Some(BeginPatchOut {
                    plo,
                    phi,
                    rhi,
                    ctrl,
                    was_active: false,
                });
            }
            let mem = ffi::mmap_anon(QMD_ORIG_CAP * size_of::<QmdOrig>()).cast::<QmdOrig>();
            if mem.is_null() {
                unlock_orig(ring);
                return None;
            }
            unsafe { *ring.orig.get() = mem };
            table = mem;
        }
        let (found, free_idx) = unsafe { find_orig_slot(table, qmd_cpu) };
        if let Some(idx) = found {
            let entry_ptr = unsafe { table.add(idx) };
            let cur = unsafe { *entry_ptr };
            if cur.busy {
                unlock_orig(ring);
                ffi::yield_now();
                continue;
            }
            let next = if record_orig {
                QmdOrig {
                    qmd_cpu,
                    orig_plo: plo,
                    orig_phi: phi,
                    orig_rlo: rlo,
                    orig_rhi: rhi,
                    orig_ctrl: ctrl,
                    seq: cur.seq.wrapping_add(1),
                    prog_off: nc.prog_off,
                    rel_off: nc.rel_off,
                    ctrl_off: nc.ctrl_off,
                    active: true,
                    busy: true,
                }
            } else {
                QmdOrig {
                    seq: cur.seq.wrapping_add(1),
                    active: true,
                    busy: true,
                    ..cur
                }
            };
            unsafe { *entry_ptr = next };
            if !cur.active {
                ring.live.fetch_add(1, Ordering::Release);
                QMD_PATCHED_LIVE.fetch_add(1, Ordering::Release);
            }
            unlock_orig(ring);
            return Some(BeginPatchOut {
                plo,
                phi,
                rhi,
                ctrl,
                was_active: cur.active,
            });
        }
        if !record_orig {
            unlock_orig(ring);
            return Some(BeginPatchOut {
                plo,
                phi,
                rhi,
                ctrl,
                was_active: false,
            });
        }
        let Some(slot_i) = free_idx else {
            unlock_orig(ring);
            return None;
        };
        let slot_ptr = unsafe { table.add(slot_i) };
        let prev_seq = unsafe { (*slot_ptr).seq };
        unsafe {
            *slot_ptr = QmdOrig {
                qmd_cpu,
                orig_plo: plo,
                orig_phi: phi,
                orig_rlo: rlo,
                orig_rhi: rhi,
                orig_ctrl: ctrl,
                seq: prev_seq.wrapping_add(1),
                prog_off: nc.prog_off,
                rel_off: nc.rel_off,
                ctrl_off: nc.ctrl_off,
                active: true,
                busy: true,
            };
        }
        ring.live.fetch_add(1, Ordering::Release);
        QMD_PATCHED_LIVE.fetch_add(1, Ordering::Release);
        unlock_orig(ring);
        return Some(BeginPatchOut {
            plo,
            phi,
            rhi,
            ctrl,
            was_active: false,
        });
    }
}

unsafe fn orig_end_patch(ring: &QmdRingState, qmd_cpu: *const u8, ok: bool, was_active: bool) {
    lock_orig(ring);
    let table = unsafe { *ring.orig.get() };
    if !table.is_null() {
        if let (Some(idx), _) = unsafe { find_orig_slot(table, qmd_cpu) } {
            let entry_ptr = unsafe { table.add(idx) };
            let mut cur = unsafe { *entry_ptr };
            cur.busy = false;
            if !ok && !was_active && cur.active {
                cur.active = false;
                ring.live.fetch_sub(1, Ordering::Release);
                QMD_PATCHED_LIVE.fetch_sub(1, Ordering::Release);
            }
            unsafe { *entry_ptr = cur };
        }
    }
    unlock_orig(ring);
}

unsafe fn orig_claim_disarm(ring: &QmdRingState, qmd_cpu: *const u8) -> Option<QmdOrig> {
    loop {
        let mut retry = false;
        let mut saved = None;
        lock_orig(ring);
        let table = unsafe { *ring.orig.get() };
        if !table.is_null() {
            if let (Some(idx), _) = unsafe { find_orig_slot(table, qmd_cpu) } {
                let entry_ptr = unsafe { table.add(idx) };
                let mut cur = unsafe { *entry_ptr };
                if cur.busy {
                    retry = true;
                } else if cur.active {
                    cur.busy = true;
                    unsafe { *entry_ptr = cur };
                    saved = Some(cur);
                }
            }
        }
        unlock_orig(ring);
        if retry {
            ffi::yield_now();
            continue;
        }
        return saved;
    }
}

unsafe fn t304_write_disarm(
    ctx: *mut c_void,
    pb: *mut *mut c_void,
    qmd_va: u64,
    saved: &QmdOrig,
    orig_prog: &[u32; 2],
    orig_rel: &[u32; 2],
) -> c_int {
    let Some(wr) = (unsafe { table_fn::<EtblT304WriteFn>(&QMD_T304, 3) }) else {
        return -1;
    };
    let prev = ffi::etbl_set_in_alloc(true);
    let mut err = unsafe {
        wr(
            ctx,
            pb,
            qmd_va.wrapping_add(saved.prog_off as u64),
            orig_prog.as_ptr().cast(),
            8,
            0,
        )
    };
    if err == 0 {
        err = unsafe {
            wr(
                ctx,
                pb,
                qmd_va.wrapping_add(saved.rel_off as u64),
                orig_rel.as_ptr().cast(),
                8,
                0,
            )
        };
    }
    if err == 0 && saved.ctrl_off != 0 {
        err = unsafe {
            wr(
                ctx,
                pb,
                qmd_va.wrapping_add(saved.ctrl_off as u64),
                addr_of!(saved.orig_ctrl).cast(),
                4,
                0,
            )
        };
    }
    let _ = ffi::etbl_set_in_alloc(prev);
    err
}

unsafe fn disarm_if_patched(
    ring: &QmdRingState,
    ctx: *mut c_void,
    pb: *mut *mut c_void,
    qmd_cpu: *mut u8,
    qmd_va: u64,
    in_place_only: bool,
) {
    if ring.live.load(Ordering::Acquire) == 0 {
        return;
    }
    let Some(saved) = (unsafe { orig_claim_disarm(ring, qmd_cpu.cast_const()) }) else {
        return;
    };
    let orig_prog: [u32; 2] = [saved.orig_plo, saved.orig_phi];
    let orig_rel: [u32; 2] = [saved.orig_rlo, saved.orig_rhi];
    let err = if in_place_only {
        0
    } else {
        unsafe { t304_write_disarm(ctx, pb, qmd_va, &saved, &orig_prog, &orig_rel) }
    };
    if err == 0 {
        unsafe {
            qmd_cpu
                .add(saved.prog_off as usize)
                .cast::<[u32; 2]>()
                .write_unaligned(orig_prog);
            qmd_cpu
                .add(saved.rel_off as usize)
                .cast::<[u32; 2]>()
                .write_unaligned(orig_rel);
            if saved.ctrl_off != 0 {
                qmd_cpu
                    .add(saved.ctrl_off as usize)
                    .cast::<u32>()
                    .write_unaligned(saved.orig_ctrl);
            }
        }
    }
    lock_orig(ring);
    let table = unsafe { *ring.orig.get() };
    if !table.is_null() {
        if let (Some(idx), _) = unsafe { find_orig_slot(table, qmd_cpu.cast_const()) } {
            let entry_ptr = unsafe { table.add(idx) };
            let mut cur = unsafe { *entry_ptr };
            cur.busy = false;
            if hw_stamp::qmd_disarm_can_clear(cur.active, saved.seq, cur.seq, err) {
                cur.active = false;
                ring.live.fetch_sub(1, Ordering::Release);
                QMD_PATCHED_LIVE.fetch_sub(1, Ordering::Release);
            }
            unsafe { *entry_ptr = cur };
        }
    }
    unlock_orig(ring);
    if err == 0 {
        QMD_CACHE_GEN.fetch_add(1, Ordering::Release);
    }
}

unsafe fn lookup_or_fill_cache(
    ev: &KernelEvent,
    nc: &mut QmdNodeCache,
    has_table: bool,
) -> Option<bool> {
    let qmd_cpu = ev.qmd_cpu.cast_const();
    let func = ev.fn_va as *const c_void;
    let cb0 = unsafe {
        qmd_cpu
            .add(ev.offsets[0] as usize)
            .cast::<u64>()
            .read_unaligned()
    };
    let grid_raw = unsafe {
        qmd_cpu
            .add(ev.offsets[1] as usize)
            .cast::<[u32; 3]>()
            .read_unaligned()
    };
    let block_raw = unsafe {
        qmd_cpu
            .add(ev.offsets[2] as usize)
            .cast::<[u32; 2]>()
            .read_unaligned()
    };
    let gen = QMD_CACHE_GEN.load(Ordering::Acquire);
    let hit = has_table
        && nc.qmd_cpu == qmd_cpu
        && nc.generation == gen
        && nc.func == func
        && nc.ver == ev.ver
        && nc.tramp_va == ev.tramp_va
        && nc.cb0 == cb0
        && nc.tpl.kind == ev.kkind
        && nc.tpl.context == ev.ctx_uid
        && nc.tpl.device == ev.dev
        && nc.grid == grid_raw
        && nc.block == block_raw;
    if hit {
        return Some(true);
    }
    let va = hw_stamp::qmd_cb0_va(ev.ver, cb0 as u32, (cb0 >> 32) as u32)?;
    let ts_off = hw_stamp::qmd::qmd_cb0_ts_offset(ev.ver)?;
    let pc_off = hw_stamp::qmd::qmd_cb0_pc_offset(ev.ver)?;
    if va == 0 || ts_off == 0 || pc_off == 0 {
        return None;
    }
    let mut shared: u32 = 0;
    let prev = ffi::etbl_set_in_alloc(true);
    let name = unsafe { ffi::qmd_kernel_info(func.cast_mut(), &mut shared) };
    let _ = ffi::etbl_set_in_alloc(prev);

    let legacy = hw_stamp::qmd_is_legacy(ev.ver);
    let (gx, gy, gz, bx, by, bz) = hw_stamp::qmd_extract_dims(
        legacy,
        grid_raw[0],
        grid_raw[1],
        grid_raw[2],
        block_raw[0],
        block_raw[1],
    );
    let (grid, block) = hw_stamp::qmd_clamp_dims([gx, gy, gz], [bx, by, bz]);
    *nc = QmdNodeCache::zeroed();
    nc.qmd_cpu = qmd_cpu;
    nc.func = func;
    nc.generation = gen;
    nc.tramp_va = ev.tramp_va;
    nc.cb0 = cb0;
    nc.ts_ptr = va.wrapping_add(ts_off);
    nc.pc_ptr = va.wrapping_add(pc_off);
    nc.grid = grid_raw;
    nc.block = block_raw;
    nc.ver = ev.ver;
    nc.prog_off = ev.offsets[3];
    nc.rel_off = ev.offsets[4];
    nc.ctrl_off = ev.offsets[5];
    nc.tpl.kind = ev.kkind;
    nc.tpl.device = ev.dev;
    nc.tpl.context = ev.ctx_uid;
    nc.tpl.name = name as usize;
    nc.tpl.detail = shared;
    nc.tpl.grid = grid;
    nc.tpl.block = block;
    Some(false)
}

unsafe fn t304_write_patch(ev: &KernelEvent, nc: &QmdNodeCache, pw: &QmdPatchWords) -> c_int {
    let Some(wr) = (unsafe { table_fn::<EtblT304WriteFn>(&QMD_T304, 3) }) else {
        return -1;
    };
    let prev = ffi::etbl_set_in_alloc(true);
    let mut err = unsafe { wr(ev.ctx, ev.pb, nc.ts_ptr, addr_of!(pw.begin).cast(), 8, 0) };
    if err == 0 && pw.write_pc {
        err = unsafe { wr(ev.ctx, ev.pb, nc.pc_ptr, addr_of!(pw.orig_pc).cast(), 8, 0) };
    }
    // Publish the new PC last. Failed writes must not poison the CPU image.
    if !ev.in_place_only {
        if err == 0 {
            err = unsafe {
                wr(
                    ev.ctx,
                    ev.pb,
                    ev.qmd_va.wrapping_add(nc.rel_off as u64),
                    pw.rel_words.as_ptr().cast(),
                    8,
                    0,
                )
            };
        }
        if err == 0 && pw.ctrl_dirty {
            err = unsafe {
                wr(
                    ev.ctx,
                    ev.pb,
                    ev.qmd_va.wrapping_add(nc.ctrl_off as u64),
                    addr_of!(pw.ctrl_val).cast(),
                    4,
                    0,
                )
            };
        }
        if err == 0 && pw.prog_dirty {
            err = unsafe {
                wr(
                    ev.ctx,
                    ev.pb,
                    ev.qmd_va.wrapping_add(nc.prog_off as u64),
                    pw.prog_words.as_ptr().cast(),
                    8,
                    0,
                )
            };
        }
    }
    let _ = ffi::etbl_set_in_alloc(prev);
    err
}

unsafe fn abort_slot(ring: &QmdRingState, ev: &KernelEvent, slot: u32, was_active: bool) {
    unsafe {
        ffi::qmd_commit_slot(ev.ridx, slot, null(), HW_ST_ABORT);
        orig_end_patch(ring, ev.qmd_cpu.cast_const(), false, was_active);
    }
}

unsafe fn patch_and_write(
    ring: &QmdRingState,
    ev: &KernelEvent,
    hit: bool,
    nc: &mut QmdNodeCache,
) -> Option<u32> {
    let (_, phi_pre, rlo_pre, rhi_pre, ctrl_pre) = unsafe {
        read_qmd_words(
            ev.qmd_cpu.cast_const(),
            nc.prog_off,
            nc.rel_off,
            nc.ctrl_off,
        )
    };
    let ring_bytes = (HW_RING_CAP as u64) * hw_stamp::HW_SLOT_BYTES;
    if !hw_stamp::qmd_can_patch_rel0(ev.ver, ev.gpu_va, ring_bytes, rlo_pre, rhi_pre, ctrl_pre) {
        return None;
    }
    if !hit || (phi_pre != nc.p_hi && phi_pre != nc.source_hi) {
        let Some((p_lo, p_hi)) = hw_stamp::qmd_patch_prog(ev.ver, ev.tramp_va, phi_pre) else {
            nc.qmd_cpu = null();
            return None;
        };
        nc.p_lo = p_lo;
        nc.p_hi = p_hi;
        nc.source_hi = phi_pre;
    }
    let bp = unsafe { orig_begin_patch(ring, ev, nc)? };
    let prog_dirty = bp.plo != nc.p_lo || bp.phi != nc.p_hi;
    let orig_pc = if prog_dirty {
        hw_stamp::qmd::qmd_decode_prog(ev.ver, bp.plo, bp.phi).unwrap_or(0)
    } else {
        0
    };
    let mut slot: u32 = 0;
    if unsafe { ffi::qmd_reserve_slot(ev.ridx, &mut slot) } != 0 {
        unsafe { orig_end_patch(ring, ev.qmd_cpu.cast_const(), false, bp.was_active) };
        return None;
    }
    let Some((begin, rel_lo, rel_hi, ctrl_val)) =
        hw_stamp::qmd_prepare_slot(ev.ver, ev.gpu_va, slot as usize, bp.rhi, bp.ctrl)
    else {
        unsafe { abort_slot(ring, ev, slot, bp.was_active) };
        return None;
    };
    let pw = QmdPatchWords {
        begin,
        orig_pc,
        write_pc: prog_dirty && orig_pc != 0 && orig_pc != ev.tramp_va,
        rel_words: [rel_lo, rel_hi],
        prog_words: [nc.p_lo, nc.p_hi],
        ctrl_val,
        ctrl_dirty: nc.ctrl_off != 0 && bp.ctrl != ctrl_val,
        prog_dirty,
    };
    if unsafe { t304_write_patch(ev, nc, &pw) } != 0 {
        unsafe { abort_slot(ring, ev, slot, bp.was_active) };
        return None;
    }
    unsafe {
        ev.qmd_cpu
            .add(nc.rel_off as usize)
            .cast::<[u32; 2]>()
            .write_unaligned(pw.rel_words);
        if pw.ctrl_dirty {
            ev.qmd_cpu
                .add(nc.ctrl_off as usize)
                .cast::<u32>()
                .write_unaligned(pw.ctrl_val);
        }
        if pw.prog_dirty {
            ev.qmd_cpu
                .add(nc.prog_off as usize)
                .cast::<[u32; 2]>()
                .write_unaligned(pw.prog_words);
        }
        orig_end_patch(ring, ev.qmd_cpu.cast_const(), true, bp.was_active);
    }
    Some(slot)
}

unsafe fn finish_work(ev: &KernelEvent, slot: u32, args: &QmdTlsArgs, nc: &mut QmdNodeCache) {
    let cid = if args.depth != 0 {
        args.corr_id
    } else {
        ffi::qmd_next_corr_id()
    };
    let ordinal = if args.in_graph_qmd {
        let next = unsafe { (*args.g_node_seq).wrapping_add(1) };
        unsafe { *args.g_node_seq = next };
        next
    } else {
        0
    };
    unsafe { ffi::qmd_match_graph_node(&mut nc.tpl, ev.fn_va, ordinal, &mut nc.node_match) };
    let mut work = nc.tpl;
    work.id = cid;
    if work.stream == 0 {
        work.stream = if args.in_graph_qmd {
            args.g_launch_stream
        } else {
            ffi::uid(ev.strm)
        };
    }
    if work.graph == 0 && args.in_graph_qmd {
        work.graph = args.g_launch_graph;
    }
    if work.node == 0 {
        work.node = ordinal as u64;
    }
    unsafe { ffi::qmd_commit_slot(ev.ridx, slot, &work, HW_ST_QMD) };
}

pub(crate) fn qmd_configure_tables(
    cbl: *const *const c_void,
    mod_tbl: *const *const c_void,
    t304: *const *const c_void,
) {
    QMD_CBL.store(cbl.cast_mut(), Ordering::Release);
    QMD_MOD.store(mod_tbl.cast_mut(), Ordering::Release);
    QMD_T304.store(t304.cast_mut(), Ordering::Release);
    QMD_READY.store(true, Ordering::Release);
}

pub(crate) fn qmd_set_ready(ready: bool) {
    QMD_READY.store(ready, Ordering::Release);
}

pub(crate) fn qmd_is_ready() -> bool {
    QMD_READY.load(Ordering::Acquire)
}

pub(crate) fn qmd_patched_live_count() -> u32 {
    QMD_PATCHED_LIVE.load(Ordering::Acquire)
}

pub(crate) fn qmd_bump_cache_gen() {
    QMD_CACHE_GEN.fetch_add(1, Ordering::Release);
}

pub(crate) fn qmd_has_tramp(ridx: c_int) -> bool {
    let Some(ring) = ring_slot(ridx) else {
        return false;
    };
    ring.tramp_va.load(Ordering::Acquire) != 0
}

pub(crate) unsafe fn qmd_reset_cache(cache: *mut c_void) {
    if !cache.is_null() {
        let bytes = QMD_NODE_CACHE_CAP * size_of::<QmdNodeCache>();
        unsafe { core::ptr::write_bytes(cache.cast::<u8>(), 0, bytes) };
    }
}

pub(crate) unsafe fn qmd_init_ring(ridx: c_int, ctx: *mut c_void, dev: c_int, gpu_va: u64) {
    let Some(ring) = ring_slot(ridx) else { return };
    ring.tramp_va.store(0, Ordering::Release);
    ring.tramp_mod.store(null_mut(), Ordering::Release);
    ring.tramp_tried.store(false, Ordering::Release);
    ring.live.store(0, Ordering::Release);
    if !QMD_READY.load(Ordering::Acquire)
        || ctx.is_null()
        || ring.tramp_tried.swap(true, Ordering::AcqRel)
    {
        return;
    }
    let Some(dev_attr) = (unsafe {
        crate::fn_from_ptr::<DevAttrFn>(ffi::load_driver_sym(
            &DEV_ATTR_CACHE,
            c"cuDeviceGetAttribute",
        ))
    }) else {
        return;
    };
    let (mut major, mut minor): (c_int, c_int) = (0, 0);
    if unsafe { dev_attr(&mut major, 75, dev) != 0 || dev_attr(&mut minor, 76, dev) != 0 } {
        return;
    }
    let arch = hw_stamp::qmd::qmd_trampoline_arch(major as u32, minor as u32);
    let ring_bytes = (HW_RING_CAP as u64) * hw_stamp::HW_SLOT_BYTES;
    if !hw_stamp::qmd_ring_va_valid(arch, gpu_va, ring_bytes) {
        return;
    }
    let Some(cbl72) = (unsafe { table_fn::<EtblCbl72Fn>(&QMD_CBL, 72) }) else {
        return;
    };
    if unsafe { cbl72(ctx, 1) } != 0 {
        return;
    }
    let Some(cubin) = build_cubin(arch) else {
        return;
    };
    let (Some(mod_load), Some(mod_get_fn), Some(mod_code_va)) = (unsafe {
        (
            table_fn::<EtblModLoadFn>(&QMD_MOD, 28),
            table_fn::<EtblModGetFuncFn>(&QMD_MOD, 6),
            table_fn::<EtblModGetCodeVaFn>(&QMD_MOD, 39),
        )
    }) else {
        return;
    };
    let (mut module, mut func, mut va): (*mut c_void, *mut c_void, u64) =
        (null_mut(), null_mut(), 0);
    if unsafe {
        mod_load(ctx, &mut module, cubin.as_ptr().cast(), 0, 0, 0) == 0
            && mod_get_fn(ctx, module, c"rupti_start_stamp".as_ptr(), &mut func) == 0
            && mod_code_va(func, &mut va) == 0
    } && hw_stamp::qmd_tramp_va_valid(arch, va)
    {
        ring.tramp_mod.store(module, Ordering::Release);
        ring.tramp_va.store(va, Ordering::Release);
    }
}

pub(crate) unsafe fn qmd_teardown_ring(ridx: c_int) -> *mut c_void {
    let Some(ring) = ring_slot(ridx) else {
        return null_mut();
    };
    let live = ring.live.swap(0, Ordering::AcqRel);
    if live != 0 {
        QMD_PATCHED_LIVE.fetch_sub(live, Ordering::Release);
    }
    QMD_CACHE_GEN.fetch_add(1, Ordering::Release);
    ring.tramp_va.store(0, Ordering::Release);
    let tmod = ring.tramp_mod.swap(null_mut(), Ordering::AcqRel);
    ring.tramp_tried.store(false, Ordering::Release);
    lock_orig(ring);
    let qo = unsafe { *ring.orig.get() };
    unsafe { *ring.orig.get() = null_mut() };
    unlock_orig(ring);
    if !qo.is_null() {
        unsafe { ffi::munmap_anon(qo.cast(), QMD_ORIG_CAP * size_of::<QmdOrig>()) };
    }
    tmod
}

fn resolve_kernel_kind(args: &QmdTlsArgs, ridx: c_int, ctx: *mut c_void) -> u32 {
    if args.in_graph_qmd && args.g_qmd_ring == ridx {
        return args.g_qmd_kind;
    }
    let mask = ffi::qmd_fast_mask(ctx);
    if (mask & ACTIVITY_BIT_10) != 0 {
        10
    } else if (mask & ACTIVITY_BIT_3) != 0 {
        3
    } else {
        0
    }
}

pub(crate) unsafe fn qmd_on_graph_kernel(w: *const u64, args_ptr: *mut QmdTlsArgs) {
    if w.is_null() || args_ptr.is_null() || !QMD_READY.load(Ordering::Acquire) {
        return;
    }
    let args = unsafe { &*args_ptr };
    let strm = unsafe { *w.add(8) as *mut c_void };
    if args.in_graph_replay || (!args.in_graph_qmd && ffi::qmd_stream_capturing(strm)) {
        return;
    }
    let ctx = unsafe { *w.add(1) as *mut c_void };
    let fn_va = unsafe { *w.add(3) };
    let qmd_cpu = unsafe { *w.add(4) as *mut u8 };
    let qmd_va = unsafe { *w.add(5) };
    let ver = unsafe { (*w.add(6) & 0xffff) as u16 };
    let pb = unsafe { *w.add(7) as *mut *mut c_void };
    if ctx.is_null()
        || qmd_cpu.is_null()
        || qmd_va == 0
        || !unsafe { ffi::qmd_valid_pb(pb) }
        || strm.is_null()
    {
        return;
    }
    let raw = w.cast::<u8>();
    let in_place_only = unsafe { *raw.add(0x32) != 0 && *raw.add(0x33) != 0 };
    let ridx = ffi::qmd_acquire_ring(ctx);
    let Some(ring) = ring_slot(ridx) else { return };
    let kkind = resolve_kernel_kind(args, ridx, ctx);
    if kkind == 0 {
        unsafe { disarm_if_patched(ring, ctx, pb, qmd_cpu, qmd_va, in_place_only) };
        ffi::qmd_release_ring(ridx);
        return;
    }
    let tramp_va = ring.tramp_va.load(Ordering::Acquire);
    let Some(offsets) = hw_stamp::qmd_layout_offsets(ver) else {
        ffi::qmd_release_ring(ridx);
        return;
    };
    if tramp_va == 0 {
        ffi::qmd_release_ring(ridx);
        return;
    }
    let (mut gpu_va, mut dev, mut ctx_uid): (u64, c_int, u32) = (0, 0, 0);
    unsafe { ffi::qmd_ring_info(ridx, &mut gpu_va, &mut dev, &mut ctx_uid) };

    let ev = KernelEvent {
        ridx,
        gpu_va,
        dev: dev as u32,
        ctx_uid,
        ctx,
        pb,
        strm,
        fn_va,
        qmd_cpu,
        qmd_va,
        ver,
        tramp_va,
        kkind,
        in_place_only,
        offsets,
    };
    let table = unsafe { get_cache(args.qmd_cache) };
    let mut local = QmdNodeCache::zeroed();
    let (has_table, nc) = if table.is_null() {
        (false, &mut local)
    } else {
        let idx = hw_stamp::qmd_hash_slot(qmd_cpu as usize, 17, QMD_NODE_CACHE_CAP - 1);
        (true, unsafe { &mut *table.add(idx) })
    };
    let Some(hit) = (unsafe { lookup_or_fill_cache(&ev, nc, has_table) }) else {
        ffi::qmd_release_ring(ridx);
        return;
    };
    if let Some(slot) = unsafe { patch_and_write(ring, &ev, hit, nc) } {
        unsafe { finish_work(&ev, slot, args, nc) };
    }
    ffi::qmd_release_ring(ridx);
}
