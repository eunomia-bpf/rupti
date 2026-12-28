//! Public CUPTI identifier queries and OpenRM/CUDA chip-name resolution.

use crate::cbid_names::{build_offsets, cstr_at};
use crate::common::{valid, SavedErrno};
use crate::{ffi, fn_from_ptr};
use core::ffi::{c_char, c_int, c_ulong, c_void};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicPtr, AtomicU32, Ordering};
use rupti::activity::{chip_id_from_cc, chip_id_from_rm};
use rupti::cupti_ops::{
    chip_name_index, chip_query_valid, metadata_handle_status, stream_id_route, CHIP_NAME_COUNT,
};
use rupti::rm_proto::{command, Alloc, RM_CONTROL};

const RM_ALLOC: c_ulong = 0xc020_462b;
const RM_FREE: c_ulong = 0xc010_4629;
const F_GETFD: c_int = 1;
const FD_CLOEXEC: c_int = 1;
const S_IFMT: u32 = 0o170000;
const S_IFCHR: u32 = 0o020000;

#[cfg(target_arch = "x86_64")]
#[repr(C)]
struct LinuxStat {
    st_dev: u64,
    st_ino: u64,
    st_nlink: u64,
    st_mode: u32,
    st_uid: u32,
    st_gid: u32,
    _pad0: u32,
    st_rdev: u64,
    _tail: [u64; 12],
}

#[cfg(target_arch = "aarch64")]
#[repr(C)]
struct LinuxStat {
    st_dev: u64,
    st_ino: u64,
    st_mode: u32,
    st_nlink: u32,
    st_uid: u32,
    st_gid: u32,
    st_rdev: u64,
    _tail: [u64; 11],
}

#[cfg(target_arch = "x86_64")]
const _: () = assert!(
    core::mem::size_of::<LinuxStat>() == 144
        && core::mem::offset_of!(LinuxStat, st_mode) == 24
        && core::mem::offset_of!(LinuxStat, st_rdev) == 40
);

#[cfg(target_arch = "aarch64")]
const _: () = assert!(
    core::mem::size_of::<LinuxStat>() == 128
        && core::mem::offset_of!(LinuxStat, st_mode) == 16
        && core::mem::offset_of!(LinuxStat, st_rdev) == 32
);

#[repr(C)]
pub struct ChipParams {
    size: usize,
    reserved: *mut c_void,
    index: usize,
    name: *const c_char,
}

#[repr(C)]
struct PciInfo {
    id: u32,
    domain: u32,
    bus: u16,
    slot: u16,
}

const CHIP_BYTES: &[u8] = concat!(
    "\0GP100\0GP102\0GP104\0GP106\0GP107\0GP108\0GV100\0GV11B\0TU102\0TU104\0TU106\0",
    "TU116\0TU117\0GA100\0GA102\0GA103\0GA104\0GA106\0GA107\0GA10B\0GH100\0AD102\0",
    "AD103\0AD104\0AD106\0AD107\0GB100\0GB102\0GB110\0GB112\0GB202\0GB203\0GB205\0",
    "GB206\0GB207\0GB10\0GB20C\0GB10C\0GP10B\0",
)
.as_bytes();
static CHIP_OFFSETS: [u16; CHIP_NAME_COUNT] = build_offsets(CHIP_BYTES);

static CHIPS: [AtomicU32; 256] = [const { AtomicU32::new(0) }; 256];
static PUSH_FN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static POP_FN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static DEV_FN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
static ATTR_FN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

extern "C" {
    fn stat(path: *const c_char, buf: *mut LinuxStat) -> c_int;
    fn fstat(fd: c_int, buf: *mut LinuxStat) -> c_int;
    fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
    fn ioctl(fd: c_int, req: c_ulong, ...) -> c_int;
}

type PushFn = unsafe extern "C" fn(*mut c_void) -> c_int;
type PopFn = unsafe extern "C" fn(*mut *mut c_void) -> c_int;
type GetDevFn = unsafe extern "C" fn(*mut c_int) -> c_int;
type GetAttrFn = unsafe extern "C" fn(*mut c_int, c_int, c_int) -> c_int;

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_device_id(context: *mut c_void, out: *mut u32) -> c_int {
    if ffi::in_fork_child() || !valid(out, 1) {
        return 1;
    }
    if (!context.is_null() && unsafe { ffi::context_device(context, out) })
        || unsafe { ffi::query_current_device(context, out) }
    {
        return 0;
    }
    if context.is_null() || ffi::inside_or_resolve() {
        return 3;
    }
    let syms: (Option<PushFn>, Option<PopFn>, Option<GetDevFn>) = unsafe {
        (
            fn_from_ptr(ffi::load_driver_sym(&PUSH_FN, c"cuCtxPushCurrent_v2")),
            fn_from_ptr(ffi::load_driver_sym(&POP_FN, c"cuCtxPopCurrent_v2")),
            fn_from_ptr(ffi::load_driver_sym(&DEV_FN, c"cuCtxGetDevice")),
        )
    };
    let (Some(push), Some(pop), Some(get)) = syms else {
        return 3;
    };
    if !ffi::begin() {
        return 3;
    }
    let mut rc = 3;
    if unsafe { push(context) } == 0 {
        let (mut prev, mut ord) = (null_mut(), 0 as c_int);
        let status = unsafe { get(&mut ord) };
        let popped = unsafe { pop(&mut prev) };
        if popped == 0 && status == 0 && ord >= 0 {
            unsafe { *out = ord as u32 };
            ffi::remember_context(context, ord as u32);
            rc = 0;
        }
        ffi::clear_cached_ctx();
    }
    unsafe { ffi::finish() };
    rc
}

fn stream_id_inputs(
    context: *mut c_void,
    stream: *mut c_void,
    thread_default: u8,
    saddr: u64,
) -> (bool, u32, u32, u32) {
    let is_def = saddr > 2 && ffi::etbl_is_default_stream(context, stream);
    let per_thread = saddr == 2 || (saddr == 0 && thread_default == 1);
    let ctx_def = if !per_thread && !context.is_null() && (saddr <= 1 || is_def) {
        ffi::ctx_default_stream_id(context)
    } else {
        0
    };
    let tid = if saddr == 2 || (saddr == 0 && thread_default == 1) {
        ffi::gettid()
    } else {
        0
    };
    let suid = if saddr > 2 && !is_def {
        ffi::uid(stream)
    } else {
        0
    };
    (is_def, ctx_def, tid, suid)
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_stream_id_ex(
    context: *mut c_void,
    stream: *mut c_void,
    thread_default: u8,
    out: *mut u32,
) -> c_int {
    let invalid_out = !valid(out, 1);
    let in_fork = ffi::in_fork_child();
    let saddr = stream as usize as u64;
    let (is_def, ctx_def, tid, suid) = if in_fork || invalid_out || thread_default > 1 {
        (false, 0, 0, 0)
    } else {
        stream_id_inputs(context, stream, thread_default, saddr)
    };
    let (rc, val) = stream_id_route(
        in_fork,
        invalid_out,
        thread_default,
        saddr,
        is_def,
        !context.is_null(),
        ctx_def,
        tid,
        suid,
    );
    if rc == 0 {
        unsafe { *out = val };
    }
    rc
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_stream_id(
    context: *mut c_void,
    stream: *mut c_void,
    out: *mut u32,
) -> c_int {
    unsafe { rs_cupti_get_stream_id_ex(context, stream, 0, out) }
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_graph_id(graph: *mut c_void, out: *mut u32) -> c_int {
    let in_fork = ffi::in_fork_child();
    let invalid_out = !valid(out, 1);
    let id = if in_fork || graph.is_null() || invalid_out {
        0
    } else {
        ffi::uid(graph)
    };
    let rc = metadata_handle_status(in_fork, graph.is_null(), invalid_out, id);
    if rc == 0 {
        unsafe { *out = id };
    }
    rc
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_graph_exec_id(exec: *mut c_void, out: *mut u32) -> c_int {
    unsafe { rs_cupti_get_graph_id(exec, out) }
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_graph_node_id(node: *mut c_void, out: *mut u64) -> c_int {
    if ffi::in_fork_child() || node.is_null() || !valid(out, 1) {
        return 1;
    }
    unsafe { *out = node as usize as u64 };
    0
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_timestamp(out: *mut u64) -> c_int {
    if ffi::in_fork_child() || !valid(out, 1) {
        return 1;
    }
    unsafe { *out = ffi::timestamp() };
    0
}

fn rm_control(fd: c_int, client: u32, object: u32, cmd: u32, data: *mut c_void, size: u32) -> bool {
    let mut ctl = command(client, object, cmd, data as usize as u64, size);
    unsafe { ioctl(fd, RM_CONTROL as c_ulong, &mut ctl) == 0 && ctl.status == 0 }
}

fn rm_alloc(
    fd: c_int,
    client: u32,
    parent: u32,
    object: u32,
    class: u32,
    data: *mut c_void,
    len: u32,
) -> u32 {
    let mut req = Alloc {
        client,
        parent,
        object,
        class,
        params: data as usize as u64,
        len,
        status: u32::MAX,
    };
    if unsafe { ioctl(fd, RM_ALLOC, &mut req) == 0 && req.status == 0 } {
        req.object
    } else {
        0
    }
}

fn load_dev_attr() -> Option<GetAttrFn> {
    unsafe { fn_from_ptr(ffi::load_driver_sym(&ATTR_FN, c"cuDeviceGetAttribute")) }
}

pub(crate) fn sysclk_khz(ordinal: u32) -> u32 {
    const CU_DEVICE_ATTRIBUTE_CLOCK_RATE: c_int = 13;
    if let Some(get) = load_dev_attr() {
        let mut khz = 0;
        if unsafe { get(&mut khz, CU_DEVICE_ATTRIBUTE_CLOCK_RATE, ordinal as c_int) } == 0
            && khz > 0
        {
            return khz as u32;
        }
    }
    1_000_000
}

fn rm_query_device_arch(fd: c_int, client: u32, info: &[u32; 8]) -> u32 {
    let mut dev = [0u32; 14];
    dev[0] = info[2];
    let parent = rm_alloc(
        fd,
        client,
        client,
        0x1000_0001,
        0x80,
        dev.as_mut_ptr().cast(),
        56,
    );
    if parent == 0 {
        return 0;
    }
    let mut sub_arg = info[3];
    let sub = rm_alloc(
        fd,
        client,
        parent,
        0x1000_0002,
        0x2080,
        (&raw mut sub_arg).cast(),
        4,
    );
    let mut arch = [0u32; 4];
    if sub != 0 && rm_control(fd, client, sub, 0x2080_1701, arch.as_mut_ptr().cast(), 16) {
        chip_id_from_rm(arch[0], arch[1])
    } else {
        0
    }
}

fn rm_chip(fd: c_int, client: u32, ordinal: c_int) -> u32 {
    let Some(get) = load_dev_attr() else {
        return 0;
    };
    let (mut dom, mut bus, mut slot) = (0, 0, 0);
    if unsafe {
        get(&mut dom, 50, ordinal) != 0
            || get(&mut bus, 33, ordinal) != 0
            || get(&mut slot, 34, ordinal) != 0
    } {
        return 0;
    }
    let mut ids = [0u32; 32];
    if client == 0 || !rm_control(fd, client, client, 0x201, ids.as_mut_ptr().cast(), 128) {
        return 0;
    }
    for id in ids {
        if id == u32::MAX {
            continue;
        }
        let mut pci = PciInfo {
            id,
            domain: 0,
            bus: 0,
            slot: 0,
        };
        let ok = rm_control(fd, client, client, 0x21b, (&raw mut pci).cast(), 12);
        if !ok
            || pci.domain != dom as u32
            || c_int::from(pci.bus) != bus
            || c_int::from(pci.slot) != slot
        {
            continue;
        }
        let mut info = [0u32; 8];
        info[0] = id;
        if rm_control(fd, client, client, 0x205, info.as_mut_ptr().cast(), 32) {
            return rm_query_device_arch(fd, client, &info);
        }
    }
    0
}

fn probe_nvidiactl_chip(ctl_rdev: u64, index: c_int) -> u32 {
    for fd in 3..4096 {
        let mut st = core::mem::MaybeUninit::<LinuxStat>::zeroed();
        let st = match unsafe { fstat(fd, st.as_mut_ptr()) } {
            0 => unsafe { st.assume_init() },
            _ => continue,
        };
        if (st.st_mode & S_IFMT) != S_IFCHR || st.st_rdev != ctl_rdev {
            continue;
        }
        let fl = unsafe { fcntl(fd, F_GETFD) };
        if fl < 0 || (fl & FD_CLOEXEC) == 0 {
            continue;
        }
        let mut root = 0u32;
        let mut client = rm_alloc(fd, 0, 0, 0, 0x41, (&raw mut root).cast(), 4);
        if client == 0 {
            client = rm_alloc(fd, 0, 0, 0, 0x41, null_mut(), 0);
        }
        if client == 0 {
            continue;
        }
        let chip = rm_chip(fd, client, index);
        let mut release = [client, 0, client, u32::MAX];
        let _ = unsafe { ioctl(fd, RM_FREE, release.as_mut_ptr()) };
        if chip != 0 {
            return chip;
        }
        break;
    }
    0
}

fn query_chip(index: usize) -> u32 {
    let mut ctl = core::mem::MaybeUninit::<LinuxStat>::zeroed();
    if unsafe { stat(c"/dev/nvidiactl".as_ptr(), ctl.as_mut_ptr()) } == 0 {
        let ctl = unsafe { ctl.assume_init() };
        if (ctl.st_mode & S_IFMT) == S_IFCHR {
            let chip = probe_nvidiactl_chip(ctl.st_rdev, index as c_int);
            if chip != 0 {
                return chip;
            }
        }
    }
    let Some(get) = load_dev_attr() else {
        return 0;
    };
    let (mut major, mut minor) = (0, 0);
    if unsafe {
        get(&mut major, 75, index as c_int) == 0 && get(&mut minor, 76, index as c_int) == 0
    } {
        chip_id_from_cc(major as u32, minor as u32)
    } else {
        0
    }
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_device_get_chip_name(params: *mut ChipParams) -> c_int {
    let in_fork = ffi::in_fork_child();
    let invalid_ptr = !valid(params, 1);
    let min_size = core::mem::size_of::<ChipParams>();
    let size = if in_fork || invalid_ptr {
        0
    } else {
        unsafe { (*params).size }
    };
    let (reserved, index) = if in_fork || invalid_ptr || size < min_size {
        (0, 0)
    } else {
        unsafe { ((*params).reserved as usize as u64, (*params).index) }
    };
    let rc = chip_query_valid(in_fork, invalid_ptr, size, min_size, reserved, index);
    if rc != 0 {
        return rc;
    }
    let Some(cache) = CHIPS.get(index) else {
        return 1;
    };
    let mut id = cache.load(Ordering::Relaxed);
    if id == 0 {
        let _errno = SavedErrno::new();
        id = query_chip(index);
        if chip_name_index(id).is_none() {
            return 27;
        }
        cache.store(id, Ordering::Relaxed);
    }
    let Some(slot) = chip_name_index(id) else {
        return 27;
    };
    let name = cstr_at(CHIP_BYTES, &CHIP_OFFSETS, slot);
    if name.is_null() {
        return 27;
    }
    unsafe { (*params).name = name };
    0
}

export_cupti!(cuptiGetDeviceId => rs_cupti_get_device_id);
export_cupti!(cuptiGetStreamIdEx => rs_cupti_get_stream_id_ex);
export_cupti!(cuptiGetStreamId => rs_cupti_get_stream_id);
export_cupti!(cuptiGetGraphId => rs_cupti_get_graph_id);
export_cupti!(cuptiGetGraphExecId => rs_cupti_get_graph_exec_id);
export_cupti!(cuptiGetGraphNodeId => rs_cupti_get_graph_node_id);
export_cupti!(cuptiGetTimestamp => rs_cupti_get_timestamp);
export_cupti!(cuptiDeviceGetChipName => rs_cupti_device_get_chip_name);
