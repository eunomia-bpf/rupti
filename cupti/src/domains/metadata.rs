//! Public CUPTI identifier queries and OpenRM/CUDA chip-name resolution.

use crate::cbid_names::{build_offsets, cstr_at};
use crate::common::{__errno_location, valid, SavedErrno};
use crate::gpu::{self, F_DUPFD_CLOEXEC};
use crate::{ffi, fn_from_ptr};
use core::ffi::{c_char, c_int, c_ulong, c_void};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicPtr, AtomicU32, Ordering};
use rupti::activity::{chip_id_from_cc, chip_id_from_rm};
use rupti::counter_ops::{client_create_ops, client_subdevice_ops, GpuOs};
use rupti::cupti_ops::{
    chip_name_index, chip_query_valid, metadata_handle_status, stream_id_route, CHIP_NAME_COUNT,
};
use rupti::profiler_ops::RmIds;
use rupti::rm_proto::{command, status, Alloc, CardInfo, PciInfo, NV_ESC_CARD_INFO, RM_CONTROL};

const RM_ALLOC: c_ulong = 0xc020_462b;
const RM_FREE: c_ulong = 0xc010_4629;
#[cfg(target_arch = "x86_64")]
const OPENAT: c_ulong = 257;
#[cfg(target_arch = "aarch64")]
const OPENAT: c_ulong = 56;
#[repr(C)]
pub struct ChipParams {
    size: usize,
    reserved: *mut c_void,
    index: usize,
    name: *const c_char,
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
    fn fcntl(fd: c_int, cmd: c_int, ...) -> c_int;
    fn close(fd: c_int) -> c_int;
    #[cfg(not(test))]
    fn syscall(number: c_ulong, ...) -> isize;
    #[cfg(not(test))]
    fn ioctl(fd: c_int, req: c_ulong, ...) -> c_int;
}

#[cfg(test)]
#[path = "../../../tests/rust/chip_name.rs"]
mod tests;
#[cfg(not(test))]
use gpu::{fd_stat, minor_exists};
#[cfg(test)]
use tests::{fd_stat, ioctl, minor_exists, syscall};

type PushFn = unsafe extern "C" fn(*mut c_void) -> c_int;
type PopFn = unsafe extern "C" fn(*mut *mut c_void) -> c_int;
type GetDevFn = unsafe extern "C" fn(*mut c_int) -> c_int;
type GetAttrFn = unsafe extern "C" fn(*mut c_int, c_int, c_int) -> c_int;

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_device_id(context: *mut c_void, out: *mut u32) -> c_int {
    if ffi::in_fork_child() || !valid(out, 1) {
        return crate::state::set_last_error(1);
    }
    if (!context.is_null() && unsafe { ffi::context_device(context, out) })
        || unsafe { ffi::query_current_device(context, out) }
    {
        return 0;
    }
    if context.is_null() || ffi::inside_or_resolve() {
        return crate::state::set_last_error(3);
    }
    let syms: (Option<PushFn>, Option<PopFn>, Option<GetDevFn>) = unsafe {
        (
            fn_from_ptr(ffi::load_driver_sym(&PUSH_FN, c"cuCtxPushCurrent_v2")),
            fn_from_ptr(ffi::load_driver_sym(&POP_FN, c"cuCtxPopCurrent_v2")),
            fn_from_ptr(ffi::load_driver_sym(&DEV_FN, c"cuCtxGetDevice")),
        )
    };
    let (Some(push), Some(pop), Some(get)) = syms else {
        return crate::state::set_last_error(3);
    };
    if !ffi::begin() {
        return crate::state::set_last_error(3);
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
    crate::state::set_last_error(rc)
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
    crate::state::set_last_error(rc)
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
    crate::state::set_last_error(rc)
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_graph_exec_id(exec: *mut c_void, out: *mut u32) -> c_int {
    unsafe { rs_cupti_get_graph_id(exec, out) }
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_graph_node_id(node: *mut c_void, out: *mut u64) -> c_int {
    if ffi::in_fork_child() || node.is_null() || !valid(out, 1) {
        return crate::state::set_last_error(1);
    }
    unsafe { *out = node as usize as u64 };
    0
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_timestamp(out: *mut u64) -> c_int {
    if ffi::in_fork_child() || !valid(out, 1) {
        return crate::state::set_last_error(1);
    }
    unsafe { *out = ffi::timestamp() };
    0
}

fn rm_control<T>(id: RmIds, cmd: u32, data: &mut T) -> i32 {
    let mut ctl = command(
        id.client,
        id.object,
        cmd,
        data as *mut T as u64,
        size_of::<T>() as u32,
    );
    let rc = unsafe { ioctl(id.fd, RM_CONTROL as c_ulong, &mut ctl) };
    status(rc as i64, ctl.status)
}

fn rm_alloc(id: RmIds, class: u32, data: *mut c_void, len: u32) -> (i32, u32) {
    let mut req = Alloc {
        client: id.client,
        parent: id.parent,
        object: id.object,
        class,
        params: data as u64,
        len,
        status: u32::MAX,
    };
    let rc = unsafe { ioctl(id.fd, RM_ALLOC, &mut req) };
    (status(rc as i64, req.status), req.object)
}

fn load_dev_attr() -> Option<GetAttrFn> {
    unsafe { fn_from_ptr(ffi::load_driver_sym(&ATTR_FN, c"cuDeviceGetAttribute")) }
}

pub(crate) fn sysclk_khz(ordinal: u32) -> Option<u32> {
    const CU_DEVICE_ATTRIBUTE_CLOCK_RATE: c_int = 13;
    let get = load_dev_attr()?;
    let mut khz = 0;
    let rc = unsafe { get(&mut khz, CU_DEVICE_ATTRIBUTE_CLOCK_RATE, ordinal as c_int) };
    (rc == 0 && khz > 0).then_some(khz as u32)
}

// Own the control FD even when CUDA is active. Borrowing a descriptor found
// by scanning the process races with close/reuse, and fails before cuInit.
fn open_node(path: &[u8; 15]) -> i32 {
    // AT_FDCWD, O_RDWR | O_CLOEXEC. Return negative errno to the resolver.
    let fd = unsafe { syscall(OPENAT, -100, path.as_ptr(), 2 | 0x80000) } as i32;
    if fd < 0 {
        let e = unsafe { *__errno_location() };
        return if e > 0 { -e } else { -5 };
    }
    if fd < 3 {
        let dup = unsafe { fcntl(fd, F_DUPFD_CLOEXEC, 3) };
        let e = unsafe { *__errno_location() };
        unsafe { close(fd) };
        if dup < 0 {
            return if e > 0 { -e } else { -5 };
        }
        dup
    } else {
        fd
    }
}

struct ChipOs {
    pci: Option<(u32, u16, u16)>,
}

impl GpuOs for ChipOs {
    fn open_nvidiactl(&mut self) -> i32 {
        let fd = open_node(b"/dev/nvidiactl\0");
        if fd < 0 || matches!(gpu::fd_stat(fd), Ok((mode, _)) if mode & 0o170000 == 0o020000) {
            return fd;
        }
        self.close_fd(fd);
        -19
    }
    fn open_nvidia_minor(&mut self, path: &[u8; 15], minor: u32) -> i32 {
        gpu::open_nvidia_minor(self, open_node(path), minor, fd_stat)
    }
    fn nvidia_minor_exists(&mut self, path: &[u8; 15], minor: u32) -> i32 {
        minor_exists(path, minor)
    }
    fn cuda_visible_ordinal(&mut self, ordinal: u32, count: u32) -> (i32, u32) {
        let env = ffi::getenv_raw(c"CUDA_VISIBLE_DEVICES");
        unsafe { gpu::visible_ordinal(env, ordinal, count) }
    }
    fn cuda_pci_bus_order(&mut self) -> bool {
        let env = ffi::getenv_raw(c"CUDA_DEVICE_ORDER");
        unsafe { gpu::pci_bus_order(env) }
    }
    fn close_fd(&mut self, fd: i32) {
        unsafe { close(fd) };
    }
    fn rm_alloc_root(&mut self, fd: i32, with_params: bool) -> (i32, u32) {
        let mut arg = 0u32;
        let (p, len) = if with_params {
            ((&raw mut arg).cast(), 4)
        } else {
            (null_mut(), 0)
        };
        rm_alloc(
            RmIds {
                fd,
                client: 0,
                parent: 0,
                object: 0,
            },
            0x41,
            p,
            len,
        )
    }
    fn cuda_device_pci(&mut self, _: u32) -> (i32, u32, u16, u16) {
        match self.pci {
            Some((d, b, s)) => (0, d, b, s),
            None => (1, 0, 0, 0),
        }
    }
    fn rm_card_info(&mut self, fd: i32) -> (i32, [CardInfo; 32]) {
        for _ in 0..64 {
            let mut cards = [CardInfo::default(); 32];
            let rc = unsafe { ioctl(fd, NV_ESC_CARD_INFO as c_ulong, cards.as_mut_ptr()) };
            if rc == 0 {
                return (0, cards);
            }
            let e = unsafe { *__errno_location() };
            if rc < 0 && e == 4 {
                continue;
            }
            return (if rc < 0 && e > 0 { -e } else { -5 }, cards);
        }
        (-4, [CardInfo::default(); 32])
    }
    fn rm_gpu_ids(&mut self, root: RmIds) -> (i32, [u32; 32]) {
        let mut ids = [u32::MAX; 32];
        (rm_control(root, 0x201, &mut ids), ids)
    }
    fn rm_gpu_pci_info(&mut self, root: RmIds, id: u32) -> (i32, u32, u16, u16) {
        let mut pci = PciInfo {
            id,
            ..PciInfo::default()
        };
        let rc = rm_control(root, 0x21b, &mut pci);
        (rc, pci.domain, pci.bus, pci.slot)
    }
    fn rm_gpu_info(&mut self, root: RmIds, id: u32) -> (i32, [u32; 8]) {
        let mut info = [0u32; 8];
        info[0] = id;
        (rm_control(root, 0x205, &mut info), info)
    }
    fn rm_alloc_dev(&mut self, root: RmIds, object: u32, instance: u64) -> i32 {
        let mut args = [0u64; 7];
        args[0] = instance;
        rm_alloc(
            RmIds {
                parent: root.client,
                object,
                ..root
            },
            0x80,
            args.as_mut_ptr().cast(),
            56,
        )
        .0
    }
    fn rm_alloc_sub(&mut self, root: RmIds, parent: u32, object: u32, mut idx: u32) -> i32 {
        rm_alloc(
            RmIds {
                parent,
                object,
                ..root
            },
            0x2080,
            (&raw mut idx).cast(),
            4,
        )
        .0
    }
    fn rm_free(&mut self, id: RmIds) -> i32 {
        let mut release = [id.client, id.parent, id.object, u32::MAX];
        let rc = unsafe { ioctl(id.fd, RM_FREE, release.as_mut_ptr()) };
        status(rc as i64, release[3])
    }
}

fn probe_nvidiactl_chip(os: &mut ChipOs, index: u32) -> (u32, bool) {
    let (_, Some(mut client)) = client_create_ops(os) else {
        return (0, false);
    };
    let mut arch = [0u32; 4];
    let (_, sub, pci_matched) = client_subdevice_ops(os, &mut client, index);
    let chip = match sub {
        Some(sub) if rm_control(sub, 0x2080_1701, &mut arch) == 0 => {
            chip_id_from_rm(arch[0], arch[1])
        }
        _ => 0,
    };
    let root = client.root;
    let _ = os.rm_free(root);
    if client.gpu >= 0 {
        os.close_fd(client.gpu);
    }
    os.close_fd(root.fd);
    (chip, pci_matched)
}

const CUDA_ERROR_INVALID_VALUE: i32 = 1;
const CUDA_ERROR_NOT_INITIALIZED: i32 = 3;
const CUDA_ERROR_DEINITIALIZED: i32 = 4;
const CUDA_ERROR_INVALID_DEVICE: i32 = 101;

fn attribute(get: GetAttrFn, index: i32, key: i32) -> Result<u32, i32> {
    let mut value = 0;
    let rc = unsafe { get(&mut value, key, index) };
    if rc != 0 {
        return Err(rc);
    }
    u32::try_from(value).map_err(|_| CUDA_ERROR_INVALID_VALUE)
}

fn cuda_pci(get: GetAttrFn, index: i32) -> Result<(u32, u16, u16), i32> {
    let domain = attribute(get, index, 50)?;
    let bus = u16::try_from(attribute(get, index, 33)?).map_err(|_| CUDA_ERROR_INVALID_VALUE)?;
    let slot = u16::try_from(attribute(get, index, 34)?).map_err(|_| CUDA_ERROR_INVALID_VALUE)?;
    Ok((domain, bus, slot))
}

fn cuda_chip(get: GetAttrFn, index: i32) -> Result<u32, i32> {
    let major = attribute(get, index, 75)?;
    let minor = attribute(get, index, 76)?;
    Ok(chip_id_from_cc(major, minor))
}

// Only a CUDA PCI match and a successful RM chip query identify the exact SKU.
fn query_chip(index: i32) -> (u32, bool) {
    let get = load_dev_attr();
    let pci = match get {
        None => None,
        Some(get) => match cuda_pci(get, index) {
            Ok(pci) => Some(pci),
            Err(CUDA_ERROR_INVALID_DEVICE) => return (0, false),
            Err(CUDA_ERROR_NOT_INITIALIZED | CUDA_ERROR_DEINITIALIZED) => None,
            Err(_) => return (cuda_chip(get, index).unwrap_or(0), false),
        },
    };
    let (chip, pci_matched) = probe_nvidiactl_chip(&mut ChipOs { pci }, index as u32);
    if pci.is_none() {
        return (chip, false);
    }
    if chip != 0 && pci_matched {
        return (chip, pci_matched);
    }
    match get.map(|get| cuda_chip(get, index)) {
        Some(Ok(id)) => (id, false),
        _ => (0, false),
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
        return crate::state::set_last_error(rc);
    }
    let Some(cache) = CHIPS.get(index) else {
        return crate::state::set_last_error(1);
    };
    let mut id = cache.load(Ordering::Relaxed);
    if id == 0 {
        let _errno = SavedErrno::new();
        let authoritative;
        (id, authoritative) = query_chip(index as i32);
        if chip_name_index(id).is_none() {
            return crate::state::set_last_error(27);
        }
        if authoritative {
            cache.store(id, Ordering::Relaxed);
        }
    }
    let Some(slot) = chip_name_index(id) else {
        return crate::state::set_last_error(27);
    };
    let name = cstr_at(CHIP_BYTES, &CHIP_OFFSETS, slot);
    if name.is_null() {
        return crate::state::set_last_error(27);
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

#[no_mangle]
unsafe extern "C" fn rs_cupti_get_context_id(context: *mut c_void, out: *mut u32) -> c_int {
    if ffi::in_fork_child() {
        return crate::state::set_last_error(12);
    }
    if !valid(out, 1) {
        return crate::state::set_last_error(1);
    }
    if context.is_null() {
        return crate::state::set_last_error(3);
    }
    let id = crate::registries::context_id(context);
    if id == 0 {
        return crate::state::set_last_error(12);
    }
    unsafe { out.write(id) };
    0
}
export_cupti!(cuptiGetContextId => rs_cupti_get_context_id);

#[no_mangle]
unsafe extern "C" fn rs_cupti_compute_capability_supported(
    major: c_int,
    minor: c_int,
    support: *mut c_int,
) -> c_int {
    if !valid(support, 1) || major < 0 || minor < 0 {
        return crate::state::set_last_error(1);
    }
    let supported = rupti::cupti_ops::compute_capability_supported(major, minor);
    unsafe { support.write(supported as c_int) };
    0
}
export_cupti!(cuptiComputeCapabilitySupported => rs_cupti_compute_capability_supported);

fn device_in_range(dev: c_int) -> bool {
    static COUNT_FN: AtomicPtr<c_void> = AtomicPtr::new(null_mut());
    let ptr = ffi::load_driver_sym(&COUNT_FN, c"cuDeviceGetCount");
    let Some(get_count) = (unsafe { fn_from_ptr::<GetDevFn>(ptr) }) else {
        return true;
    };
    let mut count = 0;
    unsafe { get_count(&mut count) == 0 && dev < count }
}

#[no_mangle]
unsafe extern "C" fn rs_cupti_device_supported(dev: c_int, support: *mut c_int) -> c_int {
    if ffi::in_fork_child() {
        return crate::state::set_last_error(12);
    }
    if !valid(support, 1) {
        return crate::state::set_last_error(1);
    }
    if dev < 0 {
        return crate::state::set_last_error(2);
    }
    let _errno = SavedErrno::new();
    let supported = if let Some(get) = load_dev_attr() {
        let (mut major, mut minor) = (0, 0);
        if unsafe { get(&mut major, 75, dev) != 0 || get(&mut minor, 76, dev) != 0 } {
            return crate::state::set_last_error(2);
        }
        rupti::cupti_ops::compute_capability_supported(major, minor)
    } else if device_in_range(dev) {
        true
    } else {
        return crate::state::set_last_error(2);
    };
    unsafe { support.write(supported as c_int) };
    0
}
export_cupti!(cuptiDeviceSupported => rs_cupti_device_supported);

#[no_mangle]
unsafe extern "C" fn rs_cupti_device_virtualization_mode(dev: c_int, mode: *mut u32) -> c_int {
    if ffi::in_fork_child() {
        return crate::state::set_last_error(12);
    }
    if !valid(mode, 1) {
        return crate::state::set_last_error(1);
    }
    let _errno = SavedErrno::new();
    if dev < 0 || !device_in_range(dev) {
        return crate::state::set_last_error(2);
    }
    unsafe { mode.write(0) };
    0
}
export_cupti!(cuptiDeviceVirtualizationMode => rs_cupti_device_virtualization_mode);
