// Exercise the exported entry point with real descriptors and mock OpenRM frames.
extern crate std;
#[path = "rm_handles.rs"]
mod rm_handles;

use super::*;
use core::ffi::CStr;
use rupti::counter_ops::{is_nvidia_minor_dev, DEVICE, SUB};
use rupti::cupti_ops::parse_cuda_visible_ordinal;
use rupti::rm_proto::Control;
use std::{cell::RefCell, fs::File, os::fd::IntoRawFd, vec::Vec};

extern "C" {
    fn cuptiDeviceGetChipName(params: *mut ChipParams) -> i32;
}

#[derive(Clone, Copy, Default, PartialEq)]
enum Mode {
    #[default]
    NoCuda,
    BeforeInit,
    Reverse,
    TiedKeys,
    LegacyBeforeInit,
    DuplicatePci,
    LegacyDuplicatePci,
    Single,
    LatePciError,
    ProbeError(i32),
    ProbeRetry,
    Deinitialized,
    InvalidDevice,
    Empty,
    BadErrno(i32),
    LegacyPci,
    Pci,
    PciMissing,
    RetryRoot,
    NoPci,
    NoPciWithCc,
    RetryCard,
    CardError(i32),
    Denied,
    BadCtl,
    BadGpu,
    Fail(u32),
    ComputeCapability,
    PciWithCc,
}

impl Mode {
    fn legacy_ids(self) -> bool {
        matches!(
            self,
            Self::NoPci
                | Self::NoPciWithCc
                | Self::LegacyPci
                | Self::LegacyBeforeInit
                | Self::LegacyDuplicatePci
                | Self::LatePciError
                | Self::Fail(0x201)
        )
    }
}

#[derive(Default)]
struct Driver {
    mode: Mode,
    fds: Vec<i32>,
    ctl: Option<i32>,
    gpu: Option<(u32, i32)>,
    selected: Option<u32>,
    pci_queries: usize,
    id_queries: usize,
    opens: usize,
    probes: Vec<u32>,
    minors: Vec<u32>,
    card_queries: usize,
    clients: usize,
    freed: usize,
    handles: rm_handles::Handles,
    rdev: Option<u64>,
}

std::thread_local! {static DRIVER: RefCell<Driver> = RefCell::new(Driver::default());}

fn live(fd: i32) -> bool {
    unsafe { fcntl(fd, 1) >= 0 }
}

pub(super) fn minor_exists(path: &[u8; 15], minor: u32) -> i32 {
    let m = CStr::from_bytes_until_nul(path)
        .unwrap()
        .to_str()
        .unwrap()
        .strip_prefix("/dev/nvidia")
        .unwrap()
        .parse::<u32>()
        .unwrap();
    assert_eq!(m, minor);
    gpu::probe_minor(|| {
        DRIVER.with_borrow_mut(|d| {
            d.probes.push(m);
            match (d.mode, m) {
                (_, 0) if d.rdev.is_some() => {
                    Ok(is_nvidia_minor_dev(0o020000, d.rdev.unwrap(), minor))
                }
                (Mode::ProbeError(e), 0) => Err(e),
                (Mode::ProbeRetry, 0) if d.probes.len() == 1 => Err(4),
                (Mode::ProbeError(_) | Mode::ProbeRetry, 0 | 1) => Ok(true),
                (Mode::Single | Mode::LegacyPci, 7) => Err(2),
                _ if (6..8).contains(&m) => Ok(true),
                _ => Err(2),
            }
        })
    })
}

pub(super) fn fd_stat(fd: i32) -> Result<(u32, u64), i32> {
    DRIVER.with_borrow(|d| {
        let (minor, gpu) = d.gpu.unwrap();
        assert_eq!(fd, gpu);
        if d.mode == Mode::BadGpu || d.rdev == Some(0x103) {
            return gpu::fd_stat(fd);
        }
        Ok((0o020000, d.rdev.unwrap_or(0xc300 | minor as u64)))
    })
}

pub(super) unsafe fn syscall(n: c_ulong, dir: i32, path: *const u8, flags: i32) -> isize {
    assert_eq!((n, dir, flags), (OPENAT, -100, 0x80002));
    let path = unsafe { CStr::from_ptr(path.cast()) }.to_str().unwrap();
    DRIVER.with_borrow_mut(|d| {
        d.opens += 1;
        if let Mode::BadErrno(e) = d.mode {
            unsafe { *__errno_location() = e };
            return -1;
        }
        let minor = match path.strip_prefix("/dev/nvidia").unwrap() {
            "ctl" => None,
            s => Some(s.parse::<u32>().unwrap()),
        };
        if let Some(m) = minor {
            d.minors.push(m);
            assert!(m < 8);
            if (m < 6
                && d.rdev.is_none()
                && !matches!(d.mode, Mode::ProbeError(_) | Mode::ProbeRetry))
                || (d.mode == Mode::LegacyPci && m != 6)
                || (m == 6 && d.mode == Mode::Denied)
            {
                unsafe { *__errno_location() = if m < 6 { 2 } else { 13 } };
                return -1;
            }
        }
        let regular = matches!(
            (d.mode, minor),
            (Mode::BadCtl, None) | (Mode::BadGpu, Some(_))
        );
        let fd = File::open(if regular {
            "/proc/self/status"
        } else {
            "/dev/null"
        })
        .unwrap()
        .into_raw_fd();
        d.fds.push(fd);
        if let Some(m) = minor {
            d.gpu = Some((m, fd));
        } else {
            d.ctl = Some(fd);
        }
        fd as isize
    })
}

pub(super) unsafe fn ioctl<T>(fd: i32, req: c_ulong, data: *mut T) -> i32 {
    DRIVER.with_borrow_mut(|d| {
        assert_eq!(Some(fd), d.ctl);
        assert!(live(fd));
        match req {
            0xc900_46c8 => {
                d.card_queries += 1;
                let error = match d.mode {
                    m if m.legacy_ids() => Some(25),
                    Mode::RetryCard if d.card_queries == 1 => Some(4),
                    Mode::CardError(e) => Some(e),
                    _ => None,
                };
                if let Some(e) = error {
                    unsafe { *__errno_location() = e };
                    return -1;
                }
                let cards = unsafe { &mut *data.cast::<[CardInfo; 32]>() };
                if d.mode != Mode::Empty {
                    // Leave holes in the table. GPU IDs, instances and minors are distinct.
                    for m in 0..8 {
                        let card = &mut cards[2 * m + 1];
                        card.valid = 1;
                        card.gpu_id = 0x100 + m as u32;
                        card.minor_number = m as u32;
                        card.pci_info.domain = 1;
                        card.pci_info.bus = if d.mode == Mode::Reverse {
                            40 - m as u8
                        } else {
                            32 + m as u8
                        };
                        card.pci_info.slot = 3;
                    }
                    if d.mode == Mode::TiedKeys {
                        cards[15].pci_info = cards[13].pci_info;
                    }
                    if d.mode == Mode::DuplicatePci {
                        cards[31] = cards[15];
                        cards[31].pci_info.function = 1;
                        cards[31].gpu_id = 0x108;
                        cards[31].minor_number = 8;
                    }
                }
            }
            RM_ALLOC => {
                let a = unsafe { &mut *data.cast::<Alloc>() };
                if d.mode == Mode::Fail(a.class)
                    || (d.mode == Mode::RetryRoot && a.class == 0x41 && a.len != 0)
                {
                    return -1;
                }
                match a.class {
                    0x41 => {
                        a.object = 42;
                        d.clients += 1;
                    }
                    0x80 => {
                        assert_eq!((a.client, a.parent, a.object, a.len), (42, 42, DEVICE, 56));
                        let instance = unsafe { *(a.params as *const u64) };
                        if d.mode == Mode::LegacyPci {
                            assert!(d.gpu.is_none());
                            assert_eq!(instance, 100 + d.selected.unwrap() as u64);
                        } else {
                            let (minor, gpu) = d.gpu.unwrap();
                            assert!(live(gpu));
                            assert_eq!(instance, 0);
                            d.selected = Some(minor);
                        }
                    }
                    0x2080 => {
                        assert_eq!((a.client, a.parent, a.object, a.len), (42, DEVICE, SUB, 4));
                        assert_eq!(unsafe { *(a.params as *const u32) }, 9);
                    }
                    _ => panic!("unexpected allocation"),
                }
                a.status = if a.class == 0x41 {
                    0
                } else {
                    d.handles.alloc(a.object)
                };
            }
            r if r == RM_CONTROL as c_ulong => {
                let c = unsafe { &mut *data.cast::<Control>() };
                assert_eq!(c.client, 42);
                d.id_queries += usize::from(c.cmd == 0x201);
                c.status = 1;
                if d.mode == Mode::Fail(c.cmd)
                    || (d.mode == Mode::PciWithCc && c.cmd == 0x2080_1701)
                {
                    return 0;
                }
                match c.cmd {
                    0x201 => {
                        assert_eq!(c.size, 128);
                        let ids = unsafe { &mut *(c.params as *mut [u32; 32]) };
                        if d.mode.legacy_ids() {
                            ids[..8].copy_from_slice(&[0, 1, 2, 3, 4, 5, 6, 7]);
                            if matches!(d.mode, Mode::LegacyDuplicatePci | Mode::LatePciError) {
                                ids[31] = 8;
                            }
                        } else if let Some((m, gpu)) = d.gpu {
                            assert!(live(gpu));
                            ids[0] = 0x100 + m;
                        }
                    }
                    0x21b => {
                        d.pci_queries += 1;
                        if matches!(d.mode, Mode::NoPci | Mode::NoPciWithCc)
                            || (d.mode == Mode::LatePciError && d.pci_queries == 9)
                        {
                            return 0;
                        }
                        assert_eq!(c.size, 12);
                        let p = unsafe { &mut *(c.params as *mut PciInfo) };
                        p.domain = 1;
                        p.bus = 32 + p.id.min(7) as u16;
                        p.slot = 3;
                    }
                    0x205 => {
                        assert_eq!(c.size, 32);
                        let i = unsafe { &mut *(c.params as *mut [u32; 8]) };
                        if d.mode.legacy_ids() {
                            assert!(d.mode == Mode::LegacyPci);
                            i[2] = 100 + i[0];
                            i[6] = 0;
                            d.selected = Some(i[0]);
                        } else {
                            let (m, gpu) = d.gpu.expect("idle GPU must be opened first");
                            assert!(live(gpu));
                            assert_eq!(i[0], 0x100 + m);
                            i[2] = 0;
                            i[6] = 0;
                        }
                        i[3] = 9;
                    }
                    0x2080_1701 => {
                        assert!(d.handles.subdevice);
                        assert!(d.mode == Mode::LegacyPci || live(d.gpu.unwrap().1));
                        assert_eq!((c.object, c.size), (SUB, 16));
                        let arch = if d.selected == Some(7) { 0x1a0 } else { 0x180 };
                        unsafe { *(c.params as *mut [u32; 4]) = [arch, 0, 0, 0] };
                    }
                    _ => panic!("unexpected control"),
                }
                c.status = 0;
            }
            RM_FREE => {
                let release = unsafe { &mut *data.cast::<[u32; 4]>() };
                assert_eq!((release[0], release[3]), (42, u32::MAX));
                release[3] = 0;
                if release[2] == DEVICE {
                    assert!(live(d.gpu.unwrap().1));
                    d.handles.free(42, release[1], DEVICE);
                    return 0;
                }
                if matches!(d.mode, Mode::Fail(0x80 | 0x2080)) {
                    assert!(!d.handles.device && !d.handles.subdevice);
                    assert!(!live(d.gpu.unwrap().1));
                } else if d.selected.is_some() && d.mode != Mode::LegacyPci {
                    assert!(live(d.gpu.unwrap().1));
                }
                d.handles.free(42, release[1], release[2]);
                d.freed += 1;
            }
            _ => panic!("unexpected ioctl"),
        }
        0
    })
}

unsafe extern "C" fn attr(out: *mut i32, key: i32, index: i32) -> i32 {
    let mode = DRIVER.with_borrow(|d| d.mode);
    let has_pci = matches!(
        mode,
        Mode::Pci
            | Mode::PciMissing
            | Mode::PciWithCc
            | Mode::DuplicatePci
            | Mode::InvalidDevice
            | Mode::RetryCard
    ) || (mode.legacy_ids() && mode != Mode::LegacyBeforeInit);
    let val = match (mode, key) {
        (_, 50) if has_pci => 1,
        // Reverse the two visible GPUs so PCI success cannot be faked by ordinal selection.
        (Mode::LegacyPci, 33) if index >= 2 => 99,
        (Mode::PciMissing, 33) => 32 + 5,
        (_, 33) if has_pci => 32 + 7 - index,
        (Mode::InvalidDevice, 34) => return 101,
        (_, 34) if has_pci => 3,
        (Mode::Deinitialized, _) => return 4,
        (Mode::ComputeCapability, 50 | 33 | 34) => return 1,
        (Mode::ComputeCapability | Mode::PciWithCc | Mode::NoPciWithCc, 75) => 8,
        (Mode::ComputeCapability | Mode::PciWithCc | Mode::NoPciWithCc, 76) => 0,
        _ => return 3,
    };
    unsafe { *out = val };
    0
}

fn query(index: usize) -> Option<&'static CStr> {
    let mut params = ChipParams {
        size: size_of::<ChipParams>(),
        reserved: null_mut(),
        index,
        name: core::ptr::null(),
    };
    unsafe { *__errno_location() = 88 };
    let rc = unsafe { cuptiDeviceGetChipName(&mut params) };
    assert_eq!(unsafe { *__errno_location() }, 88);
    if rc == 27 {
        assert!(params.name.is_null());
        return None;
    }
    assert_eq!(rc, 0);
    assert!(!params.name.is_null());
    Some(unsafe { CStr::from_ptr(params.name) })
}

fn check(mode: Mode, index: usize, expected_minor: Option<u32>) {
    DRIVER.set(Driver {
        mode,
        ..Driver::default()
    });
    CHIPS[index].store(0, Ordering::Relaxed);
    ATTR_FN.store(
        if mode == Mode::NoCuda {
            null_mut()
        } else {
            attr as *mut c_void
        },
        Ordering::Relaxed,
    );
    let name = if matches!(
        mode,
        Mode::ComputeCapability | Mode::PciWithCc | Mode::NoPciWithCc
    ) {
        Some(c"GA100")
    } else {
        expected_minor.map(|minor| if minor == 7 { c"GB100" } else { c"GH100" })
    };
    assert_eq!(query(index), name);
    let cached = CHIPS[index].load(Ordering::Relaxed);
    let exact = match (mode, expected_minor) {
        (Mode::Pci | Mode::RetryCard | Mode::LegacyPci, Some(m)) => {
            chip_id_from_rm(if m == 7 { 0x1a0 } else { 0x180 }, 0)
        }
        _ => 0,
    };
    assert_eq!(cached, exact);
    DRIVER.with_borrow(|d| {
        assert!(d.fds.iter().all(|&fd| !live(fd)));
        assert_eq!(d.clients, d.freed);
        if matches!(mode, Mode::InvalidDevice | Mode::ComputeCapability) {
            assert_eq!(d.opens, 0);
            return;
        }
        assert_eq!(
            d.clients,
            usize::from(!matches!(mode, Mode::BadCtl | Mode::Fail(0x41)))
        );
        let attempts = match mode {
            Mode::RetryCard => 2,
            Mode::CardError(4) => 64,
            _ => d.clients,
        };
        assert_eq!(d.card_queries, attempts);
        assert_eq!(
            d.id_queries,
            usize::from(mode.legacy_ids() && mode != Mode::LegacyBeforeInit)
        );
        if matches!(mode, Mode::CardError(_)) {
            assert_eq!(d.opens, 1);
        }
        let queries = match mode {
            Mode::LegacyPci => 8,
            Mode::LegacyDuplicatePci | Mode::LatePciError => 9,
            Mode::NoPci | Mode::NoPciWithCc => 1,
            _ => 0,
        };
        assert_eq!(d.pci_queries, queries);
        if mode.legacy_ids() || mode == Mode::DuplicatePci {
            assert!(d.probes.is_empty());
            assert!(d.minors.is_empty());
        }
        if let Mode::ProbeError(e) = mode {
            assert_eq!(d.probes, std::vec![0; if e == 4 { 64 } else { 1 }]);
            assert!(d.minors.is_empty());
        }
        if mode == Mode::ProbeRetry {
            assert_eq!(d.probes, [0, 0, 1, 2, 3, 4, 5, 6, 7]);
        }
        assert!(d.minors.len() <= 1);
        if let Some(m) = expected_minor.filter(|_| mode != Mode::LegacyPci) {
            assert_eq!(d.minors, [m]);
        }
        if matches!(
            mode,
            Mode::Pci | Mode::PciMissing | Mode::RetryCard | Mode::LegacyPci
        ) {
            assert!(d.probes.is_empty());
        }
        if matches!(mode, Mode::BeforeInit | Mode::Reverse | Mode::TiedKeys) {
            assert_eq!(d.probes, [0, 1, 2, 3, 4, 5, 6, 7]);
            assert_eq!(d.minors, expected_minor.as_slice());
        }
        if !matches!(mode, Mode::Fail(_)) {
            assert_eq!(d.selected, expected_minor);
        }
    });
}

fn idle_attachment() {
    DRIVER.set(Driver {
        mode: Mode::BeforeInit,
        ..Driver::default()
    });
    let mut os = ChipOs { pci: None };
    let mut client = client_create_ops(&mut os).1.unwrap();
    let root = client.root;
    assert_eq!(os.rm_gpu_ids(root), (0, [u32::MAX; 32]));
    assert_eq!(client_subdevice_ops(&mut os, &mut client, 0).0, 0);
    assert_eq!(os.rm_gpu_ids(root).1[0], 0x106);
    DRIVER.with_borrow(|d| assert_eq!(d.gpu, Some((6, client.gpu))));
    assert_eq!(os.rm_free(root), 0);
    os.close_fd(client.gpu);
    os.close_fd(root.fd);
}

const VISIBLE: &str = "CUDA_VISIBLE_DEVICES";

const ORDER: &str = "CUDA_DEVICE_ORDER";
struct RestoreVisibility(&'static str, Option<std::ffi::OsString>);

impl Drop for RestoreVisibility {
    fn drop(&mut self) {
        match &self.1 {
            Some(value) => std::env::set_var(self.0, value),
            None => std::env::remove_var(self.0),
        }
    }
}

fn masked_out(index: usize) {
    DRIVER.set(Driver {
        mode: Mode::BeforeInit,
        ..Driver::default()
    });
    ATTR_FN.store(attr as *mut c_void, Ordering::Relaxed);
    CHIPS[index].store(0, Ordering::Relaxed);
    assert_eq!(query(index), None);
    assert_eq!(CHIPS[index].load(Ordering::Relaxed), 0);
    DRIVER.with_borrow(|d| {
        assert_eq!(d.opens, 1);
        assert!(d.minors.is_empty());
        assert_eq!((d.clients, d.freed), (1, 1));
        assert!(d.fds.iter().all(|&fd| !live(fd)));
    });
}

fn visibility_before_init() {
    std::env::remove_var(ORDER);
    std::env::remove_var(VISIBLE);
    for mode in [Mode::BeforeInit, Mode::LegacyBeforeInit] {
        check(mode, 0, None);
        check(mode, 1, None);
    }
    check(Mode::Single, 0, Some(6));
    confirm_chip(false);
    std::env::set_var(VISIBLE, "1");
    check(Mode::Single, 0, None);
    std::env::set_var(ORDER, "PCI_BUS_ID");
    std::env::set_var(VISIBLE, "0,0");
    masked_out(0);
    masked_out(1);
    check(Mode::LegacyBeforeInit, 0, None);
    std::env::set_var(VISIBLE, "1,0,1");
    for ordinal in 0..3 {
        masked_out(ordinal);
    }
    check(Mode::LegacyBeforeInit, 2, None);
    std::env::set_var(VISIBLE, "0,0,foo");
    masked_out(0);
    for mask in ["0,foo", "0,99"] {
        std::env::set_var(VISIBLE, mask);
        check(Mode::BeforeInit, 0, Some(6));
        masked_out(1);
    }
    std::env::set_var(VISIBLE, "2,0");
    masked_out(0);
    masked_out(1);
    check(Mode::LegacyBeforeInit, 1, None);
    std::env::remove_var(VISIBLE);
    std::env::set_var(ORDER, "PCI_BUS_IDx");
    check(Mode::Reverse, 0, None);
    std::env::set_var(ORDER, "PCI_BUS_ID");
    check(Mode::TiedKeys, 0, None);
    check(Mode::TiedKeys, 1, None);
    check(Mode::Reverse, 0, Some(7));
    confirm_chip(false);
    for mode in [
        Mode::DuplicatePci,
        Mode::LegacyDuplicatePci,
        Mode::LatePciError,
    ] {
        check(mode, 0, None);
    }
    confirm_chip(true);
    check(Mode::NoPci, 0, None);
    std::env::set_var(VISIBLE, "1");
    check(Mode::Reverse, 0, Some(6));
    check(Mode::LegacyPci, 0, Some(7));
    check(Mode::NoPci, 0, None);
    check(Mode::LegacyBeforeInit, 0, None);
    for mode in [Mode::BeforeInit, Mode::Deinitialized, Mode::NoCuda] {
        check(mode, 0, Some(7));
    }
    masked_out(1);
    for mask in ["1,0", " \t01 ,\t0 ", "1,0,GPU-abcd"] {
        std::env::set_var(VISIBLE, mask);
        check(Mode::BeforeInit, 0, Some(7));
        check(Mode::BeforeInit, 1, Some(6));
    }
    for mask in [
        "",
        "NoDevFiles",
        "-1",
        "GPU-abcd",
        "MIG-x",
        "1 0",
        "+1",
        "4294967296",
    ] {
        std::env::set_var(VISIBLE, mask);
        masked_out(0);
        std::env::set_var(VISIBLE, std::format!("{mask},0"));
        masked_out(1);
    }
    std::env::set_var(VISIBLE, "1,,0");
    masked_out(2);
    std::env::set_var(VISIBLE, std::format!("1{}", " ".repeat(254)));
    check(Mode::BeforeInit, 0, Some(7));
    std::env::set_var(VISIBLE, std::format!("1{}", " ".repeat(255)));
    masked_out(0);
    // An initialized driver has already resolved the mask.
    check(Mode::Pci, 0, Some(7));
    assert_eq!(parse_cuda_visible_ordinal(b"4294967295", 0, u32::MAX), None);
    assert_eq!(parse_cuda_visible_ordinal(b"1", usize::MAX, 2), None);
    assert_eq!(parse_cuda_visible_ordinal(b"1,\xff", 1, 2), None);
}

// Serialize environment changes and FD liveness checks with spawning the child.
static CHIP_TEST: std::sync::Mutex<()> = std::sync::Mutex::new(());
#[test]
fn fractional_chip_name() {
    let _guard = CHIP_TEST.lock().unwrap();
    let _restore = RestoreVisibility(VISIBLE, std::env::var_os(VISIBLE));
    let _order = RestoreVisibility(ORDER, std::env::var_os(ORDER));
    visibility_before_init();
    std::env::remove_var(VISIBLE);
    for e in [13, 5, 4, 0, -1, i32::MIN] {
        check(Mode::ProbeError(e), 0, None);
    }
    check(Mode::ProbeRetry, 0, Some(0));
    idle_attachment();
    for mode in [
        Mode::NoCuda,
        Mode::BeforeInit,
        Mode::Deinitialized,
        Mode::LegacyPci,
        Mode::Pci,
    ] {
        let (first, second) = if matches!(mode, Mode::Pci | Mode::LegacyPci) {
            (7, 6)
        } else {
            (6, 7)
        };
        check(mode, 0, Some(first));
        check(mode, 1, Some(second));
        check(mode, 2, None);
    }
    // Failed PCI lookup leaves only the CUDA family name.
    check(Mode::NoPciWithCc, 0, None);
    assert_eq!(CHIPS[0].load(Ordering::Relaxed), 0);
    check(Mode::RetryCard, 0, Some(7));
    for errno in [12, 13, 5, 4, 0, -1, i32::MIN] {
        check(Mode::CardError(errno), 0, None);
    }
    check(Mode::Empty, 0, None);
    check(Mode::PciMissing, 0, None);
    check(Mode::RetryRoot, 0, Some(6));
    check(Mode::Denied, 0, None);
    check(Mode::Denied, 1, Some(7));
    check(Mode::BadCtl, 0, None);
    check(Mode::BadGpu, 0, None);
    for cmd in [0x41, 0x201, 0x205, 0x80, 0x2080, 0x2080_1701] {
        check(Mode::Fail(cmd), 0, None);
    }
    for e in [0, -1, i32::MIN] {
        DRIVER.with_borrow_mut(|d| d.mode = Mode::BadErrno(e));
        assert_eq!(open_node(b"/dev/nvidiactl\0"), -5);
    }
    check(Mode::InvalidDevice, 0, None);
    check(Mode::PciWithCc, 0, Some(7));
    // A failed RM query yields only a family name. Retry without resetting CHIPS.
    assert_eq!(CHIPS[0].load(Ordering::Relaxed), 0);
    DRIVER.with_borrow_mut(|d| d.mode = Mode::Pci);
    assert_eq!(query(0), Some(c"GB100"));
    assert_eq!(CHIPS[0].load(Ordering::Relaxed), chip_id_from_rm(0x1a0, 0));
    DRIVER.with_borrow(|d| assert_eq!((d.clients, d.freed), (2, 2)));
    check(Mode::ComputeCapability, 0, None);
    assert_eq!(CHIPS[0].load(Ordering::Relaxed), 0);

    // Before cuInit physical order is provisional. CUDA later reverses it.
    check(Mode::BeforeInit, 0, Some(6));
    confirm_chip(false);
}

fn confirm_chip(legacy: bool) {
    assert_eq!(CHIPS[0].load(Ordering::Relaxed), 0);
    DRIVER.with_borrow_mut(|d| d.mode = if legacy { Mode::LegacyPci } else { Mode::Pci });
    assert_eq!(query(0), Some(c"GB100"));
    assert_eq!(CHIPS[0].load(Ordering::Relaxed), chip_id_from_rm(0x1a0, 0));
    assert_eq!(query(0), Some(c"GB100"));
    DRIVER.with_borrow(|d| {
        assert_eq!(d.selected, Some(7));
        if legacy {
            assert!(d.minors.is_empty());
        }
        assert_eq!((d.clients, d.freed), (2, 2));
        assert!(d.fds.iter().all(|&fd| !live(fd)));
    });
}

#[test]
fn wrong_minor_identity() {
    let _guard = CHIP_TEST.lock().unwrap();
    let mut os = ChipOs { pci: None };
    let path = b"/dev/nvidia0\0\0\0";
    for rdev in [0x103, 0xc301] {
        DRIVER.set(Driver {
            rdev: Some(rdev),
            ..Default::default()
        });
        assert_eq!(os.nvidia_minor_exists(path, 0), 0);
        assert_eq!(os.open_nvidia_minor(path, 0), -19);
        DRIVER.with_borrow(|d| assert!(!live(d.gpu.unwrap().1)));
    }
}

// Close standard descriptors only in a child with no other tests running.
#[test]
fn chip_low_fd() {
    let _guard = CHIP_TEST.lock().unwrap();
    if std::env::var_os("RUPTI_TEST_LOW_FD").is_none() {
        assert!(std::process::Command::new(std::env::current_exe().unwrap())
            .arg("chip_low_fd")
            .env("RUPTI_TEST_LOW_FD", "1")
            .status()
            .unwrap()
            .success());
        return;
    }
    assert_eq!(gpu::minor_exists(b"/dev/null\0\0\0\0\0\0", 0), 0);
    assert_eq!(gpu::minor_exists(b"/proc/version\0\0", 0), 0);
    for low in [0, 1, 2] {
        let saved = unsafe { fcntl(low, F_DUPFD_CLOEXEC, 3) };
        assert!(saved >= 3);
        unsafe { close(low) };
        let fd = open_node(b"/dev/nvidiactl\0");
        assert_eq!(DRIVER.with_borrow(|d| d.ctl), Some(low));
        assert!(!live(low));
        assert!(fd >= 3);
        assert_eq!(unsafe { fcntl(fd, 1) }, 1);
        unsafe { close(fd) };
        assert_eq!(unsafe { fcntl(saved, F_DUPFD_CLOEXEC, low) }, low);
        unsafe { close(saved) };
    }
}
