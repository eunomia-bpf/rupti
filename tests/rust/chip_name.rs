// Exercise the exported entry point with real descriptors and mock OpenRM frames.
extern crate std;

use super::*;
use core::ffi::CStr;
use rupti::counter_ops::{DEVICE, SUB};
use rupti::rm_proto::Control;
use std::{cell::RefCell, fs::File, os::fd::IntoRawFd, vec::Vec};

extern "C" {
    fn cuptiDeviceGetChipName(params: *mut ChipParams) -> i32;
    fn fcntl(fd: i32, cmd: i32, ...) -> i32;
}

#[derive(Clone, Copy, Default, PartialEq)]
enum Mode {
    #[default]
    NoCuda,
    BeforeInit,
    Pci,
    PciMissing,
    RetryRoot,
    NoPci,
    Denied,
    BadCtl,
    BadGpu,
    Fail(u32),
    ComputeCapability,
}

#[derive(Default)]
struct Driver {
    mode: Mode,
    fds: Vec<i32>,
    ctl: Option<i32>,
    gpu: Option<(u32, i32)>,
    selected: Option<u32>,
    pci_queries: usize,
    clients: usize,
    freed: usize,
    subdevice: bool,
}

std::thread_local! {static DRIVER: RefCell<Driver> = RefCell::new(Driver::default());}

fn live(fd: i32) -> bool {
    unsafe { fcntl(fd, 1) >= 0 }
}

pub(super) unsafe fn syscall(n: c_ulong, dir: i32, path: *const u8, flags: i32) -> isize {
    assert_eq!((n, dir, flags), (OPENAT, -100, 0x80002));
    let path = unsafe { CStr::from_ptr(path.cast()) }.to_str().unwrap();
    DRIVER.with_borrow_mut(|d| {
        let minor = match path.strip_prefix("/dev/nvidia").unwrap() {
            "ctl" => None,
            s => Some(s.parse::<u32>().unwrap()),
        };
        if let Some(m) = minor {
            assert!(m < 8);
            if m < 6 || (m == 6 && d.mode == Mode::Denied) {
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
                        let (minor, gpu) = d.gpu.unwrap();
                        assert!(live(gpu));
                        assert_eq!(unsafe { *(a.params as *const u64) }, 100 + minor as u64);
                        d.selected = Some(minor);
                    }
                    0x2080 => {
                        assert_eq!((a.client, a.parent, a.object, a.len), (42, DEVICE, SUB, 4));
                        assert_eq!(unsafe { *(a.params as *const u32) }, 9);
                        d.subdevice = true;
                    }
                    _ => panic!("unexpected allocation"),
                }
                a.status = 0;
            }
            r if r == RM_CONTROL as c_ulong => {
                let c = unsafe { &mut *data.cast::<Control>() };
                assert_eq!(c.client, 42);
                c.status = 1;
                if d.mode == Mode::Fail(c.cmd)
                    || (d.mode == Mode::ComputeCapability && c.cmd == 0x2080_1701)
                {
                    return 0;
                }
                match c.cmd {
                    0x201 => {
                        assert_eq!(c.size, 128);
                        let ids = unsafe { &mut *(c.params as *mut [u32; 32]) };
                        ids[..8].copy_from_slice(&[0, 1, 2, 3, 4, 5, 6, 7]);
                    }
                    0x21b => {
                        d.pci_queries += 1;
                        if d.mode == Mode::NoPci {
                            return 0;
                        }
                        assert_eq!(c.size, 12);
                        let p = unsafe { &mut *(c.params as *mut PciInfo) };
                        p.domain = 1;
                        p.bus = 32 + p.id as u16;
                        p.slot = 3;
                    }
                    0x205 => {
                        assert_eq!(c.size, 32);
                        let i = unsafe { &mut *(c.params as *mut [u32; 8]) };
                        i[2] = 100 + i[0];
                        i[3] = 9;
                        i[6] = i[0];
                    }
                    0x2080_1701 => {
                        assert!(d.subdevice && live(d.gpu.unwrap().1));
                        assert_eq!((c.object, c.size), (SUB, 16));
                        unsafe { *(c.params as *mut [u32; 4]) = [0x180, 0, 0, 0] };
                    }
                    _ => panic!("unexpected control"),
                }
                c.status = 0;
            }
            RM_FREE => {
                assert_eq!(unsafe { *data.cast::<[u32; 4]>() }, [42, 0, 42, u32::MAX]);
                if d.selected.is_some() {
                    assert!(live(d.gpu.unwrap().1));
                }
                d.freed += 1;
            }
            _ => panic!("unexpected ioctl"),
        }
        0
    })
}

unsafe extern "C" fn attr(out: *mut i32, key: i32, index: i32) -> i32 {
    let mode = DRIVER.with_borrow(|d| d.mode);
    let val = match (mode, key) {
        (Mode::Pci | Mode::PciMissing | Mode::NoPci, 50) => 1,
        // Reverse the two visible GPUs so PCI success cannot be faked by ordinal selection.
        (Mode::PciMissing, 33) => 32 + 5,
        (Mode::Pci | Mode::NoPci, 33) => 32 + 7 - index,
        (Mode::Pci | Mode::PciMissing | Mode::NoPci, 34) => 3,
        (Mode::ComputeCapability, 75) => 8,
        (Mode::ComputeCapability, 76) => 0,
        _ => return 3,
    };
    unsafe { *out = val };
    0
}

fn check(mode: Mode, index: usize, expected: Option<u32>) {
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
    let mut params = ChipParams {
        size: size_of::<ChipParams>(),
        reserved: null_mut(),
        index,
        name: core::ptr::null(),
    };
    unsafe { *__errno_location() = 88 };
    let rc = unsafe { cuptiDeviceGetChipName(&mut params) };
    assert_eq!(unsafe { *__errno_location() }, 88);
    if expected.is_some() {
        assert_eq!(rc, 0);
        let chip = if mode == Mode::ComputeCapability {
            c"GA100"
        } else {
            c"GH100"
        };
        assert!(!params.name.is_null());
        assert_eq!(unsafe { CStr::from_ptr(params.name) }, chip);
    } else {
        assert_eq!(rc, 27);
        assert!(params.name.is_null());
    }
    DRIVER.with_borrow(|d| {
        assert!(!d.fds.is_empty() && d.fds.iter().all(|&fd| !live(fd)));
        assert_eq!(d.clients, d.freed);
        assert_eq!(
            d.clients,
            usize::from(!matches!(mode, Mode::BadCtl | Mode::Fail(0x41)))
        );
        assert_eq!(
            d.pci_queries > 0,
            matches!(mode, Mode::Pci | Mode::PciMissing | Mode::NoPci)
        );
        if !matches!(mode, Mode::Fail(_)) {
            assert_eq!(d.selected, expected);
        }
    });
}

#[test]
fn fractional_chip_name() {
    for mode in [Mode::NoCuda, Mode::BeforeInit, Mode::NoPci, Mode::Pci] {
        let (first, second) = if mode == Mode::Pci { (7, 6) } else { (6, 7) };
        check(mode, 0, Some(first));
        check(mode, 1, Some(second));
        check(mode, 2, None);
    }
    check(Mode::PciMissing, 0, None);
    check(Mode::RetryRoot, 0, Some(6));
    check(Mode::Denied, 0, None);
    check(Mode::Denied, 1, Some(7));
    check(Mode::BadCtl, 0, None);
    check(Mode::BadGpu, 0, None);
    for cmd in [0x41, 0x201, 0x205, 0x80, 0x2080, 0x2080_1701] {
        check(Mode::Fail(cmd), 0, None);
    }
    check(Mode::ComputeCapability, 0, Some(6));
}
