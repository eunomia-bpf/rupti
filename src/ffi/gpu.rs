//! Linux device and environment operations shared by both OpenRM clients.
use core::ffi::c_char;

pub(crate) const F_DUPFD_CLOEXEC: i32 = 1030;
const S_IFMT: u32 = 0o170000;
const S_IFCHR: u32 = 0o020000;

#[cfg(target_arch = "x86_64")]
#[repr(C)]
pub(crate) struct LinuxStat {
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
pub(crate) struct LinuxStat {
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

impl LinuxStat {
    pub(crate) fn is_char(&self) -> bool {
        self.st_mode & S_IFMT == S_IFCHR
    }
}

extern "C" {
    fn fstatat(dir: i32, path: *const c_char, buf: *mut LinuxStat, flags: i32) -> i32;
}

/// Only a missing node or a successful non-character stat may remove a slot.
pub(crate) fn probe_minor(mut stat: impl FnMut() -> Result<bool, i32>) -> i32 {
    for _ in 0..64 {
        match stat() {
            Ok(is_char) => return i32::from(is_char),
            Err(2) => return 0,
            Err(4) => continue,
            Err(e) => return if e > 0 { -e } else { -5 },
        }
    }
    -4
}

pub(crate) fn minor_exists(path: &[u8; 15]) -> i32 {
    if path[14] != 0 {
        return -22;
    }
    let mut st = core::mem::MaybeUninit::<LinuxStat>::zeroed();
    probe_minor(|| unsafe {
        if fstatat(-100, path.as_ptr().cast(), st.as_mut_ptr(), 0) == 0 {
            Ok(st.assume_init_ref().is_char())
        } else {
            Err(*crate::common::__errno_location())
        }
    })
}

/// The pointer must be null or a live getenv result. Never read beyond its NUL.
pub(crate) unsafe fn visible_ordinal(env: *const c_char, index: u32, count: u32) -> (i32, u32) {
    if env.is_null() {
        return (1, index);
    }
    for len in 0..256 {
        if unsafe { *env.add(len) } == 0 {
            let bytes = unsafe { core::slice::from_raw_parts(env.cast::<u8>(), len) };
            return match crate::cupti_ops::parse_cuda_visible_ordinal(bytes, index as usize, count)
            {
                Some(value) => (0, value),
                None => (-19, 0),
            };
        }
    }
    (-19, 0)
}

/// The pointer must be null or a live getenv result.
pub(crate) unsafe fn pci_bus_order(env: *const c_char) -> bool {
    if env.is_null() {
        return false;
    }
    for (i, byte) in b"PCI_BUS_ID\0".iter().enumerate() {
        if unsafe { *env.cast::<u8>().add(i) } != *byte {
            return false;
        }
    }
    true
}
