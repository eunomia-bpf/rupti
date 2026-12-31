use crate::rm_proto::{
    rm_control_ops, rm_correlation_ops, rm_sample_ops, Control, Correlation, Read, RmControlOs,
    RmCorrOs, RmSampleOs, Sample, RM_CONTROL,
};
use core::arch::asm;

pub(super) use super::gpu::{fd_stat, minor_exists};

extern "C" {
    pub(super) fn getenv(name: *const core::ffi::c_char) -> *const core::ffi::c_char;
    pub(super) fn close(fd: i32) -> i32;
    pub(super) fn dlopen(filename: *const core::ffi::c_char, flags: i32) -> *mut core::ffi::c_void;
    pub(super) fn dlsym(
        handle: *mut core::ffi::c_void,
        symbol: *const core::ffi::c_char,
    ) -> *mut core::ffi::c_void;
    pub(super) fn dlclose(handle: *mut core::ffi::c_void) -> i32;
}

/// Read the running kernel module's branch, independent of the userspace CUDA version.
pub(super) fn driver_prefix() -> [u8; 4] {
    #[cfg(target_arch = "x86_64")]
    const OPENAT: usize = 257;
    #[cfg(target_arch = "aarch64")]
    const OPENAT: usize = 56;
    #[cfg(target_arch = "x86_64")]
    const READ: usize = 0;
    #[cfg(target_arch = "aarch64")]
    const READ: usize = 63;
    let mut prefix = [0; 4];
    // O_RDONLY | O_CLOEXEC. A missing or short version cannot select the legacy ABI.
    unsafe {
        let path = c"/sys/module/nvidia/version";
        let fd = syscall(
            OPENAT,
            (-100isize) as usize,
            path.as_ptr() as usize,
            0x80000,
        );
        if fd >= 0 {
            syscall(
                READ,
                fd as usize,
                prefix.as_mut_ptr() as usize,
                prefix.len(),
            );
            close(fd as i32);
        }
    }
    prefix
}

#[cfg(target_arch = "x86_64")]
pub(super) const IOCTL: usize = 16;
#[cfg(target_arch = "aarch64")]
pub(super) const IOCTL: usize = 29;
pub(super) unsafe fn syscall(n: usize, a: usize, b: usize, c: usize) -> isize {
    let r: isize;
    unsafe {
        #[cfg(target_arch = "x86_64")]
        asm!(
            "syscall",
            inlateout("rax") n as isize => r,
            in("rdi") a,
            in("rsi") b,
            in("rdx") c,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack),
        );
        #[cfg(target_arch = "aarch64")]
        asm!(
            "svc 0",
            in("x8") n,
            inlateout("x0") a as isize => r,
            in("x1") b,
            in("x2") c,
            options(nostack),
        );
    }
    r
}
struct SysRmControl;
impl RmControlOs for SysRmControl {
    fn ioctl_control(&mut self, fd: i32, c: &mut Control) -> i64 {
        unsafe { syscall(IOCTL, fd as usize, RM_CONTROL, c as *mut Control as usize) as i64 }
    }
}
fn control<T>(fd: i32, client: u32, object: u32, read: Read, p: &mut T) -> i32 {
    rm_control_ops(
        &mut SysRmControl,
        fd,
        client,
        object,
        read,
        p as *mut T as u64,
        core::mem::size_of::<T>(),
    )
}
struct SysRmCorr;
impl RmCorrOs for SysRmCorr {
    fn ioctl_corr(&mut self, fd: i32, client: u32, object: u32, p: &mut Correlation) -> i32 {
        control(fd, client, object, Read::Correlation, p)
    }
}
#[no_mangle]
pub unsafe extern "C" fn rupti_rm_correlation(
    fd: i32,
    client: u32,
    object: u32,
    out: *mut Correlation,
) -> i32 {
    let (rc, value) = rm_correlation_ops(&mut SysRmCorr, super::valid(out, 1), fd, client, object);
    if let Some(p) = value {
        unsafe { out.write(p) };
    }
    rc
}
struct SysRmSample(Option<extern "C" fn() -> u64>);
impl RmSampleOs for SysRmSample {
    fn now(&mut self) -> u64 {
        self.0.map_or(0, |f| f())
    }
    fn ioctl_time(&mut self, fd: i32, client: u32, object: u32) -> (i32, u64) {
        let mut gpu = 0u64;
        let rc = control(fd, client, object, Read::Time, &mut gpu);
        (rc, gpu)
    }
}
/// Cold bracketing sample in the caller's CLOCK_MONOTONIC_RAW nanosecond domain.
/// Returns -34 on clock regression. Width is the measurement uncertainty bound.
#[no_mangle]
pub unsafe extern "C" fn rupti_rm_sample(
    fd: i32,
    client: u32,
    object: u32,
    now: Option<extern "C" fn() -> u64>,
    out: *mut Sample,
    width: *mut u64,
) -> i32 {
    let _saved = super::SavedErrno::new();
    let mut os = SysRmSample(now);
    let (rc, pair) = rm_sample_ops(
        &mut os,
        super::valid(out, 1),
        super::valid(width, 1),
        now.is_some(),
        fd,
        client,
        object,
    );
    if let Some((sample, span)) = pair {
        unsafe {
            out.write(sample);
            width.write(span);
        }
    }
    rc
}
