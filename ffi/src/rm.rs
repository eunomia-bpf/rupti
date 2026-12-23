use core::arch::asm;
use rupti_core::rm_proto::{Correlation, Read, Sample, RM_CONTROL};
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
fn control<T>(fd: i32, client: u32, object: u32, read: Read, p: &mut T) -> i32 {
    if fd < 3 {
        return -9;
    }
    let Some(mut c) = read.frame(
        client,
        object,
        p as *mut T as u64,
        core::mem::size_of::<T>(),
    ) else {
        return -22;
    };
    let r = unsafe { syscall(IOCTL, fd as usize, RM_CONTROL, &mut c as *mut _ as usize) };
    rupti_core::rm_proto::status(r as i64, c.status)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_rm_correlation(
    fd: i32,
    client: u32,
    object: u32,
    out: *mut Correlation,
) -> i32 {
    if !super::valid(out, 1) {
        return -22;
    }
    // PLATFORM_API is not assumed to equal CLOCK_MONOTONIC_RAW. Caller must
    // establish that domain before feeding samples to the affine correlator.
    let mut p = Correlation::request();
    let rc = control(fd, client, object, Read::Correlation, &mut p);
    if rc == 0 && !p.valid() {
        return -71;
    }
    if rc == 0 {
        unsafe {
            out.write(p);
        }
    }
    rc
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
    if !super::valid(out, 1) || !super::valid(width, 1) {
        return -22;
    }
    let Some(now) = now else {
        return -22;
    };
    if fd < 3 {
        return -9;
    }
    let _saved = super::SavedErrno::new();
    let before = now();
    let mut gpu = 0u64;
    let rc = control(fd, client, object, Read::Time, &mut gpu);
    let after = now();
    if rc != 0 {
        return rc;
    }
    if let Some((sample, span)) = rupti_core::rm_proto::bracket(before, after, gpu) {
        unsafe {
            out.write(sample);
            width.write(span);
        }
        return 0;
    }
    -34
}
