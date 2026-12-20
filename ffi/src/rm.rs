use core::arch::asm;
use rupti_core::rm_proto::{Correlation, Read, Sample, RM_CONTROL};

#[cfg(target_arch = "x86_64")]
const CALLS: (usize, usize, usize, usize) = (16, 257, 72, 3);
#[cfg(target_arch = "aarch64")]
const CALLS: (usize, usize, usize, usize) = (29, 56, 25, 57);

unsafe fn syscall(n: usize, a: usize, b: usize, c: usize) -> isize {
    let r: isize;
    unsafe {
        #[cfg(target_arch = "x86_64")]
        asm!("syscall",inlateout("rax") n as isize=>r,in("rdi") a,in("rsi") b,in("rdx") c,lateout("rcx") _,lateout("r11") _,options(nostack));
        #[cfg(target_arch = "aarch64")]
        asm!("svc 0",in("x8") n,inlateout("x0") a as isize=>r,in("x1") b,in("x2") c,options(nostack));
    }
    r
}
fn control<T>(fd: i32, client: u32, object: u32, read: Read, p: &mut T) -> i32 {
    let Some(mut c) = read.frame(
        client,
        object,
        p as *mut T as u64,
        core::mem::size_of::<T>(),
    ) else {
        return -22;
    };
    let r = unsafe { syscall(CALLS.0, fd as usize, RM_CONTROL, &mut c as *mut _ as usize) };
    if r < 0 {
        r as i32
    } else {
        c.status as i32
    }
}
/// Cold probe only. O_RDWR|O_CLOEXEC; duplicate to >=3 before immediate close.
#[no_mangle]
pub extern "C" fn rupti_rm_probe() -> i32 {
    let p = b"/dev/nvidiactl\0";
    let fd = unsafe { syscall(CALLS.1, (-100isize) as usize, p.as_ptr() as usize, 0x80002) };
    if fd < 0 {
        return fd as i32;
    }
    let high = if fd < 3 {
        unsafe { syscall(CALLS.2, fd as usize, 1030, 3) }
    } else {
        fd
    };
    unsafe {
        syscall(CALLS.3, fd as usize, 0, 0);
        if high >= 3 && high != fd {
            syscall(CALLS.3, high as usize, 0, 0);
        }
    };
    if high < 0 {
        high as i32
    } else {
        0
    }
}
#[no_mangle]
pub unsafe extern "C" fn rupti_rm_correlation(
    fd: i32,
    client: u32,
    object: u32,
    out: *mut Correlation,
) -> i32 {
    if out.is_null() {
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
#[no_mangle]
pub unsafe extern "C" fn rupti_rm_power_source(
    fd: i32,
    client: u32,
    object: u32,
    out: *mut u32,
) -> i32 {
    if out.is_null() {
        return -22;
    }
    let mut p = 0u32;
    let rc = control(fd, client, object, Read::Power, &mut p);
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
    now: extern "C" fn() -> u64,
    out: *mut Sample,
    width: *mut u64,
) -> i32 {
    if out.is_null() || width.is_null() {
        return -22;
    }
    let _saved = super::SavedErrno::new();
    let before = now();
    let mut gpu = 0u64;
    let rc = control(fd, client, object, Read::Time, &mut gpu);
    let after = now();
    if rc != 0 {
        return rc;
    }
    if let Some(span) = after.checked_sub(before) {
        if let Some(cpu) = before.checked_add(span / 2) {
            unsafe {
                out.write(Sample { cpu, gpu });
                width.write(span);
            }
            return 0;
        }
    }
    -34
}
use core::mem::{offset_of, size_of};
use rupti_core::rm_proto::Control;
const _: () = {
    assert!(
        size_of::<Control>() == 32
            && offset_of!(Control, cmd) == 8
            && offset_of!(Control, flags) == 12
    );
    assert!(
        offset_of!(Control, params) == 16
            && offset_of!(Control, size) == 24
            && offset_of!(Control, status) == 28
    );
    assert!(size_of::<Sample>() == 16 && offset_of!(Sample, gpu) == 8);
    assert!(
        size_of::<Correlation>() == 264
            && offset_of!(Correlation, count) == 1
            && offset_of!(Correlation, samples) == 8
    );
};
