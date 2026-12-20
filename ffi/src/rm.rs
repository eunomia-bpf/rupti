//! Linux x86-64 cold-path RM control. Caller supplies live RM client/subdevice
//! handles on a borrowed compatible fd. No resource reservation commands exist.
use core::arch::asm;
#[repr(C)]
struct Control {
    client: u32,
    object: u32,
    cmd: u32,
    flags: u32,
    params: u64,
    size: u32,
    status: u32,
}
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Sample {
    pub cpu: u64,
    pub gpu: u64,
}
#[repr(C)]
pub struct Correlation {
    pub clock: u8,
    pub count: u8,
    pad: [u8; 6],
    pub samples: [Sample; 16],
}
#[cfg(not(all(target_arch = "x86_64", target_os = "linux")))]
compile_error!("raw RM syscalls currently support Linux x86-64 only");
unsafe fn syscall(n: usize, a: usize, b: usize, c: usize) -> isize {
    let r: isize;
    unsafe {
        asm!("syscall",inlateout("rax") n as isize=>r,in("rdi") a,in("rsi") b,in("rdx") c,lateout("rcx") _,lateout("r11") _,options(nostack));
    }
    r
}
unsafe fn control(fd: i32, client: u32, object: u32, cmd: u32, p: *mut u8, size: u32) -> i32 {
    let mut c = Control {
        client,
        object,
        cmd,
        flags: 0,
        params: p as u64,
        size,
        status: u32::MAX,
    };
    let r = unsafe { syscall(16, fd as usize, 0xc020462a, &mut c as *mut _ as usize) };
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
    let fd = unsafe { syscall(2, p.as_ptr() as usize, 0x80002, 0) };
    if fd < 0 {
        return fd as i32;
    }
    let high = if fd < 3 {
        unsafe { syscall(72, fd as usize, 1030, 3) }
    } else {
        fd
    };
    unsafe {
        syscall(3, fd as usize, 0, 0);
        if high >= 3 && high != fd {
            syscall(3, high as usize, 0, 0);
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
    let mut p = Correlation {
        clock: 3,
        count: 2,
        pad: [0; 6],
        samples: [Sample::default(); 16],
    };
    let rc = unsafe {
        control(
            fd,
            client,
            object,
            0x20800406,
            &mut p as *mut _ as *mut u8,
            264,
        )
    };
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
    let rc = unsafe {
        control(
            fd,
            client,
            object,
            0x2080205a,
            &mut p as *mut _ as *mut u8,
            4,
        )
    };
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
    let before = now();
    let mut gpu = 0u64;
    let rc = unsafe {
        control(
            fd,
            client,
            object,
            0x20800403,
            &mut gpu as *mut _ as *mut u8,
            8,
        )
    };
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
