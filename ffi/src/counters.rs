// A collector owns the programmed PMA session. Take a snapshot without
// retaining caller pointers or assuming a register map for the device.
use super::{
    common::valid,
    profiler::{rupti_pm_exec, Rm},
    rm::rupti_rm_sample,
    SavedErrno,
};
use core::{
    cell::UnsafeCell,
    sync::atomic::{AtomicBool, Ordering},
};
use rupti_core::{
    pma::ChipProfile,
    rm_proto::{Batch, Sample},
};

#[repr(C)]
pub struct Source {
    profiler: Rm,
    subdevice: u32,
    ordinal: u32,
    registers: [u32; 5],
    read_end: u32,
}
#[repr(C)]
pub struct Snapshot {
    time: u64,
    words: [u32; 5],
    reserved: u32,
}

struct Session(UnsafeCell<Option<(i32, Source)>>);
// Only the successful nonblocking claimant accesses the source.
unsafe impl Sync for Session {}
static SOURCE: Session = Session(UnsafeCell::new(None));
static BUSY: AtomicBool = AtomicBool::new(false);
extern "C" {
    fn getpid() -> i32;
}

#[no_mangle]
pub unsafe extern "C" fn rupti_pm_attach(source: *const Source) -> i32 {
    if !source.is_null() && !valid(source, 1) {
        return -22;
    }
    if BUSY.swap(true, Ordering::Acquire) {
        return -16;
    }
    let state = unsafe { &mut *SOURCE.0.get() };
    let rc = if source.is_null() {
        *state = None;
        0
    } else if state.is_some() {
        -16
    } else {
        let src = unsafe { &*source };
        if src.profiler.fd < 3
            || src.subdevice == 0
            || src.read_end < 4
            || src
                .registers
                .iter()
                .any(|&r| r & 3 != 0 || r > src.read_end - 4)
        {
            -22
        } else {
            *state = Some((unsafe { getpid() }, unsafe { source.read() }));
            0
        }
    };
    BUSY.store(false, Ordering::Release);
    rc
}

unsafe fn read(src: &Source, now: extern "C" fn() -> u64, out: &mut Snapshot) -> i32 {
    let bounds = ChipProfile {
        first: 0,
        read_end: src.read_end,
        write_end: 0,
    };
    let mut batch: Batch = unsafe { core::mem::zeroed() };
    batch.count = 5;
    batch.mode = 1;
    for (op, offset) in batch.ops.iter_mut().zip(src.registers) {
        op.offset = offset;
        op.mask = u32::MAX;
    }
    let rc = unsafe { rupti_pm_exec(&src.profiler, &bounds, &mut batch) };
    if rc != 0 {
        return rc;
    }
    if batch.count != 5 || batch.ops.iter().take(5).any(|op| op.status != 0) {
        return -5;
    }
    let mut time = Sample::default();
    let mut width = 0;
    let rc = unsafe {
        rupti_rm_sample(
            src.profiler.fd,
            src.profiler.client,
            src.subdevice,
            Some(now),
            &mut time,
            &mut width,
        )
    };
    if rc == 0 {
        let mut words = [0; 5];
        for (value, op) in words.iter_mut().zip(batch.ops.iter()) {
            *value = op.value;
        }
        *out = Snapshot {
            time: time.gpu,
            words,
            reserved: 0,
        };
    }
    rc
}

#[no_mangle]
pub unsafe extern "C" fn rupti_pm_snapshot(
    ordinal: u32,
    now: Option<extern "C" fn() -> u64>,
    out: *mut Snapshot,
) -> i32 {
    let Some(now) = now else { return -22 };
    if !valid(out, 1) {
        return -22;
    }
    let _saved = SavedErrno::new();
    if BUSY.swap(true, Ordering::Acquire) {
        return -16;
    }
    let status = match unsafe { &*SOURCE.0.get() } {
        Some((owner, src)) if *owner == unsafe { getpid() } && src.ordinal == ordinal => unsafe {
            read(src, now, &mut *out)
        },
        _ => -19,
    };
    BUSY.store(false, Ordering::Release);
    status
}
