// Borrowed sources and independent OpenRM clients share the same snapshot path.
use super::{
    common::valid,
    profiler::{
        release_domains, rupti_pm_exec, rupti_pm_open, rupti_pm_program, rupti_pm_start,
        rupti_pm_stop, rupti_pm_stream_enable, rupti_pm_topology_credits, rupti_rm_free,
        rupti_rm_topology, Rm,
    },
    rm::rupti_rm_sample,
    SavedErrno,
};
use core::{
    cell::UnsafeCell,
    sync::atomic::{AtomicBool, Ordering},
};
use rupti_core::{
    pma::{self, ChipProfile},
    rm_proto::{Alloc, Batch, Sample, Stream, Topology},
};

const MAX_GPUS: usize = 16;
const BOUNDS: ChipProfile = ChipProfile {
    first: 0,
    read_end: 0x2000000,
    write_end: 0x2000000,
};
const DEVICE: u32 = 0x10000001;
const SUB: u32 = 0x10000002;
const BUFFER: u32 = 0x30000002;
const AVAILABLE: u32 = 0x30000003;

#[repr(C)]
#[derive(Clone, Copy)]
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

#[repr(C)]
#[derive(Default)]
pub struct FullSnapshot {
    time: u64,
    words: [u32; 20],
    peak_warps: u32,
    reserved: u32,
}

struct Active {
    pid: i32,
    source: Source,
    extra: [u32; 15],
    peak: u32,
    owned: Option<Client>,
}

struct Slot {
    busy: AtomicBool,
    active: UnsafeCell<Option<Active>>,
}
// Only a successful claimant can touch the cell. A child cannot inherit
// ownership, even when fork happens in the middle of an RM transaction.
unsafe impl Sync for Slot {}
static SLOTS: [Slot; MAX_GPUS] = [const {
    Slot {
        busy: AtomicBool::new(false),
        active: UnsafeCell::new(None),
    }
}; MAX_GPUS];

extern "C" {
    fn getpid() -> i32;
    fn getpagesize() -> i32;
    fn close(fd: i32) -> i32;
}

fn access(ordinal: u32, f: impl FnOnce(&mut Option<Active>) -> i32) -> i32 {
    let Some(slot) = SLOTS.get(ordinal as usize) else {
        return -22;
    };
    let _saved = SavedErrno::new();
    if slot.busy.swap(true, Ordering::Acquire) {
        return -16;
    }
    let state = unsafe { &mut *slot.active.get() };
    let rc = if state.as_ref().is_some_and(|s| s.pid != unsafe { getpid() }) {
        -19
    } else {
        f(state)
    };
    slot.busy.store(false, Ordering::Release);
    rc
}

fn attach(source: Source, extra: [u32; 15], peak: u32) -> i32 {
    if source.profiler.fd < 3
        || source.subdevice == 0
        || source.read_end < 4
        || source
            .registers
            .iter()
            .chain(&extra)
            .any(|&r| r & 3 != 0 || r > source.read_end - 4)
    {
        return -22;
    }
    access(source.ordinal, |state| {
        if state.is_some() {
            return -16;
        }
        *state = Some(Active {
            pid: unsafe { getpid() },
            source,
            extra,
            peak,
            owned: None,
        });
        0
    })
}

#[no_mangle]
pub extern "C" fn rupti_pm_detach(ordinal: u32) -> i32 {
    access(ordinal, |state| {
        if state.as_ref().is_some_and(|s| s.owned.is_none()) {
            *state = None;
        }
        0
    })
}

#[no_mangle]
pub unsafe extern "C" fn rupti_pm_attach(source: *const Source) -> i32 {
    if source.is_null() {
        for ordinal in 0..MAX_GPUS as u32 {
            let rc = rupti_pm_detach(ordinal);
            if rc != 0 {
                return rc;
            }
        }
        return 0;
    }
    if !valid(source, 1) {
        return -22;
    }
    attach(unsafe { *source }, [0; 15], 0)
}

#[no_mangle]
pub unsafe extern "C" fn rupti_pm_attach_full(
    source: *const Source,
    extra: *const [u32; 15],
    peak: u32,
) -> i32 {
    if !valid(source, 1) || !valid(extra, 1) || peak == 0 {
        return -22;
    }
    attach(unsafe { *source }, unsafe { *extra }, peak)
}

fn read(active: &Active, now: extern "C" fn() -> u64, out: &mut FullSnapshot) -> i32 {
    let src = &active.source;
    let bounds = ChipProfile {
        first: 0,
        read_end: src.read_end,
        write_end: 0,
    };
    let mut batch: Batch = unsafe { core::mem::zeroed() };
    let count = if active.peak == 0 { 5 } else { 20 };
    batch.count = count;
    batch.mode = 1;
    for (op, offset) in batch
        .ops
        .iter_mut()
        .take(count as usize)
        .zip(src.registers.into_iter().chain(active.extra))
    {
        op.offset = offset;
        op.mask = u32::MAX;
    }
    let rc = unsafe { rupti_pm_exec(&src.profiler, &bounds, &mut batch) };
    if rc != 0 {
        return rc;
    }
    if batch.count != count
        || batch
            .ops
            .iter()
            .take(count as usize)
            .any(|op| op.status != 0)
    {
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
        *out = FullSnapshot {
            time: time.gpu,
            peak_warps: active.peak,
            ..Default::default()
        };
        for (value, op) in out.words.iter_mut().zip(&batch.ops) {
            *value = op.value;
        }
    }
    rc
}

#[no_mangle]
pub unsafe extern "C" fn rupti_pm_snapshot_full(
    ordinal: u32,
    now: Option<extern "C" fn() -> u64>,
    out: *mut FullSnapshot,
) -> i32 {
    let Some(now) = now else { return -22 };
    if !valid(out, 1) {
        return -22;
    }
    access(ordinal, |state| match state {
        Some(active) => read(active, now, unsafe { &mut *out }),
        None => -19,
    })
}

#[no_mangle]
pub unsafe extern "C" fn rupti_pm_snapshot(
    ordinal: u32,
    now: Option<extern "C" fn() -> u64>,
    out: *mut Snapshot,
) -> i32 {
    if !valid(out, 1) {
        return -22;
    }
    let mut full = FullSnapshot::default();
    let rc = unsafe { rupti_pm_snapshot_full(ordinal, now, &mut full) };
    if rc == 0 {
        let mut words = [0; 5];
        words.copy_from_slice(&full.words[..5]);
        unsafe {
            out.write(Snapshot {
                time: full.time,
                words,
                reserved: 0,
            })
        };
    }
    rc
}

fn checked(rc: i32) -> Result<(), i32> {
    if rc == 0 {
        Ok(())
    } else {
        Err(rc)
    }
}

fn open_node(path: &[u8]) -> Result<i32, i32> {
    #[cfg(target_arch = "x86_64")]
    const OPENAT: usize = 257;
    #[cfg(target_arch = "aarch64")]
    const OPENAT: usize = 56;
    // Absolute path, O_RDWR | O_CLOEXEC, no creation mode.
    let fd = unsafe {
        super::rm::syscall(
            OPENAT,
            (-100isize) as usize,
            path.as_ptr() as usize,
            2 | 0x80000,
        )
    } as i32;
    if fd < 0 {
        return Err(fd);
    }
    if fd < 3 {
        unsafe { close(fd) };
        return Err(-9);
    }
    Ok(fd)
}

// One root owns all child objects including the PMA allocations. Freeing it
// also unwinds partial allocations on any error along the setup path.
struct Client {
    root: Rm,
    gpu: i32,
    channel: Option<u32>,
    programmed: Option<pma::Variant>,
}
impl Client {
    fn profiler(&self) -> Rm {
        Rm {
            parent: SUB,
            object: 0x30000001,
            ..self.root
        }
    }
    fn create() -> Result<Self, i32> {
        let fd = open_node(b"/dev/nvidiactl\0")?;
        let mut client = Self {
            root: Rm {
                fd,
                client: 0,
                parent: 0,
                object: 0,
            },
            gpu: -1,
            channel: None,
            programmed: None,
        };
        let mut arg = 0u32;
        let mut a = Alloc {
            client: 0,
            parent: 0,
            object: 0,
            class: 0x41,
            params: &mut arg as *mut _ as u64,
            len: 4,
            status: u32::MAX,
        };
        let rc = client.root.io(0xc020462b, &mut a, |a| a.status);
        if rc != 0 {
            a.params = 0;
            a.len = 0;
            a.object = 0;
            checked(client.root.io(0xc020462b, &mut a, |a| a.status))?;
        }
        if a.object == 0 {
            return Err(-71);
        }
        client.root.client = a.object;
        client.root.object = a.object;
        Ok(client)
    }

    fn device(&mut self, ordinal: u32) -> Result<Topology, i32> {
        let mut ids = [u32::MAX; 32];
        checked(self.root.cmd(0x201, &mut ids))?;
        let mut info = [0u32; 8];
        let mut found = false;
        for id in ids {
            if id == u32::MAX {
                continue;
            }
            info = [0; 8];
            info[0] = id;
            if self.root.cmd(0x205, &mut info) == 0 && info[2] == ordinal {
                found = true;
                break;
            }
        }
        if !found || info[6] > 255 {
            return Err(-19);
        }
        let mut path = *b"/dev/nvidia000\0";
        let mut pos = 11;
        for div in [100, 10, 1] {
            if info[6] >= div || div == 1 {
                *path.get_mut(pos).ok_or(-22)? = b'0' + (info[6] / div % 10) as u8;
                pos += 1;
            }
        }
        *path.get_mut(pos).ok_or(-22)? = 0;
        self.gpu = open_node(&path)?;
        let dev = Rm {
            parent: self.root.client,
            object: DEVICE,
            ..self.root
        };
        let mut args = [0u64; 7];
        args[0] = info[2] as u64;
        checked(dev.alloc(0x80, &mut args))?;
        let sub = Rm {
            parent: DEVICE,
            object: SUB,
            ..self.root
        };
        checked(sub.alloc(0x2080, &mut info[3]))?;
        let mut top = Topology::default();
        checked(unsafe { rupti_rm_topology(&sub, &mut top) })?;
        Ok(top)
    }

    fn allocate(&self, object: u32, size: u64, page: u64) -> Result<(), i32> {
        // NV_MEMORY_ALLOCATION_PARAMS, identical to alloc_pma in the probe.
        let mut mem = [0u64; 16];
        mem[0] = DEVICE as u64;
        mem[1] = 0xc000;
        let attr2 = if object == AVAILABLE { 0x400009u64 } else { 9 };
        mem[3] = 0x2b000000 | (attr2 << 32);
        mem[8] = size;
        mem[9] = page;
        checked(
            Rm {
                parent: DEVICE,
                object,
                ..self.root
            }
            .alloc(0x3e, &mut mem),
        )
    }

    fn setup(mut self, ordinal: u32) -> Result<Active, i32> {
        let top = self.device(ordinal)?;
        let v = pma::variant(top.architecture, top.implementation).ok_or(-95)?;
        let profiler = self.profiler();
        checked(unsafe { rupti_pm_open(&profiler, 0, 0, 0) })?;
        let page = unsafe { getpagesize() };
        if page <= 0 {
            return Err(-22);
        }
        let mut stream: Stream = unsafe { core::mem::zeroed() };
        stream.size = if matches!(v, pma::Variant::Gb100) {
            64 << 20
        } else {
            32 << 20
        };
        stream.mem = BUFFER;
        stream.available = AVAILABLE;
        self.allocate(BUFFER, stream.size, page as u64)?;
        self.allocate(AVAILABLE, page as u64, page as u64)?;
        checked(unsafe { rupti_pm_start(&profiler, &mut stream, 0) })?;
        self.channel = Some(stream.channel);
        checked(unsafe { rupti_pm_topology_credits(&profiler, stream.channel, &top) })?;
        let mut profile = [0; 9];
        checked(unsafe { rupti_pm_program(&profiler, &BOUNDS, &top, &mut profile) })?;
        self.programmed = Some(v);
        checked(unsafe { rupti_pm_stream_enable(&profiler, &BOUNDS, &top) })?;
        let mut registers = [0; 5];
        registers.copy_from_slice(&profile[4..]);
        Ok(Active {
            pid: unsafe { getpid() },
            source: Source {
                profiler,
                subdevice: SUB,
                ordinal,
                registers,
                read_end: BOUNDS.read_end,
            },
            extra: [0; 15],
            peak: 0,
            owned: Some(self),
        })
    }

    fn release(&mut self) -> i32 {
        let profiler = self.profiler();
        let mut rc = 0;
        if let Some(v) = self.programmed.take() {
            rc = release_domains(&profiler, v, &BOUNDS);
        }
        if let Some(channel) = self.channel.take() {
            let stop = unsafe { rupti_pm_stop(&profiler, channel, 0) };
            if rc == 0 {
                rc = stop;
            }
        }
        if self.root.client != 0 {
            let free = unsafe { rupti_rm_free(&self.root) };
            self.root.client = 0;
            if rc == 0 {
                rc = free;
            }
        }
        rc
    }
}
impl Drop for Client {
    fn drop(&mut self) {
        self.release();
        unsafe {
            if self.gpu >= 0 {
                close(self.gpu);
            }
            close(self.root.fd);
        }
    }
}

#[no_mangle]
pub extern "C" fn rupti_pm_auto_open(ordinal: u32) -> i32 {
    access(ordinal, |slot| {
        if slot.is_some() {
            return 0;
        }
        match Client::create().and_then(|client| client.setup(ordinal)) {
            Ok(active) => {
                *slot = Some(active);
                0
            }
            Err(rc) => rc,
        }
    })
}

#[no_mangle]
pub extern "C" fn rupti_pm_auto_close(ordinal: u32) -> i32 {
    access(ordinal, |slot| {
        if let Some(client) = slot.as_mut().and_then(|s| s.owned.as_mut()) {
            let rc = client.release();
            *slot = None;
            return rc;
        }
        0
    })
}
