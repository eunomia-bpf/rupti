// Borrowed sources and independent OpenRM clients share the same snapshot path.
use super::{
    common::valid,
    profiler::{
        release_domains, rupti_pm_exec, rupti_pm_open, rupti_pm_program, rupti_pm_start,
        rupti_pm_stop, rupti_pm_stream_enable, rupti_pm_update, rupti_rm_free, rupti_rm_map,
        rupti_rm_topology, rupti_rm_unmap, set_stream_credits, Mapping, Rm,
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
    rm_proto::{Alloc, Batch, Cursor, Sample, Stream, Topology},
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
    pub(crate) time: u64,
    pub(crate) words: [u32; 20],
    pub(crate) peak_warps: u32,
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

#[derive(Default)]
struct StreamAcc {
    get: u64,
    buf_size: u64,
    streaming: bool,
    has_pending: bool,
    cur_ts: u64,
    cur_words: [u32; 20],
}

// One root owns all child objects including the PMA allocations. Freeing it
// also unwinds partial allocations on any error along the setup path.
struct Client {
    root: Rm,
    gpu: i32,
    map_fd: i32,
    mapping: Mapping,
    channel: Option<u32>,
    programmed: Option<pma::Variant>,
    gpcs: u32,
    gpc_masks: [u32; 32],
    max_tpc: u32,
    armed_bases: [u32; 13],
    armed_count: usize,
    stream: StreamAcc,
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
            map_fd: -1,
            mapping: Mapping {
                device: 0,
                memory: 0,
                size: 0,
                linear: 0,
                address: core::ptr::null_mut(),
            },
            channel: None,
            programmed: None,
            gpcs: 0,
            gpc_masks: [0; 32],
            max_tpc: 0,
            armed_bases: [0; 13],
            armed_count: 0,
            stream: StreamAcc::default(),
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
        self.gpcs = top.gpcs;
        self.gpc_masks = top.masks;
        self.max_tpc = top.max_tpc;
        checked(set_stream_credits(&profiler, stream.channel, &top))?;
        let mut profile = [0; 9];
        checked(unsafe { rupti_pm_program(&profiler, &BOUNDS, &top, &mut profile) })?;
        self.programmed = Some(v);
        checked(unsafe { rupti_pm_stream_enable(&profiler, &BOUNDS, &top) })?;
        let extra = pma::pmm_extra_registers(v).ok_or(-95)?;
        let sms = if top.sms != 0 {
            top.sms
        } else {
            top.counts
                .iter()
                .take(top.gpcs as usize)
                .fold(0u32, |acc, &c| {
                    acc.saturating_add(u32::from(c).saturating_mul(2))
                })
        };
        if sms == 0 {
            return Err(-95);
        }
        let peak = pma::peak_warps(v, 1);
        if peak == 0 {
            return Err(-95);
        }
        let map_fd = open_node(b"/dev/nvidiactl\0")?;
        let mut mapping = Mapping {
            device: DEVICE,
            memory: BUFFER,
            size: stream.size as usize,
            linear: 0,
            address: core::ptr::null_mut(),
        };
        let map_rc = unsafe { rupti_rm_map(&self.root, map_fd, &mut mapping) };
        if map_rc != 0 {
            unsafe { close(map_fd) };
            return Err(map_rc);
        }
        self.map_fd = map_fd;
        self.mapping = mapping;
        self.stream.buf_size = stream.size;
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
            extra,
            peak,
            owned: Some(self),
        })
    }

    fn stop_periodic(&mut self) -> i32 {
        if !self.stream.streaming {
            return 0;
        }
        self.stream.streaming = false;
        let Some(v) = self.programmed else {
            return 0;
        };
        let profiler = self.profiler();
        let mut batch: Batch = unsafe { core::mem::zeroed() };
        batch.mode = 1;
        for i in 0..2 {
            if let Some((offset, value, mask)) = pma::pm_periodic_stop_write(v, i) {
                if let Some(op) = batch.ops.get_mut(batch.count as usize) {
                    op.op = 1;
                    op.offset = offset;
                    op.value = value;
                    op.mask = mask;
                    batch.count = batch.count.saturating_add(1);
                }
            }
        }
        if batch.count == 0 {
            return 0;
        }
        unsafe { rupti_pm_exec(&profiler, &BOUNDS, &mut batch) }
    }

    fn release(&mut self) -> i32 {
        let profiler = self.profiler();
        let mut rc = self.stop_periodic();
        if !self.mapping.address.is_null() {
            let unmap = unsafe { rupti_rm_unmap(&self.root, &mut self.mapping) };
            if rc == 0 {
                rc = unmap;
            }
        }
        if let Some(v) = self.programmed.take() {
            if self.armed_count > 0 {
                disarm_stream_units(&profiler, &self.armed_bases, self.armed_count);
                self.armed_count = 0;
            }
            let rel = release_domains(&profiler, v, &BOUNDS);
            if rc == 0 {
                rc = rel;
            }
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
            if self.map_fd >= 0 {
                close(self.map_fd);
                self.map_fd = -1;
            }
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

fn exec_batch_ops(profiler: &Rm, batch: &mut Batch, strict: bool) -> i32 {
    if batch.count == 0 {
        return 0;
    }
    let rc = unsafe { rupti_pm_exec(profiler, &BOUNDS, batch) };
    let ok = batch
        .ops
        .iter()
        .take(batch.count as usize)
        .all(|op| op.status == 0);
    batch.count = 0;
    if rc != 0 {
        rc
    } else if strict && !ok {
        -5
    } else {
        0
    }
}

fn push_write(batch: &mut Batch, offset: u32, value: u32, mask: u32) -> bool {
    let Some(op) = batch.ops.get_mut(batch.count as usize) else {
        return false;
    };
    *op = unsafe { core::mem::zeroed() };
    op.op = 1;
    op.offset = offset;
    op.value = value;
    op.mask = mask;
    batch.count = batch.count.saturating_add(1);
    true
}

fn program_stream_muxes(
    profiler: &Rm,
    v: pma::Variant,
    gpcs: u32,
    max_tpc: u32,
    masks: &[u32; 32],
) {
    let mut batch: Batch = unsafe { core::mem::zeroed() };
    batch.mode = 1;
    let mut i = 0u32;
    while let Some((off, val, mask)) = pma::pmm_unit_mux_write(v, i) {
        if !push_write(&mut batch, off, val, mask) {
            let _ = exec_batch_ops(profiler, &mut batch, false);
            let _ = push_write(&mut batch, off, val, mask);
        }
        i = i.saturating_add(1);
    }
    for group in 0..6u32 {
        let Some((gpc, _, local)) = pma::pmm_stream_tpc_slot(gpcs, max_tpc, masks, group) else {
            break;
        };
        let Some((off, val, mask)) = pma::pmm_tpc_mux_write(v, gpc, local, group) else {
            break;
        };
        if !push_write(&mut batch, off, val, mask) {
            let _ = exec_batch_ops(profiler, &mut batch, false);
            let _ = push_write(&mut batch, off, val, mask);
        }
    }
    let _ = exec_batch_ops(profiler, &mut batch, false);
}

fn program_stream_units(
    profiler: &Rm,
    v: pma::Variant,
    gpcs: u32,
    max_tpc: u32,
    masks: &[u32; 32],
    armed: &mut [u32; 13],
) -> usize {
    let mut batch: Batch = unsafe { core::mem::zeroed() };
    batch.mode = 1;
    let mut armed_count = 0usize;
    for slot in 0..13u32 {
        let (gpc, local_tpc) = match pma::pmm_stream_slot_tpc(slot) {
            Some(group) => {
                let Some((g, _, local)) = pma::pmm_stream_tpc_slot(gpcs, max_tpc, masks, group)
                else {
                    continue;
                };
                (g, local)
            }
            None => (0, 0),
        };
        let Some((base, profile, tag)) = pma::pmm_stream_unit(v, gpc, local_tpc, slot) else {
            continue;
        };
        let mut step = 0u32;
        while let Some((off, val)) = pma::pmm_metric_program_write(base, profile, tag, step) {
            let _ = push_write(&mut batch, off, val, u32::MAX);
            step = step.saturating_add(1);
        }
        let _ = exec_batch_ops(profiler, &mut batch, false);
        if let Some(entry) = armed.get_mut(armed_count) {
            *entry = base;
            armed_count += 1;
        }
    }
    armed_count
}

fn disarm_stream_units(profiler: &Rm, armed: &[u32; 13], count: usize) {
    let mut batch: Batch = unsafe { core::mem::zeroed() };
    batch.mode = 1;
    for &base in armed.iter().take(count) {
        let _ = push_write(&mut batch, base + 0x9c, 0, u32::MAX);
        let _ = push_write(&mut batch, base + 0x108, 0, u32::MAX);
    }
    let _ = exec_batch_ops(profiler, &mut batch, false);
}

fn exec_periodic_setup(
    profiler: &Rm,
    v: pma::Variant,
    gpcs: u32,
    max_tpc: u32,
    masks: &[u32; 32],
    interval_ns: u64,
    armed: &mut [u32; 13],
) -> Result<usize, i32> {
    if pma::pm_periodic_ticks(v, interval_ns).is_none() {
        return Err(if pma::pm_interval_valid(interval_ns) {
            -95
        } else {
            -22
        });
    }
    let Some(start_idx) = pma::pm_periodic_start_index(v) else {
        return Err(-95);
    };
    let mut batch: Batch = unsafe { core::mem::zeroed() };
    batch.mode = 1;
    let mut idx = 0u32;
    while idx < start_idx {
        let Some((offset, value, mask)) = pma::pm_periodic_setup_write(v, interval_ns, idx) else {
            break;
        };
        if !push_write(&mut batch, offset, value, mask) {
            return Err(-28);
        }
        idx = idx.saturating_add(1);
    }
    let rc = exec_batch_ops(profiler, &mut batch, true);
    if rc != 0 {
        return Err(rc);
    }
    program_stream_muxes(profiler, v, gpcs, max_tpc, masks);
    let armed_count = program_stream_units(profiler, v, gpcs, max_tpc, masks, armed);
    while let Some((offset, value, mask)) = pma::pm_periodic_setup_write(v, interval_ns, idx) {
        if !push_write(&mut batch, offset, value, mask) {
            return Err(-28);
        }
        idx = idx.saturating_add(1);
    }
    let rc = exec_batch_ops(profiler, &mut batch, true);
    if rc != 0 {
        disarm_stream_units(profiler, armed, armed_count);
        return Err(rc);
    }
    Ok(armed_count)
}

fn read_pma_packet(base: *const u8, offset: u64) -> [u32; 8] {
    let mut words = [0u32; 8];
    let src = unsafe { base.add(offset as usize) as *const u32 };
    for (i, w) in words.iter_mut().enumerate() {
        *w = unsafe { src.add(i).read_volatile() };
    }
    words
}

fn drain_span(
    base: *const u8,
    start: u64,
    len: u64,
    peak: u32,
    acc: &mut StreamAcc,
    out: &mut [FullSnapshot],
    emitted: &mut usize,
) -> u64 {
    let mut off = 0u64;
    while len.saturating_sub(off) >= 32 {
        let words = read_pma_packet(base, start.wrapping_add(off));
        let rec = pma::decode_pma_packet(&words);
        if rec.kind == 1 {
            if acc.has_pending {
                let Some(slot) = out.get_mut(*emitted) else {
                    return off;
                };
                *slot = FullSnapshot {
                    time: acc.cur_ts,
                    words: acc.cur_words,
                    peak_warps: peak,
                    reserved: 0,
                };
                *emitted = emitted.saturating_add(1);
            }
            acc.cur_words[4] = 0;
            acc.cur_ts = rec.timestamp_ns;
            acc.has_pending = true;
        } else if rec.kind == 2 {
            pma::pma_record_apply(&mut acc.cur_words, &rec);
        }
        off = off.saturating_add(32);
    }
    off
}

fn drain_client(active: &mut Active, out: &mut [FullSnapshot]) -> Result<(usize, bool), i32> {
    let peak = active.peak;
    let Some(client) = active.owned.as_mut() else {
        return Err(-19);
    };
    let Some(channel) = client.channel else {
        return Err(-19);
    };
    if client.mapping.address.is_null() || client.stream.buf_size < 32 {
        return Err(-19);
    }
    let profiler = client.profiler();
    let mut cur: Cursor = unsafe { core::mem::zeroed() };
    cur.channel = channel;
    cur.update = 1;
    cur.wait = 1;
    cur.request = 1;
    checked(unsafe { rupti_pm_update(&profiler, &mut cur) })?;
    let size = client.stream.buf_size;
    if cur.overflow != 0 {
        client.stream.get = cur.put.checked_rem(size).unwrap_or(0) & !31;
        client.stream.has_pending = false;
        client.stream.cur_words = [0; 20];
        return Ok((0, true));
    }
    let avail = cur.available & !31;
    let mut emitted = 0usize;
    let mut consumed = 0u64;
    if avail >= 32 {
        let Some((first, second, _)) = pma::span(client.stream.get, avail, size, false) else {
            return Err(-71);
        };
        core::sync::atomic::fence(Ordering::Acquire);
        let base = client.mapping.address as *const u8;
        let c1 = drain_span(
            base,
            client.stream.get,
            first,
            peak,
            &mut client.stream,
            out,
            &mut emitted,
        );
        consumed = c1;
        if c1 == first && second >= 32 {
            consumed += drain_span(base, 0, second, peak, &mut client.stream, out, &mut emitted);
        }
    }
    if consumed > 0 {
        let mut ack: Cursor = unsafe { core::mem::zeroed() };
        ack.channel = channel;
        ack.consumed = consumed;
        checked(unsafe { rupti_pm_update(&profiler, &mut ack) })?;
        client.stream.get = client
            .stream
            .get
            .wrapping_add(consumed)
            .checked_rem(size)
            .unwrap_or(0);
    }
    if !client.stream.streaming && client.stream.has_pending {
        if let Some(slot) = out.get_mut(emitted) {
            *slot = FullSnapshot {
                time: client.stream.cur_ts,
                words: client.stream.cur_words,
                peak_warps: peak,
                reserved: 0,
            };
            emitted = emitted.saturating_add(1);
            client.stream.has_pending = false;
        }
    }
    Ok((emitted, false))
}

#[no_mangle]
pub extern "C" fn rupti_pm_stream_start(ordinal: u32, interval_ns: u64) -> i32 {
    access(ordinal, |state| {
        let Some(active) = state.as_mut() else {
            return -19;
        };
        let Some(client) = active.owned.as_mut() else {
            return -19;
        };
        let Some(v) = client.programmed else {
            return -95;
        };
        let profiler = client.profiler();
        if client.armed_count > 0 {
            disarm_stream_units(&profiler, &client.armed_bases, client.armed_count);
            client.armed_count = 0;
        }
        let mut armed = [0u32; 13];
        match exec_periodic_setup(
            &profiler,
            v,
            client.gpcs,
            client.max_tpc,
            &client.gpc_masks,
            interval_ns,
            &mut armed,
        ) {
            Ok(armed_count) => {
                client.armed_bases = armed;
                client.armed_count = armed_count;
                client.stream.get = 0;
                client.stream.has_pending = false;
                client.stream.cur_ts = 0;
                client.stream.cur_words = [0; 20];
                client.stream.streaming = true;
                0
            }
            Err(rc) => rc,
        }
    })
}

#[no_mangle]
pub extern "C" fn rupti_pm_stream_stop(ordinal: u32) -> i32 {
    access(ordinal, |state| {
        let Some(active) = state.as_mut() else {
            return -19;
        };
        let Some(client) = active.owned.as_mut() else {
            return -19;
        };
        client.stop_periodic()
    })
}

#[no_mangle]
pub unsafe extern "C" fn rupti_pm_stream_drain(
    ordinal: u32,
    out: *mut FullSnapshot,
    max_out: usize,
    count_out: *mut usize,
    overflow_out: *mut i32,
) -> i32 {
    if !valid(count_out, 1) || !valid(overflow_out, 1) || (max_out > 0 && !valid(out, max_out)) {
        return -22;
    }
    let slice = if max_out == 0 {
        &mut [][..]
    } else {
        unsafe { core::slice::from_raw_parts_mut(out, max_out) }
    };
    access(ordinal, |state| {
        let Some(active) = state.as_mut() else {
            return -19;
        };
        match drain_client(active, slice) {
            Ok((count, overflow)) => {
                unsafe {
                    *count_out = count;
                    *overflow_out = i32::from(overflow);
                }
                0
            }
            Err(rc) => rc,
        }
    })
}
