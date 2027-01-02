// Borrowed sources and independent OpenRM clients share the same snapshot path.
pub use super::counter_ops::{FullSnapshot, Snapshot, Source};
use super::{
    common::valid,
    counter_ops::{
        attach_slot_ops, auto_close_slot_ops, auto_open_slot_ops, cuda_pci_status, detach_slot_ops,
        drain_status, read_snapshot_ops, slot_pid_matches, stream_drain_slot_ops,
        stream_start_slot_ops, stream_stop_slot_ops, truncate_snapshot, validate_source,
        ActiveState, CounterOs, GpuOs, MAX_GPUS,
    },
    profiler::{
        release_domains, rupti_pm_exec, rupti_pm_open, rupti_pm_start, rupti_pm_stream_enable,
        rupti_pm_update, rupti_rm_free, rupti_rm_map, rupti_rm_topology, rupti_rm_unmap,
        set_stream_credits, Mapping, Rm, SysProfilerOs,
    },
    profiler_ops::{pm_program_ops, release_stream_ops, MapState, RmIds},
    rm::rupti_rm_sample,
    SavedErrno,
};
use crate::{
    pma::{self, ChipProfile},
    rm_proto::{
        Alloc, Batch, CardInfo, Cursor, PciInfo, Sample, Stream, Topology, NV_ESC_CARD_INFO,
    },
};
use core::{
    cell::UnsafeCell,
    sync::atomic::{AtomicBool, AtomicI32, AtomicU32, AtomicU64, Ordering},
};

static PEAK_GEN_SEED: AtomicU64 = AtomicU64::new(0);
static NEXT_PEAK_GEN: AtomicU64 = AtomicU64::new(1);

struct Slot {
    busy: AtomicBool,
    // Writers hold busy. Odd sequence numbers cover changes to collector identity or rates.
    peak_seq: AtomicU64,
    // Positive owner PID while live, its negative during teardown, zero when empty.
    peak_pid: AtomicI32,
    peak_gen: AtomicU64,
    peak_dram_bps: AtomicU64,
    peak_lts_sps: AtomicU64,
    lts_count: AtomicU32,
    active: UnsafeCell<Option<ActiveState>>,
}
// Only a successful claimant can touch the cell. A child cannot inherit
// ownership, even when fork happens in the middle of an RM transaction.
unsafe impl Sync for Slot {}
static SLOTS: [Slot; MAX_GPUS] = [const {
    Slot {
        busy: AtomicBool::new(false),
        peak_seq: AtomicU64::new(0),
        peak_pid: AtomicI32::new(0),
        peak_gen: AtomicU64::new(0),
        peak_dram_bps: AtomicU64::new(0),
        peak_lts_sps: AtomicU64::new(0),
        lts_count: AtomicU32::new(0),
        active: UnsafeCell::new(None),
    }
}; MAX_GPUS];

type DevGetFn = unsafe extern "C" fn(*mut i32, i32) -> i32;
type GetDevAttrFn = unsafe extern "C" fn(*mut i32, i32, i32) -> i32;

extern "C" {
    fn getpid() -> i32;
    fn getpagesize() -> i32;
    fn clock_gettime(clock: i32, ts: *mut [i64; 2]) -> i32;
    fn dl_iterate_phdr(
        callback: unsafe extern "C" fn(*const PhdrInfo, usize, *mut u64) -> i32,
        data: *mut u64,
    ) -> i32;
}

unsafe fn fn_from_ptr<F: Copy>(ptr: *mut core::ffi::c_void) -> Option<F> {
    if ptr.is_null() || core::mem::size_of::<F>() != core::mem::size_of::<*mut core::ffi::c_void>()
    {
        return None;
    }
    let mut out = core::mem::MaybeUninit::<F>::uninit();
    unsafe {
        core::ptr::copy_nonoverlapping(
            (&ptr as *const *mut core::ffi::c_void).cast::<u8>(),
            out.as_mut_ptr().cast::<u8>(),
            core::mem::size_of::<F>(),
        );
        Some(out.assume_init())
    }
}

pub(super) fn rm_from_ids(id: RmIds) -> Rm {
    Rm {
        fd: id.fd,
        client: id.client,
        parent: id.parent,
        object: id.object,
    }
}

pub(super) fn raw_open_node(path: &[u8]) -> i32 {
    #[cfg(target_arch = "x86_64")]
    const OPENAT: usize = 257;
    #[cfg(target_arch = "aarch64")]
    const OPENAT: usize = 56;
    #[cfg(target_arch = "x86_64")]
    const FCNTL: usize = 72;
    #[cfg(target_arch = "aarch64")]
    const FCNTL: usize = 25;
    // Absolute path, O_RDWR | O_CLOEXEC, no creation mode.
    let fd = unsafe {
        super::rm::syscall(
            OPENAT,
            (-100isize) as usize,
            path.as_ptr() as usize,
            2 | 0x80000,
        ) as i32
    };
    if (0..3).contains(&fd) {
        // Raw syscalls already return negative errno on failure.
        unsafe {
            let dup =
                super::rm::syscall(FCNTL, fd as usize, super::gpu::F_DUPFD_CLOEXEC as usize, 3);
            super::rm::close(fd);
            return dup as i32;
        }
    }
    fd
}

type CudaDevice = Result<(GetDevAttrFn, i32), i32>;

pub(super) struct SysCounterOs {
    pub(super) now: Option<extern "C" fn() -> u64>,
    pub(super) cuda: CudaDevice,
}

fn cuda_device(lib: *mut core::ffi::c_void, ordinal: u32) -> CudaDevice {
    let get = unsafe { fn_from_ptr::<DevGetFn>(super::rm::dlsym(lib, c"cuDeviceGet".as_ptr())) };
    let attr = unsafe {
        fn_from_ptr::<GetDevAttrFn>(super::rm::dlsym(lib, c"cuDeviceGetAttribute".as_ptr()))
    };
    let (Some(get_dev), Some(get_attr)) = (get, attr) else {
        return Err(1);
    };
    let mut dev = 0;
    let rc = cuda_pci_status(unsafe { get_dev(&mut dev, ordinal as i32) });
    if rc != 0 {
        return Err(rc);
    }
    Ok((get_attr, dev))
}

// Keep one driver reference across PCI discovery and the memory queries.
pub(super) fn with_cuda(ordinal: u32, f: impl FnOnce(CudaDevice) -> i32) -> i32 {
    // RTLD_LAZY | RTLD_NOLOAD
    let lib = unsafe { super::rm::dlopen(c"libcuda.so.1".as_ptr(), 5) };
    if lib.is_null() {
        return f(Err(1));
    }
    let rc = f(cuda_device(lib, ordinal));
    unsafe { super::rm::dlclose(lib) };
    rc
}

fn cuda_pci(get_attr: GetDevAttrFn, dev: i32) -> (i32, u32, u16, u16) {
    let (mut dom, mut bus, mut slot) = (0, 0, 0);
    for (out, key) in [(&mut dom, 50), (&mut bus, 33), (&mut slot, 34)] {
        let rc = cuda_pci_status(unsafe { get_attr(out, key, dev) });
        if rc != 0 {
            return (rc, 0, 0, 0);
        }
    }
    match (u32::try_from(dom), u16::try_from(bus), u16::try_from(slot)) {
        (Ok(d), Ok(b), Ok(s)) => (0, d, b, s),
        _ => (-5, 0, 0, 0),
    }
}

impl GpuOs for SysCounterOs {
    fn open_nvidiactl(&mut self) -> i32 {
        raw_open_node(b"/dev/nvidiactl\0")
    }
    fn open_nvidia_minor(&mut self, path: &[u8; 15], minor: u32) -> i32 {
        super::gpu::open_nvidia_minor(self, raw_open_node(path), minor, super::rm::fd_stat)
    }
    fn nvidia_minor_exists(&mut self, path: &[u8; 15], minor: u32) -> i32 {
        super::rm::minor_exists(path, minor)
    }
    fn cuda_visible_ordinal(&mut self, ordinal: u32, count: u32) -> (i32, u32) {
        unsafe {
            let env = super::rm::getenv(c"CUDA_VISIBLE_DEVICES".as_ptr());
            super::gpu::visible_ordinal(env, ordinal, count)
        }
    }
    fn cuda_pci_bus_order(&mut self) -> bool {
        unsafe {
            let env = super::rm::getenv(c"CUDA_DEVICE_ORDER".as_ptr());
            super::gpu::pci_bus_order(env)
        }
    }
    fn close_fd(&mut self, fd: i32) {
        unsafe { super::rm::close(fd) };
    }
    fn rm_alloc_root(&mut self, fd: i32, with_params: bool) -> (i32, u32) {
        let mut arg = 0u32;
        let mut a = Alloc {
            client: 0,
            parent: 0,
            object: 0,
            class: 0x41,
            params: if with_params {
                &mut arg as *mut _ as u64
            } else {
                0
            },
            len: if with_params { 4 } else { 0 },
            status: u32::MAX,
        };
        let root = Rm {
            fd,
            client: 0,
            parent: 0,
            object: 0,
        };
        let rc = root.io(0xc020462b, &mut a, |p| p.status);
        (rc, a.object)
    }
    fn cuda_device_pci(&mut self, _ordinal: u32) -> (i32, u32, u16, u16) {
        match self.cuda {
            Ok((attr, dev)) => cuda_pci(attr, dev),
            Err(rc) => (rc, 0, 0, 0),
        }
    }
    fn rm_card_info(&mut self, fd: i32) -> (i32, [CardInfo; 32]) {
        for _ in 0..64 {
            let mut cards = [CardInfo::default(); 32];
            let rc = unsafe {
                super::rm::syscall(
                    super::rm::IOCTL,
                    fd as usize,
                    NV_ESC_CARD_INFO,
                    cards.as_mut_ptr() as usize,
                )
            };
            if rc == 0 {
                return (0, cards);
            }
            if rc != -4 {
                return (
                    i32::try_from(rc).ok().filter(|&e| e < 0).unwrap_or(-5),
                    cards,
                );
            }
        }
        (-4, [CardInfo::default(); 32])
    }
    fn rm_gpu_ids(&mut self, root: RmIds) -> (i32, [u32; 32]) {
        let mut ids = [u32::MAX; 32];
        let rc = rm_from_ids(root).cmd(0x201, &mut ids);
        (rc, ids)
    }
    fn rm_gpu_pci_info(&mut self, root: RmIds, id: u32) -> (i32, u32, u16, u16) {
        let mut pci = PciInfo {
            id,
            domain: 0,
            bus: 0,
            slot: 0,
        };
        let rc = rm_from_ids(root).cmd(0x21b, &mut pci);
        (rc, pci.domain, pci.bus, pci.slot)
    }
    fn rm_gpu_info(&mut self, root: RmIds, id: u32) -> (i32, [u32; 8]) {
        let mut info = [0u32; 8];
        info[0] = id;
        let rc = rm_from_ids(root).cmd(0x205, &mut info);
        (rc, info)
    }
    fn rm_alloc_dev(&mut self, root: RmIds, dev_obj: u32, instance: u64) -> i32 {
        let dev = Rm {
            parent: root.client,
            object: dev_obj,
            ..rm_from_ids(root)
        };
        let mut args = [0u64; 7];
        args[0] = instance;
        dev.alloc(0x80, &mut args)
    }
    fn rm_alloc_sub(&mut self, root: RmIds, dev_obj: u32, sub_obj: u32, mut sub_idx: u32) -> i32 {
        let sub = Rm {
            parent: dev_obj,
            object: sub_obj,
            ..rm_from_ids(root)
        };
        sub.alloc(0x2080, &mut sub_idx)
    }
    fn rm_free(&mut self, id: RmIds) -> i32 {
        unsafe { rupti_rm_free(&rm_from_ids(id)) }
    }
}

fn legacy_memory_abi() -> bool {
    let [a, b, c, dot] = super::rm::driver_prefix();
    a.is_ascii_digit()
        && b.is_ascii_digit()
        && c.is_ascii_digit()
        && dot == b'.'
        && [a, b, c] < *b"545"
}

impl CounterOs for SysCounterOs {
    fn getpid(&self) -> i32 {
        unsafe { getpid() }
    }
    fn getpagesize(&self) -> i32 {
        unsafe { getpagesize() }
    }
    fn rm_alloc_mem(
        &mut self,
        root: RmIds,
        dev_obj: u32,
        obj: u32,
        size: u64,
        page: u64,
        attr2: u64,
    ) -> i32 {
        // Class-based copies can span 128 bytes even with the legacy wire length.
        let mut mem = [0u64; 16];
        mem[0] = dev_obj as u64;
        mem[1] = 0xc000;
        // PAGE_SIZE_DEFAULT lets RM use the host page size, including 4 KiB on R535.
        mem[3] = 0x2a000000 | (attr2 << 32);
        mem[8] = size;
        mem[9] = page;
        let rm = Rm {
            parent: dev_obj,
            object: obj,
            ..rm_from_ids(root)
        };
        let mut legacy = mem;
        let rc = rm.alloc_prefix(0x3e, &mut mem, 128);
        if (rc != 0x40 && rc != 0x3a) || !legacy_memory_abi() {
            return rc;
        }
        if rm.alloc_prefix(0x3e, &mut legacy, 120) == 0 {
            0
        } else {
            rc
        }
    }
    fn rm_topology(&mut self, sub: RmIds) -> (i32, Topology) {
        let mut top = Topology::default();
        let rc = unsafe { rupti_rm_topology(&rm_from_ids(sub), &mut top) };
        (rc, top)
    }
    fn pm_open(&mut self, prof: RmIds) -> i32 {
        unsafe { rupti_pm_open(&rm_from_ids(prof), 0, 0, 0) }
    }
    fn pm_start(&mut self, prof: RmIds, stream: &mut Stream) -> i32 {
        unsafe { rupti_pm_start(&rm_from_ids(prof), stream, 0) }
    }
    fn pm_stop(&mut self, prof: RmIds, channel: u32, remaining: &mut u8) -> i32 {
        release_stream_ops(&mut SysProfilerOs, prof, channel, remaining)
    }
    fn set_stream_credits(&mut self, prof: RmIds, channel: u32, top: &Topology) -> i32 {
        set_stream_credits(&rm_from_ids(prof), channel, top)
    }
    fn pm_program(
        &mut self,
        prof: RmIds,
        bounds: &ChipProfile,
        top: &Topology,
    ) -> (i32, [u32; 9], u32) {
        let sub = Rm {
            object: prof.parent,
            ..rm_from_ids(prof)
        };
        let v = pma::variant(top.architecture, top.implementation);
        let mut integrated = 0;
        let discrete = pma::is_discrete_dram_device(
            v,
            self.cuda.ok().and_then(|(attr, dev)| {
                (unsafe { attr(&mut integrated, 18, dev) } == 0).then_some(integrated as u32)
            }),
        );
        // FB_GET_INFO_V2: active FBP, partition (FBPA), and LTC counts.
        // The published per-chip windows cover FBP0. A count alone does
        // not establish the physical index or a stride for further FBPs.
        let count = fb_query(&sub, 0x19);
        let fbp0 = count == 1 && fb_query(&sub, 0x1a) == 1;
        let available = pma::available_units(
            u32::from(fbp0),
            fb_query(&sub, 4),
            fb_query(&sub, 0x22),
            discrete,
        );
        let (rc, profile) = pm_program_ops(&mut SysProfilerOs, prof, bounds, top, available);
        (rc, profile.unwrap_or_default(), available)
    }
    fn pm_stream_enable(&mut self, prof: RmIds, bounds: &ChipProfile, top: &Topology) -> i32 {
        unsafe { rupti_pm_stream_enable(&rm_from_ids(prof), bounds, top) }
    }
    fn pm_exec(&mut self, prof: RmIds, bounds: &ChipProfile, batch: &mut Batch) -> i32 {
        unsafe { rupti_pm_exec(&rm_from_ids(prof), bounds, batch) }
    }
    fn pm_update(&mut self, prof: RmIds, cur: &mut Cursor) -> i32 {
        unsafe { rupti_pm_update(&rm_from_ids(prof), cur) }
    }
    fn rm_map(&mut self, root: RmIds, fd: i32, map: &mut MapState) -> i32 {
        let mut m = Mapping {
            device: map.device,
            memory: map.memory,
            size: map.size,
            linear: map.linear,
            address: map.address as *mut u8,
        };
        let rc = unsafe { rupti_rm_map(&rm_from_ids(root), fd, &mut m) };
        map.linear = m.linear;
        map.address = m.address as usize;
        rc
    }
    fn rm_unmap(&mut self, root: RmIds, map: &mut MapState) -> i32 {
        let mut m = Mapping {
            device: map.device,
            memory: map.memory,
            size: map.size,
            linear: map.linear,
            address: map.address as *mut u8,
        };
        let rc = unsafe { rupti_rm_unmap(&rm_from_ids(root), &mut m) };
        map.linear = m.linear;
        map.address = m.address as usize;
        rc
    }
    fn release_domains(
        &mut self,
        prof: RmIds,
        v: pma::Variant,
        bounds: &ChipProfile,
        topo: (u32, u32, &[u32; 32]),
        available: u32,
    ) -> i32 {
        release_domains(&rm_from_ids(prof), v, bounds, topo, available)
    }
    fn rm_sample_gpu(&mut self, fd: i32, client: u32, subdevice: u32) -> (i32, u64) {
        let mut time = Sample::default();
        let mut width = 0u64;
        let rc = unsafe { rupti_rm_sample(fd, client, subdevice, self.now, &mut time, &mut width) };
        (rc, time.gpu)
    }
    fn acquire_fence(&mut self) {
        core::sync::atomic::fence(Ordering::Acquire);
    }
    fn read_pma_packet(&self, base: usize, offset: u64) -> [u32; 8] {
        let mut words = [0u32; 8];
        let src = unsafe { (base as *const u8).add(offset as usize) as *const u32 };
        for (i, w) in words.iter_mut().enumerate() {
            *w = unsafe { src.add(i).read_volatile() };
        }
        words
    }
}

fn access(ordinal: u32, f: impl FnOnce(&Slot, &mut Option<ActiveState>) -> i32) -> i32 {
    let Some(slot) = SLOTS.get(ordinal as usize) else {
        return -22;
    };
    let _saved = SavedErrno::new();
    if slot.busy.swap(true, Ordering::Acquire) {
        return -16;
    }
    let state = unsafe { &mut *slot.active.get() };
    let rc = if !slot_pid_matches(state, unsafe { getpid() }) {
        -19
    } else {
        f(slot, state)
    };
    slot.busy.store(false, Ordering::Release);
    rc
}

fn attach(source: Source, extra: [u32; 15], peak: u32) -> i32 {
    if !validate_source(&source, &extra) {
        return -22;
    }
    access(source.ordinal, |slot, state| {
        let rc = attach_slot_ops(state, unsafe { getpid() }, source, extra, peak);
        if rc != 0 {
            return rc;
        }
        with_cuda(source.ordinal, |cuda| {
            publish_peaks(slot, state, cuda);
            0
        })
    })
}

#[no_mangle]
pub extern "C" fn rupti_pm_detach(ordinal: u32) -> i32 {
    access(ordinal, |slot, state| {
        if closing(state) {
            return -16;
        }
        let rc = detach_slot_ops(state);
        if state.is_none() {
            clear_peaks(slot);
        }
        rc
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

#[no_mangle]
pub unsafe extern "C" fn rupti_pm_snapshot_full(
    ordinal: u32,
    now: Option<extern "C" fn() -> u64>,
    out: *mut FullSnapshot,
) -> i32 {
    if now.is_none() || !valid(out, 1) {
        return -22;
    }
    let mut os = SysCounterOs { now, cuda: Err(1) };
    access(ordinal, |_, state| match state {
        Some(active) => {
            let (rc, snap) = read_snapshot_ops(&mut os, active);
            if rc == 0 {
                if let Some(full) = snap {
                    unsafe { out.write(full) };
                }
            }
            rc
        }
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
        unsafe { out.write(truncate_snapshot(&full)) };
    }
    rc
}

fn fb_info(src: &Source, index: u32) -> u32 {
    let sub = Rm {
        object: src.subdevice,
        ..rm_from_ids(src.profiler)
    };
    fb_query(&sub, index)
}

fn fb_query(sub: &Rm, index: u32) -> u32 {
    use crate::rm_proto::{FbInfoEntry, FbInfoV2, FB_GET_INFO_V2};
    // Request independently so an unsupported index cannot hide the other result.
    let mut frame = FbInfoV2 {
        list_size: 1,
        entries: [FbInfoEntry::default(); 128],
    };
    frame.entries[0].index = index;
    if sub.cmd(FB_GET_INFO_V2, &mut frame) == 0
        && frame.list_size == 1
        && frame.entries[0].index == index
    {
        frame.entries[0].data
    } else {
        0
    }
}

fn fb_bus_width(src: &Source) -> u32 {
    fb_info(src, crate::rm_proto::FB_BUS_WIDTH)
}

fn fb_lts_count(src: &Source) -> u32 {
    fb_info(src, crate::rm_proto::FB_LTS_COUNT)
}

fn memory_attributes(cuda: CudaDevice, width: u32, variant: Option<pma::Variant>) -> (u32, u32) {
    const INTEGRATED: i32 = 18;
    const MEMORY_CLOCK_RATE: i32 = 36;
    const GLOBAL_MEMORY_BUS_WIDTH: i32 = 37;
    let Ok((attr, dev)) = cuda else {
        return (0, 0);
    };
    let read = |key| {
        let mut value = 0;
        if unsafe { attr(&mut value, key, dev) } == 0 && value >= 0 {
            Some(value as u32)
        } else {
            None
        }
    };
    if !pma::is_discrete_dram_device(variant, read(INTEGRATED)) {
        return (0, 0);
    }
    let khz = read(MEMORY_CLOCK_RATE).unwrap_or(0);
    let bits = if width != 0 {
        width
    } else {
        read(GLOBAL_MEMORY_BUS_WIDTH).unwrap_or(0)
    };
    (bits, khz)
}

// Linux dl_phdr_info through dlpi_adds. The loader counts additions across
// unloads, even when the same address and clock tick are reused.
#[repr(C)]
struct PhdrInfo {
    addr: usize,
    name: *const u8,
    phdr: *const u8,
    phnum: u16,
    adds: u64,
}

unsafe extern "C" fn load_count(info: *const PhdrInfo, size: usize, out: *mut u64) -> i32 {
    if size >= core::mem::size_of::<PhdrInfo>() {
        unsafe { *out = (*info).adds };
    }
    1
}

fn next_peak_gen() -> u64 {
    let mut seed = PEAK_GEN_SEED.load(Ordering::Relaxed);
    if seed == 0 {
        let mut loads = 0;
        unsafe { dl_iterate_phdr(load_count, &mut loads) };
        let epoch = if loads != 0 {
            loads << 1
        } else {
            // Older loaders may omit dlpi_adds.
            const CLOCK_MONOTONIC: i32 = 1;
            let mut ts = [0; 2];
            unsafe { clock_gettime(CLOCK_MONOTONIC, &mut ts) };
            (ts[0] as u64)
                .wrapping_mul(1_000_000_000)
                .wrapping_add(ts[1] as u64)
        };
        // Concurrent loader namespaces can observe the same load count.
        let instance = &PEAK_GEN_SEED as *const AtomicU64 as usize as u64;
        let candidate = ((epoch ^ instance ^ (instance >> 32)) & 0xffff_ffff) | 1;
        seed = match PEAK_GEN_SEED.compare_exchange(
            0,
            candidate,
            Ordering::Relaxed,
            Ordering::Relaxed,
        ) {
            Ok(_) => candidate,
            Err(winner) => winner,
        };
    }
    let seq = NEXT_PEAK_GEN.fetch_add(1, Ordering::Relaxed);
    (seed << 32) | (seq & 0xffff_ffff)
}

fn publish_peaks(slot: &Slot, state: &Option<ActiveState>, cuda: CudaDevice) {
    let Some(active) = state else { return };
    let width = fb_bus_width(&active.source);
    let count = fb_lts_count(&active.source);
    let variant = active.owned.as_ref().and_then(|client| client.programmed);
    let (bits, khz) = memory_attributes(cuda, width, variant);
    let dram = pma::peak_dram_bytes_per_sec(bits, khz);
    // Only the drainer uses the slice count, under the same slot lock.
    slot.lts_count.store(count, Ordering::Relaxed);
    let generation = next_peak_gen();
    slot.peak_seq.fetch_add(1, Ordering::AcqRel);
    slot.peak_dram_bps.store(dram, Ordering::Release);
    slot.peak_lts_sps.store(0, Ordering::Release);
    slot.peak_gen.store(generation, Ordering::Release);
    slot.peak_pid.store(active.pid, Ordering::Release);
    slot.peak_seq.fetch_add(1, Ordering::Release);
}

fn clear_peaks(slot: &Slot) {
    slot.peak_seq.fetch_add(1, Ordering::AcqRel);
    slot.peak_pid.store(0, Ordering::Release);
    slot.peak_gen.store(0, Ordering::Release);
    slot.peak_dram_bps.store(0, Ordering::Release);
    slot.peak_lts_sps.store(0, Ordering::Release);
    slot.peak_seq.fetch_add(1, Ordering::Release);
}

fn update_lts_peak(slot: &Slot, lts: u64) {
    if slot.peak_lts_sps.load(Ordering::Relaxed) != lts {
        slot.peak_seq.fetch_add(1, Ordering::AcqRel);
        slot.peak_lts_sps.store(lts, Ordering::Release);
        slot.peak_seq.fetch_add(1, Ordering::Release);
    }
}

/// Read both peaks and their collector generation without contending with snapshot collection.
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_peaks(ordinal: u32, out: *mut [u64; 3]) -> i32 {
    if !valid(out, 1) {
        return -22;
    }
    let Some(slot) = SLOTS.get(ordinal as usize) else {
        return -22;
    };
    let pid = unsafe { getpid() };
    for _ in 0..4 {
        let seq1 = slot.peak_seq.load(Ordering::Acquire);
        if seq1 & 1 != 0 {
            continue;
        }
        let owner = slot.peak_pid.load(Ordering::Acquire);
        if owner != pid {
            return if owner == -pid { -16 } else { -19 };
        }
        let dram = slot.peak_dram_bps.load(Ordering::Acquire);
        let lts = slot.peak_lts_sps.load(Ordering::Acquire);
        let generation = slot.peak_gen.load(Ordering::Acquire);
        core::sync::atomic::fence(Ordering::Acquire);
        if slot.peak_seq.load(Ordering::Acquire) == seq1 {
            if generation == 0 {
                return -19;
            }
            unsafe { out.write([dram, lts, generation]) };
            return 0;
        }
    }
    -16
}

fn closing(state: &Option<ActiveState>) -> bool {
    state
        .as_ref()
        .and_then(|a| a.owned.as_ref())
        .is_some_and(|c| c.closing)
}

fn auto_open_inner(ordinal: u32, slot: &Slot, state: &mut Option<ActiveState>) -> i32 {
    if closing(state) {
        return -16;
    }
    if state.is_some() {
        return 0;
    }
    with_cuda(ordinal, |cuda| {
        let mut os = SysCounterOs { now: None, cuda };
        let rc = auto_open_slot_ops(&mut os, state, ordinal);
        if rc == 0 {
            publish_peaks(slot, state, cuda);
        }
        rc
    })
}

#[no_mangle]
pub extern "C" fn rupti_pm_auto_open(ordinal: u32) -> i32 {
    access(ordinal, |slot, state| auto_open_inner(ordinal, slot, state))
}

#[no_mangle]
pub unsafe extern "C" fn rupti_pm_auto_open_peaks(ordinal: u32, out: *mut [u64; 3]) -> i32 {
    if !valid(out, 1) {
        return -22;
    }
    access(ordinal, |slot, state| {
        if closing(state) {
            return -16;
        }
        if state.is_some() {
            return -17; // EEXIST: only a new collector transfers ownership.
        }
        let rc = auto_open_inner(ordinal, slot, state);
        if rc != 0 {
            return rc;
        }
        let generation = slot.peak_gen.load(Ordering::Acquire);
        if generation == 0 {
            return -19;
        }
        let dram = slot.peak_dram_bps.load(Ordering::Acquire);
        let lts = slot.peak_lts_sps.load(Ordering::Acquire);
        unsafe { out.write([dram, lts, generation]) };
        0
    })
}

// Zero is reserved for the original, unchecked entry points.
fn access_gen(
    ordinal: u32,
    expected_gen: u64,
    operation: impl FnOnce(&Slot, &mut Option<ActiveState>) -> i32,
) -> i32 {
    access(ordinal, |slot, state| {
        if expected_gen != 0 && slot.peak_gen.load(Ordering::Acquire) != expected_gen {
            return -19;
        }
        operation(slot, state)
    })
}

/// Query the owned collector under the same generation lock as Start.
#[no_mangle]
pub extern "C" fn rupti_pm_supported_counters(ordinal: u32, generation: u64) -> i32 {
    access_gen(ordinal, generation, |_, state| {
        let Some(active) = state else { return -19 };
        match active.owned.as_ref() {
            Some(c) if c.closing => -19,
            Some(c) => match c.programmed {
                Some(v) => {
                    pma::topology_counter_mask(v, c.gpcs, c.max_tpc, &c.gpc_masks, c.mux.available)
                        as i32
                }
                None => -19,
            },
            None if active.peak != 0 => crate::cupti_ops::PM_ALL_METRICS as i32,
            None => crate::cupti_ops::PM_BASIC_METRICS as i32,
        }
    })
}

#[no_mangle]
pub extern "C" fn rupti_pm_auto_close(ordinal: u32) -> i32 {
    auto_close_inner(ordinal, 0)
}

#[no_mangle]
pub extern "C" fn rupti_pm_auto_close_gen(ordinal: u32, expected_gen: u64) -> i32 {
    if expected_gen == 0 {
        return -22;
    }
    auto_close_inner(ordinal, expected_gen)
}

fn auto_close_inner(ordinal: u32, expected_gen: u64) -> i32 {
    let mut os = SysCounterOs {
        now: None,
        cuda: Err(1),
    };
    access_gen(ordinal, expected_gen, |slot, state| {
        // Invalidate lock-free peak reads but retain the generation for cleanup.
        if let Some(active) = state.as_ref().filter(|a| a.owned.is_some()) {
            slot.peak_seq.fetch_add(1, Ordering::AcqRel);
            slot.peak_pid.store(-active.pid, Ordering::Release);
            slot.peak_seq.fetch_add(1, Ordering::Release);
        }
        let rc = auto_close_slot_ops(&mut os, state);
        if state.is_none() {
            clear_peaks(slot);
        }
        rc
    })
}

#[no_mangle]
pub extern "C" fn rupti_pm_stream_start(ordinal: u32, interval_ns: u64) -> i32 {
    stream_start_inner(ordinal, interval_ns, 0, 0)
}

#[no_mangle]
pub extern "C" fn rupti_pm_stream_start_gen(
    ordinal: u32,
    interval_ns: u64,
    expected_gen: u64,
    required_mask: u32,
) -> i32 {
    if expected_gen == 0 {
        return -22;
    }
    stream_start_inner(ordinal, interval_ns, expected_gen, required_mask)
}

// Start needs only the device timestamp. Equal CPU endpoints form a valid
// zero-width bracket for the shared RM sampler.
extern "C" fn gpu_sample_clock() -> u64 {
    1
}

fn stream_start_inner(
    ordinal: u32,
    interval_ns: u64,
    expected_gen: u64,
    required_mask: u32,
) -> i32 {
    let mut os = SysCounterOs {
        now: Some(gpu_sample_clock),
        cuda: Err(1),
    };
    access_gen(ordinal, expected_gen, |slot, state| {
        if required_mask != 0 && pma::requested_routes(u32::MAX, required_mask) == 0 {
            return -95;
        }
        let rc = stream_start_slot_ops(
            &mut os,
            state,
            interval_ns,
            required_mask,
            expected_gen != 0,
        );
        if rc == 0 {
            update_lts_peak(slot, 0);
        }
        rc
    })
}

#[no_mangle]
pub extern "C" fn rupti_pm_stream_stop(ordinal: u32) -> i32 {
    stream_stop_inner(ordinal, 0)
}

#[no_mangle]
pub extern "C" fn rupti_pm_stream_stop_gen(ordinal: u32, expected_gen: u64) -> i32 {
    if expected_gen == 0 {
        return -22;
    }
    stream_stop_inner(ordinal, expected_gen)
}

fn stream_stop_inner(ordinal: u32, expected_gen: u64) -> i32 {
    let mut os = SysCounterOs {
        now: None,
        cuda: Err(1),
    };
    access_gen(ordinal, expected_gen, |_, state| {
        stream_stop_slot_ops(&mut os, state, expected_gen != 0)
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
    unsafe {
        stream_drain_inner::<false>(
            ordinal,
            0,
            out,
            max_out,
            count_out,
            overflow_out,
            core::ptr::null_mut(),
        )
    }
}

#[no_mangle]
pub unsafe extern "C" fn rupti_pm_stream_drain_gen(
    ordinal: u32,
    expected_gen: u64,
    out: *mut FullSnapshot,
    max_out: usize,
    count_out: *mut usize,
    overflow_out: *mut i32,
    lts_peak_out: *mut u64,
) -> i32 {
    if expected_gen == 0 {
        return -22;
    }
    unsafe {
        stream_drain_inner::<false>(
            ordinal,
            expected_gen,
            out,
            max_out,
            count_out,
            overflow_out,
            lts_peak_out,
        )
    }
}

#[no_mangle]
pub unsafe extern "C" fn rupti_pm_stream_drain_status_gen(
    ordinal: u32,
    expected_gen: u64,
    out: *mut FullSnapshot,
    max_out: usize,
    count_out: *mut usize,
    overflow_out: *mut i32,
    lts_peak_out: *mut u64,
) -> i32 {
    if expected_gen == 0 {
        return -22;
    }
    unsafe {
        stream_drain_inner::<true>(
            ordinal,
            expected_gen,
            out,
            max_out,
            count_out,
            overflow_out,
            lts_peak_out,
        )
    }
}

unsafe fn stream_drain_inner<const DETAILED: bool>(
    ordinal: u32,
    expected_gen: u64,
    out: *mut FullSnapshot,
    max_out: usize,
    count_out: *mut usize,
    overflow_out: *mut i32,
    lts_peak_out: *mut u64,
) -> i32 {
    if !valid(count_out, 1) || !valid(overflow_out, 1) || (max_out > 0 && !valid(out, max_out)) {
        return -22;
    }
    if !lts_peak_out.is_null() && !valid(lts_peak_out, 1) {
        return -22;
    }
    let mut os = SysCounterOs {
        now: None,
        cuda: Err(1),
    };
    access_gen(ordinal, expected_gen, |slot, state| {
        let slice = if max_out == 0 {
            &mut [][..]
        } else {
            unsafe { core::slice::from_raw_parts_mut(out, max_out) }
        };
        let (rc, count, overflow) = stream_drain_slot_ops(&mut os, state, slice, expected_gen != 0);
        if rc == 0 {
            let mut variant = pma::Variant::Legacy;
            let mut status = i32::from(overflow);
            let mut khz = 0;
            if let Some(client) = state.as_ref().and_then(|a| a.owned.as_ref()) {
                status = drain_status(
                    overflow,
                    client.stream.streaming,
                    client.stream.tail_pending,
                    DETAILED,
                );
                if let Some(v) = client.programmed {
                    variant = v;
                    khz = client.stream.lts_clk_khz;
                }
            }
            let slices = slot.lts_count.load(Ordering::Relaxed);
            let lts_sps = pma::peak_lts_sectors_per_sec(variant, slices, khz);
            update_lts_peak(slot, lts_sps);
            if !lts_peak_out.is_null() {
                unsafe { lts_peak_out.write(lts_sps) };
            }
            unsafe {
                *count_out = count;
                *overflow_out = status;
            }
        }
        rc
    })
}
