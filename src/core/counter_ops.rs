#![forbid(unsafe_code)]
#![allow(clippy::manual_range_contains)]
use crate::{
    pma::{self, ChipProfile, SlotFailure},
    profiler_ops::{MapState, RmIds},
    rm_proto::{Batch, CardInfo, Cursor, Stream, Topology},
};

pub const MAX_GPUS: usize = 16;
pub const BOUNDS: ChipProfile = ChipProfile {
    first: 0,
    read_end: 0x2000000,
    write_end: 0x2000000,
};
/// All supported muxes lie inside the ordinary RM register window.
pub fn profile_for(_v: pma::Variant, _offset: u32) -> ChipProfile {
    BOUNDS
}
pub const DEVICE: u32 = 0x10000001;
pub const SUB: u32 = 0x10000002;
pub const PROFILER_OBJ: u32 = 0x30000001;
pub const BUFFER: u32 = 0x30000002;
pub const AVAILABLE: u32 = 0x30000003;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Source {
    pub profiler: RmIds,
    pub subdevice: u32,
    pub ordinal: u32,
    pub registers: [u32; 5],
    pub read_end: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Snapshot {
    pub time: u64,
    pub words: [u32; 5],
    pub reserved: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct FullSnapshot {
    pub time: u64,
    pub words: [u32; 20],
    pub peak_warps: u32,
    pub reserved: u32,
}

#[derive(Clone, Copy, Default)]
pub struct StreamAcc {
    pub get: u64,
    pub buf_size: u64,
    pub streaming: bool,
    // A successful checked start pins stream controls until collector teardown.
    pub gen_owned: bool,
    // Activation may have committed even if the reply was incomplete.
    pub trigger_dirty: bool,
    // A failed activation can leave DMA packets even after successful disarm.
    pub backlog_dirty: bool,
    pub tail_pending: bool,
    pub overflow_seen: bool,
    // A discarded gap can leave a hardware-owned partial packet across Stop.
    pub overflow_remnant: bool,
    // A cursor refresh can clear the hardware flag before discard succeeds.
    pub overflow_pending: bool,
    pub has_pending: bool,
    // GPU PTIMER sampled with triggers off, immediately before activation.
    pub min_ts: u64,
    pub cur_ts: u64,
    pub prev_ts: u64,
    pub lts_clk_khz: u32,
    pub cur_words: [u32; 20],
    pub cur_sm0_parts: u32,
    pub tpcs: u32,
    pub required: u32,
    pub tick: pma::Tick,
}

// At most 192 TPCs (24 x 8 or 32 x 6), two banks each, plus
// DRAM, LTS and PCIe. Ten fixed mux indices precede the TPC ranks.
pub const MAX_ARMED: usize = 387;
pub struct MuxJournal {
    pub available: u32,
    pub dirty: u32,
    pub required: u32,
    pub pending: [bool; 202],
    pub saved: [u32; 202],
}

pub struct ClientState {
    pub closing: bool,
    pub release_remaining: u8,
    pub root: RmIds,
    pub gpu: i32,
    pub map_fd: i32,
    pub mapping: MapState,
    pub channel: Option<u32>,
    pub programmed: Option<pma::Variant>,
    pub gpcs: u32,
    pub gpc_masks: [u32; 32],
    pub max_tpc: u32,
    pub armed_bases: [u32; MAX_ARMED],
    pub armed_count: usize,
    pub mux: MuxJournal,
    pub stream: StreamAcc,
}

pub struct ActiveState {
    pub pid: i32,
    pub source: Source,
    pub extra: [u32; 15],
    pub peak: u32,
    pub owned: Option<ClientState>,
}

pub fn linux_dev_major(rdev: u64) -> u32 {
    (((rdev >> 8) & 0xfff) | ((rdev >> 32) & !0xfff)) as u32
}

pub fn linux_dev_minor(rdev: u64) -> u32 {
    ((rdev & 0xff) | ((rdev >> 12) & !0xff)) as u32
}

pub fn is_nvidia_minor_dev(mode: u32, rdev: u64, expected_minor: u32) -> bool {
    (mode & 0o170000) == 0o020000
        && linux_dev_major(rdev) == 195
        && linux_dev_minor(rdev) == expected_minor
}

pub trait GpuOs {
    fn open_nvidiactl(&mut self) -> i32;
    fn open_nvidia_minor(&mut self, path: &[u8; 15], minor: u32) -> i32;
    /// Probe a character device without attaching the GPU, even when open would be denied.
    /// Return 1 for present, 0 for absent, or negative errno on failure.
    fn nvidia_minor_exists(&mut self, path: &[u8; 15], minor: u32) -> i32;
    /// Zero maps a mask entry, positive means unset, negative rejects the prefix.
    fn cuda_visible_ordinal(&mut self, ordinal: u32, _device_count: u32) -> (i32, u32) {
        (1, ordinal)
    }
    fn cuda_pci_bus_order(&mut self) -> bool {
        false
    }
    fn close_fd(&mut self, fd: i32);
    fn rm_alloc_root(&mut self, fd: i32, with_params: bool) -> (i32, u32);
    /// Zero identifies a CUDA device, positive means unavailable, negative rejects the ordinal.
    fn cuda_device_pci(&mut self, ordinal: u32) -> (i32, u32, u16, u16);
    /// Only unsupported ioctl errors permit legacy enumeration. An empty table is authoritative.
    fn rm_card_info(&mut self, _fd: i32) -> (i32, [CardInfo; 32]) {
        (-25, [CardInfo::default(); 32])
    }
    fn rm_gpu_ids(&mut self, root: RmIds) -> (i32, [u32; 32]);
    fn rm_gpu_pci_info(&mut self, root: RmIds, id: u32) -> (i32, u32, u16, u16);
    fn rm_gpu_info(&mut self, root: RmIds, id: u32) -> (i32, [u32; 8]);
    fn rm_alloc_dev(&mut self, root: RmIds, dev_obj: u32, instance: u64) -> i32;
    fn rm_alloc_sub(&mut self, root: RmIds, dev_obj: u32, sub_obj: u32, sub_idx: u32) -> i32;
    fn rm_free(&mut self, id: RmIds) -> i32;
}

pub trait CounterOs: GpuOs {
    fn getpid(&self) -> i32;
    fn getpagesize(&self) -> i32;
    fn rm_alloc_mem(
        &mut self,
        root: RmIds,
        dev_obj: u32,
        obj: u32,
        size: u64,
        page: u64,
        attr2: u64,
    ) -> i32;
    fn rm_topology(&mut self, sub: RmIds) -> (i32, Topology);
    fn pm_open(&mut self, prof: RmIds) -> i32;
    fn pm_start(&mut self, prof: RmIds, stream: &mut Stream) -> i32;
    fn pm_stop(&mut self, prof: RmIds, channel: u32, remaining: &mut u8) -> i32;
    fn set_stream_credits(&mut self, prof: RmIds, channel: u32, top: &Topology) -> i32;
    fn pm_program(
        &mut self,
        prof: RmIds,
        bounds: &ChipProfile,
        top: &Topology,
    ) -> (i32, [u32; 9], u32);
    fn pm_stream_enable(&mut self, prof: RmIds, bounds: &ChipProfile, top: &Topology) -> i32;
    fn pm_exec(&mut self, prof: RmIds, bounds: &ChipProfile, batch: &mut Batch) -> i32;
    fn pm_update(&mut self, prof: RmIds, cur: &mut Cursor) -> i32;
    fn rm_map(&mut self, root: RmIds, fd: i32, map: &mut MapState) -> i32;
    fn rm_unmap(&mut self, root: RmIds, map: &mut MapState) -> i32;
    fn release_domains(
        &mut self,
        prof: RmIds,
        v: pma::Variant,
        bounds: &ChipProfile,
        topo: (u32, u32, &[u32; 32]),
        available: u32,
    ) -> i32;
    fn rm_sample_gpu(&mut self, fd: i32, client: u32, subdevice: u32) -> (i32, u64);
    fn acquire_fence(&mut self);
    fn read_pma_packet(&self, base: usize, offset: u64) -> [u32; 8];
}

pub fn slot_pid_matches(state: &Option<ActiveState>, cur_pid: i32) -> bool {
    match state {
        Some(s) => s.pid == cur_pid,
        None => true,
    }
}

pub fn validate_source(source: &Source, extra: &[u32; 15]) -> bool {
    if source.profiler.fd < 3 || source.subdevice == 0 || source.read_end < 4 {
        return false;
    }
    let limit = source.read_end - 4;
    let mut ok = true;
    let mut i = 0usize;
    while ok && i < 5 {
        let r = source.registers[i];
        if (r & 3) != 0 || r > limit {
            ok = false;
        }
        i += 1;
    }
    let mut j = 0usize;
    while ok && j < 15 {
        let r = extra[j];
        if (r & 3) != 0 || r > limit {
            ok = false;
        }
        j += 1;
    }
    ok
}

pub fn attach_slot_ops(
    slot: &mut Option<ActiveState>,
    pid: i32,
    source: Source,
    extra: [u32; 15],
    peak: u32,
) -> i32 {
    if slot.is_some() {
        return -16;
    }
    *slot = Some(ActiveState {
        pid,
        source,
        extra,
        peak,
        owned: None,
    });
    0
}

pub fn detach_slot_ops(slot: &mut Option<ActiveState>) -> i32 {
    let should_clear = match slot {
        Some(s) => s.owned.is_none(),
        None => false,
    };
    if should_clear {
        *slot = None;
    }
    0
}

pub fn truncate_snapshot(full: &FullSnapshot) -> Snapshot {
    Snapshot {
        time: full.time,
        words: [
            full.words[0],
            full.words[1],
            full.words[2],
            full.words[3],
            full.words[4],
        ],
        reserved: 0,
    }
}

pub fn read_snapshot_ops<O: CounterOs>(
    os: &mut O,
    active: &ActiveState,
) -> (i32, Option<FullSnapshot>) {
    // Owned PMM profiles expose domain clocks at +0x78. Only DMA carries events.
    if let Some(client) = active.owned.as_ref() {
        return (if client.closing { -19 } else { -95 }, None);
    }
    let src = &active.source;
    let bounds = ChipProfile {
        first: 0,
        read_end: src.read_end,
        write_end: 0,
    };
    let mut batch = Batch::empty(1);
    let count = if active.peak == 0 { 5u32 } else { 20u32 };
    batch.count = count;
    let mut i = 0usize;
    while i < 5 {
        batch.ops[i].offset = src.registers[i];
        batch.ops[i].mask = u32::MAX;
        i += 1;
    }
    if active.peak != 0 {
        let mut j = 0usize;
        while j < 15 {
            batch.ops[5 + j].offset = active.extra[j];
            batch.ops[5 + j].mask = u32::MAX;
            j += 1;
        }
    }
    let rc = os.pm_exec(src.profiler, &bounds, &mut batch);
    if rc != 0 {
        return (rc, None);
    }
    if batch.count != count {
        return (-5, None);
    }
    let mut k = 0usize;
    let lim = count as usize;
    let mut bad = false;
    while !bad && k < lim && k < 124 {
        if batch.ops[k].status != 0 {
            bad = true;
        }
        k += 1;
    }
    if bad {
        return (-5, None);
    }
    let (s_rc, gpu_time) = os.rm_sample_gpu(src.profiler.fd, src.profiler.client, src.subdevice);
    if s_rc != 0 {
        return (s_rc, None);
    }
    let mut words = [0u32; 20];
    let mut w = 0usize;
    while w < 20 {
        words[w] = batch.ops[w].value;
        w += 1;
    }
    (
        0,
        Some(FullSnapshot {
            time: gpu_time,
            words,
            peak_warps: active.peak,
            reserved: 0,
        }),
    )
}

pub fn validate_opened_fd<O: GpuOs>(os: &mut O, fd: i32) -> i32 {
    if fd < 0 {
        fd
    } else if fd < 3 {
        os.close_fd(fd);
        -9
    } else {
        fd
    }
}

pub fn format_nvidia_path(minor: u32) -> Option<[u8; 15]> {
    if minor > 255 {
        return None;
    }
    let mut path = *b"/dev/nvidia000\0";
    let mut pos = 11usize;
    let divs = [100u32, 10, 1];
    let mut di = 0usize;
    while di < 3 {
        let div = divs[di];
        if (minor >= div || div == 1) && pos < 14 {
            path[pos] = b'0' + ((minor / div) % 10) as u8;
            pos += 1;
        }
        di += 1;
    }
    if pos < 15 {
        path[pos] = 0;
        Some(path)
    } else {
        None
    }
}

pub fn client_profiler(root: RmIds) -> RmIds {
    RmIds {
        fd: root.fd,
        client: root.client,
        parent: SUB,
        object: PROFILER_OBJ,
    }
}

pub fn client_create_ops<O: GpuOs>(os: &mut O) -> (i32, Option<ClientState>) {
    let raw_fd = os.open_nvidiactl();
    let fd = validate_opened_fd(os, raw_fd);
    if fd < 0 {
        return (fd, None);
    }
    let (rc1, obj1) = os.rm_alloc_root(fd, true);
    let (rc, obj) = if rc1 == 0 {
        (0, obj1)
    } else {
        os.rm_alloc_root(fd, false)
    };
    if rc != 0 {
        os.close_fd(fd);
        return (rc, None);
    }
    if obj == 0 {
        os.close_fd(fd);
        return (-71, None);
    }
    (
        0,
        Some(ClientState {
            closing: false,
            release_remaining: 5,
            root: RmIds {
                fd,
                client: obj,
                parent: 0,
                object: obj,
            },
            gpu: -1,
            map_fd: -1,
            mapping: MapState {
                device: 0,
                memory: 0,
                size: 0,
                linear: 0,
                address: 0,
            },
            channel: None,
            programmed: None,
            gpcs: 0,
            gpc_masks: [0; 32],
            max_tpc: 0,
            armed_bases: [0; MAX_ARMED],
            armed_count: 0,
            mux: MuxJournal {
                available: 0,
                dirty: 0,
                required: 0,
                pending: [false; 202],
                saved: [0; 202],
            },
            stream: StreamAcc::default(),
        }),
    )
}

fn open_gpu_minor_ops<O: GpuOs>(os: &mut O, minor: u32) -> i32 {
    if minor > 255 {
        return -19;
    }
    let Some(path) = format_nvidia_path(minor) else {
        return -22;
    };
    let raw_gpu = os.open_nvidia_minor(&path, minor);
    validate_opened_fd(os, raw_gpu)
}

pub fn resolve_gpu_by_pci_ops<O: GpuOs>(
    os: &mut O,
    root: RmIds,
    ids: &[u32; 32],
    domain: u32,
    target_bus: u16,
    target_slot: u16,
) -> (i32, i32, [u32; 8]) {
    let mut matches = 0usize;
    let mut matched_id = 0;
    let mut i = 0usize;
    while i < 32 {
        let id = ids[i];
        if id != u32::MAX {
            let (rc, dom, bus, slot) = os.rm_gpu_pci_info(root, id);
            if rc != 0 {
                return (rc, -1, [0; 8]);
            }
            if dom == domain && bus == target_bus && slot == target_slot {
                matches += 1;
                matched_id = id;
            }
        }
        i += 1;
    }
    if matches != 1 {
        return (-19, -1, [0; 8]);
    }
    let (rc, info) = os.rm_gpu_info(root, matched_id);
    if rc != 0 {
        return (rc, -1, [0; 8]);
    }
    // Attached IDs need no extra FD. gpuInstance does not identify a Linux minor.
    (0, -1, info)
}

fn minor_present<O: GpuOs>(os: &mut O, minor: u32) -> i32 {
    match format_nvidia_path(minor) {
        Some(path) => os.nvidia_minor_exists(&path, minor),
        None => -19,
    }
}

/// Translate only after counting mounted GPUs. An unset mask still requires a valid index.
#[inline(always)]
fn visible_target<O: GpuOs>(os: &mut O, ordinal: u32, count: usize) -> (i32, usize) {
    if count == 0 {
        return (-19, 0);
    }
    let (rc, mapped) = os.cuda_visible_ordinal(ordinal, count as u32);
    if rc < 0 {
        return (rc, 0);
    }
    let target = if rc == 0 { mapped } else { ordinal };
    if target as usize >= count || target >= 32 {
        return (-19, 0);
    }
    (0, target as usize)
}

fn pci_key(card: &CardInfo) -> u64 {
    let p = card.pci_info;
    ((p.domain as u64) << 24) | ((p.bus as u64) << 16) | ((p.slot as u64) << 8) | p.function as u64
}

/// Stable insertion sort, touching only the live prefix.
pub fn sort_cards_by_pci(cards: &[CardInfo; 32], indices: &mut [usize; 32], count: usize) {
    let mut i = 1usize;
    while i < count && i < 32 {
        let mut j = i;
        while j > 0 {
            let left = indices[j - 1];
            let right = indices[j];
            if left >= 32 || right >= 32 {
                break;
            }
            if pci_key(&cards[left]) <= pci_key(&cards[right]) {
                break;
            }
            indices[j - 1] = right;
            indices[j] = left;
            j -= 1;
        }
        i += 1;
    }
}

// CARD_INFO can omit the PCI function, leaving ties even after sorting.
fn unique_pci_keys(cards: &[CardInfo; 32], present: &[usize; 32], count: usize) -> bool {
    let mut k = 1;
    while k < count && k < 32 {
        let left = present[k - 1];
        let right = present[k];
        if left >= 32 || right >= 32 || pci_key(&cards[left]) == pci_key(&cards[right]) {
            return false;
        }
        k += 1;
    }
    true
}

fn card_matches(card: &CardInfo, domain: u32, bus: u16, slot: u16) -> bool {
    let p = card.pci_info;
    card.valid != 0 && p.domain == domain && p.bus as u16 == bus && p.slot as u16 == slot
}

/// GET_ID_INFO_V2 requires the selected GPU to be attached.
fn open_card<O: GpuOs>(os: &mut O, root: RmIds, card: &CardInfo) -> (i32, i32, [u32; 8]) {
    let fd = open_gpu_minor_ops(os, card.minor_number);
    if fd < 0 {
        return (fd, -1, [0; 8]);
    }
    let (rc, info) = os.rm_gpu_info(root, card.gpu_id);
    if rc != 0 {
        os.close_fd(fd);
        return (rc, -1, [0; 8]);
    }
    (0, fd, info)
}

fn resolve_card_ops<O: GpuOs>(
    os: &mut O,
    root: RmIds,
    cards: &[CardInfo; 32],
    ordinal: u32,
    pci: (bool, u32, u16, u16),
) -> (i32, i32, [u32; 8]) {
    // CUDA omits the PCI function, so the entire table must agree on one card.
    if pci.0 {
        let mut matches = 0usize;
        let mut matched_idx = 32;
        let mut i = 0usize;
        while i < 32 {
            if card_matches(&cards[i], pci.1, pci.2, pci.3) {
                matches += 1;
                matched_idx = i;
            }
            i += 1;
        }
        if matches != 1 || matched_idx >= 32 {
            return (-19, -1, [0; 8]);
        }
        return open_card(os, root, &cards[matched_idx]);
    }
    let mut present = [0usize; 32];
    let mut count = 0usize;
    let mut i = 0usize;
    while i < 32 {
        let card = &cards[i];
        if card.valid != 0 {
            let probe = minor_present(os, card.minor_number);
            if probe < 0 {
                return (probe, -1, [0; 8]);
            }
            if probe == 1 && count < 32 {
                present[count] = i;
                count += 1;
            }
        }
        i += 1;
    }
    if count > 1 {
        if !os.cuda_pci_bus_order() {
            return (-19, -1, [0; 8]);
        }
        sort_cards_by_pci(cards, &mut present, count);
        if !unique_pci_keys(cards, &present, count) {
            return (-19, -1, [0; 8]);
        }
    }
    let (rc, target) = visible_target(os, ordinal, count);
    if rc != 0 {
        return (rc, -1, [0; 8]);
    }
    let selected = present[target];
    if selected >= 32 {
        return (-19, -1, [0; 8]);
    }
    open_card(os, root, &cards[selected])
}

/// ENOTTY, EINVAL, ENOSYS or EOPNOTSUPP from NV_ESC_CARD_INFO.
pub fn card_info_unsupported(rc: i32) -> bool {
    matches!(rc, -25 | -22 | -38 | -95)
}

fn resolve_gpu_ops<O: GpuOs>(os: &mut O, root: RmIds, ordinal: u32) -> (i32, i32, [u32; 8], bool) {
    let (pci_rc, dom, bus, slot) = os.cuda_device_pci(ordinal);
    if pci_rc < 0 {
        return (pci_rc, -1, [0; 8], false);
    }
    let has_pci = pci_rc == 0;
    let (card_rc, cards) = os.rm_card_info(root.fd);
    if card_rc == 0 {
        let (rc, fd, info) = resolve_card_ops(os, root, &cards, ordinal, (has_pci, dom, bus, slot));
        return (rc, fd, info, has_pci && rc == 0);
    }
    if !card_info_unsupported(card_rc) {
        return (card_rc, -1, [0; 8], false);
    }
    // GET_ATTACHED_IDS omits idle GPUs and cannot establish CUDA ordinals.
    if !has_pci {
        return (-19, -1, [0; 8], false);
    }
    let (rc, ids) = os.rm_gpu_ids(root);
    if rc != 0 {
        return (rc, -1, [0; 8], false);
    }
    let (prc, pfd, pinfo) = resolve_gpu_by_pci_ops(os, root, &ids, dom, bus, slot);
    (prc, pfd, pinfo, prc == 0)
}

/// Acquire any required GPU FD and RM handles without querying profiling topology.
/// The flag records a successful match against the CUDA PCI identity.
/// If the client already owns a GPU FD, return (-16, None, false) without
/// opening or replacing any FD. On failure, close any newly opened GPU FD
/// and leave the unbound client's GPU field unchanged at -1.
pub fn client_subdevice_ops<O: GpuOs>(
    os: &mut O,
    client: &mut ClientState,
    ordinal: u32,
) -> (i32, Option<RmIds>, bool) {
    if client.gpu >= 0 {
        return (-16, None, false);
    }
    let (res_rc, gpu_fd, info, pci_matched) = resolve_gpu_ops(os, client.root, ordinal);
    if res_rc != 0 {
        return (res_rc, None, false);
    }
    let drc = os.rm_alloc_dev(client.root, DEVICE, info[2] as u64);
    if drc != 0 {
        if gpu_fd >= 0 {
            os.close_fd(gpu_fd);
        }
        return (drc, None, false);
    }
    let src = os.rm_alloc_sub(client.root, DEVICE, SUB, info[3]);
    if src != 0 {
        let _ = os.rm_free(RmIds {
            parent: client.root.client,
            object: DEVICE,
            ..client.root
        });
        if gpu_fd >= 0 {
            os.close_fd(gpu_fd);
        }
        return (src, None, false);
    }
    client.gpu = gpu_fd;
    let sub = RmIds {
        parent: DEVICE,
        object: SUB,
        ..client.root
    };
    (0, Some(sub), pci_matched)
}

pub fn client_device_ops<O: CounterOs>(
    os: &mut O,
    client: &mut ClientState,
    ordinal: u32,
) -> (i32, Option<Topology>) {
    let (rc, sub, _) = client_subdevice_ops(os, client, ordinal);
    let Some(sub) = sub else {
        return (rc, None);
    };
    let (trc, top) = os.rm_topology(sub);
    if trc != 0 {
        return (trc, None);
    }
    (0, Some(top))
}

pub fn push_write_ops(batch: &mut Batch, offset: u32, value: u32, mask: u32) -> bool {
    let idx = batch.count as usize;
    if idx >= 124 {
        return false;
    }
    batch.ops[idx] = pma::RegOp {
        op: 1,
        offset,
        value,
        mask,
        ..Default::default()
    };
    batch.count = batch.count.saturating_add(1);
    true
}

pub fn exec_batch_ops<O: CounterOs>(
    os: &mut O,
    profiler: RmIds,
    batch: &mut Batch,
    strict: bool,
) -> i32 {
    let submitted = batch.count;
    if submitted == 0 {
        return 0;
    }
    let rc = os.pm_exec(profiler, &BOUNDS, batch);
    let returned = batch.count;
    batch.count = 0;
    if rc != 0 {
        return rc;
    }
    let lim = returned as usize;
    let mut i = 0usize;
    let mut ok = returned == submitted;
    while ok && i < lim && i < 124 {
        if batch.ops[i].status != 0 {
            ok = false;
        }
        i += 1;
    }
    if strict && (!ok || lim > 124) {
        -5
    } else {
        0
    }
}

// A strict RM batch holds 124 operations. Leave room for both trigger
// writes in the first batch. On any failure the caller retains the entire
// list, so every retry is an idempotent shutdown of the original plan.
fn disarm_remainder(count: usize) -> usize {
    count.saturating_sub(61)
}

fn disarm_batches<O: CounterOs>(
    os: &mut O,
    profiler: RmIds,
    armed: &[u32; MAX_ARMED],
    mut count: usize,
    mut batch: Batch,
) -> i32 {
    if count > MAX_ARMED {
        return -22;
    }
    loop {
        append_disarm_writes(&mut batch, armed, count);
        let rc = exec_batch_ops(os, profiler, &mut batch, true);
        count = disarm_remainder(count);
        if rc != 0 || count == 0 {
            return rc;
        }
        batch = Batch::empty(0);
    }
}

fn append_disarm_writes(batch: &mut Batch, armed: &[u32; MAX_ARMED], count: usize) {
    let mut i = disarm_remainder(count);
    while i < count && i < MAX_ARMED {
        let base = armed[i];
        let _ = push_write_ops(batch, base + 0x9c, 0, u32::MAX);
        let _ = push_write_ops(batch, base + 0x108, 0, u32::MAX);
        i += 1;
    }
}

pub fn disarm_stream_units_ops<O: CounterOs>(
    os: &mut O,
    profiler: RmIds,
    armed: &[u32; MAX_ARMED],
    count: usize,
) -> i32 {
    if count == 0 {
        return 0;
    }
    disarm_batches(os, profiler, armed, count, Batch::empty(0))
}

pub fn disarm_periodic_ops<O: CounterOs>(
    os: &mut O,
    profiler: RmIds,
    v: pma::Variant,
    armed: &[u32; MAX_ARMED],
    count: usize,
) -> i32 {
    // Stop triggers before clearing any additional batches.
    let mut batch = Batch::empty(0);
    let mut i = 0u32;
    while i < 2 {
        if let Some((offset, value, mask)) = pma::pm_periodic_stop_write(v, i) {
            let _ = push_write_ops(&mut batch, offset, value, mask);
        }
        i += 1;
    }
    if batch.count == 0 {
        return -95;
    }
    disarm_batches(os, profiler, armed, count, batch)
}

pub fn client_stop_periodic_ops<O: CounterOs>(os: &mut O, client: &mut ClientState) -> i32 {
    if !client.stream.streaming && !client.stream.trigger_dirty {
        if client.armed_count == 0 {
            return 0;
        }
        let drc = disarm_stream_units_ops(
            os,
            client_profiler(client.root),
            &client.armed_bases,
            client.armed_count,
        );
        if drc == 0 {
            client.armed_count = 0;
        }
        return drc;
    }
    let Some(v) = client.programmed else {
        return -95;
    };
    let rc = disarm_periodic_ops(
        os,
        client_profiler(client.root),
        v,
        &client.armed_bases,
        client.armed_count,
    );
    if rc != 0 {
        return rc;
    }
    client.armed_count = 0;
    client.stream.streaming = false;
    client.stream.trigger_dirty = false;
    0
}

pub fn client_release_ops<O: CounterOs>(os: &mut O, client: &mut ClientState) -> i32 {
    client.closing = true;
    let profiler = client_profiler(client.root);
    let rc = client_stop_periodic_ops(os, client);
    if rc != 0 {
        return rc;
    }
    // Retire each handle only after its release succeeds. A failed RM
    // unmap can still own the linear mapping after munmap succeeded.
    if client.mapping.address != 0 || client.mapping.linear != 0 {
        let rc = os.rm_unmap(client.root, &mut client.mapping);
        if rc != 0 {
            return rc;
        }
        client.mapping.linear = 0;
    }
    if let Some(v) = client.programmed {
        let rc = os.release_domains(
            profiler,
            v,
            &BOUNDS,
            (client.gpcs, client.max_tpc, &client.gpc_masks),
            client.mux.available,
        );
        if rc != 0 {
            return rc;
        }
        client.programmed = None;
    }
    if let Some(channel) = client.channel {
        let rc = os.pm_stop(profiler, channel, &mut client.release_remaining);
        if rc != 0 {
            return rc;
        }
        client.channel = None;
    }
    if client.root.client != 0 {
        let rc = os.rm_free(client.root);
        if rc != 0 {
            return rc;
        }
        client.root.client = 0;
    }
    0
}

fn close_client_fds<O: CounterOs>(os: &mut O, client: &mut ClientState) {
    if client.map_fd >= 0 {
        os.close_fd(client.map_fd);
        client.map_fd = -1;
    }
    if client.gpu >= 0 {
        os.close_fd(client.gpu);
        client.gpu = -1;
    }
    if client.root.fd >= 0 {
        os.close_fd(client.root.fd);
        client.root.fd = -1;
    }
}

/// Failed construction has no published slot to retry. Always release its fds.
pub fn client_drop_ops<O: CounterOs>(os: &mut O, client: &mut ClientState) -> i32 {
    let rc = client_release_ops(os, client);
    close_client_fds(os, client);
    rc
}

fn count_topology_sms(top: &Topology) -> u32 {
    if top.sms != 0 {
        return top.sms;
    }
    let mut acc = 0u32;
    let mut i = 0usize;
    let gpcs = top.gpcs as usize;
    while i < gpcs && i < 32 {
        acc = acc.saturating_add(u32::from(top.counts[i]).saturating_mul(2));
        i += 1;
    }
    acc
}

fn client_setup_stream_ops<O: CounterOs>(
    os: &mut O,
    client: &mut ClientState,
    top: &Topology,
    v: pma::Variant,
) -> (i32, u64) {
    let profiler = client_profiler(client.root);
    let orc = os.pm_open(profiler);
    if orc != 0 {
        return (orc, 0);
    }
    let page = os.getpagesize();
    if page <= 0 {
        return (-22, 0);
    }
    let mut stream = Stream::empty();
    stream.size = if matches!(v, pma::Variant::Gb100) {
        64 << 20
    } else {
        32 << 20
    };
    stream.mem = BUFFER;
    stream.available = AVAILABLE;
    let a1 = os.rm_alloc_mem(client.root, DEVICE, BUFFER, stream.size, page as u64, 9);
    if a1 != 0 {
        return (a1, 0);
    }
    let a2 = os.rm_alloc_mem(
        client.root,
        DEVICE,
        AVAILABLE,
        page as u64,
        page as u64,
        0x400009,
    );
    if a2 != 0 {
        return (a2, 0);
    }
    let st_rc = os.pm_start(profiler, &mut stream);
    if st_rc != 0 {
        return (st_rc, 0);
    }
    client.channel = Some(stream.channel);
    client.gpcs = top.gpcs;
    client.gpc_masks = top.masks;
    client.max_tpc = top.max_tpc;
    client.stream.tpcs = top.sms / 2;
    let cr_rc = os.set_stream_credits(profiler, stream.channel, top);
    if cr_rc != 0 {
        return (cr_rc, 0);
    }
    (0, stream.size)
}

fn client_setup_program_map_ops<O: CounterOs>(
    os: &mut O,
    client: &mut ClientState,
    top: &Topology,
    v: pma::Variant,
    buf_size: u64,
) -> (i32, [u32; 5], [u32; 15], u32) {
    let profiler = client_profiler(client.root);
    let (pr_rc, profile, available) = os.pm_program(profiler, &BOUNDS, top);
    if pr_rc != 0 {
        return (pr_rc, [0; 5], [0; 15], 0);
    }
    client.mux.available = available;
    client.programmed = Some(v);
    // Periodic collectors arm only after mapping, reconciliation and PTIMER.
    let en_rc = if pma::pm_periodic_start_index(v).is_some() {
        0
    } else {
        os.pm_stream_enable(profiler, &BOUNDS, top)
    };
    if en_rc != 0 {
        return (en_rc, [0; 5], [0; 15], 0);
    }
    let Some(domains) = pma::initial_domains(v, top.gpcs, top.max_tpc, &top.masks) else {
        return (-95, [0; 5], [0; 15], 0);
    };
    let Some(extra) = pma::pmm_extra_registers_at(domains) else {
        return (-95, [0; 5], [0; 15], 0);
    };
    if count_topology_sms(top) == 0 {
        return (-95, [0; 5], [0; 15], 0);
    }
    let peak = pma::peak_warps(v, 1);
    if peak == 0 {
        return (-95, [0; 5], [0; 15], 0);
    }
    let raw_mfd = os.open_nvidiactl();
    let map_fd = validate_opened_fd(os, raw_mfd);
    if map_fd < 0 {
        return (map_fd, [0; 5], [0; 15], 0);
    }
    let mut mapping = MapState {
        device: DEVICE,
        memory: BUFFER,
        size: buf_size as usize,
        linear: 0,
        address: 0,
    };
    let map_rc = os.rm_map(client.root, map_fd, &mut mapping);
    if map_rc != 0 {
        os.close_fd(map_fd);
        return (map_rc, [0; 5], [0; 15], 0);
    }
    client.map_fd = map_fd;
    client.mapping = mapping;
    client.stream.buf_size = buf_size;
    let registers = [profile[4], profile[5], profile[6], profile[7], profile[8]];
    (0, registers, extra, peak)
}

fn client_setup_inner_ops<O: CounterOs>(
    os: &mut O,
    client: &mut ClientState,
    ordinal: u32,
) -> (i32, [u32; 5], [u32; 15], u32) {
    let (drc, top_opt) = client_device_ops(os, client, ordinal);
    let Some(top) = top_opt else {
        return (drc, [0; 5], [0; 15], 0);
    };
    let Some(v) = pma::variant(top.architecture, top.implementation) else {
        return (-95, [0; 5], [0; 15], 0);
    };
    if !pma::stream_topology_valid(v, top.gpcs, top.max_tpc) {
        return (-22, [0; 5], [0; 15], 0);
    }
    let (src, buf_size) = client_setup_stream_ops(os, client, &top, v);
    if src != 0 {
        return (src, [0; 5], [0; 15], 0);
    }
    client_setup_program_map_ops(os, client, &top, v, buf_size)
}

pub fn client_setup_ops<O: CounterOs>(
    os: &mut O,
    mut client: ClientState,
    ordinal: u32,
) -> (i32, Option<ActiveState>) {
    let (rc, registers, extra, peak) = client_setup_inner_ops(os, &mut client, ordinal);
    if rc != 0 {
        let _ = client_drop_ops(os, &mut client);
        return (rc, None);
    }
    let profiler = client_profiler(client.root);
    (
        0,
        Some(ActiveState {
            pid: os.getpid(),
            source: Source {
                profiler,
                subdevice: SUB,
                ordinal,
                registers,
                read_end: BOUNDS.read_end,
            },
            extra,
            peak,
            owned: Some(client),
        }),
    )
}

pub fn auto_open_slot_ops<O: CounterOs>(
    os: &mut O,
    slot: &mut Option<ActiveState>,
    ordinal: u32,
) -> i32 {
    if slot.is_some() {
        return 0;
    }
    let (crc, client_opt) = client_create_ops(os);
    let Some(client) = client_opt else {
        return crc;
    };
    let (src, active_opt) = client_setup_ops(os, client, ordinal);
    if let Some(active) = active_opt {
        *slot = Some(active);
        0
    } else {
        src
    }
}

pub fn auto_close_slot_ops<O: CounterOs>(os: &mut O, slot: &mut Option<ActiveState>) -> i32 {
    let Some(active) = slot.as_mut() else {
        return 0;
    };
    let Some(client) = active.owned.as_mut() else {
        return 0;
    };
    client.closing = true;
    let stop = stream_stop_slot_ops(os, slot, true);
    if stop != 0 {
        return stop;
    }
    if let Some(active) = slot {
        if let Some(client) = active.owned.as_mut() {
            let rc = client_release_ops(os, client);
            if rc != 0 {
                return rc;
            }
            close_client_fds(os, client);
        }
    }
    *slot = None;
    0
}

fn record_stream_error(
    errors: &mut [SlotFailure; 13],
    slots: u32,
    rc: i32,
    ioctl: bool,
    seq: &mut u32,
) {
    *seq = seq.saturating_add(1);
    let failure = SlotFailure {
        rc,
        seq: *seq,
        ioctl,
    };
    let mut slot = 0usize;
    while slot < 13 {
        if slots & (1u32 << slot) != 0 {
            errors[slot] = pma::pmm_prefer_failure(errors[slot], failure);
        }
        slot += 1;
    }
}

/// Return status, ioctl failure and whether a failed batch may have committed.
/// Only a complete ALL_OR_NONE reply can confirm a register rejection.
pub fn exec_stream_batch_ops<O: CounterOs>(
    os: &mut O,
    profiler: RmIds,
    batch: &mut Batch,
    bounds: &ChipProfile,
) -> (i32, bool, bool) {
    let submitted = batch.count;
    if submitted == 0 {
        return (0, false, false);
    }
    let rc = os.pm_exec(profiler, bounds, batch);
    let returned = batch.count;
    batch.count = 0;
    if rc != 0 {
        return (rc, true, true);
    }
    let lim = returned as usize;
    let mut i = 0usize;
    let mut ok = returned == submitted;
    while ok && i < lim && i < 124 {
        if batch.ops[i].status != 0 {
            ok = false;
        }
        i += 1;
    }
    if returned != submitted || lim > 124 {
        (-95, false, true)
    } else if !ok {
        (-95, false, false)
    } else {
        (0, false, false)
    }
}

// The diagnostic probe assigns a distinct rank to each group. A metric
// plan uses the same verified selector fields for every active TPC: the
// SM slots present in `required` pick one combo code, where 6 and 7 are
// the cross-bank pairs (slot 0 + slot 3, slot 2 + slot 1) whose banks
// and selector bytes are disjoint.
fn mux_group(required: u32, rank: u32) -> u32 {
    if required == 0 {
        return rank;
    }
    // `required` is a counter mask: stream slot 0 supplies delta bits
    // 0/4/6, slot 1 bit 5, slot 2 bit 7, slot 3 bit 1.
    let slot0 = required & 0x51 != 0;
    let slot1 = required & 0x20 != 0;
    let slot2 = required & 0x80 != 0;
    let slot3 = required & 0x02 != 0;
    if slot0 && slot3 {
        6
    } else if slot2 && slot1 {
        7
    } else if slot2 || slot3 {
        1
    } else {
        0
    }
}

// Reconstruct offsets from the immutable topology during teardown.
fn mux_op(
    v: pma::Variant,
    topo: (u32, u32, &[u32; 32]),
    i: u32,
    required: u32,
) -> Option<(u32, u32, u32)> {
    if i < 10 {
        return pma::pmm_unit_mux_write(v, i);
    }
    let group = i - 10;
    let (g, _, local) = pma::pmm_stream_tpc_slot(topo.0, topo.1, topo.2, group)?;
    pma::pmm_tpc_mux_write(v, g, local, mux_group(required, group))
}

// Combo codes 6 and 7 program both SM banks, so their slot mask is
// the union of the two banks' masks.
fn mux_combo_slot_mask(code: u32) -> u32 {
    match code {
        6 => (1 << 0) | (1 << 3),
        7 => (1 << 2) | (1 << 1),
        _ => pma::pmm_tpc_mux_slot_mask(code),
    }
}

fn mux_slots(v: pma::Variant, i: u32, required: u32) -> u32 {
    if i < 10 {
        pma::mux_slots_for(v, i)
    } else {
        mux_combo_slot_mask(mux_group(required, i - 10))
    }
}

fn write_mux<O: CounterOs>(
    os: &mut O,
    profiler: RmIds,
    v: pma::Variant,
    op: (u32, u32, u32),
) -> (i32, bool, bool) {
    let (off, val, mask) = op;
    let mut batch = Batch::empty(0);
    let _ = push_write_ops(&mut batch, off, val, mask);
    exec_stream_batch_ops(os, profiler, &mut batch, &profile_for(v, off))
}

// A failed read cannot have modified the register, even on a short reply.
fn program_mux<O: CounterOs>(
    os: &mut O,
    profiler: RmIds,
    v: pma::Variant,
    op: (u32, u32, u32),
    journal: &mut MuxJournal,
    i: u32,
) -> (i32, bool, bool) {
    if !journal.pending[i as usize] {
        let mut batch = Batch::empty(0);
        batch.count = 1;
        batch.ops[0].op = 0;
        batch.ops[0].offset = op.0;
        batch.ops[0].mask = u32::MAX;
        let (rc, ioctl, _) = exec_stream_batch_ops(os, profiler, &mut batch, &BOUNDS);
        if rc != 0 {
            return (rc, ioctl, false);
        }
        journal.saved[i as usize] = batch.ops[0].value;
    }
    write_mux(os, profiler, v, op)
}

pub fn clear_muxes_ops<O: CounterOs>(
    os: &mut O,
    profiler: RmIds,
    v: pma::Variant,
    topo: (u32, u32, &[u32; 32]),
    journal: &mut MuxJournal,
    keep: u32,
) -> i32 {
    let mut i = 202u32;
    let mut first = 0;
    while i > 0 {
        i -= 1;
        if journal.pending[i as usize] && keep & mux_slots(v, i, journal.required) == 0 {
            let rc = if let Some((off, _, mask)) = mux_op(v, topo, i, journal.required) {
                write_mux(
                    os,
                    profiler,
                    v,
                    (off, journal.saved[i as usize] & mask, mask),
                )
                .0
            } else {
                -22
            };
            if rc == 0 {
                journal.pending[i as usize] = false;
                journal.dirty = journal.dirty.saturating_sub(1);
            } else if first == 0 {
                first = rc;
            }
        }
    }
    first
}

#[allow(clippy::too_many_arguments)]
pub fn program_stream_muxes_ops<O: CounterOs>(
    os: &mut O,
    profiler: RmIds,
    v: pma::Variant,
    topo: (u32, u32, &[u32; 32]),
    slot_errors: &mut [SlotFailure; 13],
    seq: &mut u32,
    journal: &mut MuxJournal,
) -> u32 {
    let mut routes =
        pma::requested_routes(pma::stream_routes(v, journal.available), journal.required);
    let mut i = 0u32;
    while i < 202 {
        let slots = mux_slots(v, i, journal.required);
        if routes & slots != 0 {
            if let Some(op) = mux_op(v, topo, i, journal.required) {
                let (rc, ioctl, uncertain) = program_mux(os, profiler, v, op, journal, i);
                if (rc == 0 || uncertain) && !journal.pending[i as usize] {
                    journal.pending[i as usize] = true;
                    journal.dirty = journal.dirty.saturating_add(1);
                }
                if rc != 0 {
                    routes &= !slots;
                    record_stream_error(slot_errors, slots, rc, ioctl, seq);
                }
            } else if i >= 10 {
                break;
            }
        }
        i += 1;
    }
    routes
}

#[allow(clippy::too_many_arguments)]
pub fn program_stream_units_ops<O: CounterOs>(
    os: &mut O,
    profiler: RmIds,
    v: pma::Variant,
    gpcs: u32,
    max_tpc: u32,
    masks: &[u32; 32],
    mux_units: u32,
    required: u32,
    armed: &mut [u32; MAX_ARMED],
    slot_errors: &mut [SlotFailure; 13],
    seq: &mut u32,
) -> (usize, u32) {
    let mut count = 0;
    let mut rank = 0u32;
    let mut complete = mux_units;
    while rank < 192 {
        let selected = if rank == 0 { mux_units } else { mux_units & 15 };
        if rank > 0
            && (selected == 0 || pma::pmm_stream_tpc_slot(gpcs, max_tpc, masks, rank).is_none())
        {
            break;
        }
        let target = if required == 0 { None } else { Some(rank) };
        let (next, confirmed) = program_rank_ops(
            os,
            profiler,
            v,
            gpcs,
            max_tpc,
            masks,
            selected,
            armed,
            slot_errors,
            seq,
            target,
            count,
        );
        count = next;
        complete &= confirmed | !selected;
        if required == 0 || confirmed != selected {
            break;
        }
        rank += 1;
    }
    (count, complete)
}

#[allow(clippy::too_many_arguments)]
fn program_rank_ops<O: CounterOs>(
    os: &mut O,
    profiler: RmIds,
    v: pma::Variant,
    gpcs: u32,
    max_tpc: u32,
    masks: &[u32; 32],
    mux_units: u32,
    armed: &mut [u32; MAX_ARMED],
    slot_errors: &mut [SlotFailure; 13],
    seq: &mut u32,
    rank: Option<u32>,
    mut armed_count: usize,
) -> (usize, u32) {
    let mut armed_units = 0u32;
    let mut slot = 0u32;
    while slot < 13 {
        if mux_units & (1u32 << slot) == 0 {
            slot += 1;
            continue;
        }
        let mut have_tpc = true;
        let mut gpc = 0u32;
        let mut tpc = 0u32;
        if let Some(group) = pma::pmm_stream_slot_tpc(slot) {
            if let Some((g, physical, local)) =
                pma::pmm_stream_tpc_slot(gpcs, max_tpc, masks, rank.unwrap_or(group))
            {
                gpc = g;
                tpc = match v {
                    pma::Variant::Hopper
                    | pma::Variant::Gb100
                    | pma::Variant::Gb202
                    | pma::Variant::Gb20b => physical,
                    _ => local,
                };
            } else {
                have_tpc = false;
            }
        }
        if have_tpc {
            if let Some((base, profile, tag)) = pma::pmm_stream_unit(v, gpc, tpc, slot) {
                // Each optional unit is programmed all-or-none, independently of its peers.
                let mut batch = Batch::empty(0);
                let mut step = 0u32;
                let mut more = true;
                while more {
                    if let Some((off, val)) =
                        pma::pmm_metric_program_write_for(v, base, profile, tag, step)
                    {
                        let _ = push_write_ops(&mut batch, off, val, u32::MAX);
                        step = step.saturating_add(1);
                    } else {
                        more = false;
                    }
                }
                let (rc, ioctl, maybe_committed) =
                    exec_stream_batch_ops(os, profiler, &mut batch, &BOUNDS);
                if rc != 0 {
                    record_stream_error(slot_errors, 1u32 << slot, rc, ioctl, seq);
                    if maybe_committed && armed_count < MAX_ARMED {
                        armed[armed_count] = base;
                        armed_count += 1;
                    }
                } else if armed_count < MAX_ARMED {
                    armed[armed_count] = base;
                    armed_count += 1;
                    armed_units |= 1u32 << slot;
                }
            }
        }
        slot += 1;
    }
    (armed_count, armed_units)
}

#[allow(clippy::too_many_arguments)]
pub fn prepare_periodic_setup_ops<O: CounterOs>(
    os: &mut O,
    profiler: RmIds,
    v: pma::Variant,
    topo: (u32, u32, &[u32; 32]),
    interval_ns: u64,
    required_mask: u32,
    armed: &mut [u32; MAX_ARMED],
    journal: &mut MuxJournal,
) -> (i32, usize, u32) {
    let supported = pma::pmm_supported_counter_mask(v);
    if required_mask & !supported != 0 {
        return (-95, 0, 0);
    }
    let (gpcs, max_tpc, masks) = topo;
    if !pma::stream_topology_valid(v, gpcs, max_tpc) {
        return (-95, 0, 0);
    }
    if pma::pm_periodic_ticks(v, interval_ns).is_none() {
        return (
            if pma::pm_interval_valid(interval_ns) {
                -95
            } else {
                -22
            },
            0,
            0,
        );
    }
    let Some(start_idx) = pma::pm_periodic_start_index(v) else {
        return (-95, 0, 0);
    };
    let mut batch = Batch::empty(1);
    let mut idx = 0u32;
    let mut err = 0i32;
    let mut more = true;
    while err == 0 && more && idx < start_idx {
        if let Some((offset, value, mask)) = pma::pm_periodic_setup_write(v, interval_ns, idx) {
            if !push_write_ops(&mut batch, offset, value, mask) {
                err = -28;
            } else {
                idx = idx.saturating_add(1);
            }
        } else {
            more = false;
        }
    }
    if err != 0 {
        return (err, 0, 0);
    }
    let rc1 = exec_batch_ops(os, profiler, &mut batch, true);
    if rc1 != 0 {
        return (rc1, 0, 0);
    }
    let mut slot_errors = [SlotFailure::none(); 13];
    let mut seq = 0;
    journal.required = required_mask;
    let mux_units =
        program_stream_muxes_ops(os, profiler, v, topo, &mut slot_errors, &mut seq, journal);
    let (armed_count, armed_units) = program_stream_units_ops(
        os,
        profiler,
        v,
        gpcs,
        max_tpc,
        masks,
        mux_units,
        required_mask,
        armed,
        &mut slot_errors,
        &mut seq,
    );
    if armed_units == 0 {
        let fail_rc = pma::pmm_programming_error(required_mask, 0, &slot_errors, -5);
        let drc = disarm_stream_units_ops(os, profiler, armed, armed_count);
        return (fail_rc, if drc == 0 { 0 } else { armed_count }, 0);
    }
    let routed = pma::routed_units(armed_units, mux_units);
    if required_mask & !(pma::pmm_armed_counter_mask(routed) & supported) != 0 {
        let fail_rc = pma::pmm_programming_error(required_mask, routed, &slot_errors, -95);
        let drc = disarm_stream_units_ops(os, profiler, armed, armed_count);
        return (fail_rc, if drc == 0 { 0 } else { armed_count }, 0);
    }
    let clear = clear_muxes_ops(os, profiler, v, topo, journal, routed);
    if clear != 0 {
        let drc = disarm_stream_units_ops(os, profiler, armed, armed_count);
        return (clear, if drc == 0 { 0 } else { armed_count }, 0);
    }
    (0, armed_count, idx)
}

pub fn activate_periodic_stream_ops<O: CounterOs>(
    os: &mut O,
    client: &mut ClientState,
    v: pma::Variant,
    interval_ns: u64,
    mut idx: u32,
    armed: &[u32; MAX_ARMED],
    armed_count: usize,
) -> (i32, usize, bool, bool, u64) {
    let profiler = client_profiler(client.root);
    // Setup may have overlapped late DMA. Reconcile again, then fence
    // packets still in flight by their GPU trigger timestamp.
    let brc = discard_stream_backlog_ops(os, client);
    if brc != 0 {
        let drc = disarm_stream_units_ops(os, profiler, armed, armed_count);
        return (brc, if drc == 0 { 0 } else { armed_count }, false, false, 0);
    }
    let (trc, start_ts) = os.rm_sample_gpu(client.root.fd, client.root.client, SUB);
    if trc != 0 {
        let drc = disarm_stream_units_ops(os, profiler, armed, armed_count);
        return (trc, if drc == 0 { 0 } else { armed_count }, false, false, 0);
    }
    let mut err = 0i32;
    // Blackwell enables two registers. Commit both or leave both disabled.
    let mut trigger = Batch::empty(0);
    let mut more2 = true;
    while err == 0 && more2 {
        if let Some((offset, value, mask)) = pma::pm_periodic_setup_write(v, interval_ns, idx) {
            if !push_write_ops(&mut trigger, offset, value, mask) {
                err = -28;
            } else {
                idx = idx.saturating_add(1);
            }
        } else {
            more2 = false;
        }
    }
    if err != 0 {
        let drc = disarm_stream_units_ops(os, profiler, armed, armed_count);
        return (err, if drc == 0 { 0 } else { armed_count }, false, false, 0);
    }
    let rc2 = exec_batch_ops(os, profiler, &mut trigger, true);
    if rc2 != 0 {
        let drc = disarm_periodic_ops(os, profiler, v, armed, armed_count);
        return (
            rc2,
            if drc == 0 { 0 } else { armed_count },
            drc != 0,
            true,
            0,
        );
    }
    (0, armed_count, false, false, start_ts)
}

/// The elapsed word of an LTS record counts local cycles since the previous
/// trigger. Replicated FBP records share this clock and must not be summed.
/// Round up so the window guard covers every elapsed cycle.
#[expect(
    clippy::manual_div_ceil,
    reason = "keep the integer operations explicit for extraction"
)]
pub fn lts_clock_khz(cycles: u32, prev: u64, now: u64) -> u32 {
    if prev == 0 || now <= prev {
        return 0;
    }
    let dt = (now - prev) as u128;
    let num = cycles as u128 * 1_000_000;
    let khz = (num + dt - 1) / dt;
    if khz > u32::MAX as u128 {
        0
    } else {
        khz as u32
    }
}

pub fn drain_span_ops<O: CounterOs>(
    os: &O,
    base: usize,
    span: (u64, u64),
    peak: u32,
    acc: &mut StreamAcc,
    out: &mut [FullSnapshot],
    emitted: &mut usize,
) -> u64 {
    let (start, len) = span;
    let mut off = 0u64;
    let mut full = false;
    while !full && len.saturating_sub(off) >= 32 {
        let words = os.read_pma_packet(base, start.wrapping_add(off));
        let rec = pma::decode_pma_packet(&words);
        if rec.kind == 1 {
            if rec.timestamp_ns < acc.min_ts {
                off = off.saturating_add(32);
            } else if acc.has_pending && !pma::complete_tick(&acc.tick) {
                acc.overflow_pending = true;
                return off.saturating_add(32);
            } else if acc.has_pending {
                if let Some(slot) = out.get_mut(*emitted) {
                    *slot = FullSnapshot {
                        time: acc.cur_ts,
                        words: acc.cur_words,
                        peak_warps: peak,
                        reserved: acc.cur_sm0_parts,
                    };
                    *emitted = emitted.saturating_add(1);
                    acc.tick = pma::begin_tick(rec.seq, acc.required, acc.tpcs);
                    acc.cur_sm0_parts = 0;
                    acc.prev_ts = acc.cur_ts;
                    acc.cur_ts = rec.timestamp_ns;
                    acc.has_pending = true;
                    off = off.saturating_add(32);
                } else {
                    full = true;
                }
            } else {
                // A stopped flush ends the window but keeps the session totals.
                acc.tick = pma::begin_tick(rec.seq, acc.required, acc.tpcs);
                acc.cur_sm0_parts = 0;
                acc.prev_ts = acc.cur_ts;
                acc.cur_ts = rec.timestamp_ns;
                acc.has_pending = true;
                off = off.saturating_add(32);
            }
        } else {
            if rec.kind == 2 {
                if acc.has_pending {
                    if !pma::accept_packet(&mut acc.tick, &rec, acc.required) {
                        acc.overflow_pending = true;
                        return off.saturating_add(32);
                    }
                    pma::pma_record_apply(&mut acc.cur_words, &rec);
                    if rec.tag == pma::PMA_TAG_SM0 {
                        acc.cur_sm0_parts = acc.cur_sm0_parts.saturating_add(1);
                    } else if rec.tag == pma::PMA_TAG_FBP_LTS {
                        let khz = lts_clock_khz(rec.elapsed, acc.prev_ts, acc.cur_ts);
                        if khz > acc.lts_clk_khz {
                            acc.lts_clk_khz = khz;
                        }
                    }
                } else if acc.cur_ts != 0 {
                    // The stopped flush already published this trigger. Consume
                    // the late counter and report the gap before decoding more.
                    acc.overflow_pending = true;
                    full = true;
                }
            }
            off = off.saturating_add(32);
        }
    }
    off
}

fn drain_overflow_ops<O: CounterOs>(
    os: &mut O,
    client: &mut ClientState,
    channel: u32,
    cur: Cursor,
    can_finish: bool,
) -> (i32, usize, bool) {
    // A late gap owns the tail even if alignment or acknowledgement fails.
    if !client.stream.streaming {
        client.stream.tail_pending = true;
    }
    let synced_put = cur.put.wrapping_sub(cur.available & 31);
    if (synced_put & 31) != 0 {
        // A skewed remnant alone is no evidence of a new hardware overflow.
        if cur.overflow != 0 {
            client.stream.overflow_pending = true;
        }
        return (-71, 0, false);
    }
    let avail = cur.available & !31;
    let mut ack_ov = false;
    if avail > 0 {
        let mut ack = Cursor::empty();
        ack.channel = channel;
        ack.consumed = avail;
        let arc = os.pm_update(client_profiler(client.root), &mut ack);
        if arc != 0 {
            client.stream.overflow_pending = true;
            return (arc, 0, false);
        }
        ack_ov = ack.overflow != 0;
    }
    // The incomplete suffix is still owned by hardware.
    client.stream.overflow_pending = ack_ov;
    client.stream.overflow_remnant = (cur.available & 31) != 0;
    client.stream.get = synced_put.checked_rem(client.stream.buf_size).unwrap_or(0);
    client.stream.has_pending = false;
    // Break the timestamp pair across the gap, retaining the observed peak.
    client.stream.prev_ts = 0;
    client.stream.cur_ts = 0;
    client.stream.cur_words = [0; 20];
    client.stream.cur_sm0_parts = 0;
    // A stopped channel gets one retry to recover a transient gap.
    if !client.stream.streaming {
        if client.stream.overflow_seen && can_finish {
            client.stream.overflow_seen = false;
            client.stream.overflow_pending = false;
            client.stream.overflow_remnant = false;
            client.stream.tail_pending = false;
            client.stream.backlog_dirty = true;
        } else {
            client.stream.overflow_seen = true;
        }
    }
    (0, 0, true)
}

// Publish a pass only after its packets have been acknowledged. A failed
// acknowledgement leaves the output prefix and accumulator ready for replay.
fn drain_decode_ack_ops<O: CounterOs>(
    os: &mut O,
    client: &mut ClientState,
    channel: u32,
    peak: u32,
    avail: u64,
    out: &mut [FullSnapshot],
    committed_emitted: &mut usize,
) -> (i32, u64) {
    let size = client.stream.buf_size;
    let mut staged = client.stream;
    staged.overflow_remnant = false;
    let mut pass_emitted = *committed_emitted;
    let Some((first, second, _)) = pma::span(client.stream.get, avail, size, false) else {
        return (-71, 0);
    };
    os.acquire_fence();
    let base = client.mapping.address;
    let c1 = drain_span_ops(
        os,
        base,
        (client.stream.get, first),
        peak,
        &mut staged,
        out,
        &mut pass_emitted,
    );
    let mut consumed = c1;
    if c1 == first && second >= 32 && !staged.overflow_pending {
        consumed = consumed.saturating_add(drain_span_ops(
            os,
            base,
            (0, second),
            peak,
            &mut staged,
            out,
            &mut pass_emitted,
        ));
    }
    if consumed > 0 {
        let mut ack = Cursor::empty();
        ack.channel = channel;
        ack.consumed = consumed;
        let arc = os.pm_update(client_profiler(client.root), &mut ack);
        if arc != 0 {
            if ack.overflow != 0 {
                client.stream.overflow_pending = true;
            }
            return (arc, 0);
        }
        staged.get = staged
            .get
            .wrapping_add(consumed)
            .checked_rem(size)
            .unwrap_or(0);
        client.stream = staged;
        *committed_emitted = pass_emitted;
        if ack.overflow != 0 {
            client.stream.overflow_pending = true;
        }
    }
    (0, consumed)
}

fn flush_stopped_tail_ops(
    client: &mut ClientState,
    peak: u32,
    out: &mut [FullSnapshot],
    emitted: &mut usize,
) {
    if client.stream.has_pending && !pma::complete_tick(&client.stream.tick) {
        client.stream.overflow_pending = true;
    } else if client.stream.has_pending {
        if let Some(slot) = out.get_mut(*emitted) {
            *slot = FullSnapshot {
                time: client.stream.cur_ts,
                words: client.stream.cur_words,
                peak_warps: peak,
                reserved: client.stream.cur_sm0_parts,
            };
            *emitted = emitted.saturating_add(1);
            client.stream.has_pending = false;
            client.stream.cur_sm0_parts = 0;
        }
    }
    // A zero-capacity probe cannot confirm that the last snapshot was read.
    client.stream.tail_pending = (out.is_empty() && client.stream.tail_pending)
        || *emitted != 0
        || client.stream.has_pending;
}

const MAX_STOPPED_DRAIN_PASSES: usize = 16;

/// A stopped cursor must describe one consistent ring position, even at wrap.
pub fn cursor_matches_get(get: u64, available: u64, put: u64, size: u64) -> bool {
    if size < 32 {
        return false;
    }
    let s = size as u128;
    ((get as u128 + available as u128) % s) == ((put as u128) % s)
}

fn confirm_stopped_ops<O: CounterOs>(
    os: &mut O,
    client: &mut ClientState,
    channel: u32,
    passes: usize,
) -> (i32, u64) {
    let mut check = Cursor::empty();
    check.channel = channel;
    check.update = 1;
    check.wait = 1;
    check.request = 1;
    let crc = os.pm_update(client_profiler(client.root), &mut check);
    if crc != 0 {
        if check.overflow != 0 {
            client.stream.overflow_pending = true;
        }
        return (crc, 0);
    }
    if check.overflow != 0 {
        client.stream.overflow_pending = true;
        return (-11, 0);
    }
    if !cursor_matches_get(
        client.stream.get,
        check.available,
        check.put,
        client.stream.buf_size,
    ) {
        return (-11, 0);
    }
    if check.available != 0 && ((check.available & 31) != 0 || passes >= MAX_STOPPED_DRAIN_PASSES) {
        return (-11, 0);
    }
    (0, check.available)
}

fn drain_passes_ops<O: CounterOs>(
    os: &mut O,
    client: &mut ClientState,
    channel: u32,
    peak: u32,
    avail: u64,
    out: &mut [FullSnapshot],
) -> (i32, usize, bool) {
    // Match the consumer's empty-overflow retry bit at the public read
    // boundary. An acknowledged pass alone says nothing about the result.
    let seen = client.stream.overflow_seen;
    let can_finish = !client.stream.streaming & !out.is_empty();
    let (rc, count) = drain_batches_ops(os, client, channel, peak, avail, out);
    client.stream.overflow_seen = rc != 0 && seen;
    finish_drain_ops(client, rc, count, can_finish)
}

// A confirmed empty tail has no unread DMA bytes to discard. Report its
// gap before the consumer can mistake it for EOF. Preserve committed
// prefixes and zero-capacity probes for the normal retry protocol.
fn finish_drain_ops(
    client: &mut ClientState,
    rc: i32,
    count: usize,
    can_finish: bool,
) -> (i32, usize, bool) {
    if rc == 0 && count == 0 && can_finish && client.stream.overflow_pending {
        client.stream.has_pending = false;
        client.stream.overflow_pending = false;
        client.stream.tail_pending = false;
        client.stream.overflow_seen = true;
        client.stream.prev_ts = 0;
        client.stream.cur_ts = 0;
        client.stream.cur_words = [0; 20];
        client.stream.cur_sm0_parts = 0;
        return (0, 0, true);
    }
    (rc, count, false)
}

fn drain_batches_ops<O: CounterOs>(
    os: &mut O,
    client: &mut ClientState,
    channel: u32,
    peak: u32,
    mut avail: u64,
    out: &mut [FullSnapshot],
) -> (i32, usize) {
    let streaming = client.stream.streaming;
    let capacity = out.len();
    let mut committed_emitted = 0usize;
    let mut passes = 0usize;
    while avail > 0 {
        let (arc, consumed) = drain_decode_ack_ops(
            os,
            client,
            channel,
            peak,
            avail,
            out,
            &mut committed_emitted,
        );
        if arc != 0 {
            if !streaming {
                client.stream.tail_pending = true;
            }
            return (
                if committed_emitted > 0 { 0 } else { arc },
                committed_emitted,
            );
        }
        if client.stream.overflow_pending {
            if !streaming {
                client.stream.tail_pending = true;
            }
            return (
                if committed_emitted > 0 { 0 } else { -11 },
                committed_emitted,
            );
        }
        if streaming || committed_emitted >= capacity || consumed < avail {
            if !streaming {
                client.stream.tail_pending = true;
            }
            return (0, committed_emitted);
        }
        passes = passes.saturating_add(1);
        let (crc, remaining) = confirm_stopped_ops(os, client, channel, passes);
        if crc != 0 {
            if !streaming {
                client.stream.tail_pending = true;
            }
            return (
                if committed_emitted > 0 { 0 } else { crc },
                committed_emitted,
            );
        }
        avail = remaining;
    }
    if !streaming {
        flush_stopped_tail_ops(client, peak, out, &mut committed_emitted);
    }
    (0, committed_emitted)
}

pub fn drain_client_ops<O: CounterOs>(
    os: &mut O,
    active: &mut ActiveState,
    out: &mut [FullSnapshot],
) -> (i32, usize, bool) {
    let peak = active.peak;
    let Some(client) = active.owned.as_mut() else {
        return (-19, 0, false);
    };
    let Some(channel) = client.channel else {
        return (-19, 0, false);
    };
    if client.mapping.address == 0 || client.stream.buf_size < 32 {
        return (-19, 0, false);
    }
    if client.stream.trigger_dirty || client.stream.backlog_dirty {
        return (-16, 0, false);
    }
    // Keep querying after a completed tail: a direct collector caller can
    // still observe a late hardware overflow before the next Start.
    let profiler = client_profiler(client.root);
    let mut cur = Cursor::empty();
    cur.channel = channel;
    cur.update = 1;
    cur.wait = 1;
    cur.request = 1;
    let urc = os.pm_update(profiler, &mut cur);
    if urc != 0 {
        if cur.overflow != 0 {
            client.stream.overflow_pending = true;
        }
        if !client.stream.streaming {
            client.stream.tail_pending = true;
        }
        return (urc, 0, false);
    }
    let streaming = client.stream.streaming;
    let gap_remnant = !streaming
        && client.stream.overflow_remnant
        && (cur.available & !31) == 0
        && (cur.available & 31) != 0;
    if cur.overflow != 0 || client.stream.overflow_pending || gap_remnant {
        return drain_overflow_ops(os, client, channel, cur, !out.is_empty());
    }
    if !streaming
        && !cursor_matches_get(
            client.stream.get,
            cur.available,
            cur.put,
            client.stream.buf_size,
        )
    {
        client.stream.tail_pending = true;
        return (-11, 0, false);
    }
    let avail = cur.available & !31;
    if (cur.available & 31) == 0 {
        client.stream.overflow_remnant = false;
    } else if !streaming
        && (avail == 0 || !(client.stream.overflow_seen | client.stream.overflow_remnant))
    {
        // Ordinary partial tails wait intact. After a gap, decode any late
        // complete packets and let the confirmation handle the new suffix.
        client.stream.tail_pending = true;
        return (-11, 0, false);
    }
    drain_passes_ops(os, client, channel, peak, avail, out)
}

/// Discard stopped-channel packets, including late DMA after an empty tail drain.
/// Reconcile the software cursor only after a second, clean hardware read.
pub fn discard_stream_backlog_ops<O: CounterOs>(os: &mut O, client: &mut ClientState) -> i32 {
    let Some(channel) = client.channel else {
        return -19;
    };
    let size = client.stream.buf_size;
    if size < 32 {
        return -19;
    }
    let profiler = client_profiler(client.root);
    let mut cur = Cursor::empty();
    cur.channel = channel;
    cur.update = 1;
    cur.wait = 1;
    cur.request = 1;
    let urc = os.pm_update(profiler, &mut cur);
    if urc != 0 {
        client.stream.backlog_dirty = true;
        return urc;
    }
    let avail = cur.available & !31;
    if avail > 0 {
        // Block drains until a successful start, even if the acknowledgement fails.
        client.stream.backlog_dirty = true;
        let mut ack = Cursor::empty();
        ack.channel = channel;
        ack.consumed = avail;
        let arc = os.pm_update(profiler, &mut ack);
        if arc != 0 {
            return arc;
        }
    } else if cur.overflow != 0 {
        client.stream.backlog_dirty = true;
    }
    let mut check = Cursor::empty();
    check.channel = channel;
    check.update = 1;
    check.wait = 1;
    check.request = 1;
    let crc = os.pm_update(profiler, &mut check);
    if crc != 0 {
        client.stream.backlog_dirty = true;
        return crc;
    }
    if check.overflow != 0 {
        client.stream.backlog_dirty = true;
        return -11;
    }
    // A consume advances GET only. Even aligned movement of PUT means new DMA.
    if check.available != 0 || (check.put & 31) != 0 || check.put != cur.put {
        return -11;
    }
    // Only successful activation can retire the old session and allow drains.
    let next_get = check.put.checked_rem(size).unwrap_or(0);
    if next_get != client.stream.get {
        client.stream.backlog_dirty = true;
        client.stream.get = next_get;
    }
    0
}

fn cleanup_idle_muxes<O: CounterOs>(os: &mut O, client: &mut ClientState) -> i32 {
    if client.mux.dirty == 0
        || client.stream.streaming
        || client.armed_count != 0
        || client.stream.trigger_dirty
    {
        return 0;
    }
    let Some(v) = client.programmed else {
        return -95;
    };
    clear_muxes_ops(
        os,
        client_profiler(client.root),
        v,
        (client.gpcs, client.max_tpc, &client.gpc_masks),
        &mut client.mux,
        0,
    )
}

pub fn stream_start_slot_ops<O: CounterOs>(
    os: &mut O,
    slot: &mut Option<ActiveState>,
    ns: u64,
    required: u32,
    checked: bool,
) -> i32 {
    // A rejected plan must not even retry a previous shutdown.
    if let Some(active) = slot.as_mut() {
        if let Some(client) = active.owned.as_mut() {
            if client.closing || (client.stream.gen_owned && !checked) {
                return -16;
            }
            if let Some(v) = client.programmed {
                if required
                    & !pma::topology_counter_mask(
                        v,
                        client.gpcs,
                        client.max_tpc,
                        &client.gpc_masks,
                        client.mux.available,
                    )
                    != 0
                {
                    return -95;
                }
            }
            if client.mux.dirty != 0 && !client.stream.streaming {
                let rc = stream_stop_slot_ops(os, slot, checked);
                if rc != 0 {
                    return rc;
                }
            }
        }
    }
    let rc = start_attempt_ops(os, slot, ns, required, checked);
    if rc != 0 {
        if let Some(active) = slot.as_mut() {
            if let Some(client) = active.owned.as_mut() {
                let _ = cleanup_idle_muxes(os, client);
            }
        }
    }
    rc
}

fn start_attempt_ops<O: CounterOs>(
    os: &mut O,
    slot: &mut Option<ActiveState>,
    interval_ns: u64,
    required_mask: u32,
    gen_checked: bool,
) -> i32 {
    let Some(active) = slot.as_mut() else {
        return -19;
    };
    let Some(client) = active.owned.as_mut() else {
        return -19;
    };
    if client.stream.gen_owned && !gen_checked {
        return -16;
    }
    let Some(v) = client.programmed else {
        return -95;
    };
    if pma::pm_periodic_ticks(v, interval_ns).is_none() {
        return -22;
    }
    // Reject unknown slots before disarming an earlier configuration.
    if required_mask & !pma::pmm_supported_counter_mask(v) != 0 {
        return -95;
    }
    if client.stream.streaming || client.stream.tail_pending {
        return -16;
    }
    let profiler = client_profiler(client.root);
    if client.stream.trigger_dirty {
        let drc = disarm_periodic_ops(os, profiler, v, &client.armed_bases, client.armed_count);
        if drc != 0 {
            return drc;
        }
        client.armed_count = 0;
        client.stream.trigger_dirty = false;
    } else if client.armed_count > 0 {
        let drc = disarm_stream_units_ops(os, profiler, &client.armed_bases, client.armed_count);
        if drc != 0 {
            return drc;
        }
        client.armed_count = 0;
    }
    let brc = discard_stream_backlog_ops(os, client);
    if brc != 0 {
        return brc;
    }
    let mut armed = [0u32; MAX_ARMED];
    let (setup_rc, count, idx) = prepare_periodic_setup_ops(
        os,
        profiler,
        v,
        (client.gpcs, client.max_tpc, &client.gpc_masks),
        interval_ns,
        required_mask,
        &mut armed,
        &mut client.mux,
    );
    let (rc, armed_count, trigger_dirty, backlog_dirty, start_ts) = if setup_rc == 0 {
        activate_periodic_stream_ops(os, client, v, interval_ns, idx, &armed, count)
    } else {
        (setup_rc, count, false, false, 0)
    };
    // A failed rollback leaves bases for the next stop, close or start to retry.
    if armed_count > 0 {
        client.armed_bases = armed;
        client.armed_count = armed_count;
    }
    if trigger_dirty {
        client.stream.trigger_dirty = true;
    }
    if backlog_dirty {
        client.stream.backlog_dirty = true;
    }
    if rc == 0 {
        // The bound channel keeps its cursor across sessions.
        client.stream.trigger_dirty = false;
        client.stream.backlog_dirty = false;
        client.stream.overflow_pending = false;
        client.stream.overflow_remnant = false;
        client.stream.has_pending = false;
        client.stream.min_ts = start_ts;
        client.stream.required = required_mask;
        client.stream.lts_clk_khz = 0;
        client.stream.prev_ts = 0;
        client.stream.cur_ts = 0;
        client.stream.cur_words = [0; 20];
        client.stream.cur_sm0_parts = 0;
        if gen_checked {
            client.stream.gen_owned = true;
        }
        client.stream.streaming = true;
        client.stream.tail_pending = true;
        client.stream.overflow_seen = false;
    }
    rc
}

pub fn stream_stop_slot_ops<O: CounterOs>(
    os: &mut O,
    slot: &mut Option<ActiveState>,
    gen_checked: bool,
) -> i32 {
    let Some(active) = slot.as_mut() else {
        return -19;
    };
    let Some(client) = active.owned.as_mut() else {
        return -19;
    };
    if client.stream.gen_owned && !gen_checked {
        return -16;
    }
    let rc = client_stop_periodic_ops(os, client);
    if rc != 0 {
        return rc;
    }
    cleanup_idle_muxes(os, client)
}

pub fn stream_drain_slot_ops<O: CounterOs>(
    os: &mut O,
    slot: &mut Option<ActiveState>,
    out: &mut [FullSnapshot],
    gen_checked: bool,
) -> (i32, usize, bool) {
    let Some(active) = slot.as_mut() else {
        return (-19, 0, false);
    };
    if let Some(client) = active.owned.as_ref() {
        if client.closing || (client.stream.gen_owned && !gen_checked) {
            return (-16, 0, false);
        }
    }
    drain_client_ops(os, active, out)
}

/// Only driver lifecycle errors permit physical enumeration after a CUDA call.
pub fn cuda_pci_status(rc: i32) -> i32 {
    const CUDA_ERROR_NOT_INITIALIZED: i32 = 3;
    const CUDA_ERROR_DEINITIALIZED: i32 = 4;
    const CUDA_ERROR_NO_DEVICE: i32 = 100;
    const CUDA_ERROR_INVALID_DEVICE: i32 = 101;
    match rc {
        0 => 0,
        CUDA_ERROR_NOT_INITIALIZED | CUDA_ERROR_DEINITIALIZED => 1,
        CUDA_ERROR_NO_DEVICE | CUDA_ERROR_INVALID_DEVICE => -19,
        _ => -5,
    }
}

/// Status-aware readers can distinguish a gap that released the restart
/// guard from an ordinary overflow requiring a follow-up read.
pub const TERMINAL_GAP: i32 = 2;

pub fn drain_status(overflow: bool, streaming: bool, tail_pending: bool, detailed: bool) -> i32 {
    if !overflow {
        0
    } else if detailed && !streaming && !tail_pending {
        TERMINAL_GAP
    } else {
        1
    }
}
