#![forbid(unsafe_code)]
use crate::{
    counter_ops::{client_profiler, AVAILABLE, BOUNDS, BUFFER, DEVICE},
    pc::{self, Partial, Sample},
    pma::{self, ChipProfile},
    profiler_ops::{MapState, RmIds},
    rm_proto::{Cursor, Stream, Topology},
};

pub const PC_DRAIN_MAX_PACKETS: usize = 4096;

pub struct PcStreamState {
    pub root: RmIds,
    pub gpu: i32,
    pub map_fd: i32,
    pub mapping: MapState,
    pub channel: Option<u32>,
    pub variant: Option<pma::Variant>,
    pub topology: Topology,
    pub buf_size: u64,
    pub get: u64,
    pub streaming: bool,
    pub overflow_seen: bool,
}

impl PcStreamState {
    pub fn empty() -> Self {
        Self {
            root: RmIds {
                fd: -1,
                client: 0,
                parent: 0,
                object: 0,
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
            variant: None,
            topology: Topology::default(),
            buf_size: 0,
            get: 0,
            streaming: false,
            overflow_seen: false,
        }
    }
}

pub trait PcStreamOs {
    fn open_device(&mut self, ordinal: u32) -> (i32, RmIds, i32, Topology);
    fn getpagesize(&self) -> i32;
    fn pm_open_pc(&mut self, profiler: RmIds) -> i32;
    fn rm_alloc_mem(
        &mut self,
        root: RmIds,
        device: u32,
        mem: u32,
        size: u64,
        page: u64,
        flags: u32,
    ) -> i32;
    fn pm_start_pc(&mut self, profiler: RmIds, s: &mut Stream) -> i32;
    fn pm_stop_pc(&mut self, profiler: RmIds, channel: u32) -> i32;
    fn pm_credits(&mut self, profiler: RmIds, channel: u32, top: &Topology) -> i32;
    fn pc_program(&mut self, profiler: RmIds, profile: &ChipProfile, top: &Topology) -> i32;
    fn pc_disarm(&mut self, profiler: RmIds, profile: &ChipProfile, gr_off: u32) -> i32;
    fn pm_update(&mut self, profiler: RmIds, c: &mut Cursor) -> i32;
    fn rm_map(&mut self, root: RmIds, m: &mut MapState) -> (i32, i32);
    fn rm_unmap(&mut self, root: RmIds, map_fd: i32, m: &mut MapState) -> i32;
    fn rm_free(&mut self, r: RmIds) -> i32;
    fn close_fds(&mut self, ctl_fd: i32, gpu_fd: i32, map_fd: i32);
    fn read_packet(&self, base: usize, off: u64) -> [u8; 32];
    fn acquire_fence(&mut self);
}

pub fn pc_stream_close_ops<O: PcStreamOs>(os: &mut O, state: &mut PcStreamState) -> i32 {
    let profiler = client_profiler(state.root);
    let mut err = 0i32;
    if state.streaming {
        if let Some(v) = state.variant {
            let rc = os.pc_disarm(profiler, &BOUNDS, pc::pc_disarm_gr_offset(v));
            if err == 0 {
                err = rc;
            }
        }
        state.streaming = false;
    }
    if let Some(ch) = state.channel {
        let rc = os.pm_stop_pc(profiler, ch);
        if err == 0 {
            err = rc;
        }
        state.channel = None;
    }
    if state.mapping.address != 0 {
        let rc = os.rm_unmap(state.root, state.map_fd, &mut state.mapping);
        if err == 0 {
            err = rc;
        }
    }
    if state.root.fd >= 3 && state.root.client != 0 {
        let rc = os.rm_free(state.root);
        if err == 0 {
            err = rc;
        }
    }
    os.close_fds(state.root.fd, state.gpu, state.map_fd);
    *state = PcStreamState::empty();
    err
}

fn open_setup_channel<O: PcStreamOs>(
    os: &mut O,
    state: &mut PcStreamState,
    v: pma::Variant,
    hw_buf_bytes: u64,
) -> i32 {
    let page = os.getpagesize();
    if page <= 0 {
        return -22;
    }
    let buf_size =
        pc::pc_dma_buffer_bytes(hw_buf_bytes, page as u64, matches!(v, pma::Variant::Gb100));
    let profiler = client_profiler(state.root);
    let rc = os.pm_open_pc(profiler);
    if rc != 0 {
        return rc;
    }
    let rc = os.rm_alloc_mem(state.root, DEVICE, BUFFER, buf_size, page as u64, 9);
    if rc != 0 {
        return rc;
    }
    let rc = os.rm_alloc_mem(
        state.root,
        DEVICE,
        AVAILABLE,
        page as u64,
        page as u64,
        0x400009,
    );
    if rc != 0 {
        return rc;
    }
    let mut stream = Stream::empty();
    stream.size = buf_size;
    stream.mem = BUFFER;
    stream.available = AVAILABLE;
    let rc = os.pm_start_pc(profiler, &mut stream);
    if rc != 0 {
        return rc;
    }
    state.channel = Some(stream.channel);
    let rc = os.pm_credits(profiler, stream.channel, &state.topology);
    if rc != 0 {
        return rc;
    }
    let mut mapping = MapState {
        device: DEVICE,
        memory: BUFFER,
        size: buf_size as usize,
        linear: 0,
        address: 0,
    };
    let (mrc, map_fd) = os.rm_map(state.root, &mut mapping);
    if mrc != 0 {
        return mrc;
    }
    state.map_fd = map_fd;
    state.mapping = mapping;
    state.buf_size = buf_size;
    0
}

pub fn pc_stream_open_ops<O: PcStreamOs>(
    os: &mut O,
    ordinal: u32,
    hw_buf_bytes: u64,
) -> (i32, Option<PcStreamState>) {
    let (rc, root, gpu, top) = os.open_device(ordinal);
    let mut state = PcStreamState::empty();
    state.root = root;
    state.gpu = gpu;
    state.topology = top;
    if rc != 0 {
        let _ = pc_stream_close_ops(os, &mut state);
        return (rc, None);
    }
    let Some(v) = pma::variant(state.topology.architecture, state.topology.implementation) else {
        let _ = pc_stream_close_ops(os, &mut state);
        return (-95, None);
    };
    if pma::sm_base_for(v, 0, 0, 0, 1, state.topology.max_tpc).is_none() {
        let _ = pc_stream_close_ops(os, &mut state);
        return (-95, None);
    }
    state.variant = Some(v);
    let crc = open_setup_channel(os, &mut state, v, hw_buf_bytes);
    if crc != 0 {
        let _ = pc_stream_close_ops(os, &mut state);
        return (crc, None);
    }
    (0, Some(state))
}

fn reset_partials(partials: &mut [Partial]) {
    let mut i = 0usize;
    while i < partials.len() {
        partials[i] = Partial { bits: 0, used: 0 };
        i += 1;
    }
}

pub fn pc_stream_start_ops<O: PcStreamOs>(
    os: &mut O,
    state: &mut PcStreamState,
    partials: &mut [Partial],
) -> i32 {
    if state.streaming {
        return -16;
    }
    let Some(ch) = state.channel else {
        return -19;
    };
    let profiler = client_profiler(state.root);
    let mut cursor = Cursor::empty();
    cursor.channel = ch;
    cursor.update = 1;
    cursor.wait = 1;
    cursor.request = 1;
    let rc = os.pm_update(profiler, &mut cursor);
    if rc != 0 {
        return rc;
    }
    if cursor.available != 0 && state.buf_size != 0 {
        // Align the backlog down to whole 32-byte packets so the ack
        // covers only complete packets and `state.get` never lands on
        // an unaligned tail that would loop forever on `avail >= 32`.
        let avail = if cursor.available > state.buf_size {
            state.buf_size
        } else {
            cursor.available
        };
        let avail = avail - (avail % 32);
        if avail != 0 {
            let mut ack = Cursor::empty();
            ack.channel = ch;
            ack.consumed = avail;
            let rc = os.pm_update(profiler, &mut ack);
            if rc != 0 {
                return rc;
            }
            state.get = advance_get(state.get, avail, state.buf_size);
        }
    }
    reset_partials(partials);
    let rc = os.pc_program(profiler, &BOUNDS, &state.topology);
    if rc != 0 {
        return rc;
    }
    state.streaming = true;
    state.overflow_seen = false;
    0
}

pub fn pc_stream_stop_ops<O: PcStreamOs>(os: &mut O, state: &mut PcStreamState) -> i32 {
    if !state.streaming {
        return 0;
    }
    let Some(v) = state.variant else {
        return -19;
    };
    let profiler = client_profiler(state.root);
    let rc = os.pc_disarm(profiler, &BOUNDS, pc::pc_disarm_gr_offset(v));
    if rc == 0 {
        state.streaming = false;
    }
    rc
}

fn emit_samples(out: &mut [Sample], tmp: &[Sample; 4], n: usize, emitted: &mut usize) {
    let mut k = 0usize;
    while k < n && k < 4 && *emitted < out.len() {
        out[*emitted] = tmp[k];
        *emitted += 1;
        k += 1;
    }
}

#[allow(clippy::too_many_arguments)]
fn drain_span_packets<O: PcStreamOs>(
    os: &O,
    base: usize,
    start: u64,
    span_bytes: u64,
    bw: bool,
    partials: &mut [Partial],
    out: &mut [Sample],
    emitted: &mut usize,
    dropped: &mut u64,
    budget: &mut usize,
) -> u64 {
    let mut off = 0u64;
    let mut tmp = [Sample::default(); 4];
    // Overflow-safe form of `off + 32 <= span_bytes`: `off` never
    // exceeds `span_bytes`, so `span_bytes - off` cannot underflow.
    while off <= span_bytes && span_bytes - off >= 32 && *budget > 0 && *emitted + 4 <= out.len() {
        let pkt = os.read_packet(base, start + off);
        if let Some((hdr, n)) = pc::packet(&pkt, partials, bw, &mut tmp) {
            if hdr.dropped {
                *dropped = dropped.saturating_add(1);
            }
            emit_samples(out, &tmp, n, emitted);
        }
        off += 32;
        *budget -= 1;
    }
    off
}

pub fn pc_stream_drain_ops<O: PcStreamOs>(
    os: &mut O,
    state: &mut PcStreamState,
    partials: &mut [Partial],
    saved_partials: &mut [Partial],
    out: &mut [Sample],
) -> (i32, usize, u64, bool) {
    let Some(ch) = state.channel else {
        return (-19, 0, 0, false);
    };
    let Some(v) = state.variant else {
        return (-19, 0, 0, false);
    };
    if state.mapping.address == 0 || state.buf_size < 32 {
        return (-19, 0, 0, false);
    }
    let profiler = client_profiler(state.root);
    let mut cursor = Cursor::empty();
    cursor.channel = ch;
    cursor.update = 1;
    cursor.wait = 1;
    cursor.request = 1;
    let rc = os.pm_update(profiler, &mut cursor);
    if rc != 0 {
        return (rc, 0, 0, false);
    }
    if cursor.overflow != 0 {
        state.overflow_seen = true;
        reset_partials(partials);
        // Align down to whole packets: acking an unaligned tail would
        // leave `state.get` unaligned for the next drain.
        let avail = if cursor.available > state.buf_size {
            state.buf_size
        } else {
            cursor.available
        };
        let avail = avail - (avail % 32);
        if avail != 0 {
            let mut ack = Cursor::empty();
            ack.channel = ch;
            ack.consumed = avail;
            let arc = os.pm_update(profiler, &mut ack);
            if arc != 0 {
                // Do not advance `state.get` for an unacknowledged
                // consume: the ring still holds these bytes.
                return (arc, 0, 1, true);
            }
            state.get = advance_get(state.get, avail, state.buf_size);
        }
        return (0, 0, 1, true);
    }
    let avail = cursor.available - (cursor.available % 32);
    if avail == 0 || out.len() < 4 {
        return (0, 0, 0, false);
    }
    let Some((first, second, _)) = pma::span(state.get, avail, state.buf_size, false) else {
        return (-71, 0, 0, false);
    };
    os.acquire_fence();
    let bw = pc::pc_is_blackwell(v);
    // Snapshot the partials into the caller's pre-allocated scratch
    // slice before decoding so an ack failure can restore the exact
    // pre-drain state: `state.get` is only advanced after a successful
    // ack, so the same bytes decode again and half-consumed partial
    // samples must not be double-fed. The scratch lives in
    // `PcSlotData` (FFI) rather than a 32 KiB stack array.
    debug_assert_eq!(saved_partials.len(), partials.len());
    let n = if partials.len() < saved_partials.len() {
        partials.len()
    } else {
        saved_partials.len()
    };
    let mut i = 0usize;
    while i < n {
        saved_partials[i] = partials[i];
        i += 1;
    }
    let mut emitted = 0usize;
    let mut dropped = 0u64;
    let mut budget = PC_DRAIN_MAX_PACKETS;
    let c1 = drain_span_packets(
        os,
        state.mapping.address,
        state.get,
        first,
        bw,
        partials,
        out,
        &mut emitted,
        &mut dropped,
        &mut budget,
    );
    let c2 = if c1 == first && second >= 32 {
        drain_span_packets(
            os,
            state.mapping.address,
            0,
            second,
            bw,
            partials,
            out,
            &mut emitted,
            &mut dropped,
            &mut budget,
        )
    } else {
        0
    };
    let consumed = c1 + c2;
    if consumed != 0 {
        let mut ack = Cursor::empty();
        ack.channel = ch;
        ack.consumed = consumed;
        let arc = os.pm_update(profiler, &mut ack);
        if arc != 0 {
            // Roll back partials so the unacknowledged bytes decode
            // identically on retry; `state.get` was never advanced, so
            // report zero emitted/dropped rather than stale counts for
            // bytes that will be decoded again.
            let n = if partials.len() < saved_partials.len() {
                partials.len()
            } else {
                saved_partials.len()
            };
            let mut i = 0usize;
            while i < n {
                partials[i] = saved_partials[i];
                i += 1;
            }
            return (arc, 0, 0, false);
        }
        state.get = advance_get(state.get, consumed, state.buf_size);
    }
    (0, emitted, dropped, false)
}

/// Advance a ring cursor by `delta` bytes modulo `buf_size` without
/// overflowing: both operands are reduced first, then the conditional
/// subtract keeps the result in range for every `u64` input (no bound
/// on `buf_size` is needed).
fn advance_get(_get: u64, delta: u64, buf_size: u64) -> u64 {
    if buf_size == 0 {
        return 0;
    }
    let get = _get;
    let g = get % buf_size;
    let d = delta % buf_size;
    if d >= buf_size - g {
        d - (buf_size - g)
    } else {
        g + d
    }
}
