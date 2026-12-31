#![forbid(unsafe_code)]
#![allow(clippy::manual_range_contains)]
use crate::{
    pc,
    pma::{self, ChipProfile},
    ring::valid_span,
    rm_proto::*,
};

#[derive(Clone, Copy)]
pub struct RmIds {
    pub fd: i32,
    pub client: u32,
    pub parent: u32,
    pub object: u32,
}

#[derive(Clone, Copy)]
pub struct MapState {
    pub device: u32,
    pub memory: u32,
    pub size: usize,
    pub linear: u64,
    pub address: usize,
}

pub trait ProfilerOs {
    fn rm_free(&mut self, r: RmIds) -> i32;
    fn rm_alloc_pm(&mut self, r: RmIds, sub: u32, client: u32, ctx: u32) -> i32;
    fn rm_cmd_perm(&mut self, r: RmIds) -> (i32, [u8; 3]);
    fn rm_cmd_stop_step(&mut self, r: RmIds, channel: u32, pc: bool, step: u8) -> i32;
    fn rm_cmd_start_step(
        &mut self,
        r: RmIds,
        step: u8,
        pc: bool,
        s: &mut Stream,
        ctx: u8,
    ) -> (i32, u32);
    fn rm_cmd_update(&mut self, r: RmIds, p: &mut Cursor) -> i32;
    fn rm_cmd_credits(&mut self, r: RmIds, p: &mut Credits) -> i32;
    fn rm_cmd_batch(&mut self, r: RmIds, b: &mut Batch) -> i32;
    fn rm_cmd_fecs_enable(&mut self, r: RmIds, on: bool) -> i32;
    fn rm_alloc_fecs(&mut self, r: RmIds, b: &mut Buffer) -> i32;
    fn rm_bind_fecs(&mut self, r: RmIds, sub: u32, bind: &mut Binding) -> i32;
    fn rm_map_ioctl(&mut self, r: RmIds, m: &mut Map) -> i32;
    fn rm_unmap_ioctl(&mut self, r: RmIds, u: &mut Unmap) -> i32;
    fn mmap_ro(&mut self, len: usize, fd: i32) -> (i32, usize);
    fn munmap(&mut self, addr: usize, len: usize) -> i32;
    fn acquire_fence(&mut self);
    fn rm_arch_info(&mut self, r: RmIds) -> (i32, [u32; 4]);
    fn rm_gr_info(&mut self, r: RmIds) -> (i32, u32, u32);
    fn rm_gpc_mask(&mut self, r: RmIds) -> (i32, u32);
    fn rm_tpc_mask(&mut self, r: RmIds, gpc_bit: u32) -> (i32, u32);
    fn rm_credit_pools(&mut self, r: RmIds) -> (i32, CreditPools);
    fn rm_credit_mapping(&mut self, r: RmIds, map: &mut CreditMapping) -> i32;
    fn rm_total_credits(&mut self, r: RmIds) -> (i32, u32);
    fn probe_batch(&mut self, b: &Batch);
}

pub fn pm_stop_stage_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    channel: u32,
    pc_mode: bool,
    stage: u8,
) -> i32 {
    let mut rc = 0i32;
    let mut i = stage;
    while i >= 1 {
        let code = os.rm_cmd_stop_step(r, channel, pc_mode, i);
        if rc == 0 {
            rc = code;
        }
        i -= 1;
    }
    rc
}

/// An owned stream releases a strict suffix in reverse acquisition order.
/// The cursor always identifies the next outstanding RM command.
pub fn release_stream_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    channel: u32,
    remaining: &mut u8,
) -> i32 {
    while *remaining != 0 {
        let rc = os.rm_cmd_stop_step(r, channel, false, *remaining);
        if rc != 0 {
            return rc;
        }
        *remaining -= 1;
    }
    0
}

pub fn pm_stop_ops<O: ProfilerOs>(os: &mut O, r: RmIds, channel: u32, pc_flag: i32) -> i32 {
    if pc_flag < 0 || pc_flag > 1 {
        return -22;
    }
    pm_stop_stage_ops(os, r, channel, pc_flag == 1, 5)
}

pub fn pm_start_ops<O: ProfilerOs>(os: &mut O, r: RmIds, s: &mut Stream, pc_flag: i32) -> i32 {
    if !s.valid(pc_flag) {
        return -22;
    }
    let (perm_rc, permit) = os.rm_cmd_perm(r);
    let rc = permission(perm_rc, s.ctx == 1, permit[0], permit[1]);
    if rc != 0 {
        return rc;
    }
    let ctx = s.ctx;
    let pc_mode = pc_flag == 1;
    let mut i = 0u8;
    let mut result = 0i32;
    let mut done = false;
    while !done && i < 5 {
        let (step_rc, power0) = os.rm_cmd_start_step(r, i, pc_mode, s, ctx);
        if step_rc != 0 {
            let _ = pm_stop_stage_ops(os, r, s.channel, pc_mode, i);
            result = step_rc;
            done = true;
        } else if i == 0 && power0 != 0 {
            result = power0 as i32;
            done = true;
        } else {
            i += 1;
        }
    }
    result
}

pub fn pm_credits_ops<O: ProfilerOs>(os: &mut O, r: RmIds, channel: u32, counts: &[u16]) -> i32 {
    let n = counts.len();
    if n == 0 || n > 63 || channel > 255 {
        return -22;
    }
    let mut p = Credits {
        channel: channel as u8,
        count: n as u8,
        status: 0,
        index: 0,
        entries: [[0; 2]; 63],
    };
    let mut i = 0usize;
    while i < n && i < 63 {
        p.entries[i] = [2 | ((i as u16) << 8), counts[i]];
        i += 1;
    }
    let rc = os.rm_cmd_credits(r, &mut p);
    if rc == 0 && p.status != 0 {
        -5
    } else {
        rc
    }
}

pub fn pm_exec_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
) -> i32 {
    if !pma::valid_mode(b.mode) {
        return -22;
    }
    let count = b.count as usize;
    let Some(ops) = b.ops.get(..count) else {
        return -22;
    };
    if !pma::validate(profile, ops) {
        return -22;
    }
    os.rm_cmd_batch(r, b)
}

pub fn pm_span_ops<O: ProfilerOs>(os: &mut O, c: &Cursor, g: u64, n: u64) -> Option<[u64; 3]> {
    if n > 0xffe00000 {
        return None;
    }
    let (a, b, t) = pma::span(g, c.available, n, c.overflow != 0)?;
    os.acquire_fence();
    Some([a, b, t])
}

pub fn counter_deltas_ops(
    words: &[u32],
    previous: &mut [u32; 4],
    offsets: [u32; 4],
) -> Option<[u32; 4]> {
    if words.len() > u32::MAX as usize {
        return None;
    }
    pma::deltas(words, previous, offsets)
}

pub fn pc_packet_ops(
    d: &[u8; 32],
    s: &mut [pc::Partial; 2048],
    bw: i32,
) -> Option<([pc::Sample; 4], u32, u32, i32)> {
    if bw < 0 || bw > 1 {
        return None;
    }
    let mut out = [pc::Sample::default(); 4];
    let (h, n) = pc::packet(d, s, bw != 0, &mut out)?;
    Some((out, h.tpc, h.dropped as u32, n as i32))
}

pub fn pc_add_ops(slice: &mut [pc::Hot], pc_val: u64, k: u64, n: u64, a: u64, i: u64) -> i32 {
    if slice.len() > 65536 {
        return -22;
    }
    pc::add(slice, pc_val, k, n, a, i);
    0
}

pub fn fecs_open_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    sub: u32,
    hdr: u32,
    records: u32,
    count: u32,
) -> i32 {
    let Some(mut b) = Buffer::request(sub, hdr, records, count) else {
        return -22;
    };
    let mut rc = os.rm_alloc_fecs(r, &mut b);
    if rc != 0 {
        return rc;
    }
    let mut bind = Binding::request(r.object);
    rc = os.rm_bind_fecs(r, sub, &mut bind);
    if rc == 0 {
        rc = os.rm_cmd_fecs_enable(r, true);
    }
    if rc != 0 {
        let _ = os.rm_free(r);
    }
    rc
}

pub fn fecs_pop_precheck(n: u32, h_valid: bool, data_valid: bool) -> i32 {
    if Buffer::request(0, 0, 0, n).is_none() || !h_valid || !data_valid {
        -22
    } else {
        0
    }
}

pub fn fecs_pop_bounds_check(get: u32, put: u32, n: u32, fd: i32) -> i32 {
    if get >= n || put >= n {
        -71
    } else if fd < 3 {
        -9
    } else {
        0
    }
}

pub fn report_pop_precheck(data_valid: bool, n: u32, get: u32, put: u32) -> i32 {
    if !data_valid || n < 2 || n > u32::MAX / 16 || get >= n || put >= n {
        -22
    } else {
        0
    }
}

pub fn rm_map_ops<O: ProfilerOs>(os: &mut O, r: RmIds, fd: i32, m: &mut MapState) -> i32 {
    if fd < 3 {
        return -9;
    }
    if m.size == 0 || m.size > isize::MAX as usize || m.address != 0 {
        return -22;
    }
    let mut p = Map::request(r.client, m.device, m.memory, m.size as u64, fd);
    let rc = os.rm_map_ioctl(r, &mut p);
    if rc != 0 {
        return rc;
    }
    m.linear = p.linear;
    let (map_rc, addr) = os.mmap_ro(m.size, fd);
    if map_rc != 0 {
        let _ = rm_unmap_ops(os, r, m);
        return map_rc;
    }
    m.address = addr;
    0
}

pub fn rm_unmap_ops<O: ProfilerOs>(os: &mut O, r: RmIds, m: &mut MapState) -> i32 {
    if r.fd < 3 {
        return -9;
    }
    if m.size == 0
        || m.size > isize::MAX as usize
        || (m.address != 0 && !valid_span(m.address, 1, 1, m.size))
    {
        return -22;
    }
    if m.address != 0 {
        let u_rc = os.munmap(m.address, m.size);
        if u_rc != 0 {
            return u_rc;
        }
    }
    m.address = 0;
    let mut u = Unmap::request(r.client, m.device, m.memory, m.linear);
    os.rm_unmap_ioctl(r, &mut u)
}

pub fn rm_topology_ops<O: ProfilerOs>(os: &mut O, r: RmIds) -> (i32, Option<Topology>) {
    let (rc, arch) = os.rm_arch_info(r);
    if rc != 0 {
        return (rc, None);
    }
    let Some(blackwell) = pma::register_family(arch[0]) else {
        return (-95, None);
    };
    let mut snapshot = Topology {
        architecture: arch[0],
        implementation: arch[1],
        blackwell: u32::from(blackwell),
        ..Topology::default()
    };
    let (rc, max_tpc, sm_per_tpc) = os.rm_gr_info(r);
    if rc != 0 {
        return (rc, None);
    }
    if max_tpc < 1 || max_tpc > 16 || sm_per_tpc != 2 {
        return (-95, None);
    }
    snapshot.max_tpc = max_tpc;
    let (rc, mut gpcs) = os.rm_gpc_mask(r);
    if rc != 0 {
        return (rc, None);
    }
    if gpcs == 0 {
        return (-71, None);
    }
    let mut i = 0usize;
    let mut err = 0i32;
    while err == 0 && i < 32 && gpcs != 0 {
        let g = trailing_zeros_u32(gpcs);
        let (trc, tpc_mask) = os.rm_tpc_mask(r, g);
        if trc != 0 {
            err = trc;
        } else {
            let count = tpc_mask.count_ones();
            if count < 1 || count > max_tpc || (tpc_mask >> max_tpc) != 0 {
                err = -71;
            } else {
                // Keep physical GPC holes for the PMM address calculation.
                let index = if blackwell || arch[0] == 0x180 {
                    g as usize
                } else {
                    i
                };
                if index >= snapshot.masks.len() {
                    return (-71, None);
                }
                snapshot.masks[index] = tpc_mask;
                snapshot.counts[index] = count as u16;
                snapshot.gpcs = index as u32 + 1;
                snapshot.sms += count * sm_per_tpc;
                gpcs &= gpcs - 1;
                i += 1;
            }
        }
    }
    if err != 0 {
        (err, None)
    } else {
        (0, Some(snapshot))
    }
}

pub fn topology_variant(top: &Topology) -> (i32, Option<pma::Variant>) {
    let Some(v) = pma::variant(top.architecture, top.implementation) else {
        return (-95, None);
    };
    if !pma::stream_topology_valid(v, top.gpcs, top.max_tpc) {
        return (-22, None);
    }
    let mut sms = 0u32;
    let mut i = 0usize;
    let gpcs = top.gpcs as usize;
    let mut ok = true;
    while ok && i < gpcs && i < 32 {
        let count = top.counts[i] as u32;
        let mask = top.masks[i];
        if count > top.max_tpc || mask.count_ones() != count || (mask >> top.max_tpc) != 0 {
            ok = false;
        } else {
            sms = sms.saturating_add(count.saturating_mul(2));
            i += 1;
        }
    }
    if !ok || sms == 0 || sms != top.sms {
        (-22, None)
    } else {
        (0, Some(v))
    }
}

pub fn pre_blackwell(v: pma::Variant) -> bool {
    !matches!(
        v,
        pma::Variant::Gb100 | pma::Variant::Gb202 | pma::Variant::Gb20b
    )
}

pub fn batch_flush_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    optional: bool,
) -> i32 {
    if b.count == 0 {
        return 0;
    }
    let count = b.count;
    let rc = pm_exec_ops(os, r, profile, b);
    if rc != 0 {
        return rc;
    }
    if b.count != count {
        return -5;
    }
    let mut i = 0usize;
    let mut failed = false;
    let lim = count as usize;
    while !failed && i < lim && i < 124 {
        let st = b.ops[i].status;
        if st != 0 && !(optional && st == 4) {
            failed = true;
        }
        i += 1;
    }
    if failed {
        return -5;
    }
    os.probe_batch(b);
    b.count = 0;
    b.passed = 0;
    b.direct = 0;
    0
}

pub fn batch_write_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    offset: u32,
    value: u32,
    kind: u8,
) -> i32 {
    if b.count == 124 {
        let rc = batch_flush_ops(os, r, profile, b, false);
        if rc != 0 {
            return rc;
        }
    }
    if b.write(offset, value, u32::MAX, kind) {
        0
    } else {
        -22
    }
}

pub fn legacy_flush_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    bw: bool,
    resetting: bool,
) -> i32 {
    if b.count == 0 {
        return 0;
    }
    b.passed = 0;
    b.direct = 0;
    let count = b.count;
    let rc = pm_exec_ops(os, r, profile, b);
    if rc != 0 {
        return rc;
    }
    if b.count != count {
        return -5;
    }
    let mut i = 0usize;
    let mut failed = false;
    let lim = count as usize;
    while !failed && i < lim && i < 124 {
        let op = &b.ops[i];
        let optional = resetting || (bw && op.offset >= 0x2b1138 && op.offset <= 0x2b114c);
        if op.status != 0 && !(optional && op.status == 4) {
            failed = true;
        }
        i += 1;
    }
    if failed {
        return -5;
    }
    if b.mode == 1 {
        os.probe_batch(b);
    }
    b.count = 0;
    0
}

pub fn legacy_emit_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    flags: (bool, bool),
    reg: (u32, u32, u32, u8),
) -> i32 {
    let (bw, resetting) = flags;
    let (off, val, mask, kind) = reg;
    if b.count >= 124 {
        let rc = legacy_flush_ops(os, r, profile, b, bw, resetting);
        if rc != 0 {
            return rc;
        }
    }
    if b.write(off, val, mask, kind) {
        0
    } else {
        -22
    }
}

fn pc_legacy_pmm_enable_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    n: u32,
) -> i32 {
    let mut err = 0i32;
    let mut g = 0u32;
    while err == 0 && g < n {
        err = legacy_emit_ops(
            os,
            r,
            profile,
            b,
            (false, false),
            (0x244000 + g * 0x200, 0x100, 0x100, 0),
        );
        g += 1;
    }
    if err != 0 {
        return err;
    }
    legacy_flush_ops(os, r, profile, b, false, false)
}

fn pc_legacy_globals_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    bw: bool,
    n: u32,
) -> i32 {
    let mut err = 0i32;
    let mut i = 0u32;
    let mut more = true;
    while err == 0 && more {
        if let Some((reg, v)) = pma::global_write(bw, i, n) {
            err = legacy_emit_ops(os, r, profile, b, (bw, false), (reg, v, u32::MAX, 0));
            i = i.saturating_add(1);
        } else {
            more = false;
        }
    }
    if err != 0 {
        return err;
    }
    legacy_flush_ops(os, r, profile, b, bw, false)
}

fn pc_legacy_bw_clear_gpc_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    g: u32,
    count: u32,
) -> i32 {
    let regs = [0x100u32, 0x108, 0x110, 0x120];
    let mut err = 0i32;
    let mut t = 0u32;
    while err == 0 && t < count {
        let mut ri = 0usize;
        while err == 0 && ri < 4 {
            let off = 0x200000 + g * 0x4000 + 0x200 + t * 0x200 + regs[ri];
            err = legacy_emit_ops(os, r, profile, b, (true, true), (off, 0, u32::MAX, 0));
            ri += 1;
        }
        t += 1;
    }
    err
}

fn pc_legacy_bw_clear_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    tpcs: &[u16],
) -> i32 {
    let mut err = 0i32;
    let mut g = 0usize;
    while err == 0 && g < tpcs.len() {
        err = pc_legacy_bw_clear_gpc_ops(os, r, profile, b, g as u32, tpcs[g] as u32);
        g += 1;
    }
    if err != 0 {
        return err;
    }
    legacy_flush_ops(os, r, profile, b, true, true)
}

fn pc_legacy_sm_single_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    bw: bool,
    coords: (u32, u32, u32, u32, u32),
) -> i32 {
    let (g, t, sm, count, max) = coords;
    let Some(base) = pma::sm_base(bw, g, t, sm, count, max) else {
        return -22;
    };
    let mut err = 0i32;
    let mut i = 0u32;
    let mut more = true;
    while err == 0 && more {
        if let Some((reg, v)) = pma::sm_write(bw, g, t, sm, i) {
            err = legacy_emit_ops(os, r, profile, b, (bw, false), (base + reg, v, u32::MAX, 0));
            i = i.saturating_add(1);
        } else {
            more = false;
        }
    }
    err
}

fn pc_legacy_sm_gpc_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    bw: bool,
    dims: (u32, u32, u32),
) -> i32 {
    let (g, count, max) = dims;
    let mut err = 0i32;
    let mut t = 0u32;
    while err == 0 && t < count {
        err = pc_legacy_sm_single_ops(os, r, profile, b, bw, (g, t, 0, count, max));
        if err == 0 {
            err = pc_legacy_sm_single_ops(os, r, profile, b, bw, (g, t, 1, count, max));
        }
        t += 1;
    }
    err
}

fn pc_legacy_sms_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    bw: bool,
    max: u32,
    tpcs: &[u16],
) -> i32 {
    let mut err = 0i32;
    let mut g = 0usize;
    while err == 0 && g < tpcs.len() {
        err = pc_legacy_sm_gpc_ops(os, r, profile, b, bw, (g as u32, tpcs[g] as u32, max));
        g += 1;
    }
    if err != 0 {
        return err;
    }
    legacy_flush_ops(os, r, profile, b, bw, false)
}

fn valid_tpc_counts(tpcs: &[u16], max: u32) -> bool {
    let n = tpcs.len();
    let mut idx = 0usize;
    let mut bad_tpc = false;
    while !bad_tpc && idx < n {
        let x = tpcs[idx];
        if x == 0 || x as u32 > max {
            bad_tpc = true;
        }
        idx += 1;
    }
    !bad_tpc
}

pub fn pc_program_legacy_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    params: (u32, i32, u32),
    tpcs: &[u16],
) -> i32 {
    let (c, bw_flag, max) = params;
    let n = tpcs.len();
    if !pma::valid_mode(b.mode)
        || n < 1
        || n > 63
        || max < 1
        || max > 16
        || c > 255
        || !matches!(bw_flag, 0 | 1)
    {
        return -22;
    }
    if !valid_tpc_counts(tpcs, max) {
        return -22;
    }
    let bw = bw_flag == 1;
    let gr = if bw { 0x424000u32 } else { 0x419800u32 };
    b.count = 0;
    if !bw {
        let rc = pc_legacy_pmm_enable_ops(os, r, profile, b, n as u32);
        if rc != 0 {
            return rc;
        }
    }
    let rc = pm_credits_ops(os, r, c, tpcs);
    if rc != 0 {
        return rc;
    }
    let rc = pc_legacy_globals_ops(os, r, profile, b, bw, n as u32);
    if rc != 0 {
        return rc;
    }
    if bw {
        let rc = pc_legacy_bw_clear_ops(os, r, profile, b, tpcs);
        if rc != 0 {
            return rc;
        }
    }
    let rc = legacy_emit_ops(
        os,
        r,
        profile,
        b,
        (bw, false),
        (gr + 0x304, 0x80808a, u32::MAX, 0),
    );
    if rc != 0 {
        return rc;
    }
    let rc = legacy_flush_ops(os, r, profile, b, bw, false);
    if rc != 0 {
        return rc;
    }
    let rc = pc_legacy_sms_ops(os, r, profile, b, bw, max, tpcs);
    if rc != 0 {
        return rc;
    }
    let rc = legacy_emit_ops(os, r, profile, b, (bw, false), (gr + 0x3dc, 1, u32::MAX, 1));
    if rc != 0 {
        return rc;
    }
    legacy_flush_ops(os, r, profile, b, bw, false)
}

fn legacy_gr(v: pma::Variant) -> bool {
    pre_blackwell(v) && !matches!(v, pma::Variant::Hopper)
}

pub fn program_pc_globals_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    v: pma::Variant,
    top: &Topology,
) -> i32 {
    let mut err = 0i32;
    if legacy_gr(v) {
        let mut g = 0u32;
        while err == 0 && g < top.gpcs {
            if !b.write(0x244000 + g * 0x200, 0x100, 0x100, 0) {
                err = -22;
            }
            g += 1;
        }
        if err == 0 {
            err = batch_flush_ops(os, r, profile, b, false);
        }
    }
    let mut i = 0u32;
    let mut more = true;
    while err == 0 && more {
        if let Some((reg, value)) = pma::global_write_for(v, i, top.gpcs) {
            err = batch_write_ops(os, r, profile, b, reg, value, 0);
            if err == 0 {
                let optional =
                    matches!(v, pma::Variant::Gb202) && reg >= 0x2b1138 && reg <= 0x2b114c;
                err = batch_flush_ops(os, r, profile, b, optional);
            }
            i = i.saturating_add(1);
        } else {
            more = false;
        }
    }
    err
}

fn program_pc_router_reset_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    v: pma::Variant,
    g32: u32,
) -> i32 {
    let mut err = 0i32;
    let mut i = 0u32;
    let mut more = true;
    while err == 0 && more {
        if let Some((reg, value)) = pma::gpc_router_reset(v, g32, i) {
            err = batch_write_ops(os, r, profile, b, reg, value, 0);
            i = i.saturating_add(1);
        } else {
            more = false;
        }
    }
    err
}

fn program_pc_router_gb202_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    g32: u32,
    mask: u32,
    max_tpc: u32,
) -> i32 {
    let regs = [0x100u32, 0x108, 0x110, 0x120];
    let mut err = 0i32;
    let mut t = 0u32;
    while err == 0 && t < max_tpc {
        if (mask & (1u32 << t)) != 0 {
            let mut ri = 0usize;
            while err == 0 && ri < 4 {
                err = batch_write_ops(
                    os,
                    r,
                    profile,
                    b,
                    0x200200 + g32 * 0x4000 + t * 0x200 + regs[ri],
                    0,
                    0,
                );
                ri += 1;
            }
        }
        t += 1;
    }
    err
}

fn program_pc_router_gpc_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    v: pma::Variant,
    dims: (u32, u32, u32),
) -> i32 {
    let (g32, mask, max_tpc) = dims;
    let rc = program_pc_router_reset_ops(os, r, profile, b, v, g32);
    if rc != 0 {
        return rc;
    }
    if matches!(v, pma::Variant::Gb202) {
        let rc2 = program_pc_router_gb202_ops(os, r, profile, b, g32, mask, max_tpc);
        if rc2 != 0 {
            return rc2;
        }
    }
    batch_flush_ops(os, r, profile, b, matches!(v, pma::Variant::Gb202))
}

pub fn program_pc_routers_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    v: pma::Variant,
    top: &Topology,
) -> i32 {
    let mut err = 0i32;
    let gpcs = top.gpcs as usize;
    let mut g = 0usize;
    while err == 0 && g < gpcs && g < 32 {
        if top.masks[g] != 0 {
            err = program_pc_router_gpc_ops(
                os,
                r,
                profile,
                b,
                v,
                (g as u32, top.masks[g], top.max_tpc),
            );
        }
        g += 1;
    }
    err
}

fn program_pc_sm_single_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    v: pma::Variant,
    coords: (u32, u32, u32, u32, u32, u32),
) -> i32 {
    let (g32, t, logical, sm, count, max_tpc) = coords;
    let Some(base) = pma::sm_base_for(v, g32, t, sm, count, max_tpc) else {
        return -22;
    };
    let mut err = 0i32;
    let mut i = 0u32;
    let mut more = true;
    while err == 0 && more {
        if let Some((reg, value)) = pma::sm_write_for(v, g32, logical, sm, i) {
            err = batch_write_ops(os, r, profile, b, base + reg, value, 0);
            i = i.saturating_add(1);
        } else {
            more = false;
        }
    }
    err
}

fn program_pc_sm_gpc_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    v: pma::Variant,
    dims: (u32, u32, u32, u32),
) -> i32 {
    let (g32, count, mask, max_tpc) = dims;
    let mut err = 0i32;
    let mut logical = 0u32;
    let mut physical = 0u32;
    while err == 0 && physical < max_tpc {
        if (mask & (1u32 << physical)) != 0 {
            let t = if legacy_gr(v) { logical } else { physical };
            err = program_pc_sm_single_ops(
                os,
                r,
                profile,
                b,
                v,
                (g32, t, logical, 0, count, max_tpc),
            );
            if err == 0 {
                err = program_pc_sm_single_ops(
                    os,
                    r,
                    profile,
                    b,
                    v,
                    (g32, t, logical, 1, count, max_tpc),
                );
            }
            logical += 1;
        }
        physical += 1;
    }
    err
}

pub fn program_pc_sms_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    b: &mut Batch,
    v: pma::Variant,
    top: &Topology,
) -> i32 {
    let mut err = 0i32;
    let gpcs = top.gpcs as usize;
    let mut g = 0usize;
    while err == 0 && g < gpcs && g < 32 {
        err = program_pc_sm_gpc_ops(
            os,
            r,
            profile,
            b,
            v,
            (g as u32, top.counts[g] as u32, top.masks[g], top.max_tpc),
        );
        g += 1;
    }
    if err != 0 {
        return err;
    }
    batch_flush_ops(os, r, profile, b, false)
}

pub fn pc_program_topology_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    top: &Topology,
) -> i32 {
    let (vrc, vo) = topology_variant(top);
    let Some(v) = vo else {
        return vrc;
    };
    if pma::sm_base_for(v, 0, 0, 0, 1, top.max_tpc).is_none() {
        return -95;
    }
    let gr = if legacy_gr(v) {
        0x419800u32
    } else {
        0x424000u32
    };
    let mut b = Batch::empty(1);
    let rc = batch_write_ops(os, r, profile, &mut b, gr + 0x3dc, 0, 1);
    if rc != 0 {
        return rc;
    }
    let rc = batch_flush_ops(os, r, profile, &mut b, false);
    if rc != 0 {
        return rc;
    }
    let rc = program_pc_globals_ops(os, r, profile, &mut b, v, top);
    if rc != 0 {
        return rc;
    }
    let rc = program_pc_routers_ops(os, r, profile, &mut b, v, top);
    if rc != 0 {
        return rc;
    }
    if legacy_gr(v) || matches!(v, pma::Variant::Gb202) {
        let rc = batch_write_ops(os, r, profile, &mut b, gr + 0x304, 0x80808a, 0);
        if rc != 0 {
            return rc;
        }
        let rc = batch_flush_ops(os, r, profile, &mut b, false);
        if rc != 0 {
            return rc;
        }
    }
    let rc = program_pc_sms_ops(os, r, profile, &mut b, v, top);
    if rc != 0 {
        return rc;
    }
    let enable = pma::pc_enable_value(v);
    let rc = batch_write_ops(os, r, profile, &mut b, gr + 0x3dc, enable, 1);
    if rc != 0 {
        return rc;
    }
    batch_flush_ops(os, r, profile, &mut b, false)
}

fn domain_present(d: usize, available: u32) -> bool {
    match d {
        2 => available & (1 << 9) != 0,
        3 => available & (1 << 12) != 0,
        _ => true,
    }
}

pub fn pm_program_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    top: &Topology,
    available: u32,
) -> (i32, Option<[u32; 9]>) {
    let (vrc, vo) = topology_variant(top);
    let Some(v) = vo else {
        return (vrc, None);
    };
    let Some(domains) = pma::initial_domains(v, top.gpcs, top.max_tpc, &top.masks) else {
        return (-95, None);
    };
    let Some(counter_profile) = pma::pmm_counter_profile_at(domains) else {
        return (-95, None);
    };
    let mut b = Batch::empty(1);
    let mut err = 0i32;
    let mut d = 0usize;
    let limit = if matches!(v, pma::Variant::Gb20b) {
        2
    } else {
        4
    };
    while err == 0 && d < limit {
        if !domain_present(d, available) {
            d += 1;
            continue;
        }
        let base = domains[d];
        let mut i = 0u32;
        while err == 0 && i < 9 {
            if let Some((reg, value)) = pma::pmm_program_write(base, i) {
                err = batch_write_ops(os, r, profile, &mut b, reg, value, 0);
            } else {
                err = -22;
            }
            i += 1;
        }
        d += 1;
    }
    if err != 0 {
        return (err, None);
    }
    let flush_rc = batch_flush_ops(os, r, profile, &mut b, false);
    if flush_rc != 0 {
        b.count = 0;
        let mut rd = 0usize;
        let mut rb_err = 0i32;
        while rb_err == 0 && rd < limit {
            if !domain_present(rd, available) {
                rd += 1;
                continue;
            }
            rb_err = batch_write_ops(os, r, profile, &mut b, domains[rd] + 0x9c, 0, 0);
            rd += 1;
        }
        if rb_err == 0 {
            let _ = batch_flush_ops(os, r, profile, &mut b, false);
        }
        return (flush_rc, None);
    }
    (0, Some(counter_profile))
}

pub fn pm_stream_enable_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    profile: &ChipProfile,
    top: &Topology,
) -> i32 {
    let (vrc, vo) = topology_variant(top);
    let Some(v) = vo else {
        return vrc;
    };
    let mut b = Batch::empty(1);
    let mut err = 0i32;
    let mut i = 0u32;
    while err == 0 && i < 3 {
        if let Some((reg, value)) = pma::pm_stream_enable_write(v, i) {
            err = batch_write_ops(os, r, profile, &mut b, reg, value, 0);
        }
        i += 1;
    }
    if err == 0 {
        err = batch_flush_ops(os, r, profile, &mut b, false);
    }
    err
}

pub fn unsupported_rc(rc: i32) -> bool {
    rc == -95 || rc == -25 || rc == 86 || rc == 36
}

pub fn pool_shares_ops(pools: &CreditPools, map: &CreditMapping, out: &mut [u16]) -> i32 {
    if map.status != 0 || map.count as usize != out.len() {
        return -71;
    }
    let pool_count = pools.count as usize;
    if pool_count > 30 || out.len() > 63 {
        return -71;
    }
    let n = out.len();
    let mut g = 0usize;
    let mut err = 0i32;
    while err == 0 && g < n && g < 63 {
        let q = map.queries[g];
        let kind = q[0];
        let index = q[1];
        let id = q[2];
        if kind != 2 || index as usize != g {
            err = -71;
        } else {
            let mut match_count = 0u32;
            let mut total = 0u16;
            let mut pi = 0usize;
            while pi < pool_count && pi < 30 {
                let p = &pools.pools[pi];
                if p.kind == 2 && p.id == id {
                    match_count += 1;
                    total = p.total;
                }
                pi += 1;
            }
            if match_count != 1 {
                err = -71;
            } else {
                let mut members = 0u32;
                let mut qi = 0usize;
                while qi < n && qi < 63 {
                    if map.queries[qi][2] == id {
                        members += 1;
                    }
                    qi += 1;
                }
                let share = credit_share(total as u32, members) as u16;
                if share == 0 {
                    err = -28;
                } else {
                    out[g] = share;
                }
            }
        }
        g += 1;
    }
    err
}

fn mapped_credits_ops<O: ProfilerOs>(os: &mut O, r: RmIds, out: &mut [u16]) -> i32 {
    let (mut rc, pools) = os.rm_credit_pools(r);
    if rc == 0 {
        let mut map = CreditMapping::empty();
        map.count = out.len() as u16;
        let mut g = 0usize;
        while g < out.len() && g < 63 {
            map.queries[g] = [2, g as u8, 0xff];
            g += 1;
        }
        rc = os.rm_credit_mapping(r, &mut map);
        if rc == 0 {
            return pool_shares_ops(&pools, &map, out);
        }
    }
    rc
}

pub fn query_credits_ops<O: ProfilerOs>(os: &mut O, r: RmIds, out: &mut [u16]) -> i32 {
    let rc = mapped_credits_ops(os, r, out);
    if rc == 0 {
        return 0;
    }
    if !unsupported_rc(rc) {
        return rc;
    }
    let (trc, total) = os.rm_total_credits(r);
    if trc == 0 {
        let share = credit_share(total, out.len() as u32);
        if share == 0 {
            return -28;
        }
        let mut i = 0usize;
        while i < out.len() {
            out[i] = share as u16;
            i += 1;
        }
        0
    } else if !unsupported_rc(trc) {
        trc
    } else {
        0
    }
}

// RM credit indices are dense even when the physical GPC mask has holes.
fn logical_counts(top: &Topology) -> (usize, [u16; 32]) {
    let mut counts = [0; 32];
    let mut i = 0usize;
    let mut n = 0usize;
    while i < top.gpcs as usize && i < 32 {
        if top.counts[i] != 0 && n < counts.len() {
            counts[n] = top.counts[i];
            n += 1;
        }
        i += 1;
    }
    (n, counts)
}

pub fn pm_topology_credits_ops<O: ProfilerOs>(os: &mut O, r: RmIds, c: u32, top: &Topology) -> i32 {
    if c > 255 || topology_variant(top).1.is_none() {
        return -22;
    }
    let (n, mut counts) = logical_counts(top);
    let Some(entries) = counts.get_mut(..n) else {
        return -22;
    };
    let qrc = query_credits_ops(os, r, entries);
    if qrc != 0 {
        return qrc;
    }
    let Some(slice) = counts.get(..n) else {
        return -22;
    };
    pm_credits_ops(os, r, c, slice)
}

// RM identifies pools by (router kind, opaque ID). The stream uses
// logical GPCs 0..n and one router each for FBP and SYS.
fn router(i: usize, n: usize) -> (u8, u8) {
    if i < n {
        (2, i as u8)
    } else if i == n {
        (1, 0)
    } else {
        (3, 0)
    }
}

fn pool_limit(pools: &CreditPools, kind: u8, id: u8, mapped: bool, members: u32) -> (i32, u16) {
    let mut cap = u16::MAX;
    let mut matches = 0;
    let mut i = 0;
    while i < pools.count as usize && i < 30 {
        let p = &pools.pools[i];
        if p.kind == kind && (!mapped || p.id == id) {
            if p.total < cap {
                cap = p.total;
            }
            matches += 1;
        }
        i += 1;
    }
    if matches == 0 || (mapped && matches != 1) {
        return (-71, 0);
    }
    let limit = credit_share(cap as u32, members) as u16;
    (0, if kind != 2 && limit > 16 { 16 } else { limit })
}

fn mapped_limit(pools: &CreditPools, map: &CreditMapping, i: usize, n: usize) -> (i32, u16) {
    let (kind, index) = router(i, n);
    let q = map.queries[i];
    if q[0] != kind || q[1] != index {
        return (-71, 0);
    }
    let mut members = 0;
    let mut j = 0;
    while j < map.count as usize && j < 63 {
        let other = map.queries[j];
        if other[0] == kind && other[2] == q[2] {
            members += 1;
        }
        j += 1;
    }
    pool_limit(pools, kind, q[2], true, members)
}

fn stream_mapping<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    pools: &CreditPools,
    n: usize,
    map: &mut CreditMapping,
) -> i32 {
    if pools.count == 0 {
        return -95;
    }
    if pools.count > 30 {
        return -71;
    }
    let mut extras = false;
    let mut i = 0;
    while i < pools.count as usize {
        let kind = pools.pools[i].kind;
        if kind == 1 || kind == 3 {
            extras = true;
        }
        i += 1;
    }
    let count = if extras { n + 2 } else { n };
    map.count = count as u16;
    i = 0;
    while i < count && i < 63 {
        let (kind, index) = router(i, n);
        map.queries[i] = [kind, index, 0xff];
        i += 1;
    }
    let rc = os.rm_credit_mapping(r, map);
    if rc != 0 {
        map.count = count as u16;
        return rc;
    }
    if map.status != 0 || map.count as usize != count {
        return -71;
    }
    rc
}

pub struct StreamBudget {
    pub limits: [u16; 63],
    pub total: u32,
}

fn stream_budget<O: ProfilerOs>(os: &mut O, r: RmIds, n: usize, b: &mut StreamBudget) -> i32 {
    let (rc, pools) = os.rm_credit_pools(r);
    if rc != 0 && !unsupported_rc(rc) {
        return rc;
    }
    let mut map = CreditMapping::empty();
    let mrc = if rc == 0 {
        stream_mapping(os, r, &pools, n, &mut map)
    } else {
        rc
    };
    if mrc != 0 && !unsupported_rc(mrc) {
        return mrc;
    }
    let (trc, total) = os.rm_total_credits(r);
    let complete = mrc == 0 && map.count as usize == n + 2;
    if trc != 0 && (!complete || !unsupported_rc(trc)) {
        return trc;
    }
    b.total = if trc == 0 { total } else { u32::MAX };
    stream_limits(&pools, &map, n, mrc == 0, complete, b)
}

fn stream_limits(
    pools: &CreditPools,
    map: &CreditMapping,
    n: usize,
    mapped: bool,
    complete: bool,
    b: &mut StreamBudget,
) -> i32 {
    let shared = credit_share(b.total, n as u32 + 2) as u16;
    let mut i = 0;
    while i < n + 2 && i < 63 {
        let (kind, _) = router(i, n);
        let (err, limit) = if mapped && i < map.count as usize {
            mapped_limit(pools, map, i, n)
        } else if i < map.count as usize {
            // Without IDs, budget for every router of this kind sharing
            // the smallest possible pool.
            pool_limit(pools, kind, 0, false, if i < n { n as u32 } else { 1 })
        } else {
            (0, if i < n { 40 } else { 16 })
        };
        if err != 0 {
            return err;
        }
        b.limits[i] = if !complete && shared < limit {
            shared
        } else {
            limit
        };
        i += 1;
    }
    0
}

// Validate the final wire entries, including both non-GPC routers.
fn credits_fit(p: &Credits, b: &StreamBudget) -> bool {
    let mut left = b.total;
    let mut i = p.count as usize;
    let mut fits = i <= 63;
    while fits && i != 0 {
        i -= 1;
        let x = p.entries[i][1];
        if x == 0 || x > b.limits[i] || x as u32 > left {
            fits = false;
        } else {
            left -= x as u32;
        }
    }
    fits
}

fn stream_request(c: u32, n: usize, b: &StreamBudget) -> Credits {
    let mut p = Credits {
        channel: c as u8,
        count: (n + 2) as u8,
        status: 0,
        index: 0,
        entries: [[0; 2]; 63],
    };
    let mut i = 0;
    while i < n + 2 && i < 63 {
        let (kind, index) = router(i, n);
        p.entries[i] = [kind as u16 | ((index as u16) << 8), b.limits[i]];
        i += 1;
    }
    p
}

pub fn set_stream_credits_ops<O: ProfilerOs>(os: &mut O, r: RmIds, c: u32, top: &Topology) -> i32 {
    if c > 255 || topology_variant(top).1.is_none() {
        return -22;
    }
    let (n, _) = logical_counts(top);
    let mut budget = StreamBudget {
        limits: [0; 63],
        total: 0,
    };
    let rc = stream_budget(os, r, n, &mut budget);
    if rc != 0 {
        return rc;
    }
    let mut p = stream_request(c, n, &budget);
    if !credits_fit(&p, &budget) {
        return -28;
    }
    let rc = os.rm_cmd_credits(r, &mut p);
    // SET_CREDITS replaces all allocations. Never retry with a subset.
    if rc == 0 && p.status != 0 {
        -5
    } else {
        rc
    }
}

pub fn release_domains_ops<O: ProfilerOs>(
    os: &mut O,
    r: RmIds,
    v: pma::Variant,
    profile: &ChipProfile,
    topo: (u32, u32, &[u32; 32]),
    available: u32,
) -> i32 {
    let Some(domains) = pma::initial_domains(v, topo.0, topo.1, topo.2) else {
        return -95;
    };
    let mut b = Batch::empty(1);
    let mut err = 0i32;
    let mut d = 0usize;
    let limit = if matches!(v, pma::Variant::Gb20b) {
        2
    } else {
        4
    };
    while err == 0 && d < limit {
        if !domain_present(d, available) {
            d += 1;
            continue;
        }
        err = batch_write_ops(os, r, profile, &mut b, domains[d] + 0x9c, 0, 0);
        d += 1;
    }
    if err == 0 {
        err = batch_flush_ops(os, r, profile, &mut b, false);
    }
    err
}

fn trailing_zeros_u32(mut x: u32) -> u32 {
    if x == 0 {
        return 32;
    }
    let mut n = 0u32;
    while n < 32 && (x & 1) == 0 {
        x >>= 1;
        n += 1;
    }
    n
}
