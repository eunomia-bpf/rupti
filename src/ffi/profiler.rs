// NVIDIA OpenRM NVOS21/00/54, cl90cd and ctrlb0ccprofiler (MIT).
use super::{
    common::valid,
    profiler_ops::{
        counter_deltas_ops, fecs_open_ops, fecs_pop_bounds_check, fecs_pop_precheck, pc_add_ops,
        pc_packet_ops, pc_program_legacy_ops, pc_program_topology_ops, pm_credits_ops, pm_exec_ops,
        pm_program_ops, pm_span_ops, pm_start_ops, pm_stop_ops, pm_stream_enable_ops,
        pm_topology_credits_ops, release_domains_ops, report_pop_precheck, rm_map_ops,
        rm_topology_ops, rm_unmap_ops, set_stream_credits_ops, MapState, ProfilerOs, RmIds,
    },
    rm::{syscall, IOCTL},
    Record, SavedErrno,
};
use crate::{
    fecs, pc,
    pma::{self, ChipProfile},
    report,
    rm_proto::*,
};
use core::mem::{offset_of, size_of};
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Rm {
    pub(super) fd: i32,
    pub(super) client: u32,
    pub(super) parent: u32,
    pub(super) object: u32,
}
impl Rm {
    fn ids(&self) -> RmIds {
        RmIds {
            fd: self.fd,
            client: self.client,
            parent: self.parent,
            object: self.object,
        }
    }
    fn from_ids(id: RmIds) -> Self {
        Self {
            fd: id.fd,
            client: id.client,
            parent: id.parent,
            object: id.object,
        }
    }
}
#[repr(C)]
pub struct Mapping {
    pub(super) device: u32,
    pub(super) memory: u32,
    pub(super) size: usize,
    pub(super) linear: u64,
    pub(super) address: *mut u8,
}
const _: () = {
    assert!(
        size_of::<Rm>() == 16
            && offset_of!(Rm, fd) == 0
            && offset_of!(Rm, client) == 4
            && offset_of!(Rm, parent) == 8
            && offset_of!(Rm, object) == 12
    );
    assert!(
        size_of::<Mapping>() == 32
            && offset_of!(Mapping, device) == 0
            && offset_of!(Mapping, memory) == 4
            && offset_of!(Mapping, size) == 8
            && offset_of!(Mapping, linear) == 16
            && offset_of!(Mapping, address) == 24
    );
};
macro_rules! borrow {
    ($($p:ident),* ; $($q:ident),* $(; $fail:ident)?) => {
        if false $(|| !valid($p,1))* $(|| !valid($q,1))* { return borrow!(@err $($fail)?); }
        $(let $p = unsafe { &*$p };)* $(let $q = unsafe { &mut *$q };)*
    };
    (@err) => {-22}; (@err void) => {{}};
}
impl Rm {
    pub(super) fn io<T>(&self, number: usize, p: &mut T, status: fn(&T) -> u32) -> i32 {
        if self.fd < 3 {
            return -9;
        }
        let r = unsafe { syscall(IOCTL, self.fd as usize, number, p as *mut _ as usize) };
        crate::rm_proto::status(r as i64, status(p))
    }
    pub(super) fn alloc<T>(&self, class: u32, p: &mut T) -> i32 {
        self.alloc_prefix(class, p, size_of::<T>() as u32)
    }
    pub(super) fn alloc_prefix<T>(&self, class: u32, p: &mut T, len: u32) -> i32 {
        if len as usize > size_of::<T>() {
            return -22;
        }
        let mut a = Alloc {
            client: self.client,
            parent: self.parent,
            object: self.object,
            class,
            params: p as *mut _ as u64,
            len,
            status: u32::MAX,
        };
        self.io(0xc020462b, &mut a, |p| p.status)
    }
    pub(super) fn cmd<T>(&self, cmd: u32, p: &mut T) -> i32 {
        let mut c = command(
            self.client,
            self.object,
            cmd,
            p as *mut _ as u64,
            size_of::<T>() as u32,
        );
        self.io(RM_CONTROL, &mut c, |p| p.status)
    }
}
extern "C" {
    fn mmap(p: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    fn munmap(p: *mut u8, len: usize) -> i32;
}
pub(super) struct SysProfilerOs;
impl ProfilerOs for SysProfilerOs {
    fn rm_free(&mut self, r: RmIds) -> i32 {
        Rm::from_ids(r).io(
            0xc0104629,
            &mut [r.client, r.parent, r.object, u32::MAX],
            |p| p[3],
        )
    }
    fn rm_alloc_pm(&mut self, r: RmIds, mut sub: u32, client: u32, ctx: u32) -> i32 {
        let rm = Rm::from_ids(r);
        if sub == 0 {
            rm.alloc(0xb2cc, &mut [client, ctx])
        } else {
            rm.alloc(0xb1cc, &mut sub)
        }
    }
    fn rm_cmd_perm(&mut self, r: RmIds) -> (i32, [u8; 3]) {
        let mut out = [0u8; 3];
        let rc = Rm::from_ids(r).cmd(0xb0cc011d, &mut out);
        (rc, out)
    }
    fn rm_cmd_stop_step(&mut self, r: RmIds, mut channel: u32, pc_mode: bool, step: u8) -> i32 {
        let rm = Rm::from_ids(r);
        match step {
            5 => rm.cmd(0xb0cc0108, &mut ()),
            4 => rm.cmd(if pc_mode { 0xb0cc010c } else { 0xb0cc0104 }, &mut ()),
            3 => rm.cmd(0xb0cc0102, &mut ()),
            2 => rm.cmd(0xb0cc0106, &mut channel),
            _ => rm.cmd(0xb0cc0302, &mut 0xfcfu32),
        }
    }
    fn rm_cmd_start_step(
        &mut self,
        r: RmIds,
        step: u8,
        pc_mode: bool,
        s: &mut Stream,
        mut ctx: u8,
    ) -> (i32, u32) {
        let rm = Rm::from_ids(r);
        let mut power = [0u32, 0x545, 0];
        let rc = match step {
            0 => rm.cmd(0xb0cc0301, &mut power),
            1 => rm.cmd(0xb0cc0105, s),
            2 => rm.cmd(0xb0cc0101, &mut ctx),
            3 if pc_mode => rm.cmd(0xb0cc010b, &mut ()),
            3 => rm.cmd(0xb0cc0103, &mut ctx),
            _ => rm.cmd(0xb0cc0107, &mut ()),
        };
        (rc, power[0])
    }
    fn rm_cmd_update(&mut self, r: RmIds, p: &mut Cursor) -> i32 {
        Rm::from_ids(r).cmd(0xb0cc0109, p)
    }
    fn rm_cmd_credits(&mut self, r: RmIds, p: &mut Credits) -> i32 {
        Rm::from_ids(r).cmd(0xb0cc010e, p)
    }
    fn rm_cmd_batch(&mut self, r: RmIds, b: &mut Batch) -> i32 {
        Rm::from_ids(r).cmd(0xb0cc010a, b)
    }
    fn rm_cmd_fecs_enable(&mut self, r: RmIds, on: bool) -> i32 {
        Rm::from_ids(r).cmd(0x90cd0101, &mut [u32::from(on), 1])
    }
    fn rm_alloc_fecs(&mut self, r: RmIds, b: &mut Buffer) -> i32 {
        Rm::from_ids(r).alloc(0x90cd, b)
    }
    fn rm_bind_fecs(&mut self, r: RmIds, sub: u32, bind: &mut Binding) -> i32 {
        Rm {
            object: sub,
            ..Rm::from_ids(r)
        }
        .cmd(0x20801238, bind)
    }
    fn rm_map_ioctl(&mut self, r: RmIds, m: &mut Map) -> i32 {
        Rm::from_ids(r).io(0xc038464e, m, |p| p.status)
    }
    fn rm_unmap_ioctl(&mut self, r: RmIds, u: &mut Unmap) -> i32 {
        Rm::from_ids(r).io(0xc020464f, u, |p| p.status)
    }
    fn mmap_ro(&mut self, len: usize, fd: i32) -> (i32, usize) {
        let addr = unsafe { mmap(core::ptr::null_mut(), len, 1, 1, fd, 0) };
        if addr as isize == -1 {
            (unsafe { -*super::__errno_location() }, 0)
        } else {
            (0, addr as usize)
        }
    }
    fn munmap(&mut self, addr: usize, len: usize) -> i32 {
        if unsafe { munmap(addr as *mut u8, len) } != 0 {
            unsafe { -*super::__errno_location() }
        } else {
            0
        }
    }
    fn acquire_fence(&mut self) {
        core::sync::atomic::fence(core::sync::atomic::Ordering::Acquire);
    }
    fn rm_arch_info(&mut self, r: RmIds) -> (i32, [u32; 4]) {
        let mut arch = [0u32; 4];
        let rc = Rm::from_ids(r).cmd(0x20801701, &mut arch);
        (rc, arch)
    }
    fn rm_gr_info(&mut self, r: RmIds) -> (i32, u32, u32) {
        let mut info = [[0x17u32, 0], [0x20, 0]];
        let mut request = [2u64, info.as_mut_ptr() as u64, 0, 0];
        let rc = Rm::from_ids(r).cmd(0x20801201, &mut request);
        (rc, info[0][1], info[1][1])
    }
    fn rm_gpc_mask(&mut self, r: RmIds) -> (i32, u32) {
        let mut mask = [0u64; 3];
        let rc = Rm::from_ids(r).cmd(0x2080122a, &mut mask);
        (rc, mask[2] as u32)
    }
    fn rm_tpc_mask(&mut self, r: RmIds, gpc_bit: u32) -> (i32, u32) {
        let mut request = [0u64, 0, gpc_bit as u64];
        let rc = Rm::from_ids(r).cmd(0x2080122b, &mut request);
        (rc, (request[2] >> 32) as u32)
    }
    fn rm_credit_pools(&mut self, r: RmIds) -> (i32, CreditPools) {
        let mut pools = CreditPools::empty();
        let rc = Rm::from_ids(r).cmd(0xb0cc0115, &mut pools);
        (rc, pools)
    }
    fn rm_credit_mapping(&mut self, r: RmIds, map: &mut CreditMapping) -> i32 {
        Rm::from_ids(r).cmd(0xb0cc0116, map)
    }
    fn rm_total_credits(&mut self, r: RmIds) -> (i32, u32) {
        let mut total = 0u32;
        let rc = Rm::from_ids(r).cmd(0xb0cc010d, &mut total);
        (rc, total)
    }
    fn probe_batch(&mut self, _b: &Batch) {
        #[cfg(rupti_probe)]
        unsafe {
            extern "C" {
                fn probe_batch(b: *const Batch);
            }
            probe_batch(_b);
        }
    }
}

#[no_mangle]
pub unsafe extern "C" fn rupti_rm_free(r: *const Rm) -> i32 {
    borrow!(r;);
    SysProfilerOs.rm_free(r.ids())
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_open(r: *const Rm, sub: u32, client: u32, ctx: u32) -> i32 {
    borrow!(r;);
    SysProfilerOs.rm_alloc_pm(r.ids(), sub, client, ctx)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_permission(r: *const Rm, out: *mut [u8; 3]) -> i32 {
    borrow!(r;out);
    let (rc, vals) = SysProfilerOs.rm_cmd_perm(r.ids());
    *out = vals;
    rc
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_stop(r: *const Rm, c: u32, pc: i32) -> i32 {
    borrow!(r;);
    pm_stop_ops(&mut SysProfilerOs, r.ids(), c, pc)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_start(r: *const Rm, s: *mut Stream, pc: i32) -> i32 {
    borrow!(r;s);
    pm_start_ops(&mut SysProfilerOs, r.ids(), s, pc)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_update(r: *const Rm, p: *mut Cursor) -> i32 {
    borrow!(r;p);
    SysProfilerOs.rm_cmd_update(r.ids(), p)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_credits(
    r: *const Rm,
    c: u32,
    counts: *const u16,
    n: usize,
) -> i32 {
    borrow!(r;);
    if n == 0 || n > 63 || !valid(counts, n) {
        return -22;
    }
    let slice = unsafe { core::slice::from_raw_parts(counts, n) };
    pm_credits_ops(&mut SysProfilerOs, r.ids(), c, slice)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_exec(r: *const Rm, p: *const ChipProfile, b: *mut Batch) -> i32 {
    borrow!(r,p;b);
    pm_exec_ops(&mut SysProfilerOs, r.ids(), p, b)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_span(
    c: *const Cursor,
    g: u64,
    n: u64,
    out: *mut [u64; 3],
) -> i32 {
    borrow!(c;out);
    if let Some(vals) = pm_span_ops(&mut SysProfilerOs, c, g, n) {
        *out = vals;
        0
    } else {
        -75
    }
}
#[no_mangle]
pub unsafe extern "C" fn rupti_counter_deltas(
    words: *const u32,
    len: usize,
    previous: *mut [u32; 4],
    offsets: *const [u32; 4],
    out: *mut [u32; 4],
) -> i32 {
    borrow!(offsets;previous,out);
    if !valid(words, len) {
        return -22;
    }
    let slice = unsafe { core::slice::from_raw_parts(words, len) };
    if let Some(d) = counter_deltas_ops(slice, previous, *offsets) {
        *out = d;
        0
    } else {
        -22
    }
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pc_packet(
    d: *const [u8; 32],
    s: *mut [pc::Partial; 2048],
    bw: i32,
    o: *mut [pc::Sample; 4],
    id: *mut u32,
    drop: *mut u32,
) -> i32 {
    borrow!(d;s,id,drop);
    if !valid(o, 1) {
        return -22;
    }
    if let Some((out, tpc, dropped, n)) = pc_packet_ops(d, s, bw) {
        unsafe { o.write(out) };
        *id = tpc;
        *drop = dropped;
        n
    } else {
        -22
    }
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pc_add(
    p: *mut pc::Hot,
    len: usize,
    pc: u64,
    k: u64,
    n: u64,
    a: u64,
    i: u64,
) -> i32 {
    if !valid(p, len) {
        return -22;
    }
    pc_add_ops(
        unsafe { core::slice::from_raw_parts_mut(p, len) },
        pc,
        k,
        n,
        a,
        i,
    )
}
#[no_mangle]
pub unsafe extern "C" fn rupti_fecs_enable(r: *const Rm, on: i32) -> i32 {
    borrow!(r;);
    SysProfilerOs.rm_cmd_fecs_enable(r.ids(), on != 0)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_fecs_open(
    r: *const Rm,
    sub: u32,
    hdr: u32,
    records: u32,
    count: u32,
) -> i32 {
    borrow!(r;);
    fecs_open_ops(&mut SysProfilerOs, r.ids(), sub, hdr, records, count)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_fecs_pop(
    r: *const Rm,
    h: *const fecs::Header,
    data: *const fecs::Record,
    n: u32,
    out: *mut fecs::Record,
    ready: *mut i32,
    snapshot: *mut fecs::Header,
) -> i32 {
    borrow!(r;out,ready,snapshot);
    let pre = fecs_pop_precheck(n, valid(h, 1), valid(data, n as usize));
    if pre != 0 {
        return pre;
    }
    let get = unsafe { (&raw const (*h).get).read_volatile() };
    let put = unsafe { (&raw const (*h).put).read_volatile() };
    let bc = fecs_pop_bounds_check(get, put, n, r.fd);
    if bc == -71 {
        return -71;
    }
    *ready = 0;
    *snapshot = fecs::Header {
        get,
        put,
        count: unsafe { (&raw const (*h).count).read_volatile() },
        dropped: unsafe { (&raw const (*h).dropped).read_volatile() },
        var_dropped: unsafe { (&raw const (*h).var_dropped).read_volatile() },
    };
    if bc != 0 {
        return bc;
    }
    let fecs::Poll::Acquire(index, next) = fecs::profiler_poll_step(snapshot.get, snapshot.put, n)
    else {
        return 0;
    };
    core::sync::atomic::fence(core::sync::atomic::Ordering::Acquire);
    let v = unsafe { data.add(index as usize).read_volatile() };
    let rc = r.cmd(0x90cd0102, &mut [next, 0]);
    if fecs::publish(rc, &v) {
        *out = v;
        *ready = 1;
    }
    rc
}
#[no_mangle]
pub unsafe extern "C" fn rupti_fecs_step(
    s: *mut fecs::State,
    v: *const fecs::Record,
    out: *mut [u64; 2],
) {
    borrow!(v;s,out;void);
    let (a, b) = fecs::step(s, v.tag, v.timestamp);
    *out = [a, b];
}
#[no_mangle]
pub unsafe extern "C" fn rupti_rm_map(r: *const Rm, fd: i32, m: *mut Mapping) -> i32 {
    borrow!(r;m);
    let _e = SavedErrno::new();
    let mut state = MapState {
        device: m.device,
        memory: m.memory,
        size: m.size,
        linear: m.linear,
        address: m.address as usize,
    };
    let rc = rm_map_ops(&mut SysProfilerOs, r.ids(), fd, &mut state);
    m.linear = state.linear;
    m.address = state.address as *mut u8;
    rc
}
#[no_mangle]
pub unsafe extern "C" fn rupti_rm_unmap(r: *const Rm, m: *mut Mapping) -> i32 {
    borrow!(r;m);
    let _e = SavedErrno::new();
    let mut state = MapState {
        device: m.device,
        memory: m.memory,
        size: m.size,
        linear: m.linear,
        address: m.address as usize,
    };
    let rc = rm_unmap_ops(&mut SysProfilerOs, r.ids(), &mut state);
    m.linear = state.linear;
    m.address = state.address as *mut u8;
    rc
}
#[no_mangle]
pub unsafe extern "C" fn rupti_report_pop(
    data: *const [u64; 2],
    n: u32,
    get: *mut u32,
    put: u32,
    expected: u32,
    id: u64,
    out: *mut Record,
) -> i32 {
    borrow!(;get,out);
    let pre = report_pop_precheck(valid(data, n as usize), n, *get, put);
    if pre != 0 {
        return pre;
    }
    let fecs::Poll::Acquire(index, next) = fecs::profiler_poll_step(*get, put, n) else {
        return 0;
    };
    core::sync::atomic::fence(core::sync::atomic::Ordering::Acquire);
    let [payload, time] = unsafe { data.add(index as usize).read_volatile() };
    if let Some(record) = report::publish(payload, time, expected, id) {
        *out = record;
        *get = next;
        1
    } else {
        -71
    }
}
/// Profile sequence from tinygrad runtime/ops_nv.py. Caller supplies the
/// logical topology, chip bounds and scratch storage for a single batch.
#[no_mangle]
pub unsafe extern "C" fn rupti_pc_program(
    r: *const Rm,
    p: *const ChipProfile,
    b: *mut Batch,
    c: u32,
    bw: i32,
    max: u32,
    counts: *const u16,
    n: usize,
) -> i32 {
    borrow!(r,p;b);
    if !valid(counts, n) {
        return -22;
    }
    let tpcs = unsafe { core::slice::from_raw_parts(counts, n) };
    pc_program_legacy_ops(&mut SysProfilerOs, r.ids(), p, b, (c, bw, max), tpcs)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_rm_topology(r: *const Rm, out: *mut Topology) -> i32 {
    borrow!(r;out);
    let (rc, snap) = rm_topology_ops(&mut SysProfilerOs, r.ids());
    if let Some(t) = snap {
        *out = t;
    }
    rc
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pc_program_topology(
    r: *const Rm,
    p: *const ChipProfile,
    top: *const Topology,
) -> i32 {
    borrow!(r,p,top;);
    pc_program_topology_ops(&mut SysProfilerOs, r.ids(), p, top)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_program(
    r: *const Rm,
    p: *const ChipProfile,
    top: *const Topology,
    out: *mut [u32; 9],
) -> i32 {
    borrow!(r,p,top;out);
    let (rc, prof) = pm_program_ops(&mut SysProfilerOs, r.ids(), p, top, u32::MAX);
    if let Some(vals) = prof {
        *out = vals;
    }
    rc
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_stream_enable(
    r: *const Rm,
    p: *const ChipProfile,
    top: *const Topology,
) -> i32 {
    borrow!(r,p,top;);
    pm_stream_enable_ops(&mut SysProfilerOs, r.ids(), p, top)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_topology_credits(
    r: *const Rm,
    c: u32,
    top: *const Topology,
) -> i32 {
    borrow!(r,top;);
    pm_topology_credits_ops(&mut SysProfilerOs, r.ids(), c, top)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_stream_credits(
    r: *const Rm,
    c: u32,
    top: *const Topology,
) -> i32 {
    borrow!(r, top;);
    set_stream_credits(r, c, top)
}
pub(super) fn set_stream_credits(r: &Rm, c: u32, top: &Topology) -> i32 {
    set_stream_credits_ops(&mut SysProfilerOs, r.ids(), c, top)
}
pub(super) fn release_domains(
    r: &Rm,
    v: pma::Variant,
    p: &ChipProfile,
    topo: (u32, u32, &[u32; 32]),
    available: u32,
) -> i32 {
    release_domains_ops(&mut SysProfilerOs, r.ids(), v, p, topo, available)
}
