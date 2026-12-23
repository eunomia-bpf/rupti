// NVIDIA OpenRM NVOS21/00/54, cl90cd and ctrlb0ccprofiler (MIT).
use super::{
    common::valid,
    rm::{syscall, IOCTL},
    Record, SavedErrno,
};
use core::mem::{offset_of, size_of};
use rupti_core::{
    fecs, pc,
    pma::{self, ChipProfile},
    report,
    rm_proto::*,
};
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Rm {
    pub(super) fd: i32,
    pub(super) client: u32,
    pub(super) parent: u32,
    pub(super) object: u32,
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
        rupti_core::rm_proto::status(r as i64, status(p))
    }
    pub(super) fn alloc<T>(&self, class: u32, p: &mut T) -> i32 {
        let mut a = Alloc {
            client: self.client,
            parent: self.parent,
            object: self.object,
            class,
            params: p as *mut _ as u64,
            len: size_of::<T>() as u32,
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
#[no_mangle]
pub unsafe extern "C" fn rupti_rm_free(r: *const Rm) -> i32 {
    borrow!(r;);
    r.io(
        0xc0104629,
        &mut [r.client, r.parent, r.object, u32::MAX],
        |p| p[3],
    )
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_open(r: *const Rm, mut sub: u32, client: u32, ctx: u32) -> i32 {
    borrow!(r;);
    if sub == 0 {
        r.alloc(0xb2cc, &mut [client, ctx])
    } else {
        r.alloc(0xb1cc, &mut sub)
    }
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_permission(r: *const Rm, out: *mut [u8; 3]) -> i32 {
    borrow!(r;out);
    r.cmd(0xb0cc011d, out)
}
fn stop(r: &Rm, mut channel: u32, pc: bool, stage: u8) -> i32 {
    let mut rc = 0;
    for i in (1..=stage).rev() {
        let code = match i {
            5 => r.cmd(0xb0cc0108, &mut ()),
            4 => r.cmd(if pc { 0xb0cc010c } else { 0xb0cc0104 }, &mut ()),
            3 => r.cmd(0xb0cc0102, &mut ()),
            2 => r.cmd(0xb0cc0106, &mut channel),
            _ => r.cmd(0xb0cc0302, &mut 0xfcfu32),
        };
        if rc == 0 {
            rc = code;
        }
    }
    rc
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_stop(r: *const Rm, c: u32, pc: i32) -> i32 {
    borrow!(r;);
    if !(0..=1).contains(&pc) {
        return -22;
    }
    stop(r, c, pc == 1, 5)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_start(r: *const Rm, s: *mut Stream, pc: i32) -> i32 {
    borrow!(r;s);
    if !s.valid(pc) {
        return -22;
    }
    let mut permit = [0; 3];
    let rc = permission(
        unsafe { rupti_pm_permission(r, &mut permit) },
        s.ctx == 1,
        permit[0],
        permit[1],
    );
    if rc != 0 {
        return rc;
    }
    let mut ctx = s.ctx;
    let mut power = [0u32, 0x545, 0];
    for i in 0..5 {
        let rc = match i {
            0 => r.cmd(0xb0cc0301, &mut power),
            1 => r.cmd(0xb0cc0105, s),
            2 => r.cmd(0xb0cc0101, &mut ctx),
            3 if pc == 1 => r.cmd(0xb0cc010b, &mut ()),
            3 => r.cmd(0xb0cc0103, &mut ctx),
            _ => r.cmd(0xb0cc0107, &mut ()),
        };
        if rc != 0 {
            stop(r, s.channel, pc == 1, i);
            return rc;
        }
        if i == 0 && power[0] != 0 {
            return power[0] as i32;
        }
    }
    0
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_update(r: *const Rm, p: *mut Cursor) -> i32 {
    borrow!(r;p);
    r.cmd(0xb0cc0109, p)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_credits(
    r: *const Rm,
    c: u32,
    counts: *const u16,
    n: usize,
) -> i32 {
    borrow!(r;);
    if n == 0 || n > 63 || c > 255 || !valid(counts, n) {
        return -22;
    }
    let mut p = Credits {
        channel: c as u8,
        count: n as u8,
        status: 0,
        index: 0,
        entries: [[0; 2]; 63],
    };
    for (i, e) in p.entries.iter_mut().take(n).enumerate() {
        *e = [2 | (i as u16) << 8, unsafe { *counts.add(i) }];
    }
    let rc = r.cmd(0xb0cc010e, &mut p);
    if rc == 0 && p.status != 0 {
        -5
    } else {
        rc
    }
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_exec(r: *const Rm, p: *const ChipProfile, b: *mut Batch) -> i32 {
    borrow!(r,p;b);
    if !pma::valid_mode(b.mode)
        || !b
            .ops
            .get(..b.count as usize)
            .is_some_and(|ops| pma::validate(p, ops))
    {
        return -22;
    }
    r.cmd(0xb0cc010a, b)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_span(
    c: *const Cursor,
    g: u64,
    n: u64,
    out: *mut [u64; 3],
) -> i32 {
    borrow!(c;out);
    if n > 0xffe00000 {
        return -75;
    }
    if let Some((a, b, t)) = pma::span(g, c.available, n, c.overflow != 0) {
        core::sync::atomic::fence(core::sync::atomic::Ordering::Acquire);
        *out = [a, b, t];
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
    if !valid(words, len) || len > u32::MAX as usize {
        return -22;
    }
    let slice = unsafe { core::slice::from_raw_parts(words, len) };
    if let Some(d) = pma::deltas(slice, previous, *offsets) {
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
    if !valid(o, 1) || !(0..=1).contains(&bw) {
        return -22;
    }
    let mut out = [pc::Sample::default(); 4];
    if let Some((h, n)) = pc::packet(d, s, bw != 0, &mut out) {
        unsafe { o.write(out) };
        *id = h.tpc;
        *drop = h.dropped as u32;
        n as i32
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
    if !valid(p, len) || len > 65536 {
        return -22;
    }
    pc::add(
        unsafe { core::slice::from_raw_parts_mut(p, len) },
        pc,
        k,
        n,
        a,
        i,
    );
    0
}
#[no_mangle]
pub unsafe extern "C" fn rupti_fecs_enable(r: *const Rm, on: i32) -> i32 {
    borrow!(r;);
    r.cmd(0x90cd0101, &mut [(on != 0) as u32, 1])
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
    let Some(mut b) = Buffer::request(sub, hdr, records, count) else {
        return -22;
    };
    let mut rc = r.alloc(0x90cd, &mut b);
    if rc != 0 {
        return rc;
    }
    rc = Rm { object: sub, ..*r }.cmd(0x20801238, &mut Binding::request(r.object));
    if rc == 0 {
        rc = unsafe { rupti_fecs_enable(r, 1) };
    }
    if rc != 0 {
        unsafe { rupti_rm_free(r) };
    }
    rc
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
    if Buffer::request(0, 0, 0, n).is_none() || !valid(h, 1) || !valid(data, n as usize) {
        return -22;
    }
    let get = unsafe { (&raw const (*h).get).read_volatile() };
    let put = unsafe { (&raw const (*h).put).read_volatile() };
    if get >= n || put >= n {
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
    if r.fd < 3 {
        return -9;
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
extern "C" {
    fn mmap(p: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    fn munmap(p: *mut u8, len: usize) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_rm_map(r: *const Rm, fd: i32, m: *mut Mapping) -> i32 {
    borrow!(r;m);
    let _e = SavedErrno::new();
    if fd < 3 {
        return -9;
    }
    if m.size == 0 || m.size > isize::MAX as usize || !m.address.is_null() {
        return -22;
    }
    let mut p = Map::request(r.client, m.device, m.memory, m.size as u64, fd);
    let rc = r.io(0xc038464e, &mut p, |p| p.status);
    if rc != 0 {
        return rc;
    }
    m.linear = p.linear;
    let addr = unsafe { mmap(core::ptr::null_mut(), m.size, 1, 1, fd, 0) };
    if addr as isize == -1 {
        let e = unsafe { -*super::__errno_location() };
        unsafe { rupti_rm_unmap(r, m) };
        return e;
    }
    m.address = addr;
    0
}
#[no_mangle]
pub unsafe extern "C" fn rupti_rm_unmap(r: *const Rm, m: *mut Mapping) -> i32 {
    borrow!(r;m);
    let _e = SavedErrno::new();
    if r.fd < 3 {
        return -9;
    }
    if m.size == 0
        || m.size > isize::MAX as usize
        || (!m.address.is_null() && !valid(m.address, m.size))
    {
        return -22;
    }
    if !m.address.is_null() && unsafe { munmap(m.address, m.size) } != 0 {
        return unsafe { -*super::__errno_location() };
    }
    m.address = core::ptr::null_mut();
    r.io(
        0xc020464f,
        &mut Unmap::request(r.client, m.device, m.memory, m.linear),
        |p| p.status,
    )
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
    if !valid(data, n as usize) || !(2..=u32::MAX / 16).contains(&n) || *get >= n || put >= n {
        return -22;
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
    if !pma::valid_mode(b.mode)
        || !valid(counts, n)
        || !(1..=63).contains(&n)
        || !(1..=16).contains(&max)
        || c > 255
        || !(0..=1).contains(&bw)
    {
        return -22;
    }
    let tpcs = unsafe { core::slice::from_raw_parts(counts, n) };
    if tpcs.iter().any(|&x| x == 0 || x as u32 > max) {
        return -22;
    }
    let bw = bw == 1;
    let gr = if bw { 0x424000 } else { 0x419800 };
    b.count = 0;
    let mut ctx = LegacyProgram { r, p, b, bw };
    let rc = ctx.run(c, counts, tpcs, gr, max);
    rc.err().unwrap_or(0)
}

// A GR route is two zeroed 64-bit words for the default instance.
// Publish only a complete snapshot. Sparse masks use logical GPC order.
#[no_mangle]
pub unsafe extern "C" fn rupti_rm_topology(r: *const Rm, out: *mut Topology) -> i32 {
    borrow!(r;out);
    let mut arch = [0u32; 4];
    let rc = r.cmd(0x20801701, &mut arch);
    if rc != 0 {
        return rc;
    }
    let Some(blackwell) = pma::register_family(arch[0]) else {
        return -95;
    };
    let mut snapshot = Topology {
        architecture: arch[0],
        implementation: arch[1],
        blackwell: blackwell.into(),
        ..Topology::default()
    };
    // Read physical TPC capacity separately from the largest active mask.
    // The verified sampler has two SM selectors per TPC.
    let mut info = [[0x17u32, 0], [0x20, 0]];
    let mut request = [2u64, info.as_mut_ptr() as u64, 0, 0];
    let rc = r.cmd(0x20801201, &mut request);
    if rc != 0 {
        return rc;
    }
    let [[_, max_tpc], [_, sm_per_tpc]] = info;
    if !(1..=16).contains(&max_tpc) || sm_per_tpc != 2 {
        return -95;
    }
    snapshot.max_tpc = max_tpc;
    let mut mask = [0u64; 3];
    let rc = r.cmd(0x2080122a, &mut mask);
    if rc != 0 {
        return rc;
    }
    let mut gpcs = mask[2] as u32;
    if gpcs == 0 {
        return -71;
    }
    for (entry, mask) in snapshot.counts.iter_mut().zip(&mut snapshot.masks) {
        if gpcs == 0 {
            break;
        }
        let mut request = [0, 0, gpcs.trailing_zeros() as u64];
        let rc = r.cmd(0x2080122b, &mut request);
        if rc != 0 {
            return rc;
        }
        *mask = (request[2] >> 32) as u32;
        let count = mask.count_ones();
        if !(1..=max_tpc).contains(&count) || *mask >> max_tpc != 0 {
            return -71;
        }
        *entry = count as u16;
        snapshot.gpcs += 1;
        snapshot.sms += count * sm_per_tpc;
        gpcs &= gpcs - 1;
    }
    *out = snapshot;
    0
}

struct Program<'a> {
    rm: &'a Rm,
    profile: &'a ChipProfile,
    batch: Batch,
}
impl<'a> Program<'a> {
    fn new(rm: &'a Rm, profile: &'a ChipProfile) -> Self {
        Self {
            rm,
            profile,
            batch: Batch {
                count: 0,
                mode: 1,
                passed: 0,
                direct: 0,
                ops: [pma::RegOp::default(); 124],
            },
        }
    }
    fn flush(&mut self, optional: bool) -> Result<(), i32> {
        let b = &mut self.batch;
        if b.count == 0 {
            return Ok(());
        }
        let count = b.count;
        let rc = unsafe { rupti_pm_exec(self.rm, self.profile, b) };
        if rc != 0 {
            return Err(rc);
        }
        if b.count != count
            || b.ops
                .iter()
                .take(count as usize)
                .any(|op| op.status != 0 && !(optional && op.status == 4))
        {
            return Err(-5);
        }
        #[cfg(rupti_probe)]
        unsafe {
            extern "C" {
                fn probe_batch(b: *const Batch);
            }
            probe_batch(b);
        }
        b.count = 0;
        b.passed = 0;
        b.direct = 0;
        Ok(())
    }
    fn write(&mut self, offset: u32, value: u32, kind: u8) -> Result<(), i32> {
        if self.batch.count == 124 {
            self.flush(false)?;
        }
        if self.batch.write(offset, value, u32::MAX, kind) {
            Ok(())
        } else {
            Err(-22)
        }
    }
}

fn topology_variant(top: &Topology) -> Result<pma::Variant, i32> {
    let v = pma::variant(top.architecture, top.implementation).ok_or(-95)?;
    if !(1..=32).contains(&top.gpcs) || !(1..=16).contains(&top.max_tpc) {
        return Err(-22);
    }
    let mut sms = 0;
    for (&count, &mask) in top.counts.iter().zip(&top.masks).take(top.gpcs as usize) {
        let count = count as u32;
        if count == 0
            || count > top.max_tpc
            || mask.count_ones() != count
            || mask >> top.max_tpc != 0
        {
            return Err(-22);
        }
        sms += count * 2;
    }
    if sms != top.sms {
        return Err(-22);
    }
    Ok(v)
}

struct LegacyProgram<'a> {
    r: &'a Rm,
    p: &'a ChipProfile,
    b: &'a mut Batch,
    bw: bool,
}

impl LegacyProgram<'_> {
    fn flush(&mut self, resetting: bool) -> Result<(), i32> {
        if self.b.count == 0 {
            return Ok(());
        }
        self.b.passed = 0;
        self.b.direct = 0;
        let count = self.b.count;
        let rc = unsafe { rupti_pm_exec(self.r, self.p, self.b) };
        if rc != 0 {
            return Err(rc);
        }
        if self.b.count != count
            || self.b.ops.iter().take(count as usize).any(|op| {
                let optional = resetting || (self.bw && (0x2b1138..=0x2b114c).contains(&op.offset));
                op.status != 0 && !(optional && op.status == 4)
            })
        {
            return Err(-5);
        }
        #[cfg(rupti_probe)]
        if self.b.mode == 1 {
            extern "C" {
                fn probe_batch(b: *const Batch);
            }
            unsafe { probe_batch(self.b) };
        }
        self.b.count = 0;
        Ok(())
    }

    fn emit(
        &mut self,
        resetting: bool,
        off: u32,
        val: u32,
        mask: u32,
        kind: u8,
    ) -> Result<(), i32> {
        if self.b.count >= 124 {
            self.flush(resetting)?;
        }
        if self.b.write(off, val, mask, kind) {
            Ok(())
        } else {
            Err(-22)
        }
    }

    fn program_sms(&mut self, tpcs: &[u16], max: u32) -> Result<(), i32> {
        for (g, &count) in tpcs.iter().enumerate() {
            let g = g as u32;
            for t in 0..count as u32 {
                for sm in 0..2 {
                    let base = pma::sm_base(self.bw, g, t, sm, count as u32, max).ok_or(-22)?;
                    for i in 0.. {
                        let Some((reg, v)) = pma::sm_write(self.bw, g, t, sm, i) else {
                            break;
                        };
                        self.emit(false, base + reg, v, u32::MAX, 0)?;
                    }
                }
            }
        }
        self.flush(false)
    }

    fn run(
        &mut self,
        c: u32,
        counts: *const u16,
        tpcs: &[u16],
        gr: u32,
        max: u32,
    ) -> Result<(), i32> {
        let n = tpcs.len();
        if !self.bw {
            for g in 0..n as u32 {
                self.emit(false, 0x244000 + g * 0x200, 0x100, 0x100, 0)?;
            }
            self.flush(false)?;
        }
        let rc = unsafe { rupti_pm_credits(self.r, c, counts, n) };
        if rc != 0 {
            return Err(rc);
        }
        for i in 0.. {
            let Some((reg, v)) = pma::global_write(self.bw, i, n as u32) else {
                break;
            };
            self.emit(false, reg, v, u32::MAX, 0)?;
        }
        self.flush(false)?;
        if self.bw {
            for (g, &count) in tpcs.iter().enumerate() {
                for t in 0..count as u32 {
                    for reg in [0x100, 0x108, 0x110, 0x120] {
                        let off = 0x200000 + g as u32 * 0x4000 + 0x200 + t * 0x200 + reg;
                        self.emit(true, off, 0, u32::MAX, 0)?;
                    }
                }
            }
            self.flush(true)?;
        }
        self.emit(false, gr + 0x304, 0x80808a, u32::MAX, 0)?;
        self.flush(false)?;
        self.program_sms(tpcs, max)?;
        self.emit(false, gr + 0x3dc, 1, u32::MAX, 1)?;
        self.flush(false)
    }
}

fn pre_blackwell(v: pma::Variant) -> bool {
    !matches!(
        v,
        pma::Variant::Gb100 | pma::Variant::Gb202 | pma::Variant::Gb20b
    )
}

fn program_pc_globals(b: &mut Program<'_>, v: pma::Variant, top: &Topology) -> Result<(), i32> {
    use pma::Variant;
    if pre_blackwell(v) {
        for g in 0..top.gpcs {
            // Preserve the other bits of the legacy GPC routing register.
            if !b.batch.write(0x244000 + g * 0x200, 0x100, 0x100, 0) {
                return Err(-22);
            }
        }
        b.flush(false)?;
    }
    for i in 0.. {
        let Some((reg, value)) = pma::global_write_for(v, i, top.gpcs) else {
            break;
        };
        b.write(reg, value, 0)?;
        // GB202 has optional CBLOCKs on smaller implementations.
        let optional = matches!(v, Variant::Gb202) && (0x2b1138..=0x2b114c).contains(&reg);
        b.flush(optional)?;
    }
    Ok(())
}

fn program_pc_routers(b: &mut Program<'_>, v: pma::Variant, top: &Topology) -> Result<(), i32> {
    for (g, &mask) in top.masks.iter().take(top.gpcs as usize).enumerate() {
        let g = g as u32;
        for i in 0.. {
            let Some((reg, value)) = pma::gpc_router_reset(v, g, i) else {
                break;
            };
            b.write(reg, value, 0)?;
        }
        if matches!(v, pma::Variant::Gb202) {
            for t in 0..top.max_tpc {
                if mask & (1 << t) != 0 {
                    for reg in [0x100, 0x108, 0x110, 0x120] {
                        b.write(0x200200 + g * 0x4000 + t * 0x200 + reg, 0, 0)?;
                    }
                }
            }
        }
        b.flush(matches!(v, pma::Variant::Gb202))?;
    }
    Ok(())
}

fn program_pc_sms(b: &mut Program<'_>, v: pma::Variant, top: &Topology) -> Result<(), i32> {
    for (g, (&count, &mask)) in top
        .counts
        .iter()
        .zip(&top.masks)
        .take(top.gpcs as usize)
        .enumerate()
    {
        let g = g as u32;
        let count = count as u32;
        let mut logical = 0;
        for physical in 0..top.max_tpc {
            if mask & (1 << physical) == 0 {
                continue;
            }
            let t = if pre_blackwell(v) { logical } else { physical };
            for sm in 0..2 {
                let base = pma::sm_base_for(v, g, t, sm, count, top.max_tpc).ok_or(-22)?;
                for i in 0.. {
                    let Some((reg, value)) = pma::sm_write_for(v, g, logical, sm, i) else {
                        break;
                    };
                    b.write(base + reg, value, 0)?;
                }
            }
            logical += 1;
        }
    }
    b.flush(false)
}

fn program_pc(r: &Rm, p: &ChipProfile, top: &Topology) -> Result<(), i32> {
    use pma::Variant;
    let v = topology_variant(top)?;
    // Reject an overlapping bank layout before the first register write.
    pma::sm_base_for(v, 0, 0, 0, 1, top.max_tpc).ok_or(-95)?;
    let gr = if pre_blackwell(v) { 0x419800 } else { 0x424000 };
    let mut b = Program::new(r, p);
    b.write(gr + 0x3dc, 0, 1)?;
    b.flush(false)?;
    program_pc_globals(&mut b, v, top)?;
    program_pc_routers(&mut b, v, top)?;
    if pre_blackwell(v) || matches!(v, Variant::Gb202) {
        b.write(gr + 0x304, 0x80808a, 0)?;
        b.flush(false)?;
    }
    program_pc_sms(&mut b, v, top)?;
    let enable = pma::pc_enable_value(v);
    b.write(gr + 0x3dc, enable, 1)?;
    b.flush(false)
}

#[no_mangle]
pub unsafe extern "C" fn rupti_pc_program_topology(
    r: *const Rm,
    p: *const ChipProfile,
    top: *const Topology,
) -> i32 {
    borrow!(r,p,top;);
    program_pc(r, p, top).err().unwrap_or(0)
}

#[no_mangle]
pub unsafe extern "C" fn rupti_pm_program(
    r: *const Rm,
    p: *const ChipProfile,
    top: *const Topology,
    out: *mut [u32; 9],
) -> i32 {
    borrow!(r,p,top;out);
    let result = (|| {
        let v = topology_variant(top)?;
        let domains = pma::pmm_domains(v).ok_or(-95)?;
        let profile = pma::pmm_counter_profile(v).ok_or(-95)?;
        let mut b = Program::new(r, p);
        for base in domains {
            for i in 0..9 {
                let (reg, value) = pma::pmm_program_write(base, i).ok_or(-22)?;
                b.write(reg, value, 0)?;
            }
        }
        if let Err(rc) = b.flush(false) {
            // A failed batch may have started a prefix of the four units.
            b.batch.count = 0;
            for base in domains {
                b.write(base + 0x9c, 0, 0)?;
            }
            let _ = b.flush(false);
            return Err(rc);
        }
        *out = profile;
        Ok(())
    })();
    result.err().unwrap_or(0)
}

// Continuous PMA routing is independent of the snapshot-only PMM program.
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_stream_enable(
    r: *const Rm,
    p: *const ChipProfile,
    top: *const Topology,
) -> i32 {
    borrow!(r,p,top;);
    let result = (|| {
        let v = topology_variant(top)?;
        let mut b = Program::new(r, p);
        for i in 0..3 {
            if let Some((reg, value)) = pma::pm_stream_enable_write(v, i) {
                b.write(reg, value, 0)?;
            }
        }
        b.flush(false)
    })();
    result.err().unwrap_or(0)
}

fn unsupported(rc: i32) -> bool {
    matches!(rc, 0x24 | 0x56 | -25 | -95)
}

fn pool_shares(pools: &CreditPools, map: &CreditMapping, out: &mut [u16]) -> Result<(), i32> {
    if map.status != 0 || map.count as usize != out.len() {
        return Err(-71);
    }
    let pools = pools.pools.get(..pools.count as usize).ok_or(-71)?;
    let queries = map.queries.get(..out.len()).ok_or(-71)?;
    for (g, (entry, &[kind, index, id])) in out.iter_mut().zip(queries).enumerate() {
        if kind != 2 || index as usize != g {
            return Err(-71);
        }
        let mut matches = pools.iter().filter(|p| p.kind == 2 && p.id == id);
        let total = matches.next().ok_or(-71)?.total;
        if matches.next().is_some() {
            return Err(-71);
        }
        let members = queries.iter().filter(|q| q[2] == id).count();
        *entry = credit_share(total.into(), members as u32) as u16;
        if *entry == 0 {
            return Err(-28);
        }
    }
    Ok(())
}

fn query_credits(r: &Rm, out: &mut [u16]) -> Result<(), i32> {
    let mut pools: CreditPools = unsafe { core::mem::zeroed() };
    let mut rc = r.cmd(0xb0cc0115, &mut pools);
    if rc == 0 {
        let mut map: CreditMapping = unsafe { core::mem::zeroed() };
        map.count = out.len() as u16;
        for (g, q) in map.queries.iter_mut().take(out.len()).enumerate() {
            *q = [2, g as u8, 0xff];
        }
        rc = r.cmd(0xb0cc0116, &mut map);
        if rc == 0 {
            return pool_shares(&pools, &map, out);
        }
    }
    if !unsupported(rc) {
        return Err(rc);
    }
    let mut total = 0u32;
    let rc = r.cmd(0xb0cc010d, &mut total);
    if rc == 0 {
        let share = credit_share(total, out.len() as u32);
        if share == 0 {
            return Err(-28);
        }
        out.fill(share as u16);
    } else if !unsupported(rc) {
        return Err(rc);
    }
    // Pre-pool drivers without a total query retain one credit per TPC.
    Ok(())
}

#[no_mangle]
pub unsafe extern "C" fn rupti_pm_topology_credits(
    r: *const Rm,
    c: u32,
    top: *const Topology,
) -> i32 {
    borrow!(r,top;);
    if c > 255 || topology_variant(top).is_err() {
        return -22;
    }
    let mut counts = top.counts;
    let n = top.gpcs as usize;
    let Some(entries) = counts.get_mut(..n) else {
        return -22;
    };
    if let Err(rc) = query_credits(r, entries) {
        return rc;
    }
    unsafe { rupti_pm_credits(r, c, counts.as_ptr(), n) }
}

fn extra_credit_sys(r: &Rm) -> Option<u16> {
    let mut pools: CreditPools = unsafe { core::mem::zeroed() };
    if r.cmd(0xb0cc0115, &mut pools) != 0 {
        return None;
    }
    let mut found = false;
    let mut sys = 16u16;
    for pool in pools.pools.iter().take((pools.count & 0xff) as usize) {
        if pool.kind == 3 && pool.total > 0 {
            found = true;
            sys = pool.total.min(16);
        } else if pool.kind == 1 && pool.total > 0 {
            found = true;
        }
    }
    found.then_some(sys)
}

pub(super) fn set_stream_credits(r: &Rm, c: u32, top: &Topology) -> i32 {
    if c > 255 || topology_variant(top).is_err() {
        return -22;
    }
    let Some(sys_credits) = extra_credit_sys(r) else {
        return unsafe { rupti_pm_topology_credits(r, c, top) };
    };
    let n = top.gpcs as usize;
    let mut counts = top.counts;
    let Some(entries) = counts.get_mut(..n) else {
        return -22;
    };
    if let Err(rc) = query_credits(r, entries) {
        return rc;
    }
    if n + 2 > 63 {
        return unsafe { rupti_pm_credits(r, c, counts.as_ptr(), n) };
    }
    let mut p = Credits {
        channel: c as u8,
        count: (n + 2) as u8,
        status: 0,
        index: 0,
        entries: [[0; 2]; 63],
    };
    for (i, &cnt) in counts.iter().take(n).enumerate() {
        p.entries[i] = [2 | ((i as u16) << 8), cnt];
    }
    p.entries[n] = [1, 16];
    p.entries[n + 1] = [3, sys_credits];
    let rc = r.cmd(0xb0cc010e, &mut p);
    if rc == 0 && p.status == 0 {
        0
    } else {
        unsafe { rupti_pm_credits(r, c, counts.as_ptr(), n) }
    }
}

pub(super) fn release_domains(r: &Rm, v: pma::Variant, p: &ChipProfile) -> i32 {
    let Some(domains) = pma::pmm_domains(v) else {
        return -95;
    };
    let mut b = Program::new(r, p);
    for base in domains {
        if let Err(rc) = b.write(base + 0x9c, 0, 0) {
            return rc;
        }
    }
    b.flush(false).err().unwrap_or(0)
}
