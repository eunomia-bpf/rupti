// NVIDIA OpenRM NVOS21/00/54, cl90cd and ctrlb0ccprofiler (MIT).
use super::{
    rm::{syscall, CALLS},
    Record, SavedErrno,
};
use core::mem::{offset_of, size_of};
use rupti_core::{
    fecs, pc,
    pma::{self, ChipProfile, RegOp},
    report,
    rm_proto::{Control, RM_CONTROL},
};
macro_rules! wire {
 ($name:ident $size:literal {$($f:ident:$ty:ty=$off:literal),+})=>{
 #[repr(C)] pub struct $name { $($f:$ty),+ }
 const _:()={assert!(size_of::<$name>()==$size);$(assert!(offset_of!($name,$f)==$off);)+};
 };
}
wire!(Rm 16 {fd:i32=0,client:u32=4,parent:u32=8,object:u32=12});
wire!(Alloc 32 {client:u32=0,parent:u32=4,object:u32=8,class:u32=12,params:u64=16,len:u32=24,status:u32=28});
wire!(Stream 56 {mem:u32=0,off:u64=8,size:u64=16,available:u32=24,base:u64=32,ctx:u8=40,channel:u32=44,va:u64=48});
wire!(Cursor 48 {consumed:u64=0,update:u8=8,wait:u8=9,available:u64=16,request:u8=24,put:u64=32,channel:u32=40,overflow:u8=44});
wire!(Batch 3980 {count:u32=0,mode:u32=4,passed:u8=8,direct:u8=9,ops:[RegOp;124]=12});
wire!(Credits 256 {channel:u8=0,count:u8=1,status:u8=2,index:u8=3,entries:[[u16;2];63]=4});
wire!(Buffer 72 {header:u64=0,data:u64=8,size:u32=16,count:u32=20,var:u64=24,bytes:u32=32,threshold:u32=36,notify:u64=40,free:u32=48,sub:u32=52,flags:u32=56,hdr:u32=60,records:u32=64,extra:u32=68});
wire!(Binding 24 {buffer:u32=0,size:u32=4,lod:u32=8,filter:u32=12,all:u8=16,reason:u32=20});
wire!(Mapping 32 {device:u32=0,memory:u32=4,size:usize=8,linear:u64=16,address:*mut u8=24});
wire!(Map 56 {client:u32=0,device:u32=4,memory:u32=8,offset:u64=16,len:u64=24,linear:u64=32,status:u32=40,flags:u32=44,fd:i32=48});
wire!(Unmap 32 {client:u32=0,device:u32=4,memory:u32=8,linear:u64=16,status:u32=24,flags:u32=28});
const _: () = {
    assert!(
        size_of::<RegOp>() == 32
            && offset_of!(RegOp, offset) == 12
            && offset_of!(RegOp, value) == 20
            && offset_of!(RegOp, mask) == 28
    );
    assert!(size_of::<fecs::Header>() == 32 && offset_of!(fecs::Header, dropped) == 16);
    assert!(
        size_of::<fecs::Record>() == 32
            && offset_of!(fecs::Record, tag) == 8
            && offset_of!(fecs::Record, timestamp) == 24
    );
};
impl Rm {
    fn io<T>(&self, number: usize, p: &mut T, status: fn(&T) -> u32) -> i32 {
        if self.fd < 0 {
            return -9;
        }
        let r = unsafe { syscall(CALLS.0, self.fd as usize, number, p as *mut _ as usize) };
        if r < 0 {
            r as i32
        } else {
            status(p) as i32
        }
    }
    fn alloc<T>(&self, class: u32, p: &mut T) -> i32 {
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
    fn cmd<T>(&self, cmd: u32, p: &mut T) -> i32 {
        let size = size_of::<T>() as u32;
        let mut c = Control {
            client: self.client,
            object: self.object,
            cmd,
            flags: 0,
            params: if size == 0 { 0 } else { p as *mut _ as u64 },
            size,
            status: u32::MAX,
        };
        self.io(RM_CONTROL, &mut c, |p| p.status)
    }
}
#[no_mangle]
pub extern "C" fn rupti_rm_free(r: &Rm) -> i32 {
    let mut f = [r.client, r.parent, r.object, u32::MAX];
    r.io(0xc0104629, &mut f, |p| p[3])
}
#[no_mangle]
pub extern "C" fn rupti_pm_open(r: &Rm, mut sub: u32, client: u32, ctx: u32) -> i32 {
    if sub == 0 {
        r.alloc(0xb2cc, &mut [client, ctx])
    } else {
        r.alloc(0xb1cc, &mut sub)
    }
}
#[no_mangle]
pub extern "C" fn rupti_pm_permission(r: &Rm, out: &mut [u8; 3]) -> i32 {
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
pub extern "C" fn rupti_pm_stop(r: &Rm, c: u32, pc: i32) -> i32 {
    stop(r, c, pc == 1, 5)
}
#[no_mangle]
pub extern "C" fn rupti_pm_start(r: &Rm, s: &mut Stream, pc: i32) -> i32 {
    if s.ctx > 1 || !(0..=1).contains(&pc) || s.size == 0 || s.size > 0xffe00000 {
        return -22;
    }
    let mut permit = [0; 3];
    match rupti_pm_permission(r, &mut permit) {
        0 if (if s.ctx == 1 { permit[1] } else { permit[0] }) == 0 => return -13,
        // NV_ERR_NOT_SUPPORTED: RM still enforces access during reservation.
        0 | 0x56 => {}
        rc => return rc,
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
pub extern "C" fn rupti_pm_update(r: &Rm, p: &mut Cursor) -> i32 {
    r.cmd(0xb0cc0109, p)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pm_credits(r: &Rm, c: u32, counts: *const u16, n: usize) -> i32 {
    if n == 0 || n > 63 || c > 255 || counts.is_null() {
        return -22;
    }
    let mut p = Credits { channel: c as u8, count: n as u8, status: 0, index: 0, entries: [[0; 2]; 63] };
    for (i, e) in p.entries.iter_mut().take(n).enumerate() {
        *e = [2 | (i as u16) << 8, *counts.add(i)];
    }
    let rc = r.cmd(0xb0cc010e, &mut p);
    if rc == 0 && p.status != 0 {
        -5
    } else {
        rc
    }
}
#[no_mangle]
pub extern "C" fn rupti_pm_exec(r: &Rm, p: &ChipProfile, b: &mut Batch) -> i32 {
    if b.mode != 0 || !b.ops.get(..b.count as usize).is_some_and(|ops| pma::validate(p, ops)) {
        return -22;
    }
    r.cmd(0xb0cc010a, b)
}
#[no_mangle]
pub extern "C" fn rupti_pm_span(c: &Cursor, g: u64, n: u64, out: &mut [u64; 3]) -> i32 {
    if let Some((a, b, t)) = pma::span(g, c.available, n, c.overflow != 0) {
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
    previous: &mut [u32; 4],
    offsets: &[u32; 4],
    out: &mut [u32; 4],
) -> i32 {
    if words.is_null() || len > u32::MAX as usize {
        return -22;
    }
    if let Some(d) = pma::deltas(core::slice::from_raw_parts(words, len), previous, *offsets) {
        *out = d;
        0
    } else {
        -22
    }
}
#[no_mangle]
pub unsafe extern "C" fn rupti_pc_packet(
    d: &[u8; 32],
    s: &mut [pc::Partial; 2048],
    bw: i32,
    o: *mut [pc::Sample; 4],
    id: &mut u32,
    drop: &mut u32,
) -> i32 {
    if o.is_null() {
        return -22;
    }
    let mut out = [pc::Sample::default(); 4];
    if let Some((h, n)) = pc::packet(d, s, bw != 0, &mut out) {
        o.write(out);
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
    if p.is_null() || len == 0 || len > 65536 {
        return -22;
    }
    pc::add(core::slice::from_raw_parts_mut(p, len), pc, k, n, a, i);
    0
}
#[no_mangle]
pub extern "C" fn rupti_fecs_enable(r: &Rm, on: i32) -> i32 {
    r.cmd(0x90cd0101, &mut [(on != 0) as u32, 1])
}
#[no_mangle]
pub extern "C" fn rupti_fecs_open(r: &Rm, sub: u32, hdr: u32, records: u32, count: u32) -> i32 {
    if !(2..=u32::MAX / 32).contains(&count) {
        return -22;
    }
    let mut b: Buffer = unsafe { core::mem::zeroed() };
    b.size = 32;
    b.count = count;
    b.hdr = hdr;
    b.records = records;
    b.sub = sub;
    let mut rc = r.alloc(0x90cd, &mut b);
    if rc != 0 {
        return rc;
    }
    let target = Rm { object: sub, ..*r };
    let mut bind = Binding { buffer: r.object, size: 24, lod: 0, filter: 0, all: 0, reason: 0 };
    rc = target.cmd(0x20801238, &mut bind);
    if rc == 0 {
        rc = rupti_fecs_enable(r, 1);
    }
    if rc != 0 {
        rupti_rm_free(r);
    }
    rc
}
#[no_mangle]
pub unsafe extern "C" fn rupti_fecs_pop(
    r: &Rm,
    h: *const fecs::Header,
    data: *const fecs::Record,
    n: u32,
    out: &mut fecs::Record,
    ready: &mut i32,
    snapshot: &mut fecs::Header,
) -> i32 {
    *ready = 0;
    if h.is_null() || data.is_null() {
        return -22;
    }
    let get = (&raw const (*h).get).read_volatile();
    let put = (&raw const (*h).put).read_volatile();
    if get >= n || put >= n {
        return -71;
    }
    *snapshot = fecs::Header {
        get,
        put,
        count: (&raw const (*h).count).read_volatile(),
        dropped: (&raw const (*h).dropped).read_volatile(),
        var_dropped: (&raw const (*h).var_dropped).read_volatile(),
    };
    let Some((next, _, _)) = fecs::acknowledge(snapshot, n) else {
        return 0;
    };
    core::sync::atomic::fence(core::sync::atomic::Ordering::Acquire);
    let v = data.add(get as usize).read_volatile();
    let rc = r.cmd(0x90cd0102, &mut [next, 0]);
    if rc == 0 && fecs::identity(&v).is_some() {
        *out = v;
        *ready = 1;
    }
    rc
}
#[no_mangle]
pub extern "C" fn rupti_fecs_step(s: &mut fecs::State, v: &fecs::Record, out: &mut [u64; 2]) {
    let (a, b) = fecs::step(s, v.tag, v.timestamp);
    *out = [a, b];
}
extern "C" {
    fn mmap(p: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    fn munmap(p: *mut u8, len: usize) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_rm_map(r: &Rm, fd: i32, m: &mut Mapping) -> i32 {
    let _e = SavedErrno::new();
    if m.size == 0 || !m.address.is_null() {
        return -22;
    }
    let mut p = Map {
        client: r.client,
        device: m.device,
        memory: m.memory,
        offset: 0,
        len: m.size as u64,
        linear: 0,
        status: u32::MAX,
        flags: 1,
        fd,
    };
    let rc = r.io(0xc038464e, &mut p, |p| p.status);
    if rc != 0 {
        return rc;
    }
    m.linear = p.linear;
    let addr = mmap(core::ptr::null_mut(), m.size, 1, 1, fd, 0);
    if addr as isize == -1 {
        let e = -*super::__errno_location();
        rupti_rm_unmap(r, m);
        return e;
    }
    m.address = addr;
    0
}
#[no_mangle]
pub unsafe extern "C" fn rupti_rm_unmap(r: &Rm, m: &mut Mapping) -> i32 {
    let _e = SavedErrno::new();
    if !m.address.is_null() && munmap(m.address, m.size) != 0 {
        return -*super::__errno_location();
    }
    m.address = core::ptr::null_mut();
    let mut p = Unmap {
        client: r.client,
        device: m.device,
        memory: m.memory,
        linear: m.linear,
        status: u32::MAX,
        flags: 0,
    };
    r.io(0xc020464f, &mut p, |p| p.status)
}
#[no_mangle]
pub unsafe extern "C" fn rupti_report_pop(
    data: *const [u64; 2],
    n: u32,
    get: &mut u32,
    put: u32,
    expected: u32,
    id: u64,
    out: &mut Record,
) -> i32 {
    if data.is_null() {
        return -22;
    }
    let Some(next) = fecs::next(*get, put, n) else {
        return 0;
    };
    core::sync::atomic::fence(core::sync::atomic::Ordering::Acquire);
    let [payload, time] = data.add(*get as usize).read_volatile();
    if let Some((b, time)) = report::join(payload as u32, time, expected, id) {
        *out = Record { kind: 11, time, b, ..Default::default() };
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
    r: &Rm,
    p: &ChipProfile,
    b: &mut Batch,
    c: u32,
    bw: i32,
    max: u32,
    counts: *const u16,
    n: usize,
) -> i32 {
    if counts.is_null()
        || !(1..=63).contains(&n)
        || !(1..=16).contains(&max)
        || c > 255
        || !(0..=1).contains(&bw)
    {
        return -22;
    }
    let tpcs = core::slice::from_raw_parts(counts, n);
    let bw = bw == 1;
    if tpcs.iter().any(|&x| x == 0 || x as u32 > max) {
        return -22;
    }
    let (sys, pm, gr) = if bw { (0x2b1000, 0x2b0000, 0x424000) } else { (0x24a000, 0x244000, 0x419800) };
    b.mode = 0;
    b.count = 0;
    macro_rules! flush {
        () => {
            if b.count != 0 {
                let rc = rupti_pm_exec(r, p, b);
                if rc != 0 {
                    return rc;
                }
                b.count = 0;
            }
        };
    }
    macro_rules! emit {
        ($off:expr,$val:expr) => {
            emit!($off, $val, u32::MAX, 0)
        };
        ($off:expr,$val:expr,$mask:expr,$kind:expr) => {{
            if b.count >= 124 {
                flush!();
            }
            let Some(op) = b.ops.get_mut(b.count as usize) else {
                return -22;
            };
            *op = RegOp { op: 1, kind: $kind, offset: $off, value: $val, mask: $mask, ..Default::default() };
            b.count += 1;
        }};
    }
    if !bw {
        for g in 0..n as u32 {
            emit!(pm + g * 0x200, 0x100, 0x100, 0);
        }
        flush!();
    }
    let rc = rupti_pm_credits(r, c, counts, n);
    if rc != 0 {
        return rc;
    }
    if bw {
        for i in 0..3 {
            emit!(sys + 0x128 + i * 8, 480);
            emit!(sys + 0x12c + i * 8, 0x80000000);
        }
        emit!(pm + 0xa24, 0x04000001);
        emit!(pm + 0xa10, 0x80000002);
        for (g, &count) in tpcs.iter().enumerate() {
            for t in 0..count as u32 {
                for reg in [0x100, 0x108, 0x110, 0x120] {
                    emit!(0x200000 + g as u32 * 0x4000 + 0x200 + t * 0x200 + reg, 0);
                }
            }
        }
    } else {
        for i in 0..n as u32 * 2 {
            emit!(sys + 0x65c + i * 4, u32::MAX);
        }
        emit!(sys + 0x620, 0x2000007);
    }
    emit!(gr + 0x304, 0x80808a);
    flush!();
    for (g, &count) in tpcs.iter().enumerate() {
        let g = g as u32;
        for t in 0..count as u32 {
            for sm in 0..2 {
                let Some(base) = pma::sm_base(bw, g, t, sm, count as u32, max) else {
                    return -22;
                };
                for (off, v) in [
                    (0x128, (g << 5) | (t << 1) | sm),
                    (0x40, 0x19181716),
                    (0x48, 0x1d1c1b1a),
                    (0x50, 0x1e201f),
                    (0xec, 1),
                    (0x6c, 2),
                    (0x9c, 5),
                    (0x108, if bw { 0xa0 } else { 0x20 }),
                ] {
                    emit!(base + off, v);
                }
                if bw {
                    emit!(base + 0x120, 0x100000);
                }
            }
        }
    }
    flush!();
    emit!(gr + 0x3dc, 1, u32::MAX, 1);
    flush!();
    0
}
