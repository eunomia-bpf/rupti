//! OpenRM allocation, control and response frames. Addresses are opaque wire values.

#![forbid(unsafe_code)]
// NVIDIA kernel-open/common/inc/{nv-ioctl,nv-ioctl-numbers}.h.
// _IOWR('F', NV_IOCTL_BASE + 0, nv_ioctl_card_info_t[32])
pub const NV_ESC_CARD_INFO: usize = 0xc900_46c8;
#[cfg(not(charon))]
const _: () = assert!(core::mem::size_of::<[CardInfo; 32]>() == 0x900);

wire!(#[derive(Clone, Copy, Default)]
CardPciInfo 12 {
    domain: u32 = 0, bus: u8 = 4, slot: u8 = 5, function: u8 = 6,
    vendor_id: u16 = 8, device_id: u16 = 10
});
wire!(#[derive(Clone, Copy, Default)]
CardInfo 72 {
    valid: u8 = 0, pci_info: CardPciInfo = 4, gpu_id: u32 = 16, interrupt_line: u16 = 20,
    reg_address: u64 = 24, reg_size: u64 = 32, fb_address: u64 = 40, fb_size: u64 = 48,
    minor_number: u32 = 56, dev_name: [u8; 10] = 60
});

// ctrl2080fb.h, NV2080_CTRL_FB_GET_INFO_V2_PARAMS
pub const FB_GET_INFO_V2: u32 = 0x2080_1303;
pub const FB_BUS_WIDTH: u32 = 0x0b;
pub const FB_LTS_COUNT: u32 = 0x23;
wire!(#[derive(Clone, Copy, Default)]
FbInfoEntry 8 {index:u32=0, data:u32=4});
wire!(FbInfoV2 1028 {list_size:u32=0, entries:[FbInfoEntry;128]=4});

pub const RM_CONTROL: usize = 0xc020462a;
#[derive(Clone, Copy)]
#[repr(u32)]
pub enum Read {
    Time = 0x20800403,
    Correlation = 0x20800406,
}
impl Read {
    #[allow(clippy::manual_is_multiple_of)]
    pub fn frame(self, client: u32, object: u32, params: u64, len: usize) -> Option<Control> {
        let (size, cmd, align, limit) = match self {
            Self::Time => (8, 0x20800403, 8, u64::MAX - 7),
            Self::Correlation => (264, 0x20800406, 8, u64::MAX - 263),
        };
        if len != size || params == 0 || params > limit || params % align != 0 {
            return None;
        }
        Some(Control {
            client,
            object,
            cmd,
            flags: 0,
            params,
            size: size as u32,
            status: u32::MAX,
        })
    }
}
wire!(#[derive(Clone, Copy, Default)]
Sample 16 {cpu:u64=0,gpu:u64=8});
#[repr(C)]
#[derive(Default)]
pub struct Correlation {
    pub clock: u8,
    pub count: u8,
    pad: [u8; 6],
    pub samples: [Sample; 16],
}
impl Correlation {
    pub fn request() -> Self {
        Self {
            clock: 3,
            count: 2,
            ..Self::default()
        }
    }
    pub fn valid(&self) -> bool {
        self.clock == 3 && self.count == 2
    }
}

pub fn command(client: u32, object: u32, cmd: u32, params: u64, size: u32) -> Control {
    Control {
        client,
        object,
        cmd,
        flags: 0,
        params: if size == 0 { 0 } else { params },
        size,
        status: u32::MAX,
    }
}
pub fn status(rc: i64, nv: u32) -> i32 {
    if rc < 0 {
        rc as i32
    } else {
        nv as i32
    }
}
pub fn permission(rc: i32, context: bool, device: u8, local: u8) -> i32 {
    if rc == 0x56 {
        0
    } else if rc == 0 && (if context { local } else { device }) == 0 {
        -13
    } else {
        rc
    }
}
pub fn bracket(before: u64, after: u64, gpu: u64) -> Option<(Sample, u64)> {
    if after < before {
        return None;
    }
    let width = after - before;
    Some((
        Sample {
            cpu: before + width / 2,
            gpu,
        },
        width,
    ))
}
use crate::pma::RegOp;
wire!(#[derive(Clone, Copy, Default)]
PciInfo 12 {
    id: u32 = 0,
    domain: u32 = 4,
    bus: u16 = 8,
    slot: u16 = 10
});
wire!(Control 32 {
    client: u32 = 0,
    object: u32 = 4,
    cmd: u32 = 8,
    flags: u32 = 12,
    params: u64 = 16,
    size: u32 = 24,
    status: u32 = 28
});
wire!(Alloc 32 {
    client: u32 = 0,
    parent: u32 = 4,
    object: u32 = 8,
    class: u32 = 12,
    params: u64 = 16,
    len: u32 = 24,
    status: u32 = 28
});
wire!(Stream 56 {
    mem: u32 = 0,
    off: u64 = 8,
    size: u64 = 16,
    available: u32 = 24,
    base: u64 = 32,
    ctx: u8 = 40,
    channel: u32 = 44,
    va: u64 = 48
});
wire!(Cursor 48 {
    consumed: u64 = 0,
    update: u8 = 8,
    wait: u8 = 9,
    available: u64 = 16,
    request: u8 = 24,
    put: u64 = 32,
    channel: u32 = 40,
    overflow: u8 = 44
});
wire!(Batch 3980 {
    count: u32 = 0,
    mode: u32 = 4,
    passed: u8 = 8,
    direct: u8 = 9,
    ops: [RegOp;124] = 12
});
wire!(Credits 256 {
    channel: u8 = 0,
    count: u8 = 1,
    status: u8 = 2,
    index: u8 = 3,
    entries: [[u16;2];63] = 4
});
wire!(Buffer 72 {
    header: u64 = 0,
    data: u64 = 8,
    size: u32 = 16,
    count: u32 = 20,
    var: u64 = 24,
    bytes: u32 = 32,
    threshold: u32 = 36,
    notify: u64 = 40,
    free: u32 = 48,
    sub: u32 = 52,
    flags: u32 = 56,
    hdr: u32 = 60,
    records: u32 = 64,
    extra: u32 = 68
});
wire!(Binding 24 {
    buffer: u32 = 0,
    size: u32 = 4,
    lod: u32 = 8,
    filter: u32 = 12,
    all: u8 = 16,
    reason: u32 = 20
});
wire!(Map 56 {
    client: u32 = 0,
    device: u32 = 4,
    memory: u32 = 8,
    offset: u64 = 16,
    len: u64 = 24,
    linear: u64 = 32,
    status: u32 = 40,
    flags: u32 = 44,
    fd: i32 = 48
});
wire!(Unmap 32 {
    client: u32 = 0,
    device: u32 = 4,
    memory: u32 = 8,
    linear: u64 = 16,
    status: u32 = 24,
    flags: u32 = 28
});
impl Batch {
    pub fn write(&mut self, offset: u32, value: u32, mask: u32, kind: u8) -> bool {
        if self.count >= 124 {
            return false;
        }
        self.ops[self.count as usize] = RegOp {
            op: 1,
            kind,
            offset,
            value,
            mask,
            ..Default::default()
        };
        self.count += 1;
        true
    }
}
impl Buffer {
    #[allow(clippy::manual_range_contains)]
    pub fn request(sub: u32, hdr: u32, records: u32, count: u32) -> Option<Self> {
        if count < 2 || count > u32::MAX / 32 {
            return None;
        }
        Some(Self {
            header: 0,
            data: 0,
            size: 32,
            count,
            var: 0,
            bytes: 0,
            threshold: 0,
            notify: 0,
            free: 0,
            sub,
            flags: 0,
            hdr,
            records,
            extra: 0,
        })
    }
}
impl Binding {
    pub fn request(buffer: u32) -> Self {
        Self {
            buffer,
            size: 24,
            lod: 0,
            filter: 0,
            all: 0,
            reason: 0,
        }
    }
}
impl Map {
    pub fn request(client: u32, device: u32, memory: u32, len: u64, fd: i32) -> Self {
        Self {
            client,
            device,
            memory,
            offset: 0,
            len,
            linear: 0,
            status: u32::MAX,
            flags: 1,
            fd,
        }
    }
}
impl Unmap {
    pub fn request(client: u32, device: u32, memory: u32, linear: u64) -> Self {
        Self {
            client,
            device,
            memory,
            linear,
            status: u32::MAX,
            flags: 0,
        }
    }
}
impl Stream {
    pub fn valid(&self, pc: i32) -> bool {
        self.ctx <= 1 && (pc == 0 || pc == 1) && self.size != 0 && self.size <= 0xffe00000
    }
}
#[cfg(not(charon))]
const _: () = {
    use core::mem::{offset_of, size_of};
    assert!(
        size_of::<Correlation>() == 264
            && offset_of!(Correlation, count) == 1
            && offset_of!(Correlation, samples) == 8
    );
};

wire!(#[derive(Default)]
Topology 216 {
    architecture: u32 = 0,
    implementation: u32 = 4,
    blackwell: u32 = 8,
    gpcs: u32 = 12,
    max_tpc: u32 = 16,
    sms: u32 = 20,
    counts: [u16; 32] = 24,
    masks: [u32; 32] = 88
});

// NVB0CC_CTRL_GET_CHIPLET_HS_CREDIT_POOL and GET_HS_CREDITS_MAPPING.
// Pool IDs are opaque and need not equal the array indices.
wire!(#[derive(Clone, Copy)] CreditPool 4 {total:u16=0, id:u8=2, kind:u8=3});
wire!(CreditPools 124 {pools:[CreditPool;30]=0, count:u32=120});
wire!(CreditMapping 194 {count:u16=0,status:u8=2,index:u8=3,queries:[[u8;3];63]=4,pad:u8=193});

/// Equal share of a single GPC pool, subject to the per-router limit.
pub fn credit_share(total: u32, members: u32) -> u32 {
    if members == 0 {
        return 0;
    }
    let share = total / members;
    if share > 40 {
        40
    } else {
        share
    }
}

pub trait RmControlOs {
    fn ioctl_control(&mut self, fd: i32, c: &mut Control) -> i64;
}

pub fn rm_control_ops<O: RmControlOs>(
    os: &mut O,
    fd: i32,
    client: u32,
    object: u32,
    read: Read,
    payload_ptr: u64,
    payload_size: usize,
) -> i32 {
    if fd < 3 {
        return -9;
    }
    let Some(mut c) = read.frame(client, object, payload_ptr, payload_size) else {
        return -22;
    };
    let r = os.ioctl_control(fd, &mut c);
    status(r, c.status)
}

pub trait RmCorrOs {
    fn ioctl_corr(&mut self, fd: i32, client: u32, object: u32, p: &mut Correlation) -> i32;
}

pub fn rm_correlation_ops<O: RmCorrOs>(
    os: &mut O,
    out_valid: bool,
    fd: i32,
    client: u32,
    object: u32,
) -> (i32, Option<Correlation>) {
    if !out_valid {
        return (-22, None);
    }
    let mut p = Correlation::request();
    let rc = os.ioctl_corr(fd, client, object, &mut p);
    if rc == 0 && !p.valid() {
        return (-71, None);
    }
    if rc == 0 {
        (0, Some(p))
    } else {
        (rc, None)
    }
}

pub trait RmSampleOs {
    fn now(&mut self) -> u64;
    fn ioctl_time(&mut self, fd: i32, client: u32, object: u32) -> (i32, u64);
}

pub fn rm_sample_ops<O: RmSampleOs>(
    os: &mut O,
    out_valid: bool,
    width_valid: bool,
    has_now: bool,
    fd: i32,
    client: u32,
    object: u32,
) -> (i32, Option<(Sample, u64)>) {
    if !out_valid || !width_valid || !has_now {
        return (-22, None);
    }
    if fd < 3 {
        return (-9, None);
    }
    let before = os.now();
    let (rc, gpu) = os.ioctl_time(fd, client, object);
    let after = os.now();
    if rc != 0 {
        return (rc, None);
    }
    match bracket(before, after, gpu) {
        Some(pair) => (0, Some(pair)),
        None => (-34, None),
    }
}

impl Stream {
    pub fn empty() -> Self {
        Self {
            mem: 0,
            off: 0,
            size: 0,
            available: 0,
            base: 0,
            ctx: 0,
            channel: 0,
            va: 0,
        }
    }
}
impl Cursor {
    pub fn empty() -> Self {
        Self {
            consumed: 0,
            update: 0,
            wait: 0,
            available: 0,
            request: 0,
            put: 0,
            channel: 0,
            overflow: 0,
        }
    }
}
impl Batch {
    pub fn empty(mode: u32) -> Self {
        Self {
            count: 0,
            mode,
            passed: 0,
            direct: 0,
            ops: [RegOp::default(); 124],
        }
    }
}
impl CreditPool {
    pub fn empty() -> Self {
        Self {
            total: 0,
            id: 0,
            kind: 0,
        }
    }
}
impl CreditPools {
    pub fn empty() -> Self {
        Self {
            pools: [CreditPool::empty(); 30],
            count: 0,
        }
    }
}
impl CreditMapping {
    pub fn empty() -> Self {
        Self {
            count: 0,
            status: 0,
            index: 0,
            queries: [[0; 3]; 63],
            pad: 0,
        }
    }
}
