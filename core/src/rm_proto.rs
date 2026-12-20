//! Read-only NVOS54 framing. Addresses are opaque wire values.

pub const RM_CONTROL: usize = 0xc020462a;
#[derive(Clone, Copy)]
#[repr(u32)]
pub enum Read {
    Time = 0x20800403,
    Correlation = 0x20800406,
    Power = 0x2080205a,
}
#[repr(C)]
pub struct Control {
    pub client: u32,
    pub object: u32,
    pub cmd: u32,
    pub flags: u32,
    pub params: u64,
    pub size: u32,
    pub status: u32,
}
impl Read {
    #[allow(clippy::manual_is_multiple_of)]
    pub fn frame(self, client: u32, object: u32, params: u64, len: usize) -> Option<Control> {
        let (size, cmd, align, limit) = match self {
            Self::Time => (8, 0x20800403, 8, u64::MAX - 7),
            Self::Correlation => (264, 0x20800406, 8, u64::MAX - 263),
            Self::Power => (4, 0x2080205a, 4, u64::MAX - 3),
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
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Sample {
    pub cpu: u64,
    pub gpu: u64,
}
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
