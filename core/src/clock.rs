use core::convert::TryFrom;
/// Two increasing calibration points, in nanoseconds in the same clock domain.
#[derive(Clone, Copy, Default)]
pub struct Clock {
    gpu: u64,
    cpu: u64,
    dg: u64,
    dc: u64,
    last: u64,
}
impl Clock {
    pub const fn new() -> Self {
        Self {
            gpu: 0,
            cpu: 0,
            dg: 0,
            dc: 0,
            last: 0,
        }
    }
    pub fn calibrate(&mut self, g0: u64, c0: u64, g1: u64, c1: u64) -> bool {
        match (g1.checked_sub(g0), c1.checked_sub(c0)) {
            (Some(dg), Some(dc)) if dg > 0 && dc > 0 => {
                self.gpu = g0;
                self.cpu = c0;
                self.dg = dg;
                self.dc = dc;
                true
            }
            _ => false,
        }
    }
    pub fn convert(&mut self, gpu: u64) -> Option<u64> {
        if self.dg == 0 {
            return None;
        }
        let delta = gpu.checked_sub(self.gpu)?;
        let scaled = (delta as u128).checked_mul(self.dc as u128)? / self.dg as u128;
        let value = (self.cpu as u128).checked_add(scaled)?;
        let value = u64::try_from(value).ok()?.max(self.last);
        self.last = value;
        Some(value)
    }
}
