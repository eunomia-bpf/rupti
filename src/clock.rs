#![forbid(unsafe_code)]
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
        if g1 <= g0 || c1 <= c0 {
            return false;
        }
        self.gpu = g0;
        self.cpu = c0;
        self.dg = g1 - g0;
        self.dc = c1 - c0;
        true
    }
    pub fn map(&self, t: u64) -> u128 {
        if self.dg == 0 || t < self.gpu {
            return 0;
        }
        let delta = t - self.gpu;
        delta as u128 * self.dc as u128 / self.dg as u128 + self.cpu as u128
    }
    pub fn convert(&mut self, t: u64) -> Option<u64> {
        if self.dg == 0 || t < self.gpu {
            return None;
        }
        let v = self.map(t);
        if v > u64::MAX as u128 {
            return None;
        }
        if v as u64 > self.last {
            self.last = v as u64;
        }
        Some(self.last)
    }
}

pub trait ClockLockOs {
    fn try_lock(&mut self) -> bool;
    fn unlock(&mut self);
}

pub fn clock_calibrate_ops<O: ClockLockOs>(
    os: &mut O,
    clock: &mut Clock,
    g0: u64,
    c0: u64,
    g1: u64,
    c1: u64,
) -> i32 {
    if !os.try_lock() {
        return 0;
    }
    let ok = clock.calibrate(g0, c0, g1, c1);
    os.unlock();
    if ok {
        1
    } else {
        0
    }
}

pub fn clock_convert_ops<O: ClockLockOs>(
    os: &mut O,
    clock: &mut Clock,
    out_valid: bool,
    g: u64,
) -> Option<u64> {
    if !out_valid || !os.try_lock() {
        return None;
    }
    let res = clock.convert(g);
    os.unlock();
    res
}
