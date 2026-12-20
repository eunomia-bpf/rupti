#[derive(Clone, Copy)]
pub struct Allocation {
    pub ptr: u64,
    pub bytes: u64,
}
#[derive(Clone, Copy, Default)]
#[repr(C)]
pub struct Slow {
    pub hash: u64,
    pub ns: u64,
}
pub struct Stats<const N: usize> {
    pub live: u64,
    pub high: u64,
    pub lost: u64,
    pub histogram: [u64; 65],
    pub top: [Slow; 8],
    pub allocations: [Allocation; N],
    pub names: [(u64, u64); N],
}
impl<const N: usize> Stats<N> {
    pub const fn new() -> Self {
        Self {
            live: 0,
            high: 0,
            lost: 0,
            histogram: [0; 65],
            top: [Slow { hash: 0, ns: 0 }; 8],
            allocations: [Allocation { ptr: 0, bytes: 0 }; N],
            names: [(0, 0); N],
        }
    }
    pub fn alloc(&mut self, ptr: u64, bytes: u64) -> bool {
        if ptr == 0 || self.allocations.iter().any(|a| a.ptr == ptr) {
            return false;
        }
        if let Some(total) = self.live.checked_add(bytes) {
            for a in &mut self.allocations {
                if a.ptr == 0 {
                    *a = Allocation { ptr, bytes };
                    self.live = total;
                    self.high = self.high.max(total);
                    return true;
                }
            }
        }
        self.lost = self.lost.saturating_add(1);
        false
    }
    pub fn free(&mut self, ptr: u64) -> bool {
        if ptr == 0 {
            return false;
        }
        for a in &mut self.allocations {
            if a.ptr == ptr {
                self.live = self.live.saturating_sub(a.bytes);
                *a = Allocation { ptr: 0, bytes: 0 };
                return true;
            }
        }
        false
    }
    pub fn latency(&mut self, hash: u64, ns: u64) {
        let bin = 64 - ns.leading_zeros() as usize;
        if let Some(v) = self.histogram.get_mut(bin) {
            *v = v.saturating_add(1);
        }
        let mut candidate = Slow { hash, ns };
        for s in &mut self.top {
            if candidate.ns > s.ns {
                core::mem::swap(s, &mut candidate);
            }
        }
    }
    pub fn name(&mut self, function: u64, hash: u64) -> bool {
        if function == 0 {
            return false;
        }
        for n in &mut self.names {
            if n.0 == function || n.0 == 0 {
                *n = (function, hash);
                return true;
            }
        }
        false
    }
    pub fn hash(&self, function: u64) -> u64 {
        self.names
            .iter()
            .find(|n| n.0 == function)
            .map_or(function, |n| n.1)
    }
}
