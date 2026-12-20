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
#[derive(Clone, Copy)]
pub struct Name(pub u64, pub u64);
pub struct Stats<const N: usize> {
    pub live: u64,
    pub high: u64,
    pub lost: u64,
    pub histogram: [u64; 65],
    pub top: [Slow; 8],
    pub allocations: [Allocation; N],
    pub names: [Name; N],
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
            names: [Name(0, 0); N],
        }
    }
    fn locate(&self, ptr: u64) -> usize {
        let mut i = 0;
        while i < N && self.allocations[i].ptr != ptr {
            i += 1;
        }
        i
    }
    pub fn alloc(&mut self, ptr: u64, bytes: u64) -> bool {
        if ptr == 0 || self.locate(ptr) < N {
            return false;
        }
        let i = self.locate(0);
        if i < N && self.credit(bytes) {
            self.allocations[i] = Allocation { ptr, bytes };
            true
        } else {
            self.lost = self.lost.saturating_add(1);
            false
        }
    }
    fn credit(&mut self, bytes: u64) -> bool {
        if bytes > u64::MAX - self.live {
            return false;
        }
        self.live += bytes;
        if self.live > self.high {
            self.high = self.live;
        }
        true
    }
    pub fn free(&mut self, ptr: u64) -> bool {
        let i = self.locate(ptr);
        if i >= N {
            return false;
        }
        let (ok, live, slot) = release(ptr, self.live, self.allocations[i]);
        self.live = live;
        self.allocations[i] = slot;
        ok
    }
    pub fn latency(&mut self, hash: u64, ns: u64) {
        let bin = bucket(ns);
        if bin < 65 {
            self.histogram[bin] = self.histogram[bin].saturating_add(1);
        }
        let mut candidate = Slow { hash, ns };
        let mut i = 0;
        while i < 8 {
            if candidate.ns > self.top[i].ns {
                core::mem::swap(&mut self.top[i], &mut candidate);
            }
            i += 1;
        }
    }
    pub fn name(&mut self, function: u64, hash: u64) -> bool {
        if function == 0 {
            return false;
        }
        let mut i = 0;
        while i < N && self.names[i].0 != function && self.names[i].0 != 0 {
            i += 1;
        }
        if i < N {
            self.names[i] = Name(function, hash);
            true
        } else {
            false
        }
    }
    pub fn hash(&self, function: u64) -> u64 {
        let mut i = 0;
        while i < N && self.names[i].0 != function {
            i += 1;
        }
        if i < N {
            self.names[i].1
        } else {
            function
        }
    }
}
pub fn release(ptr: u64, live: u64, a: Allocation) -> (bool, u64, Allocation) {
    if ptr == 0 || a.ptr != ptr || a.bytes > live {
        (false, live, a)
    } else {
        (true, live - a.bytes, Allocation { ptr: 0, bytes: 0 })
    }
}
pub fn bucket(ns: u64) -> usize {
    64 - ns.leading_zeros() as usize
}
impl<const N: usize> Default for Stats<N> {
    fn default() -> Self {
        Self::new()
    }
}
