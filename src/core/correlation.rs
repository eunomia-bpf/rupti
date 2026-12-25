//! Five independent correlation domains share 64 TLS entries. Zero is the
//! empty list. Only the prefix through used has ever been allocated.
#![forbid(unsafe_code)]
#[repr(C)]
pub struct Stack {
    ids: [u64; 65],
    links: [u8; 65],
    heads: [u8; 6],
    free: u8,
    used: u8,
}
pub fn allocate(free: u8, used: u8) -> (u8, u8) {
    if free != 0 && free <= used {
        (free, used)
    } else if used < 64 {
        (used + 1, used + 1)
    } else {
        (0, used)
    }
}
pub fn valid(kind: usize) -> bool {
    kind > 0 && kind < 6
}
impl Stack {
    pub const fn empty() -> Self {
        Self {
            ids: [0; 65],
            links: [0; 65],
            heads: [0; 6],
            free: 0,
            used: 0,
        }
    }
    pub fn reset(&mut self) {
        self.heads[1] = 0;
        self.heads[2] = 0;
        self.heads[3] = 0;
        self.heads[4] = 0;
        self.heads[5] = 0;
        self.used = 0;
        self.free = 0;
    }
    pub fn push(&mut self, kind: usize, id: u64) -> i32 {
        if !valid(kind) {
            return 1;
        }
        let (index, high) = allocate(self.free, self.used);
        if index == 0 || index > 64 {
            return 12;
        }
        let i = index as usize;
        if index == self.free {
            self.free = self.links[i];
        }
        self.used = high;
        self.ids[i] = id;
        self.links[i] = self.heads[kind];
        self.heads[kind] = index;
        0
    }
    pub fn peek(&self, kind: usize) -> Option<u64> {
        if !valid(kind) {
            return None;
        }
        let i = self.heads[kind] as usize;
        if i == 0 || i > 64 {
            None
        } else {
            Some(self.ids[i])
        }
    }
    pub fn pop(&mut self, kind: usize) -> (i32, u64) {
        if !valid(kind) {
            return (1, 0);
        }
        let i = self.heads[kind] as usize;
        if i == 0 || i > 64 {
            return (18, 0);
        }
        self.heads[kind] = self.links[i];
        self.links[i] = self.free;
        self.free = i as u8;
        (0, self.ids[i])
    }
}
