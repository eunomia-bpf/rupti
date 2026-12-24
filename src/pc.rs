//! Wire fields and reason groups from tinygrad extra/nv_pma/decode.py (MIT).
#![forbid(unsafe_code)]
#[derive(Clone, Copy)]
pub struct Header {
    pub len: u32,
    pub tpc: u32,
    pub dropped: bool,
}
pub fn header(word: u32) -> Option<Header> {
    let len = word & 31;
    if len > 28 {
        None
    } else {
        Some(Header {
            len,
            tpc: ((word >> 8) & 255) | ((word >> 17) & 1792),
            dropped: word & 0x10000000 != 0,
        })
    }
}
pub fn decode_tpc_id(id: u32) -> (u32, u32, u32) {
    (id >> 5, (id >> 1) & 15, id & 1)
}
wire!(#[derive(Default, Clone, Copy)]
Sample 16 {pc:u64=0,key:u8=8,wave:u8=9,active:bool=10,
    reason:u8=11});
pub fn reason(key: u8, bw: bool) -> u8 {
    if bw {
        match key {
            1 | 14 => 9,
            2 => 6,
            5 | 10 => 2,
            6 | 9 => 3,
            8 => 4,
            11 | 15 => 8,
            17 => 1,
            _ => 11,
        }
    } else {
        match key {
            1 | 15 => 9,
            2 => 7,
            3 => 6,
            6 | 11 => 2,
            7 | 10 => 3,
            9 => 4,
            12 => 8,
            18 => 1,
            _ => 11,
        }
    }
}
pub fn ampere(x: u64) -> Sample {
    let key = ((x >> 45) & 31) as u8;
    Sample {
        pc: (x & 0x1fff_ffff_ffff) << 4,
        key,
        wave: ((x >> 50) & 63) as u8,
        active: x & (1 << 62) != 0,
        reason: reason(key, false),
    }
}
pub fn blackwell(x: u64, y: u8) -> Sample {
    let key = (x & 63) as u8;
    Sample {
        pc: ((x >> 8) & 0x1f_ffff_ffff_ffff) << 4,
        key,
        wave: (((x >> 6) & 3) as u8) << 4 | (y >> 4),
        active: y & 8 != 0,
        reason: reason(key, true),
    }
}
wire!(#[derive(Default, Clone, Copy)]
Partial 16 {bits:u64=0,used:u8=8});
impl Partial {
    pub fn reset(&mut self, dropped: bool) {
        if dropped {
            self.bits = 0;
            self.used = 0;
        }
    }
    pub fn feed(&mut self, byte: u8, bw: bool) -> Option<Sample> {
        let size = if bw { 9 } else { 8 };
        if self.used >= size {
            self.reset(true);
        }
        if self.used < 8 {
            self.bits |= (byte as u64) << (self.used * 8);
        }
        self.used += 1;
        if self.used < size {
            None
        } else {
            let bits = self.bits;
            self.reset(true);
            if bw {
                Some(blackwell(bits, byte))
            } else {
                Some(ampere(bits))
            }
        }
    }
}
#[allow(clippy::question_mark)]
pub fn packet(
    data: &[u8; 32],
    states: &mut [Partial],
    bw: bool,
    out: &mut [Sample; 4],
) -> Option<(Header, usize)> {
    let word = u32::from_le_bytes([data[4], data[5], data[6], data[7]]);
    let Some(h) = header(word) else {
        return None;
    };
    let idx = h.tpc as usize;
    if idx >= states.len() {
        return None;
    }
    let s = &mut states[idx];
    s.reset(h.dropped);
    let mut i = 0;
    let mut n = 0;
    while i < h.len && i < 28 && n < 4 {
        let j = i as usize;
        if let Some(v) = s.feed(data[if j < 4 { j } else { j + 4 }], bw) {
            out[n] = v;
            n += 1;
        }
        i += 1;
    }
    Some((h, n))
}
wire!(
/// Space-Saving, keyed by PC and raw stall key. Lane counts require an external source.
#[derive(Clone, Copy, Default)]
Hot 48 {pc:u64=0,key:u64=8,samples:u64=16,error:u64=24,
    active_lanes:u64=32,issued_lanes:u64=40});
pub fn credit(h: &mut Hot, n: u64, active: u64, issued: u64) {
    h.samples = h.samples.saturating_add(n);
    h.active_lanes = h.active_lanes.saturating_add(active);
    h.issued_lanes = h.issued_lanes.saturating_add(issued);
}
pub fn add(table: &mut [Hot], pc: u64, key: u64, n: u64, active: u64, issued: u64) {
    if table.is_empty() || n == 0 {
        return;
    }
    let mut i = 0;
    let mut low = table.len();
    while i < table.len() && !(table[i].pc == pc && table[i].key == key) {
        if low >= table.len() || table[i].samples < table[low].samples {
            low = i;
        }
        i += 1;
    }
    if i == table.len() && low < table.len() {
        i = low;
        let error = table[i].samples;
        table[i] = Hot {
            pc,
            key,
            samples: error,
            error,
            active_lanes: 0,
            issued_lanes: 0,
        };
    }
    if i < table.len() {
        credit(&mut table[i], n, active, issued);
    }
}
