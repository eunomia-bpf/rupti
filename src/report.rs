//! NVC56F GP_ENTRY and SEMAPHORED, little endian words.
#![forbid(unsafe_code)]
pub fn gpfifo(lo: u32, hi: u32) -> (u64, u32) {
    (
        ((hi as u64 & 255) << 32) | (lo as u64 & 0xfffffffc),
        (hi >> 10) & 0x1fffff,
    )
}
pub fn release16(d: u32) -> bool {
    d & 0x100001f == 2
}
pub fn join(payload: u32, timestamp: u64, expected: u32, correlation: u64) -> Option<(u64, u64)> {
    if payload == expected {
        Some((correlation, timestamp))
    } else {
        None
    }
}
#[allow(clippy::question_mark)]
pub fn consume(
    words: &[[u64; 2]],
    get: u32,
    put: u32,
    expected: u32,
    correlation: u64,
) -> Option<(u32, u64, u64)> {
    let Some(next) = crate::fecs::next(get, put, words.len() as u32) else {
        return None;
    };
    if (get as usize) >= words.len() {
        return None;
    }
    let r = words[get as usize];
    let Some((id, t)) = join(r[0] as u32, r[1], expected, correlation) else {
        return None;
    };
    Some((next, id, t))
}
/// C56F incrementing packet starting at SEMAPHOREA.
pub fn pushbuffer(w: [u32; 5]) -> Option<(u64, u32)> {
    if w[0] & 0xffff_1fff != 0x2004_0004 || !release16(w[4]) {
        None
    } else {
        Some((
            ((w[1] & 255) as u64) << 32 | (w[2] & 0xffff_fffc) as u64,
            w[3],
        ))
    }
}
/// First 32 words of NVIDIA clc6c0qmd/clc9c0qmd V03 or clcec0qmd V05.
/// Only enabled four-word reports. Return address and low payload.
pub fn qmd(w: &[u32; 32], v5: bool, slot: u8) -> Option<(u64, u32)> {
    if slot > 1 {
        return None;
    }
    let second = slot == 1;
    let i = if second { 28 } else { 24 };
    if v5 {
        if (w[14] >> 20) & 15 != 5 || (w[9] >> (slot * 16)) & 7 != 1 {
            return None;
        }
        let j = if second { 24 } else { 15 };
        Some((
            ((w[j + 1] & 0x1ff_ffff) as u64) << 32 | w[j] as u64,
            w[j + 2],
        ))
    } else {
        if (w[18] >> 4) & 15 != 3 || w[i + 1] & 0xc080_0000 != 0x0080_0000 {
            return None;
        }
        Some((((w[i + 1] & 255) as u64) << 32 | w[i] as u64, w[i + 2]))
    }
}
pub fn publish(payload: u64, time: u64, expected: u32, id: u64) -> Option<crate::ring::Record> {
    if let Some((b, time)) = join(payload as u32, time, expected, id) {
        Some(crate::ring::Record {
            kind: 11,
            time,
            b,
            ..Default::default()
        })
    } else {
        None
    }
}
