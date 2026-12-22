#![cfg_attr(feature = "libfuzzer-sys", no_main)]
use rupti_core::{fecs, pc, pma, report};
use std::hint::black_box;

#[cfg(feature = "libfuzzer-sys")]
libfuzzer_sys::fuzz_target!(|bytes: &[u8]| exercise(bytes));

pub fn exercise(bytes: &[u8]) {
    let mut states = [pc::Partial::default(); 2048];
    let mut hot = [pc::Hot::default(); 8];
    let mut contexts = [fecs::Context::default(); 4];
    let mut state = fecs::State::default();
    let mut prev = [0; 4];
    let mut qmd = [0; 32];
    for (i, chunk) in bytes.chunks(32).enumerate() {
        let mut packet = [0; 32];
        packet[..chunk.len()].copy_from_slice(chunk);
        let [a, b, c, d] = std::array::from_fn(|j| {
            u64::from_le_bytes(packet[j * 8..j * 8 + 8].try_into().unwrap())
        });
        let w: [u32; 8] = std::array::from_fn(|j| {
            u32::from_le_bytes(packet[j * 4..j * 4 + 4].try_into().unwrap())
        });
        let h = fecs::Header {
            get: w[0],
            put: w[1],
            count: b,
            dropped: c,
            var_dropped: d,
        };
        black_box(fecs::acknowledge(&h, w[2]));
        black_box(fecs::step(&mut state, packet[8], d));
        if let Some(r) = fecs::decode([a, b, c, d]) {
            black_box(fecs::track(&mut contexts, &r, c != 0));
            black_box(fecs::publish(w[3] as i32, &r));
        }
        let op = pma::RegOp {
            op: packet[0],
            kind: packet[1],
            status: packet[2],
            quad: packet[3],
            group: w[1],
            subgroup: w[2],
            offset: w[3],
            hi: w[4],
            value: w[5],
            mask_hi: w[6],
            mask: w[7],
        };
        let profile = pma::ChipProfile {
            first: 0,
            read_end: w[1],
            write_end: w[2],
        };
        black_box(pma::validate(&profile, &[op]));
        black_box(pma::valid_mode(w[0]));
        if let Some((x, y, next)) = pma::span(a, b, c, d & 1 != 0) {
            assert!(x <= c - a && x + y == b && next < c);
        }
        black_box(pma::deltas(&w, &mut prev, [w[4], w[5], w[6], w[7]]));
        let size = (packet[31] % 9) as usize;
        pc::add(&mut hot[..size], a, b, c, d, a);
        let mut out = [pc::Sample::default(); 4];
        if let Some((h, n)) = pc::packet(&packet, &mut states, bytes[0] & 1 != 0, &mut out) {
            assert!(h.len <= 28 && states[h.tpc as usize].used < 9);
            for sample in &out[..n] {
                assert_eq!(sample.pc & 15, 0);
                pc::add(&mut hot, sample.pc, sample.key.into(), 1, 0, 0);
            }
        }
        let start = i % 4 * 8;
        qmd[start..start + 8].copy_from_slice(&w);
        black_box(report::qmd(&qmd, a & 1 != 0, packet[1] & 3));
        black_box(report::pushbuffer(w[..5].try_into().unwrap()));
        black_box(report::gpfifo(w[0], w[1]));
        black_box(report::consume(
            &[[a, b], [c, d]],
            w[2] & 3,
            w[3] & 3,
            w[4],
            d,
        ));
        assert_eq!(report::publish(a, b, w[4], d).is_some(), w[0] == w[4]);
    }
    black_box(hot);
}
