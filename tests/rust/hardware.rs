use rupti::{fecs, graph, pc, pma, report};

fn frame(id: u32, drop: bool, bytes: &[u8]) -> [u8; 32] {
    let mut p = [0; 32];
    let word = bytes.len() as u32 | ((id & 255) << 8) | ((id >> 8) << 25) | ((drop as u32) << 28);
    p[4..8].copy_from_slice(&word.to_le_bytes());
    for (i, &v) in bytes.iter().enumerate() {
        p[if i < 4 { i } else { i + 4 }] = v;
    }
    p
}
#[test]
fn interleaved_tpc_and_drop() {
    let mut state = vec![pc::Partial::default(); 2048];
    let mut out = [pc::Sample::default(); 4];
    let v = 0x123456789abcdefu64;
    let bytes = v.to_le_bytes();
    let mut feed = |id, d, x: &[u8]| {
        let (h, n) = pc::packet(&frame(id, d, x), &mut state, false, &mut out).unwrap();
        assert_eq!((h.tpc, h.dropped), (id, d));
        (n, out[0].pc, state[id as usize].used)
    };
    assert_eq!(feed(2047, false, &bytes[..7]).0, 0);
    assert_eq!(feed(127, false, &bytes[..4]).0, 0);
    assert_eq!(
        feed(2047, false, &bytes[7..]),
        (1, (v & ((1 << 45) - 1)) << 4, 0)
    );
    assert_eq!(feed(127, true, &[1; 28]).2, 4);
    assert_eq!(feed(127, true, &[]).2, 0);
    assert_eq!(pc::decode_tpc_id(2047), (63, 15, 1));
    for n in 29..32 {
        assert!(pc::header(n).is_none());
    }
    let x = (1u64 << 52) | 0x1234;
    let b = ((x << 8) | 0xc8).to_le_bytes();
    assert_eq!(
        pc::packet(&frame(4, false, &b), &mut state, true, &mut out)
            .unwrap()
            .1,
        0
    );
    assert_eq!(
        pc::packet(&frame(4, false, &[0xb8]), &mut state, true, &mut out)
            .unwrap()
            .1,
        1
    );
    let s = out[0];
    assert_eq!(
        (s.pc, s.key, s.reason, s.wave, s.active),
        (x << 4, 8, 4, 59, true)
    );
    let a = pc::ampere((1 << 62) | (63 << 50) | (9 << 45) | ((1 << 45) - 1));
    assert_eq!(
        (a.pc, a.wave, a.active, a.reason),
        (((1 << 45) - 1) << 4, 63, true, 4)
    );
}
#[test]
fn context_intervals() {
    let mut slots = [fecs::Context::default(); 2];
    let mut record = |id: u64, t: u64, tag: u64, gap| {
        let r = fecs::decode([2 | (3 << 16), tag | (id << 32), 55 | (9 << 48), t]).unwrap();
        assert_eq!(fecs::identity(&r), Some((55, 9)));
        fecs::track(&mut slots, &r, gap).unwrap()
    };
    record(1, 10, 4, false);
    assert_eq!(record(1, 20, 5, false), (0, 10));
    record(0, 21, 6, false);
    record(1, 26, 1, false);
    assert_eq!(record(1, 30, 12, false), (10, 4));
    assert_eq!(record(1, 33, 3, false), (0, 3));
    assert_eq!(record(0, 41, 7, false), (20, 0));
    record(1, 50, 5, false);
    record(0, 51, 254, false);
    assert_eq!(record(1, 55, 13, false), (0, 0));
    record(1, 60, 5, false);
    assert_eq!(record(1, 65, 7, true), (0, 0));
    for n in 2..100 {
        for g in 0..n {
            let h = fecs::Header {
                get: g,
                put: (g + n - 1) % n,
                count: 0,
                dropped: 12,
                var_dropped: 7,
            };
            assert_eq!(fecs::acknowledge(&h, n), Some(((g + 1) % n, 12, 7)));
            assert!(fecs::next(g, g, n).is_none());
        }
    }
}
#[test]
fn counters_and_bounds() {
    let p = pma::ChipProfile {
        first: 0x244000,
        read_end: 0x244008,
        write_end: 0x244004,
    };
    let mut op = pma::RegOp {
        offset: p.first,
        op: 1,
        mask: 1,
        value: 1,
        ..Default::default()
    };
    assert!(pma::validate(&p, &[op; 124]));
    assert!(!pma::validate(&p, &[op; 125]));
    op.offset += 4;
    assert!(!pma::valid(&p, &op));
    op.op = 0;
    assert!(pma::valid(&p, &op));
    op.offset -= 1;
    assert!(!pma::valid(&p, &op));
    let mut prev = [u32::MAX, 0, 1, 2];
    assert_eq!(
        pma::deltas(&[0, 1, 2, 3], &mut prev, [0, 4, 8, 12]),
        Some([1; 4])
    );
    assert_eq!(pma::deltas(&[4, 5], &mut prev, [0, 4, 8, 12]), None);
    assert_eq!(prev, [0, 1, 2, 3]);
    assert_eq!(
        pma::span(u64::MAX - 1, u64::MAX, u64::MAX, false),
        Some((1, u64::MAX - 1, u64::MAX - 1))
    );
    let mut top = [pc::Hot::default(); 2];
    for i in [1, 1, 2, 3, 1] {
        pc::add(&mut top, i, 11, 1, 32, 12);
    }
    assert_eq!(top[0].samples, 3);
    assert_eq!(top[1].error, 1);
}
#[test]
fn published_release_fields() {
    assert_eq!(report::gpfifo(0x101, 2 | (16 << 10)), (0x200000100, 16));
    assert_eq!(
        report::pushbuffer([0x20040004, 1, 32, 7, 2]),
        Some((0x100000020, 7))
    );
    assert!(report::pushbuffer([0x20040004, 1, 32, 7, (1 << 24) | 2]).is_none());
    let mut w = [0; 32];
    w[18] = 3 << 4;
    w[25] = 1 << 23;
    w[26] = 42;
    assert_eq!(report::qmd(&w, false, 0), Some((0, 42)));
    w[25] |= 1 << 30;
    assert!(report::qmd(&w, false, 0).is_none());
    w[14] = 5 << 20;
    w[9] = 1 << 16;
    w[25] = 1 << 24;
    assert_eq!(report::qmd(&w, true, 1), Some((1 << 56, 42)));
    assert!(graph::ready(&[2, 1], 0).is_none());
    assert!(graph::bridge(1, 0, 2, true, true).is_none());
}

#[test]
fn shadow_boundaries_and_overwrite() {
    // In a diamond both arms and the join require separate starts.
    assert_eq!(graph::shadow(0, 0, 0, 1), Some((0, 1, 2, false)));
    assert_eq!(graph::shadow(1, 2, 1, 2), Some((2, 3, 4, true)));
    assert_eq!(graph::shadow(1, 2, 1, 4), Some((4, 5, 6, true)));
    assert_eq!(graph::shadow(2, 1, 3, 6), Some((6, 7, 8, true)));
    assert_eq!(graph::shadow(1, 1, 7, 8), Some((7, 8, 9, false)));
    assert_eq!(graph::shadow(2, 1, 62, 63), None);
    let mut ring = graph::StampRing::default();
    for _ in 0..257 {
        ring = graph::transition(ring, true);
    }
    assert_eq!((ring.head, ring.pending, ring.lost), (1, 256, 1));
    for _ in 0..256 {
        ring = graph::transition(ring, false);
    }
    assert_eq!((ring.head, ring.pending, ring.drained), (1, 0, 256));
    let mut stamps = [0; 64];
    stamps[0] = u64::MAX;
    assert_eq!(
        graph::decode_slot(&stamps, 0, 1, 1),
        Some((u64::MAX, u64::MAX))
    );
    assert_eq!(graph::decode_slot(&stamps, 1, 2, i64::MIN), Some((0, 0)));
    assert_eq!(graph::decode_slot(&stamps, 0, 64, 0), None);
}

#[test]
fn blackwell_profiles_and_sparse_selectors() {
    use pma::Variant::*;
    for (arch, implementation, bases, control, mux) in [
        (
            0x1b0,
            2,
            [0x200800, 0x201800, 0x180400, 0x263000],
            0xa0,
            0x1e201f,
        ),
        (
            0x1a0,
            0,
            [0x180a00, 0x181e00, 0x201800, 0x24c000],
            0x20,
            0x1e001f,
        ),
        (
            0x1b0,
            0xb,
            [0x180400, 0x181000, 0x200200, 0x240000],
            0xa0,
            0x1e201f,
        ),
    ] {
        let v = pma::variant(arch, implementation).unwrap();
        assert_eq!(pma::pmm_domains(v), Some(bases));
        let [sm0, sm1, fbp, sys] = bases;
        assert_eq!(
            pma::pmm_counter_profile(v),
            Some([
                sm0 + 0x9c,
                5,
                sm0 + 0x9c,
                0,
                sm0 + 0x78,
                sm1 + 0x78,
                fbp + 0x78,
                sys + 0x78,
                sm0 + 0xbc,
            ])
        );
        let program = [
            (0x9c, 0),
            (0xec, 1),
            (0x50, 0x1b1a1918),
            (0x40, 0x1d1c),
            (0x20, 0x0c10003f),
            (0x30, 0x08000000),
            (0x34, 0x0a000000),
            (0x6c, 2),
            (0x9c, 5),
        ];
        for base in bases {
            for (i, (off, value)) in program.into_iter().enumerate() {
                assert_eq!(
                    pma::pmm_program_write(base, i as u32),
                    Some((base + off, value))
                );
            }
            assert_eq!(pma::pmm_program_write(base, 9), None);
        }
        let step = if matches!(v, Gb202) { 0x400 } else { 0x200 };
        // The separate SM setup path uses interleaved banks on GB202.
        let sm1 = if matches!(v, Gb202) { 0x200a00 } else { sm1 };
        // Two logical TPCs at physical selectors zero and five.
        assert_eq!(pma::sm_base_for(v, 0, 5, 0, 2, 6), Some(sm0 + 5 * step));
        assert_eq!(pma::sm_base_for(v, 0, 5, 1, 2, 6), Some(sm1 + 5 * step));
        let writes: Vec<_> = (0..32)
            .map_while(|i| pma::sm_write_for(v, 0, 1, 1, i))
            .collect();
        assert!(writes.contains(&(0x108, control)));
        assert!(writes.contains(&(0x50, mux)));
        assert!(writes.contains(&(0x128, 3)));
        for args in [
            (63, 0, 0, 1, 1),
            (0, 16, 0, 1, 1),
            (0, 0, 2, 1, 1),
            (0, 0, 0, 2, 1),
            (0, 0, 0, 1, 17),
        ] {
            assert_eq!(
                pma::sm_base_for(v, args.0, args.1, args.2, args.3, args.4),
                None
            );
        }
    }
    assert!(pma::variant(0x200, 0).is_none());
    assert!(pma::pmm_domains(Legacy).is_none());
    assert!(pma::pmm_program_write(u32::MAX - 3, 1).is_none());
    assert!(pma::pmm_program_write(1, 0).is_none());
    assert_eq!(pma::gpc_router_reset(Gb100, 2, 4), Some((0x1906ec, 1)));
    assert_eq!(pma::gpc_router_reset(Gb20b, 1, 0), Some((0x184108, 0)));
    assert_eq!(pma::gpc_router_reset(Gb20b, 1, 9), Some((0x1842ec, 1)));
    assert_eq!(pma::gpc_router_reset(Gb20b, 1, 10), None);
}

#[test]
fn mixed_timeline_and_sync_gaps() {
    use rupti::{activity::Work, timeline::Fifo};
    let work = |kind, id, graph, stream| Work {
        kind,
        id,
        graph,
        stream,
        device: 0,
        context: 0,
        detail: 0,
        bytes: 0,
        name: 0,
        grid: [0; 3],
        block: [0; 3],
        dynamic: 0,
        node: 0,
        event: 0,
        runtime: 0,
        sequence: 0,
    };
    for kind in [1, 2, 3, 10] {
        for next in [1, 2, 3, 10] {
            let mut q = Fifo::empty();
            let a = work(kind, 1, 7, 5);
            let b = work(next, 100, 11, 5);
            assert_eq!(q.prepare(5, &a, &None), Some(false));
            q.finish();
            assert_eq!(q.prepare(5, &b, &Some(a)), Some(true));
            q.finish();
            q.break_chain();
            assert_eq!(q.prepare(5, &b, &Some(a)), Some(false));
            q.finish();
            assert_eq!(q.prepare(6, &work(next, 101, 9, 6), &Some(b)), Some(false));
            q.finish();
            assert_eq!(q.prepare(6, &work(38, 102, 0, 6), &Some(b)), Some(false));
        }
    }
}

#[test]
fn timeline_span_and_reanchor_monotonic() {
    let (carry, start, end) = rupti::timeline::span(10_000_000_000, 250_000_000_000, 1_000);
    assert_eq!(carry, 250_000_001_000);
    assert_eq!(start, 260_000_000_000);
    assert_eq!(end, 260_000_001_000);
    assert_eq!(end - start, 1_000);

    // Re-anchor never moves backwards past floor even if host clock lags.
    assert_eq!(rupti::timeline::reanchor(end, end - 500, end - 100), end);
    assert_eq!(
        rupti::timeline::reanchor(end, end + 1_000, end + 3_000),
        end + 2_000
    );
    assert_eq!(rupti::timeline::advance_floor(end, end - 1), end);
    assert_eq!(rupti::timeline::advance_floor(end, end + 50), end + 50);
    assert!(!rupti::timeline::stale_anchor(
        1_000,
        2_000_000_999,
        2_000_000_000
    ));
    assert!(rupti::timeline::stale_anchor(
        1_000,
        2_000_001_000,
        2_000_000_000
    ));
}
