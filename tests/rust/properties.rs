mod cpol;
mod rm_handles;
use rupti::{
    clock::Clock,
    event::{Pool, State},
    ring::{Record, Ring},
};
#[test]
fn millions_of_transitions() {
    let ring = Ring::<8>::new();
    let mut reference = std::collections::VecDeque::new();
    let mut rng = 17u64;
    let mut clock = Clock::new();
    assert!(clock.calibrate(0, 0, 1000, 1001));
    let mut last = 0;
    let mut pool = Pool::<4>::new();
    for (i, s) in pool.slots.iter_mut().enumerate() {
        s.start = i as u64 * 2 + 1;
        s.end = s.start + 1;
    }
    let steps = if cfg!(miri) { 128 } else { 2_000_000u64 };
    for step in 0..steps {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        if rng & 1 == 0 {
            let r = Record {
                a: step,
                b: !step,
                ..Record::default()
            };
            if ring.push(r) {
                reference.push_back(r);
            } else {
                assert_eq!(reference.len(), 8);
            }
        } else {
            assert!(ring.pop() == reference.pop_front());
        }
        let c = clock.convert(rng >> 1).unwrap();
        assert!(c >= last);
        last = c;
        if let Some(i) = pool.reserve(rng % 8, 1, true) {
            assert!(pool.slots[i].state == State::Recording);
            assert!(pool.recorded(i, true));
            assert!(!pool.recorded(i, true));
            assert!(!pool.query(i, false, false));
            assert!(pool.query(i, true, false));
            assert!(!pool.query(i, true, false));
        }
    }
}
#[test]
fn boundary_cases() {
    let r = Ring::<0>::new();
    assert!(!r.push(Record::default()));
    assert!(r.pop().is_none());
    let r = Ring::<1>::new();
    assert!(!r.push(Record::default()));
    assert!(r.pop().is_none());
    let mut c = Clock::new();
    assert!(c.convert(0).is_none());
    assert!(!c.calibrate(1, 1, 1, 2));
    assert!(c.calibrate(0, u64::MAX - 1, 1, u64::MAX));
    assert!(c.convert(u64::MAX).is_none());
    let mut p = Pool::<1>::new();
    p.slots[0].start = 1;
    p.slots[0].end = 2;
    assert!(p.reserve(0, 0, true).is_none());
    assert!(p.reserve(0, 1, false).is_none());
    let i = p.reserve(0, 1, true).unwrap();
    assert!(p.recorded(i, false));
    assert!(p.slots[i].state == State::Retired);
    assert!(p.reserve(0, 1, true).is_none());
}

#[test]
fn select_cuda_event_requires_explicit_kind_36() {
    use rupti::activity::{select, Work};

    let mk = || Work {
        kind: 36,
        id: 0,
        device: 0,
        context: 0,
        stream: 0,
        detail: 0,
        bytes: 0,
        name: 0,
        grid: [0; 3],
        block: [0; 3],
        dynamic: 0,
        graph: 0,
        node: 0,
        event: 77,
        runtime: 0,
        sequence: 0,
    };
    for timestamps in [false, true] {
        let mut w = mk();
        let should_time = select(&mut w, 1u64 << 38, 123, true, 9, timestamps);
        assert_eq!(w.kind, 0);
        assert_eq!(w.sequence, 123);
        assert!(!should_time);
    }

    for timestamps in [false, true] {
        let mut w = mk();
        let should_time = select(
            &mut w,
            (1u64 << 36) | (1u64 << 38),
            456,
            true,
            9,
            timestamps,
        );
        assert_eq!(w.kind, 36);
        assert_eq!(w.sequence, 456);
        assert_eq!(should_time, timestamps);
    }
}

#[test]
fn hw_stamp_invariants() {
    use rupti::{clock::Clock, hw_stamp::*};

    assert_eq!(slot_index(0), 0);
    assert_eq!(slot_index(65535), 65535);
    assert_eq!(slot_index(65536), 0);
    assert_eq!(slot_va(0x1000, 3, false), 0x1000 + 96);
    assert_eq!(slot_va(0x1000, 3, true), 0x1000 + 112);

    assert_eq!(decode_pair(0, 10, 1, 20), None);
    assert_eq!(decode_pair(1, 10, 0, 20), None);
    assert_eq!(decode_pair(1, 50, 1, 40), Some((50, 50)));
    assert_eq!(decode_pair(1, 50, 1, 80), Some((50, 80)));

    let mut clk = Clock::new();
    assert!(clk.calibrate(1000, 5000, 2000, 6000));
    assert_eq!(calibrate_pair(&clk, 1200, 1500), Some((5200, 5500)));
    assert_eq!(calibrate_pair(&clk, 1500, 1200), Some((5500, 5500)));

    let mut cur = HwCursor::new();
    assert_eq!(cur.reserve(), Some(0));
    assert_eq!(cur.pending(), 1);
    assert_eq!(cur.scan_limit(false), 1);
    assert_eq!(cur.retire(false), None);
    assert_eq!(cur.retire(true), Some(0));
    assert_eq!(cur.pending(), 0);
    cur.tail = cur.head + HW_RING_CAP as u64;
    assert_eq!(cur.reserve(), None);
    assert_eq!(cur.dropped, 1);

    assert_eq!(normalize_runtime_cbid(505), 211);
    assert_eq!(normalize_runtime_cbid(506), 214);
    assert_eq!(normalize_runtime_cbid(211), 211);
    assert_eq!(normalize_runtime_cbid(41), 41);

    assert_eq!(pushbuf_engine(10, 99), 0);
    assert_eq!(pushbuf_engine(2, 99), 6);
    assert_eq!(pushbuf_engine(2, 0), 0);
    for &ver in &[2u16, 0x0202, 0x0302, 3, 4, 0x0104, 5] {
        let ts = rupti::hw_stamp::qmd::qmd_cb0_ts_offset(ver).unwrap();
        let pc = rupti::hw_stamp::qmd::qmd_cb0_pc_offset(ver).unwrap();
        assert!(
            pc + 8 <= ts || ts + 8 <= pc,
            "CB0 pc/ts overlap for ver {ver:#x}"
        );
        let va = 0x1_2345_6780u64;
        let (lo, hi) = rupti::hw_stamp::qmd_patch_prog(ver, va, 0xfe00_0000).unwrap();
        assert_eq!(rupti::hw_stamp::qmd::qmd_decode_prog(ver, lo, hi), Some(va));
    }
    assert_eq!(pushbuf_engine(1, 3), 3);
    assert_eq!(pushbuf_engine(1, 99), 2);

    assert_eq!(map_driver_domain(6), 1);
    assert_eq!(map_driver_domain(7), 2);
    assert_eq!(map_driver_domain(2), 3);
    assert_eq!(map_driver_domain(5), 4);
    assert_eq!(map_driver_domain(3), 0);

    assert_eq!(graph_stamp_offset(0, 0, 144), Some(0));
    assert_eq!(graph_stamp_offset(7, 143, 144), Some(7 * 144 + 143));
    assert_eq!(graph_stamp_offset(255, 143, 144), Some(255 * 144 + 143));
    assert_eq!(graph_stamp_offset(256, 0, 144), None);
    assert_eq!(graph_stamp_offset(0, 144, 144), None);
    assert_eq!(graph_stamp_offset(0, 32768, 32769), Some(32768));
    assert_eq!(graph_stamp_offset(0, 0, 32770), None);
}

#[test]
fn qmd_trampoline_arch_and_cb0_contract() {
    use rupti::hw_stamp::{
        decode_qmd_pair, qmd_cb0_ts_offset, qmd_cb0_va, qmd_patch_prog, qmd_patch_rel,
        qmd_trampoline_arch,
    };
    assert_eq!(qmd_trampoline_arch(12, 0), 1);
    assert_eq!(qmd_trampoline_arch(10, 0), 2);
    assert_eq!(qmd_trampoline_arch(9, 0), 3);
    assert_eq!(qmd_trampoline_arch(8, 9), 4);
    assert_eq!(qmd_trampoline_arch(8, 0), 5);
    assert_eq!(qmd_trampoline_arch(8, 6), 5);
    assert_eq!(qmd_trampoline_arch(7, 5), 0);

    // Null CB0 and unknown QMD versions must be rejected cleanly.
    assert_eq!(qmd_cb0_va(0x0005, 0, 0), None);
    assert_eq!(qmd_cb0_va(0x0005, 0, 0xfff8_0000), None);
    assert_eq!(qmd_cb0_va(0x9999, 0x1000, 1), None);
    assert_eq!(
        qmd_cb0_va(0x0005, 0x0400_0421, 0x0000_0004),
        Some(0x0000_0101_0001_0840)
    );
    assert_eq!(
        qmd_cb0_va(0x0003, 0x1234_5678, 0xfff0_0005),
        Some(0x0000_0005_1234_5678)
    );

    assert_eq!(qmd_cb0_ts_offset(0x0005), Some(0x170));
    assert_eq!(qmd_cb0_ts_offset(0x0104), Some(0x170));
    assert_eq!(qmd_cb0_ts_offset(0x0004), Some(0x120));
    assert_eq!(qmd_cb0_ts_offset(0x0003), Some(0x1880));
    assert_eq!(qmd_cb0_ts_offset(0x0002), None);

    // Program address patching preserves unrelated upper control bits and checks alignment.
    assert_eq!(qmd_patch_prog(0x0005, 0, 0), None);
    assert_eq!(qmd_patch_prog(0x0005, 0x1000_0004, 0), None);
    let (plo, phi) = qmd_patch_prog(0x0005, 0x0000_0100_0571_b700, 0xabc0_0000).unwrap();
    assert_eq!(plo, 0x0057_1b70);
    assert_eq!(phi & 0xffe0_0000, 0xabc0_0000 & 0xffe0_0000);
    assert_eq!(phi & 0x001f_ffff, 0x10);
    let (plo4, phi4) = qmd_patch_prog(0x0104, 0x0000_007f_1234_5600, 0xfe00_0000).unwrap();
    assert_eq!(plo4, 0x1234_5600);
    assert_eq!(phi4, 0xfe00_007f);
    let (plo3, phi3) = qmd_patch_prog(0x0003, 0x0000_0015_8765_4320, 0xdead_0000).unwrap();
    assert_eq!(plo3, 0x8765_4320);
    assert_eq!(phi3, 0xdeac_0015);

    // Release semaphore patching enforces 16-byte alignment and arms release enable bit.
    assert_eq!(qmd_patch_rel(0x0005, 0, 0, 0), None);
    assert_eq!(qmd_patch_rel(0x0005, 0x1008, 0, 0), None);
    let (rlo, rhi, rctrl) =
        qmd_patch_rel(0x0005, 0x0000_712d_7900_0010, 0xaa00_0000, 0x1006_0001).unwrap();
    assert_eq!(rlo, 0x7900_0010);
    assert_eq!(rhi & 0xfe00_0000, 0xaa00_0000 & 0xfe00_0000);
    assert_eq!(rhi & 0x01ff_ffff, 0x712d);
    assert_eq!(rctrl, 0x0001_0001);
    let (rlo3, rhi3, rctrl3) =
        qmd_patch_rel(0x0003, 0x0000_0055_2200_0030, 0x1234_5600, 0x77).unwrap();
    assert_eq!(rlo3, 0x2200_0030);
    assert_eq!(rhi3 & 0x0080_0000, 0x0080_0000);
    assert_eq!(rhi3 & 0xff, 0x55);
    assert_eq!(rctrl3, 0x77);

    // Monotonic QMD timestamp pair decoding.
    assert_eq!(decode_qmd_pair(0, 100), None);
    assert_eq!(decode_qmd_pair(100, 0), None);
    assert_eq!(decode_qmd_pair(100, 250), Some((100, 250)));
    assert_eq!(decode_qmd_pair(250, 100), Some((250, 250)));
}

#[test]
fn sync_actions_by_domain() {
    use rupti::hw_stamp::sync_action;

    for id in 0..1024 {
        let driver = match id {
            121 => 1,
            295 | 436 => 2,
            126 | 440 => 3,
            17 | 800 => 4,
            119 | 441 | 587 | 588 => 5,
            _ => 0,
        };
        let runtime = match id {
            137 => 1,
            147 | 247 => 2,
            131 | 239 => 3,
            126 | 165 => 4, // 166 is cudaDeviceGetLimit in both toolkits.
            135 | 242 | 370 | 371 => 5,
            _ => 0,
        };
        assert_eq!(sync_action(1, id), driver, "driver {id}");
        assert_eq!(sync_action(2, id), runtime, "runtime {id}");
        assert_eq!(sync_action(3, id), 0);
    }
}

#[test]
fn qmd_rel0_external_guard() {
    use rupti::hw_stamp;
    let ring_base = 0x10_0000_0000u64;
    let ring_bytes = (hw_stamp::HW_RING_CAP as u64) * hw_stamp::HW_SLOT_BYTES;
    for ver in [2u16, 0x0202, 0x0302, 3, 4, 0x0104, 5] {
        // Unarmed Release-0 is always patchable.
        assert!(hw_stamp::qmd_can_patch_rel0(
            ver, ring_base, ring_bytes, 0, 0, 0
        ));
        // Externally armed Release-0 (target outside our ring) must NEVER be overwritten.
        let ext_va = 0x20_0000_0100u64;
        let (rlo, rhi, rctrl) = hw_stamp::qmd_patch_rel(ver, ext_va, 0, 0).unwrap();
        assert!(!hw_stamp::qmd_can_patch_rel0(
            ver, ring_base, ring_bytes, rlo, rhi, rctrl
        ));
        // Previously patched Release-0 (target inside our ring) remains re-patchable.
        let own_va = ring_base + 16;
        let (olo, ohi, octrl) = hw_stamp::qmd_patch_rel(ver, own_va, 0, 0).unwrap();
        assert!(hw_stamp::qmd_can_patch_rel0(
            ver, ring_base, ring_bytes, olo, ohi, octrl
        ));
    }
    assert!(!hw_stamp::qmd_can_patch_rel0(
        0x9999, ring_base, ring_bytes, 0, 0, 0
    ));
}

#[test]
fn sysclk_conversion() {
    use rupti::pma::sysclk_cycles_to_ns;
    assert_eq!(sysclk_cycles_to_ns(100_001, 2_000_000), Some(50_000));
    assert_eq!(sysclk_cycles_to_ns(1, 0), None);
    assert_eq!(sysclk_cycles_to_ns(u64::MAX, 1_000_000), Some(u64::MAX));
    assert_eq!(sysclk_cycles_to_ns(u64::MAX, 999_999), None);
}

#[test]
fn pma_extra_and_periodic_stream_contract() {
    use rupti::pma::{
        decode_pma_packet, eval_metric_with_peaks, max_warps_per_sm, peak_warps,
        pm_periodic_setup_write, pm_periodic_start_index, pm_periodic_stop_write,
        pm_periodic_ticks, pma_record_apply, pmm_domains, pmm_extra_registers,
        pmm_metric_program_write, pmm_metric_program_write_for, pmm_stream_slot_tpc,
        pmm_stream_tpc_slot, pmm_stream_unit, pmm_tpc_mux_write, pmm_unit_mux_write, sm_mux, valid,
        ChipProfile, RegOp, Variant, PMA_TAG_FBP, PMA_TAG_FBP_LTS, PMA_TAG_FBP_LTS_HIT,
        PMA_TAG_SM0, PMA_TAG_SM1, PMA_TAG_SM_ACTIVE, PMA_TAG_SM_L1, PMA_TAG_SM_STALL_BAR,
        PMA_TAG_SM_STALL_LSB, PMA_TAG_SM_STALL_MATH, PMA_TAG_SM_STALL_SSB, PMA_TAG_SM_STALL_WAIT,
        PMA_TAG_SM_TENSOR, PMA_TAG_SYS,
    };
    let bounds = ChipProfile {
        first: 0,
        read_end: 0x2000000,
        write_end: 0x2000000,
    };
    for (v, warps) in [
        (Variant::Volta, 64),
        (Variant::Turing, 32),
        (Variant::Ampere, 64),
        (Variant::Ga10x, 48),
        (Variant::Ga10b, 48),
        (Variant::Ada, 48),
        (Variant::Hopper, 64),
        (Variant::Gb100, 64),
        (Variant::Gb202, 48),
        (Variant::Gb20b, 48),
    ] {
        assert_eq!(max_warps_per_sm(v), warps);
        assert_eq!(peak_warps(v, 170), 170 * warps);
        let extra = pmm_extra_registers(v).unwrap();
        for r in extra {
            assert_eq!(r & 3, 0);
            assert!(r <= bounds.read_end - 4);
        }
    }
    assert_eq!(max_warps_per_sm(Variant::Legacy), 0);
    assert_eq!(peak_warps(Variant::Legacy, 100), 0);
    assert!(pmm_extra_registers(Variant::Legacy).is_none());

    // Hopper, Ada and Blackwell all support 108 MHz hardware periodic PMA triggers.
    for v in [
        Variant::Hopper,
        Variant::Ada,
        Variant::Gb100,
        Variant::Gb202,
        Variant::Gb20b,
    ] {
        assert_eq!(pm_periodic_ticks(v, 100_000), Some(10_800));
        assert!(pm_periodic_ticks(v, 49_999).is_none());
        assert_eq!(pm_periodic_ticks(v, 50_000), Some(5_400));
        assert_eq!(pm_periodic_ticks(v, 100_000_000), Some(10_800_000));
        assert!(pm_periodic_ticks(v, 100_000_001).is_none());
        if matches!(v, Variant::Ada) {
            assert_eq!(
                pm_periodic_setup_write(v, 100_000_000, 21),
                Some((0x24a698, 10_800_000, u32::MAX))
            );
        } else if matches!(v, Variant::Hopper) {
            for i in 0..23 {
                let (off, val, mask) =
                    pm_periodic_setup_write(Variant::Gb100, 100_000_000, i).unwrap();
                let addr = match off {
                    0x2b0a24 => 0x24aa44,
                    0x2b0a10 => 0x24aa20,
                    _ => off - 0x66620,
                };
                assert_eq!(
                    pm_periodic_setup_write(v, 100_000_000, i),
                    Some((addr, val, mask))
                );
            }
        } else {
            assert_eq!(
                pm_periodic_setup_write(v, 100_000_000, 16),
                Some((0x2b1120, 10_800_000, u32::MAX))
            );
            assert_eq!(
                pm_periodic_setup_write(v, 100_000_000, 17),
                Some((0x2b1124, 0, u32::MAX))
            );
        }
        let expected_len = match v {
            Variant::Ada => 27,
            _ => 23,
        };
        let expected_start = match v {
            Variant::Ada => 26,
            _ => 21,
        };
        assert_eq!(pm_periodic_start_index(v), Some(expected_start));
        let doms = pmm_domains(v).unwrap();
        for i in 0..expected_len {
            let (off, val, mask) = pm_periodic_setup_write(v, 100_000, i).unwrap();
            let op = RegOp {
                op: 1,
                offset: off,
                value: val,
                mask,
                ..Default::default()
            };
            assert!(valid(&bounds, &op), "invalid setup op {i} off=0x{off:x}");
            // PMASYS-only setup must never arm legacy PMM domain bases (no GB202 0x200000 collision).
            for base in doms {
                assert!(
                    off < base || off >= base + 0x200,
                    "setup op {i} off=0x{off:x} collides with domain base 0x{base:x}"
                );
            }
        }
        assert!(pm_periodic_setup_write(v, 100_000, expected_len).is_none());
        for i in 0..2 {
            let (off, val, mask) = pm_periodic_stop_write(v, i).unwrap();
            let op = RegOp {
                op: 1,
                offset: off,
                value: val,
                mask,
                ..Default::default()
            };
            assert!(valid(&bounds, &op));
        }
        assert!(pm_periodic_stop_write(v, 2).is_none());

        // Unit muxes, per-GPC/TPC unicast muxes, and all defined metric stream PMM units must validate.

        let mut ui = 0;
        for idx in 0..10 {
            let Some((off, val, mask)) = pmm_unit_mux_write(v, idx) else {
                continue;
            };
            assert_ne!(off, 0x424304);
            let op = RegOp {
                op: 1,
                offset: off,
                value: val,
                mask,
                ..Default::default()
            };
            assert!(valid(&rupti::counter_ops::profile_for(v, off), &op));
            ui += 1;
        }
        let expected_mux = match v {
            Variant::Gb20b => 3,
            Variant::Ada => 4,
            Variant::Gb100 => 5,
            Variant::Hopper => 5,
            Variant::Gb202 => 5,
            _ => 7,
        };
        assert_eq!(ui, expected_mux);
        for gpc in [0u32, 1u32] {
            for slot in 0..6 {
                let (off, val, mask) = pmm_tpc_mux_write(v, gpc, slot + 1, slot).unwrap();
                let op = RegOp {
                    op: 1,
                    offset: off,
                    value: val,
                    mask,
                    ..Default::default()
                };
                assert!(valid(&bounds, &op));
            }
        }
        let (off_g0, _, _) = pmm_tpc_mux_write(v, 0, 0, 0).unwrap();
        let (off_g1, _, _) = pmm_tpc_mux_write(v, 1, 0, 0).unwrap();
        let (expected_base, expected_gpc_stride) = match v {
            Variant::Ada => (0x0050_4304, 0x8000),
            _ => (0x0050_5304, 0x10000),
        };
        assert_eq!(off_g0, expected_base);
        assert_eq!(off_g1 - off_g0, expected_gpc_stride);
        if matches!(v, Variant::Gb100 | Variant::Gb202 | Variant::Gb20b) {
            assert_ne!(off_g0, 0x0050_4304);
            assert_ne!(off_g1, 0x0051_4304);
        }
        assert!(pmm_tpc_mux_write(v, 63, 0, 0).is_none());
        assert!(pmm_tpc_mux_write(v, 0, 16, 0).is_none());
        assert!(pmm_tpc_mux_write(v, 0, 0, 8).is_none());
        // Cross-bank combos 6 (slot 0 + slot 3) and 7 (slot 2 + slot 1)
        // program disjoint PMM banks and selector bytes in one write.
        assert_eq!(
            pmm_tpc_mux_write(v, 0, 0, 6).unwrap().1,
            sm_mux(v, 0) | sm_mux(v, 3)
        );
        assert_eq!(
            pmm_tpc_mux_write(v, 0, 0, 7).unwrap().1,
            sm_mux(v, 2) | sm_mux(v, 1)
        );

        let mut seen_tags = std::collections::BTreeSet::new();
        let mut seen_bases = std::collections::BTreeSet::new();
        for slot in (0..13).filter(|&slot| slot != 11) {
            let (gpc, local_tpc) = match pmm_stream_slot_tpc(slot) {
                Some(group) if group >= 4 => (1, group - 4),
                Some(group) => (0, group),
                None => (0, 0),
            };
            let (base, profile, tag) = pmm_stream_unit(v, gpc, local_tpc, slot).unwrap();
            assert!(seen_tags.insert(tag), "duplicate tag 0x{tag:x}");
            assert!(seen_bases.insert(base), "duplicate base 0x{base:x}");
            for step in 0..29 {
                let (off, val) = pmm_metric_program_write_for(v, base, profile, tag, step).unwrap();
                let op = RegOp {
                    op: 1,
                    offset: off,
                    value: val,
                    mask: u32::MAX,
                    ..Default::default()
                };
                assert!(valid(&bounds, &op));
            }
            assert!(pmm_metric_program_write_for(v, base, profile, tag, 29).is_none());
        }
        assert!(pmm_stream_unit(v, 0, 0, 13).is_none());
        assert!(pmm_stream_unit(v, 63, 0, 0).is_none());
        assert!(pmm_stream_unit(v, 0, 16, 0).is_none());
    }
    assert!(pm_periodic_ticks(Variant::Volta, 100_000).is_none());
    assert!(pm_periodic_start_index(Variant::Legacy).is_none());
    assert_eq!(pmm_stream_slot_tpc(0), Some(0));
    assert_eq!(pmm_stream_slot_tpc(4), Some(2));
    assert_eq!(pmm_stream_slot_tpc(8), Some(5));
    assert_eq!(pmm_stream_slot_tpc(9), None);

    // Multi-GPC TPC slot spill when GPC 0 has fewer than 6 active TPCs (2 GPCs x 4 TPCs/GPC).
    let mut masks4 = [0u32; 32];
    masks4[0] = 0b1111;
    masks4[1] = 0b10110; // phys TPCs 1, 2, 4 active -> local 0, 1, 2
    assert_eq!(pmm_stream_tpc_slot(2, 5, &masks4, 0), Some((0, 0, 0)));
    assert_eq!(pmm_stream_tpc_slot(2, 5, &masks4, 3), Some((0, 3, 3)));
    assert_eq!(pmm_stream_tpc_slot(2, 5, &masks4, 4), Some((1, 1, 0)));
    assert_eq!(pmm_stream_tpc_slot(2, 5, &masks4, 5), Some((1, 2, 1)));
    assert_eq!(pmm_stream_tpc_slot(2, 5, &masks4, 6), Some((1, 4, 2)));
    let mut masks_small = [0u32; 32];
    masks_small[0] = 0b0111;
    assert_eq!(pmm_stream_tpc_slot(1, 4, &masks_small, 2), Some((0, 2, 2)));
    assert_eq!(pmm_stream_tpc_slot(1, 4, &masks_small, 3), None);
    assert_eq!(pmm_stream_tpc_slot(0, 4, &masks4, 0), None);
    assert_eq!(pmm_stream_tpc_slot(33, 4, &masks4, 0), None);

    // Profile 0 co-locates sm__cycles_active (0x17) in ev1 (0x24 = 0x0208_0001, 0x40 = 0x0017_1d1c).
    assert_eq!(
        pmm_metric_program_write(0x20_0800, 0, 0x3f5, 14),
        Some((0x20_0824, 0x0208_0001))
    );
    assert_eq!(
        pmm_metric_program_write(0x20_0800, 0, 0x3f5, 17),
        Some((0x20_0840, 0x0017_1d1c))
    );

    // Real silicon packet shapes: trigger (0x0e), GPC/SYS (0x06), and FBP (0x0a).
    let trig = decode_pma_packet(&[0x181cc21c, 0x0e00ff00, 0, 0, 1, 0, 0xb8ead440, 0x18f3de04]);
    assert_eq!(trig.kind, 1);
    assert_eq!(trig.seq, 1);
    assert_eq!(trig.timestamp_ns, 0x18f3de04_b8ead440);

    let mut acc = [0u32; 20];
    let mk_pkt = |hdr: u32, tag: u32, el: u32, e0: u32, e1: u32, e2: u32, e3: u32| {
        decode_pma_packet(&[el, (hdr << 24) | (tag << 8), e0, e1, e2, e3, 1, 0])
    };

    // Co-located SM0 carries elapsed, warps_active (ev0), and sm__cycles_active (ev1) atomically.
    let mut partial = [0u32; 20];
    let sm0_partial = mk_pkt(0x06, PMA_TAG_SM0, 18_000, 240, 10, 0, 0);
    assert!(pma_record_apply(&mut partial, &sm0_partial));
    assert_eq!(partial[0], 10);
    assert_eq!(partial[4], 18_000);
    assert_eq!(partial[6], 240);
    assert_eq!(
        eval_metric_with_peaks(3, &partial, 48, 100_000, 1, 10_000_000, 20_000_000),
        (24_000, 480)
    ); // exact 50% occupancy on 1 active TPC!

    // Feed all metric tags (including FBP hdr=0x0a) and verify all 20 words are populated!
    let sm0_a = mk_pkt(0x06, PMA_TAG_SM0, 18_000, 100, 200, 0, 0);
    let sm0_b = mk_pkt(0x06, PMA_TAG_SM0, 18_000, 250, 300, 0, 0); // second partition sums!
    assert!(pma_record_apply(&mut acc, &sm0_a));
    assert!(pma_record_apply(&mut acc, &sm0_b));
    assert_eq!(acc[0], 500);
    assert_eq!(acc[4], 36_000);
    assert_eq!(acc[6], 350);

    assert!(pma_record_apply(
        &mut acc,
        &mk_pkt(0x06, PMA_TAG_SM1, 0, 10, 20, 30, 40)
    ));
    assert!(pma_record_apply(
        &mut acc,
        &mk_pkt(0x06, PMA_TAG_SM_L1, 0, 70, 7, 0, 0)
    ));
    assert!(pma_record_apply(
        &mut acc,
        &mk_pkt(0x06, PMA_TAG_SM_TENSOR, 0, 1, 2, 3, 4)
    ));
    assert!(pma_record_apply(
        &mut acc,
        &mk_pkt(0x06, PMA_TAG_SM_ACTIVE, 0, 0, 0, 0, 0)
    ));
    assert!(pma_record_apply(
        &mut acc,
        &mk_pkt(0x06, PMA_TAG_SM_STALL_LSB, 0, 5, 5, 5, 5)
    ));
    assert!(pma_record_apply(
        &mut acc,
        &mk_pkt(0x06, PMA_TAG_SM_STALL_WAIT, 0, 6, 6, 6, 6)
    ));
    assert!(pma_record_apply(
        &mut acc,
        &mk_pkt(0x06, PMA_TAG_SM_STALL_BAR, 0, 7, 7, 7, 7)
    ));
    assert!(pma_record_apply(
        &mut acc,
        &mk_pkt(0x06, PMA_TAG_SM_STALL_SSB, 0, 8, 8, 8, 8)
    ));
    assert!(pma_record_apply(
        &mut acc,
        &mk_pkt(0x06, PMA_TAG_SM_STALL_MATH, 0, 9, 9, 9, 9)
    ));
    // FBP packets arrive with header 0x0a on hardware!
    let fbp_dram = mk_pkt(0x0a, PMA_TAG_FBP, 0, 300, 400, 0, 0);
    assert_eq!(fbp_dram.kind, 2);
    assert_eq!(fbp_dram.tag, PMA_TAG_FBP);
    assert!(pma_record_apply(&mut acc, &fbp_dram));
    assert!(pma_record_apply(
        &mut acc,
        &mk_pkt(0x0a, PMA_TAG_FBP_LTS, 0, 800, 71, 72, 73)
    ));
    assert!(pma_record_apply(
        &mut acc,
        &mk_pkt(0x0a, PMA_TAG_FBP_LTS_HIT, 0, 150, 81, 82, 83)
    ));
    assert!(pma_record_apply(
        &mut acc,
        &mk_pkt(0x06, PMA_TAG_SYS, 0, 130, 140, 110, 120)
    ));

    assert_eq!(acc[0], 500); // sm__cycles_active
    assert_eq!(acc[1], 10); // sm__pipe_tensor_cycles_active
    assert_eq!(acc[2], 800); // lts__t_sectors
    assert_eq!(acc[3], 700); // dram__bytes == read + write
    assert_eq!(acc[4], 36_000); // sm__cycles_elapsed
    assert_eq!(acc[5], 100); // sm__inst_issued
    assert_eq!(acc[6], 350); // sm__warps_active (multi-partition sum!)
    assert_eq!(acc[7], 77); // l1tex__t_sectors (previously zero!)
    assert_eq!(acc[8], 150);
    assert_eq!(acc[9], 300); // dram__bytes_read
    assert_eq!(acc[10], 400); // dram__bytes_write
    assert_eq!(acc[11], 110); // nvlrx__bytes
    assert_eq!(acc[12], 120); // nvltx__bytes
    assert_eq!(acc[13], 130); // pcie__read_bytes
    assert_eq!(acc[14], 140); // pcie__write_bytes (previously zero!)
    assert_eq!(acc[15], 20); // stalled_long_scoreboard
    assert_eq!(acc[16], 24); // stalled_wait
    assert_eq!(acc[17], 28); // stalled_barrier (previously zero!)
    assert_eq!(acc[18], 32); // stalled_short_scoreboard
    assert_eq!(acc[19], 36); // stalled_math_pipe_throttle
    assert!(acc.iter().all(|&w| w > 0));

    let unk = decode_pma_packet(&[0; 8]);
    assert_eq!(unk.kind, 0);
    assert!(!pma_record_apply(&mut acc, &unk));
}

#[test]
fn dom3_layout_calibration_and_decode() {
    use rupti::activity::intern_slot;
    use rupti::hw_stamp::{dom3_calibrate, dom3_decode_dims};
    // CUDA 13 / Hopper H20 layout: w5=(4,1), w6=(64,8), w7=(1,1) -> grid=(4,1,1), block=(64,8,1)
    let w5 = 4u64 | (1u64 << 32);
    let w6 = 64u64 | (8u64 << 32);
    let w7 = 1u64 | (1u64 << 32);
    assert_eq!(dom3_calibrate(w5, w6, w7, [4, 1, 1], [64, 8, 1]), 1);
    assert_eq!(dom3_decode_dims(1, w5, w6, w7), [4, 1, 1, 64, 8, 1]);
    assert_eq!(dom3_decode_dims(0, w5, w6, w7), [4, 1, 1, 64, 8, 1]);
    // Legacy layout: w5=(4,1), w6=(2,64), w7=(8,3) -> grid=(4,1,2), block=(64,8,3)
    let lw5 = 4u64 | (1u64 << 32);
    let lw6 = 2u64 | (64u64 << 32);
    let lw7 = 8u64 | (3u64 << 32);
    assert_eq!(dom3_calibrate(lw5, lw6, lw7, [4, 1, 2], [64, 8, 3]), 2);
    assert_eq!(dom3_decode_dims(2, lw5, lw6, lw7), [4, 1, 2, 64, 8, 3]);
    // Ambiguous symmetric launch (gz == bx == by == bz == 1) must return 0 (uncalibrated)
    let sw6 = 1u64 | (1u64 << 32);
    let sw7 = 1u64 | (1u64 << 32);
    assert_eq!(dom3_calibrate(w5, sw6, sw7, [4, 1, 1], [1, 1, 1]), 0);
    // 65536-slot NVTX intern probe stays in bounds with wraparound
    assert_eq!(intern_slot(65535, 1), 0);
    assert!(intern_slot(0xdead_beef, 12345) < 65536);
}

#[test]
fn nvtx_backward_shift_and_wave1_guards() {
    use rupti::activity::{
        capture, capture_should_remove_stream, nvtx_marker_detail, nvtx_should_shift,
    };
    use rupti::hw_stamp::qmd_disarm_can_clear;

    // #43: NVTX detail depends strictly on callback ID, never on text pointer.
    assert_eq!(nvtx_marker_detail(1), 1);
    assert_eq!(nvtx_marker_detail(4), 2);
    assert_eq!(nvtx_marker_detail(8), 2);
    assert_eq!(nvtx_marker_detail(7), 4);
    assert_eq!(nvtx_marker_detail(11), 4);

    // #47: etbl_stream_arg_slot matches LP64 CUDA 12/13 parameter structs with zero OOB slots.
    {
        use rupti::activity::etbl_stream_arg_slot;
        assert_eq!(etbl_stream_arg_slot(6, 62), 2); // cuMemcpyDtoHAsync (24 B)
        assert_eq!(etbl_stream_arg_slot(6, 64), 2); // cuMemcpyDtoDAsync (24 B)
        assert_eq!(etbl_stream_arg_slot(6, 60), 3); // cuMemcpyHtoDAsync (32 B)
        assert_eq!(etbl_stream_arg_slot(6, 67), 3); // cuMemcpyAtoHAsync (32 B)
        assert_eq!(etbl_stream_arg_slot(6, 66), 4); // cuMemcpyHtoAAsync (40 B)
        assert_eq!(etbl_stream_arg_slot(6, 776), 8); // cuMemcpyBatchAsync v1 (72 B)
        assert_eq!(etbl_stream_arg_slot(6, 777), 8);
        assert_eq!(etbl_stream_arg_slot(6, 796), 7); // cuMemcpyBatchAsync_v2 (64 B)
        assert_eq!(etbl_stream_arg_slot(6, 797), 7);
        assert_eq!(etbl_stream_arg_slot(6, 778), 4); // cuMemcpy3DBatchAsync v1 (40 B)
        assert_eq!(etbl_stream_arg_slot(6, 779), 4);
        assert_eq!(etbl_stream_arg_slot(6, 798), 3); // cuMemcpy3DBatchAsync_v2 (32 B)
        assert_eq!(etbl_stream_arg_slot(6, 799), 3);
        assert_eq!(etbl_stream_arg_slot(6, 652), -2);
        assert_eq!(etbl_stream_arg_slot(7, 430), -2);
        assert_eq!(etbl_stream_arg_slot(7, 505), 6);
        assert_eq!(etbl_stream_arg_slot(0, 62), -1);
        for d in [0u32, 6, 7, 9] {
            for id in 0..1024u32 {
                let s = etbl_stream_arg_slot(d, id);
                assert!((-2..=8).contains(&s));
                if d != 6 && d != 7 {
                    assert_eq!(s, -1);
                }
            }
        }
    }

    // #44.2: capture_should_remove_stream matches capture(d, rc, false) < d exactly.
    for rc in [-1, 0, 1, 2, 900, 901, 902, 999] {
        let rm = capture_should_remove_stream(rc);
        assert_eq!(rm, capture(1, rc, false) < 1);
        assert_eq!(rm, capture(3, rc, false) < 3);
    }

    // #44.1: qmd_disarm_can_clear rejects concurrent seq bump or restore error.
    assert!(qmd_disarm_can_clear(true, 7, 7, 0));
    assert!(!qmd_disarm_can_clear(false, 7, 7, 0));
    assert!(!qmd_disarm_can_clear(true, 7, 8, 0));
    assert!(!qmd_disarm_can_clear(true, 7, 7, 1));

    // #41.4: Knuth Algorithm R backward-shift oracle (zero tombstones, exact membership).
    assert!(!nvtx_should_shift(0, 1, 0, 0));
    assert!(!nvtx_should_shift(0, 1, 0, 3));
    assert!(!nvtx_should_shift(5, 5, 2, 256));
    assert!(!nvtx_should_shift(255, 0, 0, 256));
    assert!(nvtx_should_shift(255, 0, 254, 256));

    const CAP: usize = 256;
    let hash_slot = |k: u64| -> usize {
        ((((k ^ (k >> 32)) as u32).wrapping_mul(2654435761)) >> 8) as usize & (CAP - 1)
    };
    let mut table = [0u64; CAP];
    let mut live = std::collections::HashSet::new();
    for round in 0..8u64 {
        for i in 1..=180u64 {
            let key = round * 1000 + i;
            let home = hash_slot(key);
            for step in 0..CAP {
                let idx = (home + step) & (CAP - 1);
                if table[idx] == 0 {
                    table[idx] = key;
                    live.insert(key);
                    break;
                }
            }
        }
        let keys: Vec<u64> = live.iter().copied().collect();
        for key in keys {
            let home = hash_slot(key);
            let mut pos = None;
            for step in 0..CAP {
                let idx = (home + step) & (CAP - 1);
                assert_ne!(table[idx], 0, "lost live key {key}");
                if table[idx] == key {
                    pos = Some(idx);
                    break;
                }
            }
            let mut hole = pos.unwrap();
            let mut cur = (hole + 1) & (CAP - 1);
            for _ in 1..CAP {
                if table[cur] == 0 {
                    break;
                }
                let chome = hash_slot(table[cur]);
                if nvtx_should_shift(hole as u32, cur as u32, chome as u32, CAP as u32) {
                    table[hole] = table[cur];
                    hole = cur;
                }
                cur = (cur + 1) & (CAP - 1);
            }
            table[hole] = 0;
            live.remove(&key);
        }
        assert!(
            table.iter().all(|&v| v == 0),
            "table must be 100% empty (zero tombstones)"
        );
    }
}

#[test]
fn buffer_ordering_sync_mem_and_retire_wait() {
    assert!(rupti::activity::buffer_is_ordered_kind(12));
    assert!(rupti::activity::buffer_is_ordered_kind(13));
    assert!(!rupti::activity::buffer_is_ordered_kind(10));
    assert!(!rupti::activity::buffer_is_ordered_kind(49));

    for pool in 0..=80usize {
        let p = pool.min(64);
        for &reserve_ordered in &[false, true] {
            for &ordered in &[false, true] {
                let cnt = rupti::activity::buffer_probe_count(pool, ordered, reserve_ordered);
                if p == 0 {
                    assert_eq!(cnt, 0);
                } else if ordered {
                    assert_eq!(cnt, 1);
                } else if reserve_ordered && p > 1 {
                    assert_eq!(cnt, p - 1);
                } else {
                    assert_eq!(cnt, p);
                }
                for step in 0..cnt {
                    for tid in [0usize, 1, 7, 63, 64, 9999] {
                        for &pt in &[false, true] {
                            let slot = rupti::activity::buffer_probe_slot(
                                pool,
                                step,
                                tid,
                                pt,
                                ordered,
                                reserve_ordered,
                            );
                            assert!(slot < p);
                            if ordered {
                                assert_eq!(slot, 0);
                            } else if reserve_ordered && p > 1 {
                                assert!(slot >= 1 && slot < p);
                            }
                        }
                    }
                }
            }
        }
    }

    assert_eq!(rupti::activity::sync_mem_op_kind(1, 29), 0x3b);
    assert_eq!(rupti::activity::sync_mem_op_kind(1, 31), 0x4b);
    assert_eq!(rupti::activity::sync_mem_op_kind(1, 33), 0x33);
    assert_eq!(rupti::activity::sync_mem_op_kind(1, 244), 0x5b);
    assert_eq!(rupti::activity::sync_mem_op_kind(2, 21), 0x5b);
    assert_eq!(rupti::activity::sync_mem_op_kind(2, 23), 0x6c);
    assert_eq!(rupti::activity::sync_mem_op_kind(2, 24), 0x14);
    assert_eq!(rupti::activity::sync_mem_op_kind(2, 140), 0x7b);
    assert_eq!(rupti::activity::sync_mem_op_kind(3, 29), 0);
    assert_eq!(rupti::activity::sync_mem_op_kind(1, 9999), 0);

    assert_eq!(rupti::activity::alloc_extent_bytes(256, 16, 1, 1), 4096);
    assert_eq!(
        rupti::activity::alloc_extent_bytes(u64::MAX, 2, 1, 1),
        u64::MAX
    );
    assert_eq!(rupti::activity::alloc_extent_bytes(0, 16, 4, 4), 0);
    assert_eq!(rupti::activity::channel_elem_bytes(32, 32, 0, 0), 8);
    assert_eq!(rupti::activity::channel_elem_bytes(8, 8, 8, 8), 4);
    assert_eq!(rupti::activity::channel_elem_bytes(-5, 0, 0, 0), 0);
    assert_eq!(rupti::activity::channel_elem_bytes(1, 0, 0, 0), 1);

    assert_eq!(rupti::hw_stamp::retire_wait_action(0, 0, 100), 0);
    assert_eq!(rupti::hw_stamp::retire_wait_action(0, 200, 100), 0);
    assert_eq!(rupti::hw_stamp::retire_wait_action(1, 50, 100), 1);
    assert_eq!(rupti::hw_stamp::retire_wait_action(1, 100, 100), 2);
    assert_eq!(rupti::hw_stamp::retire_wait_action(3, 999, 100), 2);
}

#[test]
fn issue_55_hopper_cupti_parity() {
    use rupti::activity::{
        apply_kernel_extra, apply_mem_extra, copy_detail_mem, encode, kernel_local_memory_total,
        resolve_stream_id, runtime_memcpy_dir, sanitize_shared_memory_config,
        sm_shared_memory_executed, KernelExtra, KernelResources, Work,
    };

    // 1. Runtime memcpy direction & pinned/pageable/device/managed memory kinds
    assert_eq!(runtime_memcpy_dir(0, 0, 0), 9); // H2H
    assert_eq!(runtime_memcpy_dir(1, 0, 0), 1); // H2D
    assert_eq!(runtime_memcpy_dir(2, 0, 0), 2); // D2H
    assert_eq!(runtime_memcpy_dir(3, 0, 0), 8); // D2D -> DTOD (NEVER 3/HTOA!)
    assert_eq!(runtime_memcpy_dir(4, 2, 3), 1); // Default pinned->dev => HTOD
    assert_eq!(runtime_memcpy_dir(4, 3, 1), 2); // Default dev->pageable => DTOH
    assert_eq!(runtime_memcpy_dir(4, 3, 3), 8); // Default dev->dev => DTOD
    assert_eq!(runtime_memcpy_dir(4, 5, 3), 8); // Default managed->dev => DTOD
    assert_eq!(runtime_memcpy_dir(4, 1, 2), 9); // Default pageable->pinned => HTOH
    assert_eq!(copy_detail_mem(8, 0, 0), 0x0103_0308);
    assert_eq!(copy_detail_mem(1, 2, 3), 0x0103_0201); // HTOD pinned->device
    assert_eq!(copy_detail_mem(2, 3, 1), 0x0101_0302); // DTOH device->pageable
    assert_eq!(copy_detail_mem(1, 5, 3), 0x0103_0501); // HTOD managed->device

    // 2. CUsharedconfig sanitization
    assert_eq!(sanitize_shared_memory_config(0), 0);
    assert_eq!(sanitize_shared_memory_config(1), 1);
    assert_eq!(sanitize_shared_memory_config(2), 2);
    assert_eq!(sanitize_shared_memory_config(50), 0);
    assert_eq!(sanitize_shared_memory_config(100), 0);
    assert_eq!(sanitize_shared_memory_config(u32::MAX), 0);

    // 3. Hopper sm_90 & Blackwell sm_100/120 & Ampere sm_80/86 & Turing sm_75 SMEM carveouts
    assert_eq!(
        sm_shared_memory_executed(9, 0, 232_448, 0, 197_632, 0),
        200_704
    );
    assert_eq!(
        sm_shared_memory_executed(9, 0, 232_448, 0, 232_448, 100),
        233_472
    );
    assert_eq!(
        sm_shared_memory_executed(9, 0, 232_448, 4096, 128, 50),
        135_168
    );
    assert_eq!(
        sm_shared_memory_executed(10, 0, 232_448, 0, 232_448, 100),
        233_472
    );
    assert_eq!(
        sm_shared_memory_executed(8, 0, 166_912, 0, 160_000, 0),
        167_936
    );
    assert_eq!(
        sm_shared_memory_executed(12, 0, 101_376, 0, 90_000, 0),
        102_400
    );
    assert_eq!(
        sm_shared_memory_executed(7, 5, 65_536, 0, 40_000, 0),
        65_536
    );

    // 4. Unified default stream ID resolution
    let def_id = 0x8000_0042;
    let tid = 12345;
    let custom = 0x8000_0099;
    assert_eq!(
        resolve_stream_id(true, 0xdead, 0xdead, 0xdead, def_id, tid, custom),
        def_id
    );
    assert_eq!(
        resolve_stream_id(true, 0, 0xdead, 0xdead, def_id, tid, custom),
        def_id
    );
    assert_eq!(
        resolve_stream_id(true, 1, 0xdead, 0xdead, def_id, tid, custom),
        def_id
    );
    assert_eq!(
        resolve_stream_id(false, 0, 0xdead, 0xdead, def_id, tid, custom),
        def_id
    );
    assert_eq!(
        resolve_stream_id(false, 0, 0, 0, def_id, tid, custom),
        def_id
    );
    assert_eq!(
        resolve_stream_id(true, 2, 0xdead, 0xdead, def_id, tid, custom),
        tid
    );
    assert_eq!(
        resolve_stream_id(true, 0x7777, 0x7777, 0xdead, def_id, tid, custom),
        custom
    );

    // 5. localMemoryTotal_v2 & KernelExtra / MemExtra record words
    assert_eq!(
        kernel_local_memory_total(0, [1, 1, 1], [32, 1, 1], 1024, 132 * 2048),
        132 * 2048 * 1024
    );
    let mut w = Work {
        kind: 10,
        id: 1,
        device: 0,
        context: 2,
        stream: 3,
        detail: 0,
        bytes: 0,
        name: 0,
        grid: [1, 1, 1],
        block: [32, 1, 1],
        dynamic: 0,
        graph: 0,
        node: 0,
        event: 0,
        runtime: 1,
        sequence: 0,
    };
    w.set_kernel(&KernelResources {
        registers_per_thread: 32,
        shared_memory_config: 2,
        cache_config: 0,
        static_shared_memory: 0,
        local_memory_per_thread: 0,
        shared_memory_executed: 200_704,
        cluster: [4, 1, 1],
        padding: 0,
    });
    let ext = KernelExtra {
        channel_id: 3,
        channel_type: 1,
        max_potential_cluster_size: 8,
        max_active_clusters: 4,
        local_memory_total: 276_824_064,
        priority: -3,
        is_carveout_requested: 1,
        carveout_requested: 100,
        shmem_limit_config: 1,
        pad: 0,
    };
    let words = apply_kernel_extra(encode(&w, 10, 20, 0), &ext);
    assert_eq!(words[21] & 0xffff_ffff, 3);
    assert_eq!(words[21] >> 32, 1);
    assert_eq!(words[24], 276_824_064);
    assert_eq!(words[25] & 0xffff_ffff, 8);
    assert_eq!(words[25] >> 32, 4);
    assert_eq!(words[27] as u32 as i32, -3);
    let mwords = apply_mem_extra(encode(&w, 10, 20, 0), 99, 77, 5, 2);
    assert_eq!(mwords[8], 99);
    assert_eq!(mwords[9] & 0xffff_ffff, 77);
    assert_eq!(mwords[9] >> 32, 5);
    assert_eq!(mwords[10], 2);
}

#[test]
fn pr_b_verified_cupti_core() {
    use rupti::activity::{encode_work, pack_api_records, KernelExtra, Work};
    use rupti::correlation::Stack;
    use rupti::graph::{GraphCore, GraphOs, Replay, Slot as GraphSlot};
    use rupti::ring::Record;
    use rupti::timeline::{Slot, TimelineCore, TimelineOs, N, REANCHOR_NS};

    // 1. encode_work dispatches kernel extra vs memcpy/memset extra cleanly.
    let mut kw = Work {
        kind: 10,
        id: 7,
        device: 0,
        context: 1,
        stream: 5,
        detail: 0,
        bytes: 0,
        name: 0,
        grid: [1, 1, 1],
        block: [32, 1, 1],
        dynamic: 0,
        graph: 11,
        node: 22,
        event: 1,
        runtime: 1,
        sequence: 0,
    };
    let kext = KernelExtra {
        channel_id: 9,
        channel_type: 1,
        max_potential_cluster_size: 4,
        max_active_clusters: 2,
        local_memory_total: 4096,
        priority: -2,
        is_carveout_requested: 1,
        carveout_requested: 50,
        shmem_limit_config: 1,
        pad: 0,
    };
    let kwords = encode_work(&kw, 100, 200, 0, &kext);
    assert_eq!(kwords[21] & 0xffff_ffff, 9);
    assert_eq!(kwords[21] >> 32, 1);
    assert_eq!(kwords[24], 4096);
    assert_eq!(kwords[27] as u32 as i32, -2);

    kw.kind = 1;
    let mwords = encode_work(&kw, 100, 200, 0, &kext);
    assert_eq!(mwords[8], 22);
    assert_eq!(mwords[9] & 0xffff_ffff, 11);
    assert_eq!(mwords[9] >> 32, 5);
    assert_eq!(mwords[10], 1); // kind==1 && event==1 => COMPUTE

    kw.kind = 2;
    let mswords = encode_work(&kw, 100, 200, 0, &kext);
    assert_eq!(mswords[10], 1); // kind==2 => COMPUTE (matches official CUPTI Memset4)

    // 2. pack_api_records packs external correlation IDs + 5-word API payload.
    let api = [10u64, 20, 30, 40, 0x1234_5678];
    let mut stack = Stack::empty();
    let (buf0, bytes0, cnt0) = pack_api_records(&api, &stack);
    assert_eq!((bytes0, cnt0), (40, 1));
    assert_eq!(&buf0[..5], &api);

    assert_eq!(stack.push(1, 0xaa), 0);
    assert_eq!(stack.push(5, 0xbb), 0);
    let (buf2, bytes2, cnt2) = pack_api_records(&api, &stack);
    assert_eq!((bytes2, cnt2), ((6 + 5) * 8, 3));
    assert_eq!(buf2[0], 39u64 | (1u64 << 32));
    assert_eq!(buf2[1], 0xaa);
    assert_eq!(buf2[2], 0x1234_5678);
    assert_eq!(buf2[3], 39u64 | (5u64 << 32));
    assert_eq!(buf2[4], 0xbb);
    assert_eq!(&buf2[6..11], &api);

    // 3. TimelineCore state machine via mock TimelineOs.
    struct MockTl {
        next_ev: u64,
        now: u64,
        epoch_gen: u64,
        put_ok: bool,
        ready_rc: i32,
        dropped: Vec<u64>,
        emitted: Vec<(u64, u64)>,
        lost: usize,
    }
    impl TimelineOs for MockTl {
        fn make_event(&mut self) -> Option<u64> {
            self.next_ev += 1;
            Some(self.next_ev)
        }
        fn drop_event(&mut self, handle: u64) {
            self.dropped.push(handle);
        }
        fn put_event(&mut self, _handle: u64, _stream: u64) -> bool {
            self.put_ok
        }
        fn ready_event(&mut self, _handle: u64) -> i32 {
            self.ready_rc
        }
        fn elapsed_ns(&mut self, a: u64, b: u64) -> Option<u64> {
            (a != 0 && b != 0).then_some(500)
        }
        fn timestamp(&mut self) -> u64 {
            self.now
        }
        fn lost(&mut self) {
            self.lost += 1;
        }
        fn emit_work(&mut self, _w: &Work, start: u64, end: u64) {
            self.emitted.push((start, end));
        }
        fn chain_epoch(&self) -> u64 {
            self.epoch_gen
        }
    }

    let mut slots: Vec<Slot> = (0..N).map(|_| Slot::empty()).collect();
    let mut tl = TimelineCore::new();
    let mut os = MockTl {
        next_ev: 0,
        now: 10_000,
        epoch_gen: 0,
        put_ok: false,
        ready_rc: 0,
        dropped: Vec::new(),
        emitted: Vec::new(),
        lost: 0,
    };
    // Calibration rollback drops freshly created anchor on put_event failure.
    assert!(!tl.calibrate_ops(&mut os, 42, 7));
    assert_eq!(tl.anchor, 0);
    assert_eq!(os.dropped, vec![1]);

    os.put_ok = true;
    kw.kind = 10;
    assert!(tl.begin_ops(&mut os, &mut slots, 42, 7, kw));
    tl.finish_ops(&mut os, &mut slots, true);
    assert_eq!(tl.q.len, 1);
    tl.poll_ops(&mut os, &mut slots, true, false);
    assert_eq!(tl.q.len, 0);
    assert_eq!(os.emitted.len(), 1);
    assert!(os.emitted[0].0 <= os.emitted[0].1);

    // Stale reanchor advances epoch and clears chain when idle.
    os.now += REANCHOR_NS + 100;
    assert!(tl.calibrate_ops(&mut os, 42, 7));
    assert!(tl.epoch >= os.emitted[0].1);

    // Release drops anchor and all nonzero slot handles cleanly.
    tl.release_ops(&mut os, &mut slots);
    assert_eq!(tl.anchor, 0);
    assert_eq!(tl.context, 0);
    assert!(os.dropped.len() >= 4);

    // 4. GraphCore::plan_stamps_ops via mock GraphOs.
    struct MockGraph {
        kinds: [i32; 2],
        param_ok: bool,
    }
    impl GraphOs for MockGraph {
        fn pid(&self) -> u64 {
            1
        }
        fn now(&mut self) -> u64 {
            1
        }
        fn query_node_count(&mut self, _g: u64) -> Option<usize> {
            Some(2)
        }
        fn query_edge_count(&mut self, _g: u64) -> Option<usize> {
            Some(1)
        }
        fn fill_nodes(&mut self, _g: u64, nodes: &mut [u64; 32], n: usize) -> Option<usize> {
            nodes[0] = 100;
            nodes[1] = 200;
            Some(n)
        }
        fn fill_edges(
            &mut self,
            _g: u64,
            from: &mut [u64; 128],
            to: &mut [u64; 128],
            m: usize,
        ) -> Option<usize> {
            from[0] = 100;
            to[0] = 200;
            Some(m)
        }
        fn node_kind(&mut self, node: u64) -> Option<i32> {
            Some(if node == 100 {
                self.kinds[0]
            } else {
                self.kinds[1]
            })
        }
        fn node_params(&mut self, node: u64) -> Option<u64> {
            self.param_ok.then_some(node + 1)
        }
        fn event_create(&mut self) -> Option<u64> {
            None
        }
        fn event_destroy(&mut self, _ev: u64) -> i32 {
            0
        }
        fn event_record(&mut self, _ev: u64, _stream: u64) -> i32 {
            0
        }
        fn event_query(&mut self, _ev: u64) -> i32 {
            0
        }
        fn event_elapsed_ns(&mut self, _a: u64, _b: u64) -> Option<u64> {
            None
        }
        fn add_event_node(&mut self, _g: u64, _h: bool, _d: u64, _e: u64) -> Option<u64> {
            None
        }
        fn add_dep(&mut self, _g: u64, _f: u64, _t: u64) -> i32 {
            0
        }
        fn remove_node(&mut self, _node: u64) -> i32 {
            0
        }
        fn observe(&mut self, _r: Record) {}
        fn call_instantiate(&mut self) -> (i32, u64) {
            (0, 0)
        }
        fn call_launch(&mut self) -> i32 {
            0
        }
        fn call_destroy(&mut self) -> i32 {
            0
        }
    }
    let mut gc = GraphCore {
        state: Replay {
            owner: 0,
            exec: 0,
            pending: 0,
            lost: 0,
        },
        completion: 0,
        stream: 0,
        id: 0,
        epoch: 0,
        ptimer: 0,
        pending_time: 0,
        reference: 0,
        slots: [GraphSlot::default(); 32],
        nodes: [0; 32],
        from: [0; 128],
        to: [0; 128],
        plan: [0; 96],
        incoming: [0; 32],
    };
    let mut mg = MockGraph {
        kinds: [0, 0],
        param_ok: true,
    };
    assert_eq!(gc.plan_stamps_ops(&mut mg, 1, 1), None); // exceeds budget
    let total = gc
        .plan_stamps_ops(&mut mg, 1, 8)
        .expect("valid 2-kernel chain");
    assert_eq!(total, 3); // 1 root + 2 chained kernel ends
    assert_eq!(gc.slots[0].node, 100);
    assert_eq!(gc.slots[0].function, 101);
    assert_eq!(gc.slots[1].node, 200);
    assert_eq!(gc.slots[1].function, 201);
    mg.kinds[1] = 1;
    assert_eq!(gc.plan_stamps_ops(&mut mg, 1, 8), None); // non-kernel rejected
}

#[test]
fn pr_c_verified_cupti_ops() {
    use rupti::cupti_ops::*;

    assert_eq!(validate_scope_kind(true, false, 1, 8), 1);
    assert_eq!(validate_scope_kind(false, true, 1, 8), 1);
    assert_eq!(validate_scope_kind(false, false, 61, 8), 21);
    assert_eq!(validate_scope_kind(false, false, 1, 0), 21);
    assert_eq!(validate_scope_kind(false, false, 10, 224), 0);
    assert_eq!(apply_scope_mask(0b1010, 0b0100, 0b0010), 0b1100);
    assert_eq!(domain_mask_index(2), None);
    assert_eq!(domain_mask_index(3), Some(0));
    assert_eq!(domain_mask_index(5), Some(2));
    assert_eq!(domain_mask_index(6), None);
    assert!(domain_callback_active(1u64 << 13, 13));
    assert!(!domain_callback_active(u64::MAX, 64));
    assert_eq!(domain_update_bits(0), u64::MAX);
    assert_eq!(domain_update_bits(5), 1u64 << 5);
    assert_eq!(domain_update_bits(64), 0);

    assert_eq!(cbid_table_index(1, 0), Some((1, 0)));
    assert_eq!(cbid_table_index(1, 845), Some((1, 845)));
    assert_eq!(cbid_table_index(1, 846), None);
    assert_eq!(cbid_table_index(2, 558), Some((2, 558)));
    assert_eq!(cbid_table_index(2, 559), None);
    assert_eq!(chip_name_index(0), None);
    assert_eq!(chip_name_index(39), Some(39));
    assert_eq!(chip_name_index(40), None);
    assert_eq!(
        stream_id_route(false, false, 1, 0, false, false, 0, 77, 0),
        (0, 77)
    );
    assert_eq!(
        stream_id_route(false, false, 0, 2, false, false, 0, 88, 0),
        (0, 88)
    );
    assert_eq!(
        stream_id_route(false, false, 0, 0, false, true, 99, 0, 0),
        (0, 99)
    );
    for (stream, alias) in [(0, false), (1, false), (0x1000, true)] {
        assert_eq!(
            stream_id_route(false, false, 0, stream, alias, true, 0, 0, 42),
            (12, 0)
        );
    }
    assert_eq!(
        stream_id_route(false, false, 0, 0x1000, false, true, 99, 0, 0),
        (12, 0)
    );
    assert_eq!(
        stream_id_route(false, false, 0, 0x1000, false, true, 99, 0, 42),
        (0, 42)
    );
    assert_eq!(metadata_handle_status(false, false, false, 7), 0);
    assert_eq!(metadata_handle_status(false, false, false, 0), 12);
    assert_eq!(metadata_handle_status(false, true, false, 7), 1);

    assert_eq!(alloc_match_entry(true, 0, 0, 0, 0x1000, 1, 5), 1);
    assert_eq!(alloc_match_entry(false, 0x1000, 1, 5, 0x1000, 1, 5), 2);
    assert_eq!(alloc_match_entry(false, 0x1000, 2, 9, 0x1000, 2, 5), 2);
    assert_eq!(alloc_match_entry(false, 0, 0, 0, 0x1000, 1, 5), 3);
    assert_eq!(alloc_match_entry(false, 0, 1, 0, 0x1000, 1, 5), 0);
    assert_eq!(stream_work_detail(1, true), 2);
    assert_eq!(stream_work_detail(0, true), 1);
    assert_eq!(stream_work_detail(1, false), 0);
    assert_eq!(
        should_emit_memory_record((1u64 << 45) | (1u64 << 49), true, true),
        (true, false)
    );
    assert_eq!(
        should_emit_memory_record((1u64 << 45) | (1u64 << 49), false, true),
        (true, true)
    );
    assert_eq!(peer_copy_detail(0x0102_0304, false), 0x0002_0304);
    assert_eq!(peer_copy_detail(0x0102_0304, true), 0x0102_0304);

    assert_eq!(nvtx_live_tag(0), 2);
    assert_eq!(nvtx_live_tag(1), 2);
    assert_eq!(nvtx_live_tag(5), 10);
    assert_eq!(nvtx_start_gen(0), 1);
    assert_eq!(nvtx_start_gen(9), 9);

    let mut shard = [NvtxStartSlot::default(); NVTX_START_SHARD_CAP];
    nvtx_start_record_shard(&mut shard, 1, 1001);
    nvtx_start_record_shard(&mut shard, 1, 1002);
    assert!(nvtx_start_consume_shard(&mut shard, 1, 1001));
    assert!(!nvtx_start_consume_shard(&mut shard, 1, 1001));
    assert!(nvtx_start_consume_shard(&mut shard, 1, 1002));
    assert!(!nvtx_start_consume_shard(&mut shard, 1, 1002));

    let mut frames = [NvtxFrame::default(); NVTX_STACK_CAP];
    let (d1, k1, ov1) = nvtx_stack_push(&mut frames, 0, 0, 11);
    assert_eq!((d1, k1, ov1), (1, 11, false));
    let (d2, k2, ov2) = nvtx_stack_push(&mut frames, d1, 7, 22);
    assert_eq!((d2, k2, ov2), (2, 22, false));
    let (d3, popped_d0) = nvtx_stack_pop(&mut frames, d2, 0);
    assert_eq!((d3, popped_d0), (1, 11));
    let (d4, popped_d7) = nvtx_stack_pop(&mut frames, d3, 7);
    assert_eq!((d4, popped_d7), (0, 22));
    let (dov, kov, ov) = nvtx_stack_push(&mut frames, 64, 0, 99);
    assert_eq!((dov, kov, ov), (65, 0, true));
    assert_eq!(nvtx_stack_pop(&mut frames, 65, 0), (64, 0));

    assert!(nvtx_intern_fits(0, 10));
    assert!(!nvtx_intern_fits(NVTX_ARENA_BYTES, 0));
    assert_eq!(nvtx_reg_handle_index(0, 10), None);
    assert_eq!(nvtx_reg_handle_index(1, 10), Some(0));
    assert_eq!(nvtx_reg_handle_index(11, 10), None);
    assert_eq!(nvtx_narrow_ascii(b'A' as u32), b'A');
    assert_eq!(nvtx_narrow_ascii(0x1f), b'?');
    assert_eq!(nvtx_narrow_ascii(0x2603), b'?');
    assert_eq!(fnv1a_bytes(b"hello"), 0x4f9f_2cab);
}

#[test]
fn issue_59_shmem_limit_config_and_memset_channel() {
    use rupti::activity::{
        apply_kernel_extra, encode, encode_work, kernel_shmem_limit_config, KernelExtra, Work,
    };

    // <= 48 KiB default limit -> DEFAULT (0)
    assert_eq!(kernel_shmem_limit_config(0, 0, 49_152, 49_152), 0);
    assert_eq!(kernel_shmem_limit_config(1024, 48_128, 49_152, 0), 0);
    // > 48 KiB opt-in max dynamic -> OPTIN (1)
    assert_eq!(kernel_shmem_limit_config(0, 0, 65_536, 49_152), 1);
    assert_eq!(kernel_shmem_limit_config(0, 0, 197_632, 0), 1);
    // > 48 KiB static + dynamic total (even if max_dyn unknown/0) -> OPTIN (1)
    assert_eq!(kernel_shmem_limit_config(1024, 65_536, 0, 49_152), 1);
    assert_eq!(kernel_shmem_limit_config(u32::MAX, u32::MAX, 0, 49_152), 1);

    // apply_kernel_extra writes shmemLimitConfig at r[19] low 32 bits (offset 152)
    // without disturbing graphId in r[19] high 32 bits (offset 156).
    let w = Work {
        kind: 10,
        id: 1,
        device: 0,
        context: 1,
        stream: 2,
        detail: 0,
        bytes: 0,
        name: 0,
        grid: [1, 1, 1],
        block: [32, 1, 1],
        dynamic: 98_304,
        graph: 0xdead_beef,
        node: 42,
        event: 0,
        runtime: 1,
        sequence: 0,
    };
    let mut ext = KernelExtra {
        channel_id: 2,
        channel_type: 1,
        max_potential_cluster_size: 0,
        max_active_clusters: 0,
        local_memory_total: 0,
        priority: 0,
        is_carveout_requested: 0,
        carveout_requested: 0,
        shmem_limit_config: 1,
        pad: 0,
    };
    let words = apply_kernel_extra(encode(&w, 10, 20, 0), &ext);
    assert_eq!(words[19] & 0xffff_ffff, 1);
    assert_eq!(words[19] >> 32, 0xdead_beef);

    ext.shmem_limit_config = 0;
    let words0 = apply_kernel_extra(encode(&w, 10, 20, 0), &ext);
    assert_eq!(words0[19] & 0xffff_ffff, 0);
    assert_eq!(words0[19] >> 32, 0xdead_beef);

    // Memset4 (kind == 2) emits channelType == 1 (COMPUTE).
    let mut wm = w;
    wm.kind = 2;
    wm.event = 0;
    let ms = encode_work(&wm, 10, 20, 0, &ext);
    assert_eq!(ms[10], 1);
}

#[test]
fn counter_image_layouts() {
    use rupti::cupti_ops::*;
    for size in [PM_HEADER_SIZE_V1, PM_HEADER_SIZE] {
        for (signature, expected_size) in [
            (PLAN_SIGNATURE, PM_HEADER_SIZE_V1),
            (IMAGE_SIGNATURE_V2, PM_HEADER_SIZE),
        ] {
            assert_eq!(
                profiler_image_header_valid_for(size, signature, PM_ALL_METRICS, 1, 1),
                size == expected_size
            );
            assert!(!profiler_image_header_valid_for(size, signature, 0, 1, 1));
            assert!(!profiler_image_header_valid_for(
                size,
                signature,
                PM_ALL_METRICS + 1,
                1,
                1
            ));
            assert!(!profiler_image_header_valid_for(size, signature, 1, 2, 1));
        }
        for cap in (1..=65536).chain([65537, 100_000, 1_000_000, PM_COUNT_LIMIT]) {
            let bytes = size + cap * PM_SAMPLE_SIZE;
            assert_eq!(profiler_image_layout(bytes), Some((size, cap)));
            assert_eq!(
                profiler_image_capacity(bytes),
                (size == PM_HEADER_SIZE).then_some(cap)
            );
            assert_eq!(
                profiler_sample_offset_in(size, cap - 1),
                Some(bytes - PM_SAMPLE_SIZE)
            );
        }
        assert_eq!(profiler_image_layout(size), None);
        assert_eq!(
            profiler_image_layout(size + (PM_COUNT_LIMIT + 1) * PM_SAMPLE_SIZE),
            None
        );
        assert_eq!(profiler_sample_offset_in(size, PM_COUNT_LIMIT), None);
    }
    for invalid in [0, 15, 17, 31, 33, usize::MAX] {
        assert_eq!(
            profiler_image_layout(invalid.saturating_add(PM_SAMPLE_SIZE)),
            None
        );
        assert_eq!(profiler_sample_offset_in(invalid, 0), None);
    }
}

#[test]
fn pr_d_verified_profiler_ops() {
    use rupti::cupti_ops::{
        profiler_configure_check, profiler_data_size, profiler_deadline_catchup,
        profiler_decode_stop_reason, profiler_image_capacity, profiler_image_header_valid,
        profiler_pm_status, profiler_sample_deltas, profiler_sample_offset, profiler_valid_plan,
        IMAGE_SIGNATURE_V2, PLAN_SIGNATURE, PM_ALL_METRICS, PM_BASIC_METRICS, PM_COUNT_LIMIT,
        PM_HEADER_SIZE, PM_SAMPLE_SIZE,
    };

    assert!(profiler_valid_plan(PLAN_SIGNATURE, 1));
    assert!(profiler_valid_plan(PLAN_SIGNATURE, PM_ALL_METRICS));
    assert!(!profiler_valid_plan(PLAN_SIGNATURE, 0));
    assert!(!profiler_valid_plan(PLAN_SIGNATURE, PM_ALL_METRICS + 1));
    assert!(!profiler_valid_plan(0, 1));

    assert_eq!(profiler_image_capacity(0), None);
    assert_eq!(profiler_image_capacity(PM_HEADER_SIZE), None);
    assert_eq!(
        profiler_image_capacity(PM_HEADER_SIZE + PM_SAMPLE_SIZE - 1),
        None
    );
    assert_eq!(
        profiler_image_capacity(PM_HEADER_SIZE + PM_SAMPLE_SIZE),
        Some(1)
    );
    assert_eq!(
        profiler_image_capacity(PM_HEADER_SIZE + PM_COUNT_LIMIT * PM_SAMPLE_SIZE),
        Some(PM_COUNT_LIMIT)
    );
    assert_eq!(
        profiler_image_capacity(PM_HEADER_SIZE + (PM_COUNT_LIMIT + 1) * PM_SAMPLE_SIZE),
        None
    );

    assert!(profiler_image_header_valid(IMAGE_SIGNATURE_V2, 1, 0, 1));
    assert!(profiler_image_header_valid(IMAGE_SIGNATURE_V2, 1, 1, 1));
    assert!(!profiler_image_header_valid(IMAGE_SIGNATURE_V2, 1, 2, 1));
    assert!(!profiler_image_header_valid(PLAN_SIGNATURE, 1, 0, 1));
    assert!(!profiler_image_header_valid(0, 1, 0, 1));

    assert_eq!(profiler_data_size(0), None);
    assert_eq!(profiler_data_size(1), Some(PM_HEADER_SIZE + PM_SAMPLE_SIZE));
    assert_eq!(
        profiler_data_size(PM_COUNT_LIMIT as u32),
        Some(PM_HEADER_SIZE + PM_COUNT_LIMIT * PM_SAMPLE_SIZE)
    );
    assert_eq!(profiler_data_size(PM_COUNT_LIMIT as u32 + 1), None);

    assert_eq!(profiler_sample_offset(0), Some(PM_HEADER_SIZE));
    assert_eq!(
        profiler_sample_offset(PM_COUNT_LIMIT - 1),
        Some(PM_HEADER_SIZE + (PM_COUNT_LIMIT - 1) * PM_SAMPLE_SIZE)
    );
    assert_eq!(profiler_sample_offset(PM_COUNT_LIMIT), None);

    assert_eq!(profiler_pm_status(0), 0);
    assert_eq!(profiler_pm_status(-13), 35);
    assert_eq!(profiler_pm_status(-1), 35);
    assert_eq!(profiler_pm_status(0x1b), 35);
    assert_eq!(profiler_pm_status(0x6b), 35);
    assert_eq!(profiler_pm_status(-16), 13);
    assert_eq!(profiler_pm_status(-11), 13);
    assert_eq!(profiler_pm_status(-19), 27);

    assert_eq!(
        profiler_configure_check(
            true,
            false,
            100_000,
            4096,
            PLAN_SIGNATURE,
            1,
            0,
            PM_ALL_METRICS
        ),
        (1, 0)
    );
    assert_eq!(
        profiler_configure_check(
            false,
            false,
            100_000,
            4096,
            PLAN_SIGNATURE,
            PM_ALL_METRICS,
            0,
            PM_BASIC_METRICS
        ),
        (27, 0)
    );
    assert_eq!(
        profiler_configure_check(
            false,
            false,
            100_000,
            4096,
            PLAN_SIGNATURE,
            1,
            2,
            PM_ALL_METRICS
        ),
        (1, 0)
    );
    assert_eq!(
        profiler_configure_check(false, false, 50, 4096, PLAN_SIGNATURE, 1, 0, PM_ALL_METRICS),
        (1, 0)
    );
    assert_eq!(
        profiler_configure_check(
            false,
            false,
            100_000,
            50,
            PLAN_SIGNATURE,
            1,
            0,
            PM_ALL_METRICS
        ),
        (1, 0)
    );
    assert_eq!(
        profiler_configure_check(
            false,
            false,
            100_000,
            100 * PM_SAMPLE_SIZE,
            PLAN_SIGNATURE,
            1,
            0,
            PM_ALL_METRICS
        ),
        (0, 100)
    );
    assert_eq!(
        profiler_configure_check(
            false,
            false,
            100_000,
            100_000 * PM_SAMPLE_SIZE,
            PLAN_SIGNATURE,
            1,
            0,
            PM_ALL_METRICS
        ),
        (0, 65_536)
    );
    assert_eq!(
        profiler_configure_check(false, false, 50, 1, PLAN_SIGNATURE, 1, 1, PM_ALL_METRICS),
        (1, 0)
    );
    assert_eq!(
        profiler_configure_check(
            false,
            false,
            50_000,
            4096,
            PLAN_SIGNATURE,
            1,
            1,
            PM_ALL_METRICS
        ),
        (0, 39)
    );

    assert_eq!(profiler_decode_stop_reason(5, 5), 1);
    assert_eq!(profiler_decode_stop_reason(4, 5), 2);

    let prev = [u32::MAX; 20];
    let cur = [9u32; 20];
    assert_eq!(profiler_sample_deltas(&prev, &cur), [10u32; 20]);

    assert_eq!(profiler_deadline_catchup(1000, 900, 100), 1000);
    assert_eq!(profiler_deadline_catchup(1000, 1250, 100), 1200);
    assert_eq!(profiler_deadline_catchup(1000, 1250, 0), 1000);

    // Hardware counter-slot mask decoupling and derived metric formulas (Issues #70, #72).
    use rupti::pma::{
        avg_rate_per_second, eval_metric_with_peaks, metric_slot_mask, rate_per_second,
    };
    assert_eq!(PM_ALL_METRICS, 0x000f_ffff);
    assert_eq!(PM_BASIC_METRICS, 0x1f);
    assert_eq!(rate_per_second(42, 0), (0, 1));
    assert_eq!(rate_per_second(20, 100_000), (20_000_000_000, 100_000));
    assert_eq!(
        rate_per_second(u32::MAX, 1).0,
        u32::MAX as u128 * 1_000_000_000
    );
    // A 32-byte-sector count scaled to bytes/s must not wrap at u32::MAX.
    assert_eq!(
        eval_metric_with_peaks(
            24,
            &[
                0,
                0,
                0,
                u32::MAX,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0
            ],
            48,
            1,
            2,
            10_000_000,
            20_000_000
        ),
        (u32::MAX as u128 * 32 * 1_000_000_000, 1)
    );
    assert_eq!(avg_rate_per_second(42, 0, 2), (0, 1));
    assert_eq!(
        avg_rate_per_second(20, 100_000, 0),
        (20_000_000_000, 100_000)
    );
    assert_eq!(
        avg_rate_per_second(20, 100_000, 1),
        (20_000_000_000, 100_000)
    );
    assert_eq!(
        avg_rate_per_second(20, 100_000, 2),
        (20_000_000_000, 200_000)
    );
    assert_eq!(
        avg_rate_per_second(20, u64::MAX, 2),
        (20_000_000_000, 2 * u128::from(u64::MAX))
    );
    assert_eq!(
        avg_rate_per_second(1, u64::MAX, 2),
        (1_000_000_000, 2 * u128::from(u64::MAX))
    );

    let d: [u32; 20] = [
        10, 5, 30, 18, 20, 40, 100, 50, 15, 10, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    ];
    assert_eq!(
        eval_metric_with_peaks(21, &d, 48, 100_000, 2, 10_000_000, 20_000_000),
        (1_000, 20)
    ); // sm__cycles_active 50%
    assert_eq!(
        eval_metric_with_peaks(22, &d, 48, 100_000, 2, 10_000_000, 20_000_000),
        (4_000, 80)
    ); // sm__issue_active 50%
    assert_eq!(
        eval_metric_with_peaks(23, &d, 48, 100_000, 0, 10_000_000, 20_000_000),
        (20_000_000_000, 100_000)
    ); // gpc clock (1 part default)
    assert_eq!(
        eval_metric_with_peaks(23, &d, 48, 100_000, 2, 10_000_000, 20_000_000),
        (20_000_000_000, 200_000)
    ); // gpc clock (2 SM0 parts -> 100 kHz)
       // d[3], d[9], d[10] are raw 32-byte sectors: byte rates scale by 32.
    assert_eq!(
        eval_metric_with_peaks(24, &d, 48, 100_000, 2, 10_000_000, 20_000_000),
        (576_000_000_000, 100_000)
    ); // dram bytes/s
    assert_eq!(
        eval_metric_with_peaks(25, &d, 48, 100_000, 2, 10_000_000, 20_000_000),
        (320_000_000_000, 100_000)
    ); // dram read B/s
    assert_eq!(
        eval_metric_with_peaks(26, &d, 48, 100_000, 2, 10_000_000, 20_000_000),
        (256_000_000_000, 100_000)
    ); // dram write B/s
    assert_eq!(
        eval_metric_with_peaks(27, &d, 48, 100_000, 2, 10_000_000, 20_000_000),
        (11_000_000_000, 100_000)
    ); // nvlrx B/s
    assert_eq!(
        eval_metric_with_peaks(28, &d, 48, 100_000, 2, 10_000_000, 20_000_000),
        (12_000_000_000, 100_000)
    ); // nvltx B/s
    assert_eq!(
        eval_metric_with_peaks(29, &d, 48, 100_000, 2, 10_000_000, 20_000_000),
        (13_000_000_000, 100_000)
    ); // pcie read B/s
    assert_eq!(
        eval_metric_with_peaks(30, &d, 48, 100_000, 2, 10_000_000, 20_000_000),
        (14_000_000_000, 100_000)
    ); // pcie write B/s

    // Non-interference: changing any counter slot outside metric_slot_mask(m) leaves eval_metric_with_peaks invariant.
    for m in 0..35u32 {
        let mask = metric_slot_mask(m);
        assert!(mask != 0 && (mask & !PM_ALL_METRICS) == 0);
        let mut alt = d;
        for (bit, slot) in alt.iter_mut().enumerate() {
            if (mask & (1u32 << bit)) == 0 {
                *slot = slot.wrapping_add(777);
            }
        }
        assert_eq!(
            eval_metric_with_peaks(m, &d, 48, 100_000, 2, 10_000_000, 20_000_000),
            eval_metric_with_peaks(m, &alt, 48, 100_000, 2, 10_000_000, 20_000_000),
            "metric {m} read a slot outside its mask {mask:#x}"
        );
    }
}

#[test]
fn pr_e1_verified_qmd_ops() {
    use rupti::hw_stamp::*;
    for v in [2u16, 0x202, 0x302, 3] {
        assert!(qmd_is_legacy(v));
        assert!(qmd_ver_supported(v));
        assert!(qmd_layout_offsets(v).is_some());
    }
    for v in [4u16, 0x104, 5] {
        assert!(!qmd_is_legacy(v));
        assert!(qmd_ver_supported(v));
        assert!(qmd_layout_offsets(v).is_some());
    }
    for v in [0u16, 1, 6, 0xffff] {
        assert!(!qmd_ver_supported(v));
        assert_eq!(qmd_layout_offsets(v), None);
    }
    assert_eq!(
        qmd_layout_offsets(3),
        Some([0x80, 0x30, 0x48, 0xc0, 0x70, 0])
    );
    assert_eq!(
        qmd_layout_offsets(2),
        Some([0x80, 0x30, 0x48, 0xc0, 0x68, 0x10])
    );
    assert_eq!(
        qmd_layout_offsets(4),
        Some([0xc0, 0x80, 0x90, 0x98, 0x60, 0x28])
    );
    assert_eq!(
        qmd_layout_offsets(5),
        Some([0xa8, 0x9c, 0x88, 0x80, 0x60, 0x24])
    );

    let (g, b) = qmd_clamp_dims([0, 70000, 0xffff_ffff], [0, 500, 100]);
    assert_eq!(g, [1, 65535, 65535]);
    assert_eq!(b, [1, 500, 2]);
    assert!(b[0] * b[1] * b[2] <= 1024 && b[2] <= 64);
    let (g2, b2) = qmd_clamp_dims([0xffff_ffff, 3, 4], [2048, 99, 99]);
    assert_eq!(g2, [0x7fff_ffff, 3, 4]);
    assert_eq!(b2, [1024, 1, 1]);

    let ring_bytes = 65536u64 * 16;
    assert!(!qmd_ring_va_valid(0, 0x1000, ring_bytes));
    assert!(!qmd_ring_va_valid(1, 0, ring_bytes));
    assert!(!qmd_ring_va_valid(1, 0x1008, ring_bytes));
    assert!(qmd_ring_va_valid(1, 1u64 << 45, ring_bytes));
    assert!(!qmd_ring_va_valid(4, 1u64 << 40, ring_bytes));
    assert!(qmd_ring_va_valid(4, (1u64 << 40) - ring_bytes, ring_bytes));
    assert!(!qmd_ring_va_valid(
        4,
        (1u64 << 40) - ring_bytes + 16,
        ring_bytes
    ));

    assert!(!qmd_tramp_va_valid(1, 0));
    assert!(!qmd_tramp_va_valid(1, 0x1008));
    assert!(qmd_tramp_va_valid(1, (1u64 << 57) - 16));
    assert!(!qmd_tramp_va_valid(1, 1u64 << 57));
    assert!(qmd_tramp_va_valid(4, (1u64 << 49) - 16));
    assert!(!qmd_tramp_va_valid(4, 1u64 << 49));

    for arch in 1..=6 {
        let (sm, flags, variant) = qmd_cubin_params(arch).unwrap();
        assert!(sm > 0 && flags > 0 && variant <= 3);
    }
    assert_eq!(qmd_cubin_params(0), None);
    assert_eq!(qmd_cubin_params(7), None);

    assert!(qmd_hash_slot(0x1234_5678_9000, 19, 4095) < 4096);
    assert_eq!(qmd_hash_slot(0x1234_5678_9000, 32, 4095), 0);
    assert!(qmd_orig_need_record(true, 0x1000, 0x2000));
    assert!(!qmd_orig_need_record(true, 0x2000, 0x2000));
    assert!(!qmd_orig_need_record(false, 0x1000, 0x2000));
}

#[test]
fn pr_e2a_verified_dyn_graph_ops() {
    use rupti::graph::*;
    assert!(dyn_bucket_start(0xdead_beef_cafe_babe) < 2 * MAX_GRAPH_NODES);
    assert_eq!(dyn_memcpy_dir(1, 2), 1);
    assert_eq!(dyn_memcpy_dir(2, 1), 2);
    assert_eq!(dyn_memcpy_dir(1, 1), 9);
    assert_eq!(dyn_memcpy_dir(2, 2), 8);

    assert_eq!(dyn_node_kind(0, false, false), 1);
    assert_eq!(dyn_node_kind(1, true, false), 2);
    assert_eq!(dyn_node_kind(1, false, true), 0);
    assert_eq!(dyn_node_kind(2, false, true), 3);
    assert_eq!(dyn_node_kind(4, false, false), 4);
    assert_eq!(dyn_node_kind(9, true, true), 0);

    assert!(dyn_kind_enabled(1, 0, 1 << 1));
    assert!(dyn_kind_enabled(1, 0, 1 << 22));
    assert!(!dyn_kind_enabled(1, 10, 1 << 10));
    assert!(dyn_kind_enabled(2, 0, 1 << 2));
    assert!(!dyn_kind_enabled(2, 10, 0));
    assert!(dyn_kind_enabled(10, 10, 0));
    assert!(!dyn_kind_enabled(10, 0, 1 << 1));

    assert_eq!(dyn_memcpy_bytes(64, 0, 0), 64);
    assert_eq!(dyn_memcpy_bytes(64, 4, 2), 512);
    assert_eq!(dyn_memcpy_bytes(u64::MAX, 2, 2), u64::MAX);
    assert_eq!(dyn_memset_bytes(4, 16, 0), 64);
    assert_eq!(dyn_memset_bytes(4, 16, 3), 192);
    assert_eq!(dyn_memset_bytes(u32::MAX, u64::MAX, 2), u64::MAX);

    assert_eq!(dyn_probe_offset(100, 110, 50), Some(55));
    assert_eq!(dyn_probe_offset(100, 99, 50), None);
    assert_eq!(dyn_probe_offset(100, 110, 0), None);
    assert_eq!(dyn_probe_offset(100, u64::MAX, 50), None);

    assert_eq!(dyn_resolve_timestamps(100, 120, 50), Some((150, 170)));
    assert_eq!(dyn_resolve_timestamps(120, 100, 50), Some((170, 170)));
    assert_eq!(dyn_resolve_timestamps(0, 100, 50), None);
    assert_eq!(dyn_resolve_timestamps(10, 20, -20), None);
    assert_eq!(
        dyn_resolve_timestamps(i64::MAX as u64, i64::MAX as u64, 10),
        None
    );

    assert_eq!(dyn_resolve_timestamps(100, 120, i64::MIN), None);

    assert!(!dyn_row_slots_valid(0));
    assert!(dyn_row_slots_valid(1));
    assert!(dyn_row_slots_valid((2 * MAX_GRAPH_NODES + 1) as u32));
    assert!(!dyn_row_slots_valid((2 * MAX_GRAPH_NODES + 2) as u32));
}

#[test]
fn pr_e2b_verified_graph_ops() {
    use rupti::graph::{
        bank_next, capacity, capture_bucket_start, format_graph_label, graph_child_range,
        graph_chunk_coords, graph_describe_kind, graph_storage_bytes, parse_budget_step,
        ptx_drain_split, ptx_is_linear_step, write_small_dec, CAPTURE_CAP, GRAPH_CAP,
        MAX_GRAPH_NODES,
    };

    assert_eq!(parse_budget_step(0, b'3'), Some(3));
    assert_eq!(parse_budget_step(3, b'2'), Some(32));
    assert_eq!(parse_budget_step(32, b'x'), None);
    assert_eq!(parse_budget_step(32, b'/'), None);
    assert_eq!(parse_budget_step(1638, b'5'), Some(MAX_GRAPH_NODES as u32));
    assert_eq!(parse_budget_step(16384, b'9'), Some(MAX_GRAPH_NODES as u32));

    assert_eq!(graph_storage_bytes(0, 96), None);
    assert_eq!(graph_storage_bytes(MAX_GRAPH_NODES + 1, 96), None);
    assert_eq!(graph_storage_bytes(32, 0), None);
    assert_eq!(graph_storage_bytes(32, 96), Some(32 * 112));
    assert_eq!(graph_storage_bytes(4096, 96), Some(4096 * 112));

    for h in [0u64, 1, 0xdeadbeef, u64::MAX, 0x123456789abcdef0] {
        assert!(capture_bucket_start(h) < CAPTURE_CAP);
    }

    assert_eq!(ptx_drain_split(256, 1), None);
    assert_eq!(ptx_drain_split(0, 0), None);
    assert_eq!(ptx_drain_split(0, 257), None);
    assert_eq!(ptx_drain_split(10, 5), Some((5, 0)));
    assert_eq!(ptx_drain_split(250, 10), Some((6, 4)));
    assert_eq!(ptx_drain_split(255, 256), Some((1, 255)));

    assert_eq!(capacity(0), GRAPH_CAP);
    assert_eq!(capacity(512), 512);
    assert_eq!(capacity(GRAPH_CAP + 1), GRAPH_CAP);
    assert_eq!(graph_chunk_coords(0), Some((0, 0)));
    assert_eq!(graph_chunk_coords(65), Some((1, 1)));
    assert_eq!(graph_chunk_coords(GRAPH_CAP - 1), Some((63, 63)));
    assert_eq!(graph_chunk_coords(GRAPH_CAP), None);

    assert_eq!(rupti::cupti_ops::scope_slot(255, 1), 0);
    assert_eq!(rupti::cupti_ops::scope_probe_action(0, 0x1000), 0);
    assert_eq!(rupti::cupti_ops::scope_probe_action(0x1000, 0x1000), 1);
    assert_eq!(rupti::cupti_ops::scope_probe_action(usize::MAX, 0x1000), 2);
    assert_eq!(rupti::cupti_ops::scope_probe_action(0x2000, 0x1000), 3);
    assert_eq!(
        rupti::cupti_ops::scope_probe_action(usize::MAX, usize::MAX),
        2
    );

    assert_eq!(
        rupti::hw_stamp::etbl_runtime_graph_update_to_driver(326),
        Some(538)
    );
    assert_eq!(
        rupti::hw_stamp::etbl_runtime_graph_update_to_driver(332),
        None
    );
    assert_eq!(
        rupti::hw_stamp::etbl_runtime_graph_update_to_driver(335),
        Some(696)
    );
    assert_eq!(
        rupti::hw_stamp::etbl_runtime_graph_update_to_driver(333),
        Some(563)
    );

    assert_eq!(
        rupti::hw_stamp::etbl_runtime_graph_update_to_driver(361),
        Some(586)
    );
    assert_eq!(
        rupti::hw_stamp::etbl_runtime_graph_update_to_driver(447),
        Some(714)
    );
    assert_eq!(
        rupti::hw_stamp::etbl_runtime_graph_update_to_driver(1),
        None
    );

    assert_eq!(bank_next(0, 1), None);
    assert_eq!(bank_next(0, 9), None);
    assert_eq!(bank_next(4, 4), None);
    assert_eq!(bank_next(0, 8), Some(1));
    assert_eq!(bank_next(7, 8), Some(0));

    assert!(ptx_is_linear_step(true, 0, 1, 0));
    assert!(ptx_is_linear_step(true, 5, 6, 5));
    assert!(!ptx_is_linear_step(false, 0, 1, 0));
    assert!(!ptx_is_linear_step(true, 0, 2, 0));

    assert_eq!(graph_describe_kind(0), 10);
    assert_eq!(graph_describe_kind(1), 1);
    assert_eq!(graph_describe_kind(2), 2);
    assert_eq!(graph_describe_kind(4), 0);
    assert_eq!(graph_describe_kind(-1), 0);

    let orig = [10u64, 20, 20, 20, 30];
    assert_eq!(graph_child_range(&orig, 5, 20), Some((1, 4)));
    assert_eq!(graph_child_range(&orig, 5, 99), None);
    assert_eq!(graph_child_range(&orig, 6, 20), None);

    let mut buf = [0u8; 80];
    assert_eq!(write_small_dec(0, &mut buf, 0), 1);
    assert_eq!(&buf[..1], b"0");
    assert_eq!(write_small_dec(4096, &mut buf, 0), 4);
    assert_eq!(&buf[..4], b"4096");
    assert_eq!(write_small_dec(16384, &mut buf, 0), 5);
    assert_eq!(&buf[..5], b"16384");
    let len = format_graph_label(120, 48, &mut buf);
    assert_eq!(&buf[..len], b"<graph:120_nodes,48_kernels>");
    assert_eq!(buf[len], 0);
    let len0 = format_graph_label(0, 0, &mut buf);
    assert_eq!(&buf[..len0], b"<graph:0_nodes,0_kernels>");
    assert_eq!(format_graph_label(MAX_GRAPH_NODES + 1, 0, &mut buf), 0);
    assert_eq!(buf[0], 0);
}

#[test]
fn etbl_helpers_match_specs() {
    use rupti::hw_stamp::{
        etbl_bit_pos, etbl_cbid_alias, etbl_is_graph_inst, etbl_is_graph_update, etbl_is_ptsz_api,
        etbl_is_runtime_memcpy, etbl_ring_next_state, etbl_update_v2_dispatch,
        etbl_want_fixed_mask,
    };

    assert_eq!(etbl_bit_pos(0, 1), None);
    assert_eq!(etbl_bit_pos(3, 1), None);
    assert_eq!(etbl_bit_pos(1, 1024), None);
    assert_eq!(etbl_bit_pos(1, 0), Some((0, 0, 1)));
    assert_eq!(etbl_bit_pos(2, 65), Some((1, 1, 2)));
    assert_eq!(etbl_bit_pos(2, 1023), Some((1, 15, 1u64 << 63)));

    assert_eq!(etbl_cbid_alias(2, 211), Some(505));
    assert_eq!(etbl_cbid_alias(2, 214), Some(506));
    assert_eq!(etbl_cbid_alias(1, 211), None);
    assert_eq!(etbl_cbid_alias(2, 215), None);

    for id in [31, 41, 215, 225] {
        assert!(etbl_is_runtime_memcpy(id));
    }
    assert!(!etbl_is_runtime_memcpy(42));

    for id in [513, 578, 643, 656, 657] {
        assert!(etbl_is_graph_inst(id));
    }
    assert!(!etbl_is_graph_inst(514));

    for id in [561, 696, 538, 692, 562, 563, 586, 714] {
        assert!(etbl_is_graph_update(id));
    }
    assert!(!etbl_is_graph_update(516));

    assert!(etbl_is_ptsz_api(7, 214));
    assert!(etbl_is_ptsz_api(7, 506));
    assert!(!etbl_is_ptsz_api(7, 211));
    assert!(etbl_is_ptsz_api(6, 418));
    assert!(etbl_is_ptsz_api(6, 442));
    assert!(etbl_is_ptsz_api(6, 799));
    assert!(!etbl_is_ptsz_api(6, 417));

    assert_eq!(
        etbl_want_fixed_mask(0, false, false, false, false, false),
        0
    );
    assert_eq!(
        etbl_want_fixed_mask(1 << 10, true, false, false, false, false),
        (1 << 0) | (1 << 1) | (1 << 2)
    );
    assert_eq!(
        etbl_want_fixed_mask(1 << 2, true, false, false, true, true),
        (1 << 0) | (1 << 4) | (1 << 5) | (1 << 6)
    );
    assert_eq!(
        etbl_want_fixed_mask(0, true, true, false, false, false),
        (1 << 0) | (1 << 2)
    );
    assert_eq!(etbl_want_fixed_mask(0, true, false, true, true, true), 0x7f);

    assert_eq!(etbl_update_v2_dispatch(0), Some((692, 16, false)));
    assert_eq!(etbl_update_v2_dispatch(1), Some((562, 32, false)));
    assert_eq!(etbl_update_v2_dispatch(2), Some((563, 16, false)));
    assert_eq!(etbl_update_v2_dispatch(4), Some((586, 16, true)));
    assert_eq!(etbl_update_v2_dispatch(3), None);
    assert_eq!(etbl_update_v2_dispatch(-1), None);

    assert_eq!(etbl_ring_next_state(true), 0);
    assert_eq!(etbl_ring_next_state(false), 3);
}

#[test]
fn shim_cupti_ops_helpers_match_specs() {
    use rupti::cupti_ops::*;

    assert_eq!(parse_env_u32(b"", 256, 0), Some(0));
    assert_eq!(parse_env_u32(b"256", 256, 0), Some(256));
    assert_eq!(parse_env_u32(b"2570", 256, 0), None);
    assert_eq!(parse_env_u32(b"12a", 256, 0), None);
    assert_eq!(parse_env_u32(b"4096", 0, 2048), Some(2048));
    assert_eq!(parse_env_u32(b"64", 0, 2048), Some(64));
    assert_eq!(parse_env_u32(b"64x", 0, 2048), None);

    assert_eq!(handle_hash(0), 0);
    assert_ne!(handle_hash(0x1234_5678), 0);

    assert_eq!(cupti_result_index(0), Some(0));
    assert_eq!(cupti_result_index(13), Some(13));
    assert_eq!(cupti_result_index(39), Some(9));
    assert_eq!(cupti_result_index(2), Some(10));
    assert_eq!(cupti_result_index(-1), None);

    assert_eq!(stream_lifecycle_kind(1, 124), 1);
    assert_eq!(stream_lifecycle_kind(1, 326), 2);
    assert_eq!(stream_lifecycle_kind(2, 202), 1);
    assert_eq!(stream_lifecycle_kind(2, 130), 2);
    assert_eq!(stream_lifecycle_kind(3, 124), 0);

    assert_eq!(async_alloc_flags(1, 598), 3);
    assert_eq!(async_alloc_flags(1, 599), 11);
    assert_eq!(async_alloc_flags(1, 600), 1);
    assert_eq!(async_alloc_flags(1, 612), 15);
    assert_eq!(async_alloc_flags(2, 373), 3);
    assert_eq!(async_alloc_flags(2, 376), 9);
    assert_eq!(async_alloc_flags(2, 392), 15);
    assert_eq!(async_alloc_flags(2, 372), 0);

    assert!(sync_transfer_id(1, 249));
    assert!(sync_transfer_id(1, 413));
    assert!(!sync_transfer_id(1, 252));
    assert!(sync_transfer_id(2, 215));
    assert!(!sync_transfer_id(2, 41));

    assert_eq!(launch_dims_kind(6, 652), 1);
    assert_eq!(launch_dims_kind(7, 431), 2);
    assert_eq!(launch_dims_kind(6, 478), 3);
    assert_eq!(launch_dims_kind(7, 506), 4);
    assert_eq!(launch_dims_kind(5, 652), 0);

    assert_eq!(driver_meta_action(322), 1);
    assert_eq!(driver_meta_action(680), 2);
    assert_eq!(driver_meta_action(517), 3);
    assert_eq!(driver_meta_action(545), 4);
    assert_eq!(driver_meta_action(386), 5);
    assert_eq!(driver_meta_action(757), 6);
    assert_eq!(driver_meta_action(1), 0);

    assert_eq!(ptr_mem_kind(0, 1, 0, 2), 5);
    assert_eq!(ptr_mem_kind(1, 0, 1, 0), 1);
    assert_eq!(ptr_mem_kind(1, 0, 3, 2), 0);
    assert_eq!(ptr_mem_kind(1, 0, 0, 1), 2);
    assert_eq!(ptr_mem_kind(1, 0, 0, 2), 3);
    assert_eq!(ptr_mem_kind(1, 0, 0, 3), 4);
    assert_eq!(ptr_mem_kind(1, 0, 0, 4), 5);
    assert_eq!(ptr_mem_kind(1, 0, 0, 9), 0);

    assert_eq!(cga_cache_key(0, 0, 0, 0, 0), 1);
    assert_ne!(cga_cache_key(0x1000, 1, 128, 4096, 2), 0);

    assert!(hook_suffix_valid(b""));
    assert!(hook_suffix_valid(b"_v2"));
    assert!(hook_suffix_valid(b"_v3"));
    assert!(hook_suffix_valid(b"_v4"));
    assert!(hook_suffix_valid(b"_ptsz"));
    assert!(hook_suffix_valid(b"_v2_ptsz"));
    assert!(!hook_suffix_valid(b"_v5"));
    assert!(!hook_suffix_valid(b"_v3_ptsz"));

    assert_eq!(sync_callback_event(3, 131), 1);
    assert_eq!(sync_callback_event(4, 165), 2);
    assert_eq!(sync_callback_event(2, 131), 0);
    assert_eq!(sync_callback_event(3, 999), 0);
}

#[test]
fn linux_device_numbers() {
    use rupti::counter_ops::{is_nvidia_minor_dev, linux_dev_major, linux_dev_minor};

    for major in [0u32, 1, 195, 256, 4095, 4096, 0x10c3, u32::MAX] {
        for minor in [0u32, 3, 255, 256, 0xabcdef, u32::MAX] {
            let (a, b) = (major as u64, minor as u64);
            let dev = ((a & 0xfffff000) << 32)
                | ((a & 0xfff) << 8)
                | ((b & 0xffffff00) << 12)
                | (b & 0xff);
            assert_eq!(linux_dev_major(dev), major);
            assert_eq!(linux_dev_minor(dev), minor);
            assert_eq!(is_nvidia_minor_dev(0o020660, dev, minor), major == 195);
            assert!(!is_nvidia_minor_dev(0o020660, dev, minor ^ 256));
            assert!(!is_nvidia_minor_dev(0o100660, dev, minor));
        }
    }
}

#[test]
fn issue_76_hopper_container_and_sibling_path() {
    use rupti::counter_ops::{
        client_create_ops, client_device_ops, client_drop_ops, client_subdevice_ops, CounterOs,
        GpuOs,
    };
    use rupti::cupti_ops::format_sibling_path;
    use rupti::pma::{pmm_domains, pmm_stream_unit, sm_base_for, ChipProfile, Variant};
    use rupti::profiler_ops::{MapState, RmIds};
    use rupti::rm_proto::{Batch, CardInfo, Cursor, Stream, Topology};

    // 1. Hopper GH100 max_tpc=9 pairwise disjointness across 7 GPCs x 9 TPCs x 2 SMs
    //    plus cross-consistency with pmm_domains and pmm_stream_unit.
    let mut addrs = Vec::new();
    for g in 0..7u32 {
        for t in 0..9u32 {
            for sm in 0..2u32 {
                let a = sm_base_for(Variant::Hopper, g, t, sm, 9, 9).unwrap();
                assert_eq!(a % 512, 0);
                assert!(a + 0x128 < 0x40_0000);
                addrs.push(a);
            }
        }
    }
    addrs.sort_unstable();
    for pair in addrs.windows(2) {
        assert!(
            pair[0] + 0x128 < pair[1],
            "Hopper SM overlap: {:#x} vs {:#x}",
            pair[0],
            pair[1]
        );
    }
    let hdom = pmm_domains(Variant::Hopper).unwrap();
    assert_eq!(
        hdom[0],
        sm_base_for(Variant::Hopper, 0, 0, 0, 9, 9).unwrap()
    );
    assert_eq!(
        hdom[1],
        sm_base_for(Variant::Hopper, 0, 0, 1, 9, 9).unwrap()
    );
    assert_eq!(
        pmm_stream_unit(Variant::Hopper, 0, 0, 0).unwrap().0,
        hdom[0]
    );
    assert_eq!(
        pmm_stream_unit(Variant::Hopper, 0, 0, 1).unwrap().0,
        hdom[1]
    );
    assert!(sm_base_for(Variant::Hopper, 0, 0, 0, 1, 10).is_none());
    assert_eq!(sm_base_for(Variant::Hopper, 0, 7, 0, 7, 9), Some(0x181800));

    // 2. Sibling library path formatter: NUL-terminated, overflow-safe, traversal-free.
    let mut out = [0xAAu8; 64];
    let n =
        format_sibling_path(b"/opt/rupti/lib/libcupti.so.13", b"librupti.so", &mut out).unwrap();
    assert_eq!(&out[..n], b"/opt/rupti/lib/librupti.so");
    assert_eq!(out[n], 0);
    assert!(format_sibling_path(b"libcupti.so.13", b"librupti.so", &mut out).is_none());
    assert!(format_sibling_path(b"/opt/libcupti.so", b"", &mut out).is_none());
    assert!(format_sibling_path(b"/opt/libcupti.so", b".", &mut out).is_none());
    assert!(format_sibling_path(b"/opt/libcupti.so", b"..", &mut out).is_none());
    assert!(format_sibling_path(b"/opt/libcupti.so", b"../librupti.so", &mut out).is_none());
    assert!(format_sibling_path(b"/a/b\0", b"librupti.so", &mut [0u8; 14]).is_none());
    let mut exact = [0x55u8; 15];
    let n2 = format_sibling_path(b"/a/libcupti.so", b"librupti.so", &mut exact).unwrap();
    assert_eq!(n2, 14);
    assert_eq!(&exact[..14], b"/a/librupti.so");
    assert_eq!(exact[14], 0);
    assert!(format_sibling_path(b"/a/libcupti.so", b"a\0b", &mut out).is_none());

    // 3. Fractional-GPU container ordinal resolution (PCI BDF with non-zero slots,
    //    legacy PCI errors, non-contiguous {1,6} & {2,3,4,5} mounts, -EACCES preservation).
    struct ContainerMock {
        legacy: bool,
        mounted: Vec<u32>,
        probe_rc: i32,
        pci_order: bool,
        denied: Vec<u32>,
        cuda_pci: Vec<(u32, u16, u16)>,
        rm_pci: Vec<(u32, u16, u16)>,
        pci_rc: i32,
        info_rc: i32,
        next_fd: i32,
        opened_fds: Vec<i32>,
        closed_fds: Vec<i32>,
        selected_instance: Option<u64>,
        alloc_rc: (i32, i32),
        handles: rm_handles::Handles,
    }
    impl ContainerMock {
        fn new(mounted: &[u32], denied: &[u32], cuda_pci: &[(u32, u16, u16)]) -> Self {
            Self {
                legacy: !cuda_pci.is_empty(),
                mounted: mounted.to_vec(),
                probe_rc: 0,
                pci_order: false,
                denied: denied.to_vec(),
                cuda_pci: cuda_pci.to_vec(),
                rm_pci: (0..8u16).map(|b| (0u32, 0x10 + b, 0u16)).collect(),
                pci_rc: 0,
                info_rc: 0,
                next_fd: 10,
                opened_fds: Vec::new(),
                closed_fds: Vec::new(),
                selected_instance: None,
                alloc_rc: (0, 0),
                handles: Default::default(),
            }
        }
    }
    impl GpuOs for ContainerMock {
        fn open_nvidiactl(&mut self) -> i32 {
            3
        }
        fn cuda_pci_bus_order(&mut self) -> bool {
            self.pci_order
        }
        fn nvidia_minor_exists(&mut self, path: &[u8; 15], minor: u32) -> i32 {
            assert_eq!(
                rupti::counter_ops::format_nvidia_path(minor).as_ref(),
                Some(path)
            );
            if self.probe_rc < 0 && minor == 0 {
                return self.probe_rc;
            }
            i32::from(self.mounted.contains(&minor) || self.denied.contains(&minor))
        }
        fn open_nvidia_minor(&mut self, path: &[u8; 15], minor: u32) -> i32 {
            assert!(!self.legacy);
            assert_eq!(
                rupti::counter_ops::format_nvidia_path(minor).as_ref(),
                Some(path)
            );
            if self.denied.contains(&minor) {
                return -13; // -EACCES
            }
            if self.mounted.contains(&minor) {
                let fd = self.next_fd;
                self.next_fd += 1;
                self.opened_fds.push(fd);
                fd
            } else {
                -2 // -ENOENT
            }
        }
        fn close_fd(&mut self, fd: i32) {
            self.closed_fds.push(fd);
        }
        fn rm_alloc_root(&mut self, _: i32, _: bool) -> (i32, u32) {
            (0, 1)
        }
        fn cuda_device_pci(&mut self, ordinal: u32) -> (i32, u32, u16, u16) {
            if let Some(&(d, b, s)) = self.cuda_pci.get(ordinal as usize) {
                (0, d, b, s)
            } else {
                (1, 0, 0, 0)
            }
        }
        fn rm_card_info(&mut self, _: i32) -> (i32, [CardInfo; 32]) {
            let mut cards = [CardInfo::default(); 32];
            if self.legacy {
                return (-25, cards);
            }
            for (i, &(domain, bus, slot)) in self.rm_pci.iter().enumerate() {
                let c = &mut cards[i];
                c.valid = 1;
                c.gpu_id = 0x100 + i as u32;
                c.minor_number = i as u32;
                c.pci_info.domain = domain;
                c.pci_info.bus = bus as u8;
                c.pci_info.slot = slot as u8;
            }
            (0, cards)
        }
        fn rm_gpu_ids(&mut self, _: RmIds) -> (i32, [u32; 32]) {
            assert!(!self.cuda_pci.is_empty());
            let mut ids = [u32::MAX; 32];
            for (i, slot) in ids.iter_mut().enumerate().take(8) {
                *slot = 0x100 + i as u32;
            }
            (0, ids)
        }
        fn rm_gpu_pci_info(&mut self, _: RmIds, gpu_id: u32) -> (i32, u32, u16, u16) {
            if self.pci_rc != 0 {
                return (self.pci_rc, 0, 0, 0);
            }
            let idx = (gpu_id - 0x100) as usize;
            let (d, b, s) = self.rm_pci[idx];
            (0, d, b, s)
        }
        fn rm_gpu_info(&mut self, _: RmIds, gpu_id: u32) -> (i32, [u32; 8]) {
            let inst = gpu_id - 0x100;
            let mut info = [0u32; 8];
            info[0] = gpu_id;
            info[2] = inst; // host instance
            info[3] = 0; // subdevice
            info[6] = 0; // gpuInstance
            (if inst == 0 { self.info_rc } else { 0 }, info)
        }
        fn rm_alloc_dev(&mut self, _: RmIds, object: u32, inst: u64) -> i32 {
            self.selected_instance = Some(inst);
            if self.alloc_rc.0 != 0 {
                return self.alloc_rc.0;
            }
            self.handles.alloc(object) as i32
        }
        fn rm_alloc_sub(&mut self, _: RmIds, _: u32, object: u32, _: u32) -> i32 {
            if self.alloc_rc.1 != 0 {
                return self.alloc_rc.1;
            }
            self.handles.alloc(object) as i32
        }
        fn rm_free(&mut self, id: RmIds) -> i32 {
            self.handles.free(id.client, id.parent, id.object);
            0
        }
    }

    impl CounterOs for ContainerMock {
        fn getpid(&self) -> i32 {
            1
        }
        fn getpagesize(&self) -> i32 {
            4096
        }
        fn rm_alloc_mem(&mut self, _: RmIds, _: u32, _: u32, _: u64, _: u64, _: u64) -> i32 {
            0
        }
        fn rm_topology(&mut self, _: RmIds) -> (i32, Topology) {
            (0, Topology::default())
        }
        fn pm_open(&mut self, _: RmIds) -> i32 {
            0
        }
        fn pm_start(&mut self, _: RmIds, _: &mut Stream) -> i32 {
            0
        }
        fn pm_stop(&mut self, _: RmIds, _: u32, _: &mut u8) -> i32 {
            0
        }
        fn set_stream_credits(&mut self, _: RmIds, _: u32, _: &Topology) -> i32 {
            0
        }
        fn pm_program(&mut self, _: RmIds, _: &ChipProfile, _: &Topology) -> (i32, [u32; 9], u32) {
            (0, [0; 9], u32::MAX)
        }
        fn pm_stream_enable(&mut self, _: RmIds, _: &ChipProfile, _: &Topology) -> i32 {
            0
        }
        fn pm_exec(&mut self, _: RmIds, _: &ChipProfile, _: &mut Batch) -> i32 {
            0
        }
        fn pm_update(&mut self, _: RmIds, _: &mut Cursor) -> i32 {
            0
        }
        fn rm_map(&mut self, _: RmIds, _: i32, _: &mut MapState) -> i32 {
            0
        }
        fn rm_unmap(&mut self, _: RmIds, _: &mut MapState) -> i32 {
            0
        }
        fn release_domains(
            &mut self,
            _: RmIds,
            _: Variant,
            _: &ChipProfile,
            _: (u32, u32, &[u32; 32]),
            _: u32,
        ) -> i32 {
            0
        }
        fn rm_sample_gpu(&mut self, _: i32, _: u32, _: u32) -> (i32, u64) {
            (0, 0)
        }
        fn acquire_fence(&mut self) {}
        fn read_pma_packet(&self, _: usize, _: u64) -> [u32; 8] {
            [0; 8]
        }
    }

    for failure in [(-5, 0), (0, -5)] {
        let mut os = ContainerMock::new(&[6], &[], &[]);
        let mut c = client_create_ops(&mut os).1.unwrap();
        os.alloc_rc = failure;
        let (rc, sub, matched) = client_subdevice_ops(&mut os, &mut c, 0);
        assert_eq!((rc, sub.is_none(), matched, c.gpu), (-5, true, false, -1));
        assert_eq!(os.opened_fds, [10]);
        assert_eq!(os.closed_fds, [10]);
        assert!(!os.handles.device && !os.handles.subdevice);

        os.alloc_rc = (0, 0);
        let (rc, sub, _) = client_subdevice_ops(&mut os, &mut c, 0);
        assert_eq!((rc, sub.is_some(), c.gpu), (0, true, 11));
        assert!(os.handles.device && os.handles.subdevice);
        let (rc, sub, matched) = client_subdevice_ops(&mut os, &mut c, 0);
        assert_eq!((rc, sub.is_none(), matched, c.gpu), (-16, true, false, 11));
        assert_eq!(os.opened_fds, [10, 11]);
        assert_eq!(os.closed_fds, [10]);
        assert_eq!(client_drop_ops(&mut os, &mut c), 0);
        assert_eq!(os.closed_fds, [10, 11, 3]);
    }
    for legacy in [false, true] {
        let mut os = ContainerMock::new(&[0, 1], &[], &[(0, 0x10, 0)]);
        os.legacy = legacy;
        os.rm_pci[7] = os.rm_pci[0];
        let mut c = client_create_ops(&mut os).1.unwrap();
        assert_eq!(client_device_ops(&mut os, &mut c, 0).0, -19);
        assert!(os.opened_fds.is_empty());
    }
    for rc in [-5, 1, 0x56] {
        let mut os = ContainerMock::new(&[0, 1], &[], &[(0, 0x10, 0)]);
        os.info_rc = rc;
        let mut c = client_create_ops(&mut os).1.unwrap();
        let (status, sub, matched) = client_subdevice_ops(&mut os, &mut c, 0);
        assert_eq!((status, sub.is_none(), matched), (rc, true, false));
        assert!(os.opened_fds.is_empty() && os.selected_instance.is_none());
    }
    for (legacy, mounted, rc) in [
        (true, &[6][..], -19),
        (false, &[6][..], 0),
        (false, &[6, 7][..], -19),
    ] {
        let mut os = ContainerMock::new(mounted, &[], &[]);
        os.legacy = legacy;
        let mut c = client_create_ops(&mut os).1.unwrap();
        let (status, sub, matched) = client_subdevice_ops(&mut os, &mut c, 0);
        assert_eq!((status, sub.is_some(), matched), (rc, rc == 0, false));
        assert_eq!(os.opened_fds.len(), usize::from(rc == 0));
    }
    for rc in [-13, -5, -4] {
        let mut os = ContainerMock::new(&[0, 1], &[], &[]);
        os.probe_rc = rc;
        let mut c = client_create_ops(&mut os).1.unwrap();
        assert_eq!(client_device_ops(&mut os, &mut c, 0).0, rc);
        assert!(os.opened_fds.is_empty() && os.selected_instance.is_none());
    }
    for rc in [0, -5, 0x56] {
        let mut os = ContainerMock::new(&[0, 1], &[], &[(0, 0x10, 0)]);
        os.pci_order = true;
        os.rm_pci.swap(0, 1);
        os.pci_rc = rc;
        let mut c = client_create_ops(&mut os).1.unwrap();
        assert_eq!(client_device_ops(&mut os, &mut c, 0).0, rc);
        assert!(os.opened_fds.is_empty());
        assert_eq!(os.selected_instance, (rc == 0).then_some(1));
    }

    // 3a. Tier 1 PCI BDF match with CUDA_VISIBLE_DEVICES reordering (ord 0 -> host GPU 7, ord 1 -> host GPU 6).
    let mut os = ContainerMock::new(&[6], &[], &[(0, 0x17, 0), (0, 0x16, 0)]);
    let mut c = client_create_ops(&mut os).1.unwrap();
    let (rc, top) = client_device_ops(&mut os, &mut c, 0);
    assert_eq!(rc, 0);
    assert!(top.is_some());
    assert_eq!(os.selected_instance, Some(7));
    assert_eq!(c.gpu, -1);
    assert_eq!(client_drop_ops(&mut os, &mut c), 0);
    assert_eq!(os.closed_fds, [3]);
    let mut c = client_create_ops(&mut os).1.unwrap();
    let (rc, sub, matched) = client_subdevice_ops(&mut os, &mut c, 1);
    assert_eq!((rc, sub.is_some(), matched, c.gpu), (0, true, true, -1));
    assert_eq!(os.selected_instance, Some(6));
    assert!(os.opened_fds.is_empty());
    assert_eq!(client_drop_ops(&mut os, &mut c), 0);
    assert_eq!(os.closed_fds, [3, 3]);

    // 3b. Tier 1 PCI BDF with shared bus & distinct non-zero 16-bit slots (KVM/VFIO passthrough VMs).
    let mut os = ContainerMock::new(&[0, 1], &[], &[(0, 0, 5), (0, 0, 4)]);
    os.rm_pci[0] = (0, 0, 4);
    os.rm_pci[1] = (0, 0, 5);
    let mut c = client_create_ops(&mut os).1.unwrap();
    assert_eq!(client_device_ops(&mut os, &mut c, 0).0, 0);
    assert_eq!(os.selected_instance, Some(1));
    assert_eq!(client_drop_ops(&mut os, &mut c), 0);
    let mut c = client_create_ops(&mut os).1.unwrap();
    assert_eq!(client_device_ops(&mut os, &mut c, 1).0, 0);
    assert_eq!(os.selected_instance, Some(0));

    // 3d. Tier 2 fractional container {6, 7} without CUDA loaded: ord 0 -> 6, ord 1 -> 7, ord 2 -> -19.
    let mut os = ContainerMock::new(&[6, 7], &[], &[]);
    os.pci_order = true;
    let mut c0 = client_create_ops(&mut os).1.unwrap();
    assert_eq!(client_device_ops(&mut os, &mut c0, 0).0, 0);
    assert_eq!(os.selected_instance, Some(6));
    assert_eq!(os.opened_fds.len() - os.closed_fds.len(), 1);

    let mut os = ContainerMock::new(&[6, 7], &[], &[]);
    os.pci_order = true;
    let mut c1 = client_create_ops(&mut os).1.unwrap();
    assert_eq!(client_device_ops(&mut os, &mut c1, 1).0, 0);
    assert_eq!(os.selected_instance, Some(7));
    assert_eq!(os.opened_fds.len(), 1);
    assert!(os.closed_fds.is_empty());

    let mut os = ContainerMock::new(&[6, 7], &[], &[]);
    os.pci_order = true;
    let mut c2 = client_create_ops(&mut os).1.unwrap();
    assert_eq!(client_device_ops(&mut os, &mut c2, 2).0, -19);
    assert_eq!(os.opened_fds.len(), os.closed_fds.len());

    // 3e. Tier 2 non-contiguous fractional container {1, 6}: injective ord 0 -> 1, ord 1 -> 6, ord 2 -> -19.
    for (ord, expected) in [(0u32, Some(1u64)), (1, Some(6)), (2, None)] {
        let mut os = ContainerMock::new(&[1, 6], &[], &[]);
        os.pci_order = true;
        let mut c = client_create_ops(&mut os).1.unwrap();
        let (rc, _) = client_device_ops(&mut os, &mut c, ord);
        if let Some(inst) = expected {
            assert_eq!(rc, 0);
            assert_eq!(os.selected_instance, Some(inst));
            assert_eq!(os.opened_fds.len() - os.closed_fds.len(), 1);
        } else {
            assert_eq!(rc, -19);
            assert_eq!(os.opened_fds.len(), os.closed_fds.len());
        }
    }

    // 3f. Tier 2 shifted fractional container {2, 3, 4, 5}: injective ord 0..3 -> 2..5.
    for ord in 0..4u32 {
        let mut os = ContainerMock::new(&[2, 3, 4, 5], &[], &[]);
        os.pci_order = true;
        let mut c = client_create_ops(&mut os).1.unwrap();
        assert_eq!(client_device_ops(&mut os, &mut c, ord).0, 0);
        assert_eq!(os.selected_instance, Some((ord + 2) as u64));
        assert_eq!(os.opened_fds.len() - os.closed_fds.len(), 1);
    }

    // 3g. Dense host with GPU 1 -EACCES: ord 0 -> 0, ord 1 -> -13 (never skips to GPU 2), ord 2 -> 2.
    let mut os = ContainerMock::new(&[0, 2], &[1], &[]);
    os.pci_order = true;
    let mut c = client_create_ops(&mut os).1.unwrap();
    assert_eq!(client_device_ops(&mut os, &mut c, 1).0, -13);
    assert_eq!(os.opened_fds.len(), os.closed_fds.len());
    let mut os = ContainerMock::new(&[0, 2], &[1], &[]);
    os.pci_order = true;
    let mut c = client_create_ops(&mut os).1.unwrap();
    assert_eq!(client_device_ops(&mut os, &mut c, 2).0, 0);
    assert_eq!(os.selected_instance, Some(2));
}

#[test]
fn pci_order_sorts_only_the_present_prefix() {
    use rupti::{counter_ops::sort_cards_by_pci, rm_proto::CardInfo};
    let mut cards = [CardInfo::default(); 32];
    for (i, card) in cards.iter_mut().enumerate() {
        let p = &mut card.pci_info;
        p.domain = if i & 8 != 0 { u32::MAX } else { 0 };
        p.bus = ((i >> 2) & 1) as u8;
        p.slot = ((i >> 1) & 1) as u8;
        p.function = (i & 1) as u8;
    }
    for n in 0..=32 {
        let mut indices = core::array::from_fn(|i| 31 - i);
        let mut expected = indices;
        expected[..n].sort_by_key(|&i| {
            let p = cards[i].pci_info;
            (p.domain, p.bus, p.slot, p.function)
        });
        sort_cards_by_pci(&cards, &mut indices, n);
        assert_eq!(indices, expected);
    }
}

#[test]
fn visibility_requires_distinct_numeric_prefixes() {
    use rupti::cupti_ops::parse_cuda_visible_ordinal as parse;
    for mask in ["0,0", "1,0,1", "0,1,0", "01, 1 ,0", "0,0,foo", "2,0"] {
        for ordinal in 0..3 {
            assert_eq!(parse(mask.as_bytes(), ordinal, 2), None);
        }
    }
    for mask in ["0,foo", "0,99", "0,,0", "0,1x,0", "0,4294967296", "0,1 0"] {
        assert_eq!(parse(mask.as_bytes(), 0, 2), Some(0));
        assert_eq!(parse(mask.as_bytes(), 1, 2), None);
    }
    assert_eq!(parse(b"0,1", 0, 2), Some(0));
    assert_eq!(parse(b"0,1", 1, 2), Some(1));
    assert_eq!(parse(b"64", 0, u32::MAX), None);
    for x in 0..64 {
        for y in 0..64 {
            let pair = format!("{x}, {y:02}");
            assert_eq!(parse(pair.as_bytes(), 0, 64), (x != y).then_some(x));
            assert_eq!(parse(pair.as_bytes(), 1, 64), (x != y).then_some(y));
            let mask = format!("{pair}, {x}");
            assert_eq!(parse(mask.as_bytes(), 0, 64), None);
            assert_eq!(parse(mask.as_bytes(), 1, 64), None);
            assert_eq!(parse(mask.as_bytes(), 2, 64), None);
        }
    }
}

#[test]
fn dram_clock_units() {
    use rupti::pma::{is_discrete_dram_device as discrete, peak_dram_bytes_per_sec, Variant::*};
    for integrated in [None, Some(0), Some(1), Some(2)] {
        assert_eq!(discrete(None, integrated), integrated == Some(0));
        for v in [
            Legacy, Volta, Turing, Ampere, Ga10x, Hopper, Ada, Gb202, Gb100,
        ] {
            assert_eq!(discrete(Some(v), integrated), integrated != Some(1));
        }
        // An RM width of 256 bits cannot make an LPDDR data rate a DDR clock.
        for v in [Ga10b, Gb20b] {
            let is_discrete = discrete(Some(v), integrated);
            assert!(!is_discrete);
            let width = if is_discrete { 256 } else { 0 };
            assert_eq!(peak_dram_bytes_per_sec(width, 8_533_000), 0);
        }
    }
}

#[test]
fn gb110_fractional_clock_wrap() {
    use rupti::counter_ops::lts_clock_khz;
    use rupti::pma::{
        eval_metric_with_peaks, peak_lts_sectors_per_sec, throughput_window_representable as fits,
        variant, Variant,
    };
    let gb110 = variant(0x1a0, 3).unwrap();
    assert!(matches!(gb110, Variant::Gb100));
    let cycles = 7_615_191;
    let dt = 4_000_000;
    let khz = lts_clock_khz(cycles, 1_000_000, 1_000_000 + dt);
    assert_eq!(khz, 1_903_798);
    assert!(fits(peak_lts_sectors_per_sec(gb110, 188, khz - 1), dt));
    let peak = peak_lts_sectors_per_sec(gb110, 188, khz);
    assert!(!fits(peak, dt));
    let mut delta = [0; 20];
    delta[2] = cycles.wrapping_mul(564);
    assert_eq!(delta[2], 428);
    assert_eq!(
        eval_metric_with_peaks(31, &delta, 64, dt, 1, 0, peak),
        (0, 1)
    );
    // Overflow in the peak itself also prevents certification of the window.
    assert!(!fits(peak_lts_sectors_per_sec(gb110, u32::MAX, khz), dt));
}

#[test]
fn memory_peak_reference_and_limits() {
    use rupti::counter_ops::lts_clock_khz;
    use rupti::pma::{
        eval_metric_with_peaks, peak_dram_bytes_per_sec as dram, peak_lts_sectors_per_sec as lts,
        throughput_pct_of_peak as pct, variant, Variant::*,
    };
    assert_eq!(lts_clock_khz(191_700, 1_000_000, 1_100_000), 1_917_000);
    for (cycles, prev, now) in [
        (0, 1, 2),
        (100, 0, 100),
        (100, 100, 100),
        (100, 100, 99),
        (u32::MAX, 1, 2),
    ] {
        assert_eq!(lts_clock_khz(cycles, prev, now), 0);
    }
    let bps = dram(7936, 3_996_000);
    assert_eq!(bps, 7_928_064_000_000);
    // GB300 (GB110) has 188 active slices, GB10 (GB20B) has 16.
    let sps = lts(Gb100, 188, 1_917_000);
    assert_eq!(sps, 1_081_188_000_000);
    assert_eq!(sps, 564 * 1_917_000_000);
    assert_eq!(lts(Gb20b, 16, 1_917_000), 32 * 1_917_000_000);
    let mut d = [0; 20];
    d[2] = 37_402_000;
    d[3] = 695_890_000;
    d[9] = 357_600_000;
    d[10] = d[3] - d[9];
    for id in 0..31 {
        assert_eq!(
            rupti::pma::eval_metric(id, &d, 64, 100_000, 2),
            eval_metric_with_peaks(id, &d, 64, 100_000, 2, bps, sps)
        );
    }
    // d[3]/d[9]/d[10] are sectors: at 32 bytes each these counts exceed
    // the sustained DRAM peak and clamp to 100%.
    for id in 32..=34 {
        assert_eq!(
            eval_metric_with_peaks(id, &d, 64, 100_000, 2, bps, sps),
            (100, 1)
        );
        assert_eq!(rupti::pma::eval_metric(id, &d, 64, 100_000, 2), (0, 1));
    }
    let mut sub = [0; 20];
    sub[3] = 10_000_000;
    let (n, q) = eval_metric_with_peaks(32, &sub, 64, 100_000, 2, bps, sps);
    assert!((n as f64 / q as f64 - 40.364).abs() < 0.01);
    for (v, rate) in [
        (Legacy, 0),
        (Volta, 1),
        (Turing, 1),
        (variant(0x170, 0).unwrap(), 3),
        (variant(0x170, 2).unwrap(), 1),
        (variant(0x170, 11).unwrap(), 2),
        (Ada, 2),
        (Hopper, 3),
        (Gb100, 3),
        (Gb202, 2),
        (Gb20b, 2),
    ] {
        assert_eq!(lts(v, 7, 123), 7 * 123_000 * rate);
        assert_eq!(lts(v, 0, 123), 0);
        assert_eq!(lts(v, 7, 0), 0);
        assert_eq!(lts(v, u32::MAX, u32::MAX), 0);
    }
    for (width, clk) in [(0, 1000), (7935, 1000), (7936, 0), (u32::MAX - 7, u32::MAX)] {
        assert_eq!(dram(width, clk), 0);
    }
    assert_eq!(pct(1, 0, 1), (0, 1));
    assert_eq!(pct(1, 1, 0), (0, 1));
    assert_eq!(pct(u64::MAX, 1, 1), (100, 1));
    assert_eq!(pct(1, 1, 1_000_000_000), (100, 1));
    for (count, peak, ns) in [
        (500_000_000_000_000, 10_000_000_000_000, 100_000_000_000),
        (u64::MAX - 1, u64::MAX, 1_000_000_000),
        (u64::MAX, u64::MAX, u64::MAX),
    ] {
        let (n, q) = pct(count, peak, ns);
        assert!(u128::from(n) < 100 * q);
        assert_eq!(
            n as u128,
            count as u128 * 100_000_000_000 * q / (peak as u128 * ns as u128)
        );
    }
}

#[test]
fn gb110_throughput_windows() {
    use rupti::pma::{
        eval_metric_with_peaks, lts_window_representable as lts_fits, throughput_pct_of_peak,
        throughput_window_representable as fits,
    };
    let (dram, lts) = (7_928_064_000_000u64, 1_081_188_000_000u64);
    let mut d = [0; 20];
    d[2] = 5_000_000_000u64 as u32;
    d[3] = 4_294_967_296u64 as u32;
    assert_eq!((d[2], d[3]), (705_032_704, 0));
    assert!(!lts_fits(lts, 10_000_000));
    assert!(!fits(dram, 1_000_000));
    assert_eq!(
        eval_metric_with_peaks(31, &d, 64, 10_000_000, 1, dram, lts),
        (0, 1)
    );
    let (n, q) = throughput_pct_of_peak(5_000_000_000, lts, 10_000_000);
    assert_eq!(n, (5_000_000_000u128 * 100 * q / 10_811_880_000) as u64);
    // Sector counts fit the 32x DRAM window even at 1 ms, so a zero
    // sector count evaluates to an exact zero percentage.
    for id in 32..=34 {
        assert_eq!(
            eval_metric_with_peaks(id, &d, 64, 1_000_000, 1, dram, lts),
            (0, 100_000_000)
        );
    }
    // A 102% tag burst wraps even though sustained throughput alone fits.
    assert!(fits(lts, 3_900_000));
    assert!(!lts_fits(lts, 3_900_000));
    let burst = lts as u128 * 3_900_000 * 102 / 100_000_000_000;
    d[2] = burst as u32;
    assert_eq!(d[2], 5_998_568);
    assert_eq!(
        eval_metric_with_peaks(31, &d, 64, 3_900_000, 1, dram, lts),
        (0, 1)
    );
    assert!(!lts_fits(u64::MAX, u64::MAX));
    assert!(!lts_fits(0, 0));
    assert!(lts_fits(u32::MAX as u64, 250_000_000));
    assert!(!lts_fits(u32::MAX as u64, 250_000_001));
    for (id, slot, peak, ns) in [
        (31, 2, lts, 100_000),
        (31, 2, lts, 900_000),
        (32, 3, dram, 500_000),
        (33, 9, dram, 500_000),
        (34, 10, dram, 500_000),
    ] {
        assert!(if id == 31 {
            lts_fits(peak, ns)
        } else {
            fits(peak, ns)
        });
        // DRAM slots are sector counts: half peak in sectors is 32x fewer.
        d[slot] = (peak * ns
            / (if id == 31 {
                2_000_000_000
            } else {
                64_000_000_000
            })) as u32;
        assert_eq!(
            eval_metric_with_peaks(id, &d, 64, ns, 1, dram, lts),
            (5_000_000_000, 100_000_000)
        );
    }
    assert!(fits(u32::MAX as u64, 1_000_000_000));
    assert!(!fits(u32::MAX as u64, 1_000_000_001));
    assert!(!fits(u64::MAX, u64::MAX));
}

#[test]
fn cupti_query_boundaries() {
    use rupti::cupti_ops::*;
    let codes = [
        0, 1, 3, 12, 18, 19, 21, 27, 35, 39, 2, 7, 10, 13, 15, 17, 46, 8,
    ];
    for rc in -1..=1000 {
        assert_eq!(cupti_result_index(rc), codes.iter().position(|&x| x == rc));
    }
    for domain in 0..=6 {
        for id in 0..=1025 {
            let valid = match domain {
                1 | 2 => (1..1024).contains(&id),
                3..=5 => (1..64).contains(&id),
                _ => false,
            };
            assert_eq!(callback_query_valid(domain, id), valid);
        }
    }
    for x in 0..=255 {
        let size = match x {
            0 | 2 => Some(size_of::<usize>()),
            5 | 9 | 15..=18 => Some(1),
            21 => Some(4),
            _ => None,
        };
        assert_eq!(activity_attr_size(x), size);
        assert_eq!(thread_id_type_valid(x), x < 2);
        assert_eq!(profiler_type_valid(x), matches!(x, 0 | 1));
        assert_eq!(activity_flag_valid(x as u8), x < 2);
    }
    for major in [i32::MIN, -1, 0, 5, 6, 8, 10, 12, i32::MAX] {
        for minor in [0, 1, 9, i32::MAX] {
            assert_eq!(compute_capability_supported(major, minor), major >= 6);
        }
    }
}

#[test]
fn cpol_watchbus_and_mux_fields() {
    use rupti::pma::{
        periodic_metric_slot_mask, pmm_metric_program_write_for, pmm_unit_mux_write, sm_mux,
        variant, Variant::*,
    };
    assert_eq!(periodic_metric_slot_mask(4), 1 << 1);
    assert_eq!(periodic_metric_slot_mask(5), (1 << 1) | (1 << 4));
    if let Some(dir) = std::env::var_os("RUPTI_CPOL_DIR") {
        cpol::check(std::path::Path::new(&dir));
    }
    for (_, arch, imp) in cpol::CHIPS {
        let v = variant(arch, imp).unwrap();
        let dc = matches!(v, Gb100 | Hopper);
        let high = if dc { 0x8000_0000 } else { 0 };
        let tensor = if matches!(v, Hopper | Ada) {
            0x80ff80
        } else {
            0x80fe80
        };
        for (profile, expected) in [
            0x808081, 0x808280, 0xb18080, tensor, 0x808086, 0x808680, 0x808a80, 0x808580, 0x808980,
        ]
        .into_iter()
        .enumerate()
        {
            assert_eq!(sm_mux(v, profile as u32), high | expected);
        }
        let word = |profile, tag, i| {
            pmm_metric_program_write_for(v, 0x180a00, profile, tag, i)
                .unwrap()
                .1
        };
        // API 130001, realtime SM_A, warps_active + cycles_active + cycles_elapsed.
        let sm0 = [
            (0x00, 0),
            (0x04, 0x0800_0000),
            (0x08, 0),
            (0x0c, 0),
            (0x20, 0x0c10_003f),
            (0x24, 0x0208_0001),
            (0x28, 0),
            (0x2c, 0),
            (0x40, 0x0017_1d1c),
            (0x44, 0xff00),
            (0x48, 0),
            (0x4c, 0),
            (0x50, 0x1b1a_1918),
            (0x54, 0),
            (0x58, 0),
            (0x5c, 0),
        ];
        for (i, pair) in sm0.into_iter().enumerate() {
            assert_eq!(
                pmm_metric_program_write_for(v, 0, 0, 0x3f5, 9 + i as u32),
                Some(pair)
            );
        }
        assert_eq!(word(4, 0x3f9, 21), 0x16);
        assert_eq!(
            word(1, 0x3f6, 21),
            match v {
                Ada => 0x7262_5242,
                Hopper | Gb100 => 0x7464_5444,
                _ => 0x8474_6454,
            }
        );
        assert_eq!(
            word(3, 0x3f8, 21),
            if dc || matches!(v, Ada) {
                0x6f5f_4f3f
            } else {
                0x7f6f_5f4f
            }
        );
        assert_eq!(
            (word(2, 0x3f7, 21), word(2, 0x3f7, 17)),
            if dc || matches!(v, Ada) {
                (0x7978_7776, 0x7d7c_7b7a)
            } else {
                (0x8988_8786, 0x9291_908a)
            }
        );
        assert_eq!(
            word(2, 0x3f7, 19),
            if dc || matches!(v, Ada) {
                0x7f7e
            } else {
                0x9493
            }
        );
        assert_eq!(
            [13, 14].map(|i| word(2, 0x3f7, i)),
            [0x0c10001f, 0x0c38001f]
        );
        for (profile, tag, first) in [
            (
                5,
                0x3fa,
                match v {
                    Hopper => 0x4342_4140,
                    Gb100 => 0x3e3d_3c3b,
                    _ => 0x4e4d_4c4b,
                },
            ),
            (6, 0x3fb, if dc { 0x4342_4140 } else { 0x5352_5150 }),
            (7, 0x3fc, if dc { 0x3938_3736 } else { 0x4948_4746 }),
            (5, 0x3fd, if dc { 0x3e3d_3c3b } else { 0x4e4d_4c4b }),
            (7, 0x3fe, if dc { 0x3938_3736 } else { 0x4948_4746 }),
        ] {
            let mut expected = [0; 4];
            for n in 0..if dc { 15 } else { 16 } {
                let k = if dc { 5 } else { 4 };
                let signal = (first & 255) + (n / k * 16 + n % k) as u32;
                expected[n / 4] |= signal << (n % 4 * 8);
            }
            assert_eq!([21, 17, 19, 23].map(|i| word(profile, tag, i)), expected);
            assert_eq!(
                [13, 14, 15, 16].map(|i| word(profile, tag, i)),
                if dc {
                    [0x0c10001f, 0x0c38001f, 0x0c60001f, 0]
                } else {
                    [0x0c10000f, 0x0c30000f, 0x0c50000f, 0x0c70000f]
                }
            );
        }
        assert_eq!(word(8, 0x54f, 21), 0x1716);
        assert_eq!(
            [21, 17].map(|i| word(9, 0x551, i)),
            if matches!(v, Ada) {
                [0x5958_5756, 0x17]
            } else {
                [0x1918_1716, 0x1c]
            }
        );
        assert_eq!(word(10, 0x552, 21), 0x1c);
        let sys = match v {
            Gb100 => 0x1617,
            Hopper => 0x3938,
            Ada => 0x1a34,
            Gb202 => 0x5958,
            _ => 0,
        };
        assert_eq!(word(11, 0x3f4, 21), sys);
        assert_eq!(word(11, 0x3f3, 21), sys & 0xffff);
        assert_eq!(word(11, 0x3f3, 11), 0);
        assert_eq!(word(11, 0x3f3, 12), 0);
        let (a, b) = match v {
            Hopper | Ada => ((0x17e350, 1, 0x7ff), (0x17e378, 0, 0x7e0)),
            Gb100 | Gb20b => ((0x1c6350, 0x21, 0x1fff), (0x1c6378, 0, 0xfe0)),
            _ => ((0x17e350, 0x21, 0x1fff), (0x17e378, 0, 0xfe0)),
        };
        assert_eq!(pmm_unit_mux_write(v, 1), None);
        assert_eq!(pmm_unit_mux_write(v, 2), Some(a));
        let dram = match v {
            Ada => (0x9a01e0, 0xe1, 0xff1),
            Hopper => (0x9a01e0, 0x5a1, 0xff1),
            Gb100 => (0x9a01e0, 0x561, 0x1ff1),
            _ => (0x9a01e0, 0x6c1, 0x1ff1),
        };
        if !matches!(v, Gb20b) {
            assert_eq!(pmm_unit_mux_write(v, 3), Some(dram));
        }
        let pcie = match v {
            Ada => Some((0x884f4, 0x800001cb, 0x800003ff)),
            Gb100 => Some((0xe6e0b4, 0x108, 0x17f)),
            Gb20b => None,
            _ => Some((0x879e0, 0x80000000, 0x80003fff)),
        };
        assert_eq!(pmm_unit_mux_write(v, 5), pcie);
        for i in 6..10 {
            assert_eq!(pmm_unit_mux_write(v, i), None);
        }
        assert_eq!(
            pmm_unit_mux_write(v, if matches!(v, Gb20b) { 3 } else { 4 }),
            if matches!(v, Ada) { None } else { Some(b) }
        );
    }
}

#[test]
fn stream_write_windows() {
    use rupti::{
        counter_ops::profile_for,
        pma::{valid, RegOp, Variant::*},
    };
    for v in [Hopper, Gb100, Gb202, Gb20b, Ada] {
        for offset in [
            0x2000000, 0x29284fc, 0x2928500, 0x2928504, 0x2928510, 0x2928514,
        ] {
            let op = RegOp {
                op: 1,
                offset,
                mask: 1,
                ..Default::default()
            };
            assert!(!valid(&profile_for(v, offset), &op));
        }
    }
}

#[test]
fn partition_tick_requires_exact_counts_and_representable_deltas() {
    use rupti::pma::*;
    let packet =
        |seq, tag, n| decode_pma_packet(&[100, 0x0600_0000u32 | (tag << 8), n, n, 0, 0, seq, 0]);
    let mask = 0x71;
    let mut tick = begin_tick(17, mask, 2);
    let mut totals = [0; 20];
    assert!(!accept_packet(
        &mut tick,
        &packet(16, PMA_TAG_SM0, 10),
        mask
    ));
    for tag in [PMA_TAG_SM1, PMA_TAG_SM0, PMA_TAG_SM0, PMA_TAG_SM1] {
        assert!(!complete_tick(&tick));
        assert!(accept_packet(&mut tick, &packet(17, tag, 10), mask));
        assert!(pma_record_apply(&mut totals, &packet(17, tag, 10)));
    }
    assert!(complete_tick(&tick));
    assert!(!accept_packet(&mut tick, &packet(17, PMA_TAG_SM1, 1), mask));
    assert_eq!((totals[0], totals[4], totals[5]), (20, 200, 40));
    assert_eq!(eval_formula(21, &totals, 64, 1000, 2, 0, 0), (2000, 200));
    assert_eq!(tick_sum(u32::MAX - 1, 1), Some(u32::MAX));
    assert_eq!(tick_sum(u32::MAX, 1), None);
    let mut overflow = begin_tick(1, 1, 2);
    assert!(accept_packet(
        &mut overflow,
        &packet(1, PMA_TAG_SM0, u32::MAX),
        1
    ));
    assert!(!accept_packet(&mut overflow, &packet(1, PMA_TAG_SM0, 1), 1));
    assert!(!accept_packet(
        &mut begin_tick(1, 32, 1),
        &packet(1, PMA_TAG_SM1, u32::MAX),
        32
    ));
    let fbp = packet(1, PMA_TAG_FBP, u32::MAX);
    for mask in [0, 8, 0x200, 0x400, 0x600, 0x608] {
        assert_eq!(
            accept_packet(&mut begin_tick(1, mask, 1), &fbp, mask),
            mask != 0 && mask & 8 == 0
        );
    }
    let mut diagnostic = begin_tick(1, 0, 1);
    assert!(accept_packet(
        &mut diagnostic,
        &packet(1, PMA_TAG_SM0, u32::MAX),
        0
    ));
    assert!(!accept_packet(
        &mut diagnostic,
        &packet(1, PMA_TAG_SM0, 1),
        0
    ));
    assert_eq!(requested_routes(u32::MAX, 0x83), 0);
    assert_eq!(requested_routes(u32::MAX, 0x71), 3);
    assert_eq!(requested_routes(u32::MAX, 0x82), 12);
    // Cross-bank pairs are conflict-free: required counter bits for
    // {slot 0, slot 3} (0x51|0x02) select slot bits 0x09, and for
    // {slot 2, slot 1} (0x80|0x20) select slot bits 0x06.
    assert_eq!(requested_routes(u32::MAX, 0x53), 0x09);
    assert_eq!(requested_routes(u32::MAX, 0xa0), 0x06);
    // Same-bank pairs are rejected: {slot 0, slot 2} and {slot 1, slot 3}.
    assert_eq!(requested_routes(u32::MAX, 0xd1), 0);
    assert_eq!(requested_routes(u32::MAX, 0x22), 0);
}

#[test]
fn metric_descriptors_cover_valid_slots_and_widen_pcie() {
    use rupti::pma::*;
    let mut selected = 0;
    for id in (0..=64).chain([u32::MAX]) {
        // Canonical IDs 0..=41 and 43..=57; ID 42 was deduplicated into
        // canonical ID 5 (tensor avg pct of peak sustained elapsed).
        let enabled = id <= 41 || (43..=57).contains(&id);
        assert_eq!(formula(id).is_some(), enabled);
        let bit = formula_bit(id);
        if enabled {
            assert_eq!(bit, 1u64 << id);
            assert_eq!(selected & bit, 0);
            selected |= bit;
            let slots = formula_slots(formula(id).unwrap());
            assert_eq!(slots == 0, id == 35);
            assert!(slots < 1 << 20);
            assert_ne!(eval_formula(id, &[u32::MAX; 20], 0, 0, 0, 0, 0).1, 0);
        } else {
            assert_eq!(bit, 0);
        }
    }
    assert_eq!(selected.count_ones(), 57);
    assert_eq!(formula(42), None);
    assert_eq!(formula(5), Some(Formula::Counter(5)));
    // Metric 5 is the canonical tensor avg: d[1] / (4 * d[4]).
    assert_eq!(
        eval_formula(
            5,
            &[0, 40, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            64,
            1000,
            2,
            0,
            0
        ),
        (100, 1)
    );
    assert_eq!(
        eval_formula(
            5,
            &[0, 20, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            64,
            1000,
            2,
            0,
            0
        ),
        (2_000, 40)
    );
    // WarpsAvgElapsed: d[6] / (d[4] * peak), not clamped by peak alone.
    let d1600: [u32; 20] = std::array::from_fn(|i| {
        if i == 4 {
            100
        } else if i == 6 {
            1600
        } else {
            0
        }
    });
    assert_eq!(
        eval_formula(44, &d1600, 64, 1000, 2, 0, 0),
        (1600 * 100, 6400)
    );
    let d0: [u32; 20] = std::array::from_fn(|i| if i == 6 { 1600 } else { 0 });
    assert_eq!(eval_formula(44, &d0, 64, 1000, 2, 0, 0), (0, 1));
    assert_eq!(formula(44), Some(Formula::WarpsAvgElapsed));
    assert_eq!(formula_slots(Formula::WarpsAvgElapsed), (1 << 4) | (1 << 6));
    assert_eq!(metric_slot_mask(44), (1 << 4) | (1 << 6));
    assert_eq!(metric_slot_mask(5), (1 << 1) | (1 << 4));
    assert_eq!(metric_slot_mask(42), 0);
    assert_eq!(formula(43), Some(Formula::Rate(1)));
    assert_eq!(formula(45), Some(Formula::Rate(6)));
    assert_eq!(formula(46), Some(Formula::Rate(4)));
    assert_eq!(formula(53), Some(Formula::Rate(3)));
    assert_eq!(formula(54), Some(Formula::Rate(9)));
    assert_eq!(formula(55), Some(Formula::Rate(10)));
    assert_eq!(formula(56), Some(Formula::TBytesRate(2)));
    assert_eq!(formula_slots(Formula::Rate(6)), 1 << 6);
    assert_eq!(formula_slots(Formula::Rate(4)), 1 << 4);
    assert_eq!(
        eval_formula(
            43,
            &[0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            64,
            2000,
            2,
            0,
            0
        ),
        (100_000_000_000, 2000)
    );
    assert_eq!(
        eval_formula(
            45,
            &[0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            64,
            2000,
            2,
            0,
            0
        ),
        (100_000_000_000, 2000)
    );
    assert_eq!(
        eval_formula(
            46,
            &[0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            64,
            2000,
            2,
            0,
            0
        ),
        (100_000_000_000, 2000)
    );
    assert_eq!(
        eval_formula(
            53,
            &[0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            64,
            2000,
            2,
            0,
            0
        ),
        (100_000_000_000, 2000)
    );
    assert_eq!(
        eval_formula(36, &[u32::MAX; 20], 0, 1, 0, 0, 0),
        (2 * u128::from(u32::MAX), 1)
    );
    assert_eq!(
        eval_formula(35, &[0; 20], 0, u64::MAX, 0, 0, 0),
        (u128::from(u64::MAX), 1)
    );
    // Sector-to-byte conversions at the u32::MAX boundary.
    assert_eq!(
        eval_formula(
            9,
            &[
                0,
                0,
                0,
                u32::MAX,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0
            ],
            0,
            1,
            0,
            0,
            0
        ),
        (u32::MAX as u128 * 32, 1)
    );
    assert_eq!(
        eval_formula(
            48,
            &[
                0,
                0,
                0,
                u32::MAX,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0
            ],
            0,
            1,
            0,
            0,
            0
        ),
        (u32::MAX as u128, 1)
    );
    assert_eq!(
        eval_formula(
            52,
            &[
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                u32::MAX,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0
            ],
            0,
            1,
            0,
            0,
            0
        ),
        (u32::MAX as u128 * 32, 1)
    );
    assert_eq!(
        eval_formula(
            57,
            &[
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                u32::MAX,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0
            ],
            0,
            1,
            0,
            0,
            0
        ),
        (u32::MAX as u128 * 32 * 1_000_000_000, 1)
    );
    assert_eq!(
        eval_formula(
            53,
            &[
                0,
                0,
                0,
                u32::MAX,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0
            ],
            0,
            1,
            0,
            0,
            0
        ),
        (u32::MAX as u128 * 1_000_000_000, 1)
    );
    assert_eq!(
        eval_formula(
            24,
            &[
                0,
                0,
                0,
                u32::MAX,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0
            ],
            0,
            1,
            0,
            0,
            0
        ),
        (u32::MAX as u128 * 32 * 1_000_000_000, 1)
    );
}

#[test]
fn verified_pc_sampling_core() {
    use rupti::pc::*;
    use rupti::pma::Variant;

    // 1. Period validation: 5..=31 only.
    for p in 0..=40u32 {
        assert_eq!(pc_sampling_period_valid(p), (5..=31).contains(&p));
    }

    // 2. Stall reason validation & bit mask construction.
    for r in 0..=20u32 {
        let valid = (1..=PC_STALL_REASON_COUNT as u32).contains(&r);
        assert_eq!(pc_stall_reason_valid(r), valid);
        assert_eq!(
            pc_stall_mask_bit(r),
            if valid { 1u32 << (r - 1) } else { 0 }
        );
    }
    assert_eq!(pc_build_stall_mask(&[]), None);
    assert_eq!(pc_build_stall_mask(&[0]), None);
    assert_eq!(pc_build_stall_mask(&[1, 13]), None);
    assert_eq!(
        pc_build_stall_mask(&[1, 4, 8, 4]),
        Some((1 << 0) | (1 << 3) | (1 << 7))
    );
    assert_eq!(
        pc_build_stall_mask(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]),
        Some(PC_STALL_ALL_MASK)
    );

    // 3. DMA buffer sizing (default, GB100 64 MiB default, min/max clamping, page alignment).
    assert_eq!(pc_dma_buffer_bytes(0, 4096, false), PC_HW_BUF_DEFAULT);
    assert_eq!(pc_dma_buffer_bytes(0, 4096, true), PC_HW_BUF_GB100_DEFAULT);
    assert_eq!(pc_dma_buffer_bytes(1, 4096, false), PC_HW_BUF_MIN);
    assert_eq!(pc_dma_buffer_bytes(u64::MAX, 4096, false), PC_HW_BUF_MAX);
    assert_eq!(
        pc_dma_buffer_bytes(PC_HW_BUF_MIN + 1, 65536, false) % 65536,
        0
    );
    assert!(pc_dma_buffer_bytes(PC_HW_BUF_MIN + 1, 65536, false) > PC_HW_BUF_MIN);
    assert_eq!(pc_dma_buffer_bytes(PC_HW_BUF_MIN, 0, false) % 4096, 0);
    // page == 0 short-circuits to the minimum, regardless of request.
    assert_eq!(pc_dma_buffer_bytes(0, 0, false), PC_HW_BUF_MIN);
    assert_eq!(pc_dma_buffer_bytes(u64::MAX, 0, true), PC_HW_BUF_MIN);
    // Oversize or non-dividing page requests stay within [MIN, MAX],
    // 32-byte aligned.
    for page in [1u64, 4096, 65536, 1 << 20, (1 << 20) + 1, u64::MAX] {
        for req in [
            0u64,
            1,
            PC_HW_BUF_MIN + 1,
            PC_HW_BUF_MAX - 1,
            PC_HW_BUF_MAX + 1,
            u64::MAX,
        ] {
            let v = pc_dma_buffer_bytes(req, page, false);
            assert!(
                (PC_HW_BUF_MIN..=PC_HW_BUF_MAX).contains(&v),
                "page={page} req={req} v={v}"
            );
            assert_eq!(v % 32, 0, "page={page} req={req} v={v}");
        }
    }

    // 4. Configuration attribute set/get validation.
    assert_eq!(pc_validate_attr_set(1, 12, false), 0);
    assert_eq!(pc_validate_attr_set(1, 4, false), 1);
    assert_eq!(pc_validate_attr_set(1, 32, false), 1);
    assert_eq!(pc_validate_attr_set(1, u64::from(u32::MAX) + 1, false), 1);
    assert_eq!(pc_validate_attr_set(2, 3, true), 0);
    assert_eq!(pc_validate_attr_set(2, 0, true), 1);
    assert_eq!(pc_validate_attr_set(2, 3, false), 1);
    assert_eq!(pc_validate_attr_set(3, PC_SCRATCH_MIN, false), 0);
    assert_eq!(pc_validate_attr_set(3, PC_SCRATCH_MIN - 1, false), 1);
    assert_eq!(pc_validate_attr_set(4, PC_HW_BUF_MIN, false), 0);
    assert_eq!(pc_validate_attr_set(4, PC_HW_BUF_MIN - 1, false), 1);
    assert_eq!(pc_validate_attr_set(4, PC_HW_BUF_MAX, false), 0);
    assert_eq!(pc_validate_attr_set(4, PC_HW_BUF_MAX + 1, false), 1);
    assert_eq!(pc_validate_attr_set(5, PC_MODE_CONTINUOUS as u64, false), 0);
    assert_eq!(pc_validate_attr_set(5, PC_MODE_SERIALIZED as u64, false), 0);
    assert_eq!(pc_validate_attr_set(5, 3, false), 1);
    assert_eq!(pc_validate_attr_set(6, 0, false), 0);
    assert_eq!(pc_validate_attr_set(6, 1, false), 0);
    assert_eq!(pc_validate_attr_set(6, 2, false), 1);
    assert_eq!(pc_validate_attr_set(7, PC_OUTPUT_PARSED as u64, false), 0);
    assert_eq!(pc_validate_attr_set(7, 2, false), 1);
    assert_eq!(pc_validate_attr_set(8, 0, true), 0);
    assert_eq!(pc_validate_attr_set(8, 0, false), 1);
    assert_eq!(pc_validate_attr_set(9, 0, false), 0);
    assert_eq!(pc_validate_attr_set(9, PC_SLEEP_MAX, false), 0);
    assert_eq!(pc_validate_attr_set(9, PC_SLEEP_MAX + 1, false), 1);
    assert_eq!(pc_validate_attr_set(0, 0, true), 1);
    assert_eq!(pc_validate_attr_set(10, 0, true), 1);

    for a in 0..=12u32 {
        let expect = match a {
            1 | 3 | 4 | 5 | 6 | 9 => 0,
            2 | 7 | 8 => 7,
            _ => 1,
        };
        assert_eq!(pc_validate_attr_get(a), expect);
    }

    // 5. Full lifecycle truth table.
    for enabled in [false, true] {
        for start_stop in [false, true] {
            for running in [false, true] {
                assert_eq!(
                    pc_lifecycle_op(0, enabled, start_stop, running),
                    if enabled { 7 } else { 0 }
                );
                for op in [1, 3, 6] {
                    assert_eq!(
                        pc_lifecycle_op(op, enabled, start_stop, running),
                        if enabled { 0 } else { 7 }
                    );
                }
                assert_eq!(
                    pc_lifecycle_op(2, enabled, start_stop, running),
                    if enabled && !(start_stop && running) {
                        0
                    } else {
                        7
                    }
                );
                assert_eq!(
                    pc_lifecycle_op(4, enabled, start_stop, running),
                    if enabled && start_stop && !running {
                        0
                    } else {
                        7
                    }
                );
                assert_eq!(
                    pc_lifecycle_op(5, enabled, start_stop, running),
                    if enabled && start_stop && running {
                        0
                    } else {
                        7
                    }
                );
                assert_eq!(pc_lifecycle_op(7, enabled, start_stop, running), 1);
            }
        }
    }

    // 6. Legacy activity period decoding.
    assert_eq!(pc_activity_period_exp(11, 1, 0), None);
    assert_eq!(pc_activity_period_exp(12, 1, 0), Some(5));
    assert_eq!(pc_activity_period_exp(12, 2, 0), Some(8));
    assert_eq!(pc_activity_period_exp(12, 3, 0), Some(12));
    assert_eq!(pc_activity_period_exp(12, 4, 0), Some(16));
    assert_eq!(pc_activity_period_exp(12, 5, 0), Some(20));
    assert_eq!(pc_activity_period_exp(12, 6, 0), None);
    assert_eq!(pc_activity_period_exp(16, 0, 14), Some(14));
    assert_eq!(pc_activity_period_exp(16, 3, 4), None);

    // 7. Pagination planner.
    assert_eq!(pc_drain_plan(10, 0, 4), (4, 6));
    assert_eq!(pc_drain_plan(10, 4, 4), (4, 2));
    assert_eq!(pc_drain_plan(10, 8, 4), (2, 0));
    assert_eq!(pc_drain_plan(10, 12, 4), (0, 0));
    assert_eq!(pc_drain_plan(10, 0, 0), (0, 10));

    // 8. Architecture register disarm offsets & Blackwell flag.
    for v in [
        Variant::Volta,
        Variant::Turing,
        Variant::Ampere,
        Variant::Ada,
        Variant::Hopper,
        Variant::Gb100,
        Variant::Gb202,
        Variant::Gb20b,
    ] {
        let expect_gr = match v {
            Variant::Hopper | Variant::Gb100 | Variant::Gb202 | Variant::Gb20b => 0x4243dc,
            _ => 0x419bdc,
        };
        let expect_bw = matches!(v, Variant::Gb100 | Variant::Gb202 | Variant::Gb20b);
        assert_eq!(pc_disarm_gr_offset(v), expect_gr);
        assert_eq!(pc_is_blackwell(v), expect_bw);
    }

    // 9. Errno -> CUptiResult mapping.
    assert_eq!(pc_status_from_errno(0), 0);
    assert_eq!(pc_status_from_errno(-13), 35);
    assert_eq!(pc_status_from_errno(-16), 26);
    assert_eq!(pc_status_from_errno(-12), 8);
    assert_eq!(pc_status_from_errno(-22), 1);
    assert_eq!(pc_status_from_errno(-19), 27);
    assert_eq!(pc_status_from_errno(-95), 27);
    assert_eq!(pc_status_from_errno(-5), 9);

    // 10. Open-addressed bucket table & filtering.
    assert_eq!(pc_bucket_slot(0x1000, 0, 0), 0);
    let mut buckets = [PcBucket::default(); 8];
    assert_eq!(pc_bucket_record(&mut [], 0x100, 1, PC_STALL_ALL_MASK), 0);
    assert_eq!(pc_bucket_record(&mut buckets, 0, 1, PC_STALL_ALL_MASK), 0);
    assert_eq!(
        pc_bucket_record(&mut buckets, 0x100, 0, PC_STALL_ALL_MASK),
        0
    );
    assert_eq!(
        pc_bucket_record(&mut buckets, 0x100, 13, PC_STALL_ALL_MASK),
        0
    );
    // Filtered-out stall reason returns 0 and does not allocate a bucket.
    assert_eq!(pc_bucket_record(&mut buckets, 0x100, 2, 1 << 0), 0);
    // Insert & accumulate: both a new bucket and an existing one return
    // PC_RECORD_STORED.
    assert_eq!(
        pc_bucket_record(&mut buckets, 0x1000, 1, PC_STALL_ALL_MASK),
        PC_RECORD_STORED
    );
    assert_eq!(
        pc_bucket_record(&mut buckets, 0x1000, 4, PC_STALL_ALL_MASK),
        PC_RECORD_STORED
    );
    assert_eq!(
        pc_bucket_record(&mut buckets, 0x1000, 4, PC_STALL_ALL_MASK),
        PC_RECORD_STORED
    );
    let b = buckets.iter().find(|b| b.pc == 0x1000).unwrap();
    assert_eq!(b.total, 3);
    assert_eq!(b.stalls[0], 1);
    assert_eq!(b.stalls[3], 2);
    // Fill all 8 slots, then 9th unique PC returns PC_RECORD_DROPPED
    // cleanly without panicking (probe limit exhausted).
    for k in 1..8u64 {
        assert_eq!(
            pc_bucket_record(&mut buckets, 0x2000 + k * 0x10, 1, PC_STALL_ALL_MASK),
            PC_RECORD_STORED
        );
    }
    assert_eq!(
        pc_bucket_record(&mut buckets, 0x9990, 1, PC_STALL_ALL_MASK),
        PC_RECORD_DROPPED
    );

    // 11. 64-bit FNV-1a cubin CRC.
    assert_eq!(pc_cubin_crc(&[]), 0xcbf2_9ce4_8422_2325);
    assert_eq!(pc_cubin_crc(b"123456789"), 0x06d5_5739_23c6_cdfc);
    assert_ne!(pc_cubin_crc(b"kernel_a"), pc_cubin_crc(b"kernel_b"));
}
