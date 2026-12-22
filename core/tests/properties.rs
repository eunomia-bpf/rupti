use rupti_core::{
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
    use rupti_core::activity::{select, Work};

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
