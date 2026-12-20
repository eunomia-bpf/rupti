use rupti_core::{
    clock::Clock,
    event::{Pool, State},
    ring::{Record, Ring},
    stats::Stats,
};
#[test]
fn millions_of_transitions() {
    let ring = Ring::<8>::new();
    let mut model = std::collections::VecDeque::new();
    let mut rng = 17u64;
    let mut clock = Clock::new();
    assert!(clock.calibrate(0, 0, 1000, 1001));
    let mut last = 0;
    let mut pool = Pool::<4>::new();
    for (i, s) in pool.slots.iter_mut().enumerate() {
        s.start = i as u64 * 2 + 1;
        s.end = s.start + 1;
    }
    let mut stats = Stats::<32>::new();
    let mut live = [0u64; 32];
    for step in 0..2_000_000u64 {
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
                model.push_back(r);
            } else {
                assert_eq!(model.len(), 8);
            }
        } else {
            assert_eq!(ring.pop(), model.pop_front());
        }
        let c = clock.convert(rng >> 1).unwrap();
        assert!(c >= last);
        last = c;
        if let Some(i) = pool.reserve(rng % 8, 1, true) {
            assert_eq!(pool.slots[i].state, State::Recording);
            assert!(pool.recorded(i, true));
            assert!(!pool.recorded(i, true));
            assert!(!pool.query(i, false, false));
            assert!(pool.query(i, true, false));
            assert!(!pool.query(i, true, false));
        }
        let i = (rng % 32) as usize;
        if live[i] == 0 {
            let bytes = (rng % 999) + 1;
            assert!(stats.alloc(i as u64 + 1, bytes));
            live[i] = bytes;
        } else {
            assert!(stats.free(i as u64 + 1));
            live[i] = 0;
        }
        assert_eq!(stats.live, live.iter().sum());
        assert!(stats.high >= stats.live);
        stats.latency(rng, rng);
    }
    assert_eq!(stats.histogram.iter().sum::<u64>(), 2_000_000);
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
    let mut a = Stats::<2>::new();
    assert!(a.alloc(1, u64::MAX));
    assert!(!a.alloc(2, 1));
    assert!(a.free(1));
    assert_eq!(a.live, 0);
    a.latency(1, u64::MAX);
    assert_eq!(a.histogram[64], 1);
    let mut p = Pool::<1>::new();
    p.slots[0].start = 1;
    p.slots[0].end = 2;
    assert!(p.reserve(0, 0, true).is_none());
    assert!(p.reserve(0, 1, false).is_none());
    let i = p.reserve(0, 1, true).unwrap();
    assert!(p.recorded(i, false));
    assert_eq!(p.slots[i].state, State::Retired);
    assert!(p.reserve(0, 1, true).is_none());
}
#[test]
fn concurrent_queue_integrity() {
    use std::sync::Arc;
    let r = Arc::new(Ring::<64>::new());
    let done = Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let mut threads = vec![];
    for thread in 0..4 {
        let r = r.clone();
        let done = done.clone();
        threads.push(std::thread::spawn(move || {
            for i in 0..100_000 {
                let n = thread * 100_000 + i;
                r.push(Record {
                    a: n,
                    b: !n,
                    ..Record::default()
                });
            }
            done.fetch_add(1, std::sync::atomic::Ordering::Release);
        }));
    }
    let mut count = 0;
    loop {
        if let Some(v) = r.pop() {
            assert_eq!(v.a, !v.b);
            count += 1;
        } else if done.load(std::sync::atomic::Ordering::Acquire) == 4 {
            break;
        }
    }
    for t in threads {
        t.join().unwrap();
    }
    while let Some(v) = r.pop() {
        assert_eq!(v.a, !v.b);
        count += 1;
    }
    assert_eq!(
        count + r.dropped.load(std::sync::atomic::Ordering::Relaxed),
        400_000
    );
}
