// Bounded sequential harnesses. Atomic interleavings require separate reasoning.
#[kani::proof]
#[kani::unwind(12)]
fn ring_recycles() {
    let r = crate::ring::Ring::<2>::new();
    let x: u64 = kani::any();
    assert!(r.push(crate::ring::Record {
        a: x,
        ..Default::default()
    }));
    assert_eq!(r.pop().map(|v| v.a), Some(x));
    assert!(r.pop().is_none());
    assert!(r.push(Default::default()));
    assert!(r.push(Default::default()));
    assert!(!r.push(Default::default()));
}
#[kani::proof]
fn clock_monotone() {
    let mut c = crate::clock::Clock::new();
    let a: u32 = kani::any();
    let b: u32 = kani::any();
    assert!(c.calibrate(0, 0, 1, 1));
    let x = c.convert(a as u64);
    let y = c.convert(b as u64);
    assert!(y >= x);
}
#[kani::proof]
#[kani::unwind(3)]
fn event_recycle() {
    let mut p = crate::event::Pool::<1>::new();
    p.slots[0].start = 1;
    p.slots[0].end = 2;
    assert_eq!(p.reserve(0, 1, true), Some(0));
    assert!(p.recorded(0, true));
    assert!(!p.recorded(0, true));
    assert!(p.query(0, true, false));
    assert!(!p.query(0, true, false));
}
#[kani::proof]
#[kani::unwind(67)]
fn allocation_and_histogram() {
    let mut s = crate::stats::Stats::<1>::new();
    let bytes: u64 = kani::any();
    let ns: u64 = kani::any();
    assert!(s.alloc(1, bytes));
    assert_eq!(s.live, bytes);
    assert!(s.free(1));
    assert_eq!(s.live, 0);
    s.latency(1, ns);
    let mut sum = 0;
    for n in s.histogram {
        sum += n;
    }
    assert_eq!(sum, 1);
}

#[kani::proof]
fn clock_overflow_rejected() {
    let mut c = crate::clock::Clock::new();
    let gpu: u64 = kani::any();
    assert!(c.calibrate(0, u64::MAX - 1, 1, u64::MAX));
    let result = c.convert(gpu);
    if gpu > 1 {
        assert_eq!(result, None);
    } else {
        assert_eq!(result, Some(u64::MAX - 1 + gpu));
    }
}
