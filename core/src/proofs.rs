// Bounded sequential harnesses. Atomic interleavings require separate reasoning.
#[kani::proof]
#[kani::unwind(12)]
fn ring_recycles() {
    let r = crate::ring::Ring::<2>::new();
    let x: u64 = kani::any();
    assert!(r.push(crate::ring::Record { a: x, ..Default::default() }));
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

#[kani::proof]
fn rm_reads() {
    use crate::rm_proto::{Correlation, Read};
    let p: u64 = kani::any();
    let n: usize = kani::any();
    let (read, size, cmd) = match kani::any::<u8>() {
        0 => (Read::Time, 8, 0x20800403),
        _ => (Read::Correlation, 264, 0x20800406),
    };
    let r = read.frame(1, 2, p, n);
    assert_eq!(
        r.is_some(),
        n == size && p != 0 && p % (size.min(8) as u64) == 0 && p <= u64::MAX - (size as u64 - 1)
    );
    if let Some(c) = r {
        assert_eq!(c.cmd, cmd);
        assert_eq!(c.size as usize, size);
    }
    let mut c = Correlation::request();
    c.count = kani::any();
    c.clock = kani::any();
    assert_eq!(c.valid(), c.count == 2 && c.clock == 3);
}

#[kani::proof]
fn ring_exhaustion() {
    let pos: u64 = kani::any();
    assert!(crate::ring::index(pos, 1024) < 1024);
    let (head, dropped) = crate::ring::offer(pos, pos, 1024);
    assert_eq!(dropped, pos > u64::MAX - 1024);
    if !dropped {
        let (tail, seq) = crate::ring::take(head, pos, 1024);
        assert_eq!(tail, head);
        assert_eq!(seq, pos + 1024);
    }
}
#[kani::proof]
fn fecs_dma() {
    use crate::fecs::*;
    let (g, p, n): (u32, u32, u32) = kani::any();
    if let Some(i) = next(g, p, n) {
        assert!(i < n && g != p && g < n && p < n);
    }
    let mut s = State {
        flags: kani::any(),
        active: kani::any(),
        request: kani::any(),
        save: kani::any(),
        restore: kani::any(),
        resets: kani::any(),
    };
    if let Some(r) = decode(kani::any()) {
        let (run, phase) = step(&mut s, r.tag, r.timestamp);
        assert!(run <= r.timestamp && phase <= r.timestamp);
        if r.tag == 254 {
            assert_eq!(s.flags, 0);
        }
    }
}
#[kani::proof]
fn pma_cursor() {
    let (g, a, n, o): (u64, u64, u64, bool) = kani::any();
    let s = crate::pma::span(g, a, n, o);
    assert_eq!(s.is_some(), !o && g < n && a <= n);
    if let Some((x, y, t)) = s {
        assert_eq!(x + y, a);
        assert!(t < n && x <= n - g);
    }
}
#[kani::proof]
#[kani::unwind(5)]
fn register_bounds() {
    use crate::pma::*;
    let p = ChipProfile { first: kani::any(), read_end: kani::any(), write_end: kani::any() };
    let r = RegOp {
        op: kani::any(),
        kind: kani::any(),
        offset: kani::any(),
        mask: kani::any(),
        value: kani::any(),
        ..Default::default()
    };
    if validate(&p, &[r, r]) {
        assert!(r.op <= 1 && r.mask != 0 && r.offset >= p.first && r.offset & 3 == 0);
        assert!(r.offset + 4 <= if r.op == 0 { p.read_end } else { p.write_end });
    }
    let mut prev = kani::any();
    let _ = deltas(&[1, 2, 3, 4], &mut prev, kani::any());
}
#[kani::proof]
#[kani::unwind(5)]
fn graph_order() {
    use crate::graph::*;
    let n = kani::any();
    if let Some((x, y, z)) = bracket(kani::any(), n, kani::any(), kani::any()) {
        assert!(x < y && y < z && z < 3 * n && n <= 32);
    }
    if let Some((x, y)) = bridge(kani::any(), kani::any(), n, kani::any(), kani::any()) {
        assert!(x < y && y < 3 * n);
    }
    let a: [u32; 4] = kani::any();
    let done = kani::any();
    if let Some(i) = ready(&a, done) {
        assert_eq!(a[i] & !done, 0);
    }
    let mut s = Slot { start: kani::any(), end: kani::any(), ..Default::default() };
    let _ = take(&mut s);
    assert_eq!(take(&mut s), (0, 0));
}
#[kani::proof]
fn semaphore_dma() {
    let data: [[u64; 2]; 2] = kani::any();
    let (g, p, k, c) = kani::any();
    if let Some((i, id, t)) = crate::report::consume(&data, g, p, k, c) {
        assert!(i < 2 && id == c && data[g as usize][0] as u32 == k && t == data[g as usize][1]);
    }
}
#[kani::proof]
#[kani::unwind(4)]
fn sample_fields() {
    use crate::pc::*;
    let bw = kani::any();
    if let Some(h) = header(kani::any()) {
        assert!(h.len <= 28 && h.tpc < 2048);
    }
    let mut s = Partial { bits: kani::any(), used: kani::any() };
    if let Some(r) = s.feed(kani::any(), bw) {
        assert!(r.key < 64 && r.wave < 64 && r.reason <= 11 && r.pc & 15 == 0);
    }
    assert!(s.used < if bw { 9 } else { 8 });
    let mut t = [Hot { samples: kani::any(), ..Default::default() }; 2];
    let old = t[0].samples;
    add(&mut t, kani::any(), kani::any(), kani::any(), kani::any(), kani::any());
    assert!(t[0].samples >= old);
}
#[kani::proof]
#[kani::unwind(30)]
fn packet() {
    use crate::pc::*;
    let d: [u8; 32] = kani::any();
    let mut s = [Partial::default(); 1];
    if let Some((h, n)) = crate::pc::packet(&d, &mut s, false, &mut [Sample::default(); 4]) {
        assert_eq!(h.tpc, 0);
        assert!(s[0].used < 8 && n <= 4);
    }
}
#[kani::proof]
fn releases() {
    use crate::report::*;
    let w: [u32; 32] = kani::any();
    let i = kani::any();
    if let Some((a, _)) = qmd(&w, kani::any(), i) {
        assert!(i < 2 && a < (1 << 57));
    }
    if let Some((a, _)) = pushbuffer(kani::any()) {
        assert!(a < (1 << 40) && a & 3 == 0);
    }
}
