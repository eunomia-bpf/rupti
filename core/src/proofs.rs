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

#[kani::proof]
fn correlation_domains() {
    let mut s = crate::correlation::Stack::empty();
    let (x, y, k): (u64, u64, u8) = kani::any();
    let k = k as usize;
    assert_eq!(s.push(1, x), 0);
    let code = s.push(k, y);
    if (1..6).contains(&k) {
        assert_eq!(code, 0);
        assert_eq!(s.pop(k), (0, y));
    } else {
        assert_eq!(code, 1);
    }
    assert_eq!(s.pop(1), (0, x));
    assert_eq!(s.pop(1).0, 18);
    assert_eq!(s.push(1, y), 0);
    s.reset();
    assert_eq!(s.pop(1).0, 18);
}
#[kani::proof]
#[kani::unwind(66)]
fn correlation_full() {
    let mut s = crate::correlation::Stack::empty();
    for i in 0..64 {
        assert_eq!(s.push(3, i), 0);
    }
    assert_eq!(s.push(3, 64), 12);
    assert_eq!(s.pop(3), (0, 63));
    assert_eq!(s.push(2, 65), 0);
    assert_eq!(s.pop(3), (0, 62));
}
#[kani::proof]
fn fifo_wrap() {
    use crate::timeline::*;
    let (head, len): (usize, usize) = kani::any();
    kani::assume(head < N && len < N);
    let mut q = Fifo { head, tail: (head + len) % N, len, stream: 0, chain: false };
    if len < N - 1 {
        assert_ne!(q.tail, previous(q.head));
    }
    q.finish();
    assert_eq!(q.tail, (q.head + q.len) % N);
    assert!(q.len < N);
    q.retire(head);
    assert_eq!(q.tail, (q.head + q.len) % N);
    assert_eq!(poll(true, false, false, len), 0);
    if len > 0 {
        assert!(poll(kani::any(), kani::any(), kani::any(), len) < len);
    }
}
fn work(kind: u32, id: u32) -> crate::activity::Work {
    crate::activity::Work {
        kind,
        id,
        device: 0,
        context: 1,
        stream: 2,
        detail: 0,
        bytes: 0,
        name: 0,
        grid: [1; 3],
        block: [1; 3],
        dynamic: 0,
        graph: 0,
        node: 0,
        event: 0,
        runtime: 0,
        sequence: 0,
    }
}
#[kani::proof]
fn chained_interval() {
    use crate::timeline::*;
    let id: u32 = kani::any();
    let mut q = Fifo::empty();
    q.finish();
    let mut s = Slot::empty();
    s.end = kani::any();
    let end = s.end;
    s.stage(work(10, id), false);
    let stream: u64 = kani::any();
    let link = q.prepare(stream, &work(10, id.wrapping_add(1)), &s.work);
    assert_eq!(link, Some(stream == 0));
    s.clear(false);
    assert_eq!(start(true, 0, s.end), end);
    q.scan(true);
    assert!(!q.chain);
}
#[kani::proof]
fn activity_bounds() {
    use crate::activity::*;
    let (pos, len, k, p): (usize, usize, u32, u32) = kani::any();
    let n = size(k, p);
    assert!(n <= 224 && n % 8 == 0);
    let end = cursor(pos, len, k, p);
    if end != 0 {
        assert!(readable(pos, len) && pos < end && end <= len && end % 8 == 0);
        assert_eq!(append(pos, len, 0, 1, n), end);
    }
    assert_eq!(append(pos, len, 1, 1, n), 0);
}
#[kani::proof]
fn encoded_record() {
    let (kind, id, start, end): (u32, u32, u64, u64) = kani::any();
    let r = crate::activity::encode(&work(kind, id), start, end, 0);
    assert_eq!(r[0] as u32, kind);
    if kind == 10 || kind == 3 {
        assert!(r[2] == start && r[3] >= start && r[11] >> 32 == id as u64);
    }
}
#[kani::proof]
fn replay_ownership() {
    use crate::graph::*;
    let n: usize = kani::any();
    assert_eq!(per_node(n), (1..=32).contains(&n));
    let mut s = Replay { owner: 0, exec: 0, pending: 0, lost: 0 };
    assert!(s.claim(1));
    assert!(!s.claim(kani::any()));
    s.exec = 2;
    s.launch(true);
    assert_eq!(s.complete(600), 0);
    let success: bool = kani::any();
    s.destroy(success);
    s.release(success);
    assert_eq!(s.owner == 0, success);
    assert_eq!(s.pending + s.lost, 1);
    if !success {
        assert_eq!(s.complete(0), 1);
        assert_eq!(s.complete(0), 0);
    }
}

#[kani::proof]
fn subscriber_buffer() {
    let (capacity, limit, count, used, n): (usize, usize, usize, usize, usize) = kani::any();
    let mut b = crate::activity::Buffer { capacity, limit, count, used };
    if b.reserve(n) {
        assert!(b.used == used + n && b.used <= capacity && b.used % 8 == 0 && b.count == count + 1);
    } else {
        assert!(b.used == used && b.count == count);
    }
    let base: usize = kani::any();
    if crate::activity::region(base, capacity) {
        assert!(base != 0 && base % 8 == 0 && base.checked_add(capacity).is_some());
    }
}
#[kani::proof]
fn graph_route() {
    let (x, o, p, i): (u64, u64, u64, u64) = kani::any();
    let r = crate::graph::route(x, o, p, i, true, false);
    assert_eq!(r == 1, crate::graph::owned(p, o, i, x));
    assert_eq!(r == 0, x == 0);
    assert_eq!(crate::graph::route(x, o, p, i, true, true), 0);
}
