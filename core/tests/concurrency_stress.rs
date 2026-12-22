use rupti_core::ring::{Record, Ring};
use std::sync::{atomic::Ordering, Barrier};
use std::thread;

fn record(id: u64) -> Record {
    Record::unpack(std::array::from_fn(|i| {
        (id + 1)
            .wrapping_mul(0x9e3779b97f4a7c15)
            .rotate_left(i as u32 * 7)
    }))
}

#[test]
fn concurrent_queue_integrity() {
    const WRITERS: usize = 4;
    const PER_WRITER: usize = if cfg!(miri) { 12 } else { 100_000 };
    const N: usize = 7;
    let mut ring = Ring::<N>::new();
    let start = Barrier::new(WRITERS + 1);
    // Force a full queue before racing reservations. Leave a known live suffix.
    for i in 0..N {
        assert!(ring.push(record(i as u64)));
    }
    assert!(!ring.push(record(N as u64)));
    let mut next = [0; WRITERS];
    let consumed = WRITERS * PER_WRITER;
    let mut check = |r: Record, index: usize| {
        // The first word uniquely identifies the writer. Check all eight words
        // and the exact per-writer FIFO order, including across physical laps.
        let id = if index < N {
            index
        } else {
            let w = (0..WRITERS)
                .find(|&w| record((N + w + next[w] * WRITERS) as u64).kind == r.kind)
                .unwrap();
            next[w] += 1;
            N + w + (next[w] - 1) * WRITERS
        };
        assert_eq!(Record::pack(r), Record::pack(record(id as u64)));
    };
    let attempts = thread::scope(|scope| {
        let producers: Vec<_> = (0..WRITERS)
            .map(|w| {
                let (ring, start) = (&ring, &start);
                scope.spawn(move || {
                    let mut attempts = 0;
                    start.wait();
                    for i in 0..PER_WRITER {
                        let r = record((N + w + i * WRITERS) as u64);
                        loop {
                            attempts += 1;
                            if ring.push(r) {
                                break;
                            }
                            thread::yield_now();
                        }
                    }
                    attempts
                })
            })
            .collect();
        start.wait();
        for i in 0..consumed {
            loop {
                if let Some(r) = ring.pop() {
                    check(r, i);
                    break;
                }
                thread::yield_now();
            }
        }
        N + 1
            + producers
                .into_iter()
                .map(|t| t.join().unwrap())
                .sum::<usize>()
    });
    let mut live = 0;
    while let Some(r) = ring.pop() {
        check(r, consumed + live);
        live += 1;
    }
    assert_eq!(live, N);
    assert_eq!(next, [PER_WRITER; WRITERS]);
    assert_eq!(
        attempts,
        consumed + live + ring.dropped.load(Ordering::Relaxed) as usize
    );
    ring.dropped.store(u64::MAX, Ordering::Relaxed);
    for i in 0..N {
        assert!(ring.push(record(i as u64)));
    }
    assert!(!ring.push(record(0)));
    assert_eq!(ring.dropped.load(Ordering::Relaxed), u64::MAX);
    ring.reset();
    assert!(ring.pop().is_none());
    assert_eq!(ring.dropped.load(Ordering::Relaxed), 0);
}
