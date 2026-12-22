#![cfg_attr(feature = "libfuzzer-sys", no_main)]
use rupti_core::{activity, correlation, graph, rm_proto as rm, timeline};
use std::hint::black_box;

#[cfg(feature = "libfuzzer-sys")]
libfuzzer_sys::fuzz_target!(|bytes: &[u8]| exercise(bytes));

pub fn exercise(bytes: &[u8]) {
    let mut stack = correlation::Stack::empty();
    let mut fifo = timeline::Fifo::empty();
    let mut last = None;
    let mut replay = graph::Replay {
        owner: 0,
        exec: 0,
        pending: 0,
        lost: 0,
    };
    let mut edges = [0; 32];
    let nodes = std::array::from_fn(|i| i as u64);
    let mut cursor = activity::Cursor {
        pos: 0,
        len: bytes.len(),
        skip: false,
    };
    let profile = 12 + bytes.last().copied().unwrap_or(0) as u32 % 3;
    while cursor.check() == 0 {
        let kind = u32::from_le_bytes(bytes[cursor.pos..cursor.pos + 4].try_into().unwrap());
        cursor.skip = true;
        let before = cursor.pos;
        if cursor.consume(kind, profile) != -1 {
            break;
        }
        assert!(before < cursor.pos && cursor.pos <= bytes.len());
    }
    for chunk in bytes.chunks(32) {
        let mut data = [0; 32];
        data[..chunk.len()].copy_from_slice(chunk);
        let [a, b, c, d] =
            std::array::from_fn(|i| u64::from_le_bytes(data[i * 8..i * 8 + 8].try_into().unwrap()));
        let (x, y) = (a as u32, (a >> 32) as u32);
        let mut buffer = activity::Buffer {
            capacity: a as usize,
            limit: b as usize,
            count: c as usize,
            used: d as usize,
        };
        if buffer.reserve(activity::size(x, profile)) {
            assert!(buffer.used <= buffer.capacity);
        }
        black_box(activity::region(a as usize, b as usize));
        let mut header = activity::Cursor {
            pos: c as usize,
            len: d as usize,
            skip: b & 1 != 0,
        };
        black_box(header.check());
        black_box(header.consume(x, y));
        let mut work = activity::Work {
            kind: x,
            id: y,
            device: x,
            context: y,
            stream: b as u32,
            detail: (b >> 32) as u32,
            bytes: c,
            name: d as usize,
            grid: [x, y, b as u32],
            block: [c as u32, d as u32, y],
            dynamic: x,
            graph: (c >> 32) as u32,
            node: d,
            event: x,
            runtime: y,
            sequence: a,
        };
        black_box(activity::encode(&work, b, c, d as i32));
        black_box(activity::select(
            &mut work,
            d,
            y,
            b & 1 != 0,
            b as u32,
            c & 1 != 0,
        ));
        for &op in chunk {
            let k = (op & 7) as usize;
            match op >> 6 {
                0 => {
                    if stack.push(k, a) == 0 {
                        assert_eq!(stack.peek(k), Some(a));
                    }
                }
                1 => {
                    black_box(stack.pop(k));
                }
                2 => {
                    if fifo.prepare(b, &work, &last).is_some() {
                        fifo.finish();
                        last = Some(work);
                    }
                }
                _ => {
                    fifo.scan(op & 8 != 0);
                    fifo.retire(fifo.head);
                    if op == 255 {
                        stack.reset();
                    }
                }
            }
            assert!(fifo.len < timeline::N && (fifo.head + fifo.len) % timeline::N == fifo.tail);
        }
        graph::connect(&nodes, 32, &mut edges, a & 63, b & 63);
        black_box(graph::ready(&edges, x));
        black_box(graph::route(a, b, c, d, x & 1 != 0, y & 1 != 0));
        match data[0] % 5 {
            0 => {
                if replay.claim(a) {
                    replay.exec = b;
                }
            }
            1 => replay.launch(b != 0),
            2 => {
                black_box(replay.complete(y as i32));
            }
            3 => replay.destroy(c & 1 != 0),
            _ => replay.release(d & 1 != 0),
        }
        black_box(rm::command(x, y, b as u32, c, d as u32));
        for read in [rm::Read::Time, rm::Read::Correlation] {
            black_box(read.frame(x, y, c, d as usize));
        }
        black_box(rm::status(a as i64, y));
        black_box(rm::permission(x as i32, b & 1 != 0, data[2], data[3]));
        black_box(rm::Buffer::request(x, y, b as u32, c as u32));
        let mut response = rm::Correlation::request();
        response.clock = data[0];
        response.count = data[1];
        black_box(response.valid());
    }
    black_box(replay);
}
