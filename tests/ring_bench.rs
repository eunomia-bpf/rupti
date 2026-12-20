extern crate rupti_core;
use rupti_core::ring::{Record, Ring};
fn main() {
    let r = Ring::<1024>::new();
    let t = std::time::Instant::now();
    for i in 0..1_000_000 {
        std::hint::black_box(r.push(Record {a:i,..Default::default()}));
        std::hint::black_box(r.pop());
    }
    println!("safe_ring_push_plus_pop_ns={:.2}",t.elapsed().as_nanos() as f64/1_000_000.0);
    let mut elapsed=0;
    for _ in 0..10000 {
        let t=std::time::Instant::now();
        for i in 0..1024 {std::hint::black_box(r.push(Record {a:i,..Default::default()}));}
        elapsed+=t.elapsed().as_nanos();
        for _ in 0..1024 {std::hint::black_box(r.pop());}
    }
    println!("safe_ring_push_ns={:.2}",elapsed as f64/10240000.0);
}
