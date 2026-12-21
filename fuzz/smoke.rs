mod fuzz_activity;
mod fuzz_dma;

fn main() {
    let mut rng = 0x9312_47ca_35ab_f021u64;
    let mut next = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng as usize
    };
    let mut seeds = [[0u8; 512]; 4];
    seeds[1].fill(255);
    for frame in seeds[2].as_chunks_mut::<32>().0 {
        frame[0] = 3;
        frame[4] = 9;
        frame[8] = 4;
    }
    for frame in seeds[3].as_chunks_mut::<32>().0 {
        frame[0] = 2;
        frame[4] = 1;
        frame[8] = 5;
        frame[16] = 8;
    }
    for i in 0..16384 {
        let mut bytes = seeds[i % seeds.len()];
        let n = if i < 513 { i } else { next() % 513 };
        for _ in 0..1 + next() % 64 {
            bytes[next() % 512] ^= next() as u8;
        }
        fuzz_dma::exercise(&bytes[..n]);
        fuzz_activity::exercise(&bytes[..n]);
    }
    println!("16384 deterministic inputs per target");
}
