# rupti-core

Safe `no_std` state machines for CUDA profiling on Linux. This crate contains
clock correlation, activity encoding, bounded queues, graph planning, PC packet
decoding and OpenRM register programs. It forbids unsafe Rust. The repository
contains the pinned Rust extraction and Lean 4 proofs.

```rust
use rupti_core::pma::{variant, pmm_counter_profile};
let chip = variant(0x1b0, 0xb).unwrap();
assert_eq!(pmm_counter_profile(chip).unwrap()[4], 0x180478);
```

See the repository documentation for hardware setup and C interfaces.
