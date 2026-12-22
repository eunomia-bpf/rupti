# rupti

Linux CUDA profiling interfaces: clock correlation, activity rings, CUDA graph
timing and OpenRM PC sampling and PMM counters. The pure state machines live in
`rupti-core`; this crate supplies the C ABI and the Rust interface to it.

```rust
assert!(rupti::rupti_ring_bytes() > 0);
```

The default `std` feature supports ordinary Rust applications. For the minimal
C shared and static libraries, run:

```sh
CARGO_PROFILE_RELEASE_PANIC=abort cargo rustc --release \
  --no-default-features --crate-type staticlib,cdylib
```

The C SDK also includes the public header and CUDA 12/13 activity libraries;
see the repository for its installation and hardware permission requirements.
