# Release checks and measurements

Measured on 2026-12-20 with Rust 1.98.1 on Linux x86-64, Intel Core Ultra 9
285K. AArch64 tests ran under QEMU user emulation. No NVIDIA device was
available. The cold device probe returned −2 and preserved errno.

| Check | Local result |
| --- | --- |
| Production sources | 2,861 lines of 3,000 including comments and blanks, excluding the bounded harnesses |
| Extraction and Lean | Fresh, zero extraction errors, 81 named theorems across eight files, 1,732 declarations audited including generated helpers |
| Kani | 15 core and 2 boundary harnesses passed, 0 failed |
| Rust tests on each architecture | 2,000,000 mixed transitions, boundary cases, 400,000 concurrent pushes |
| Shared and static libraries | 95 public functions matched the header, full archive linked with panic rejection |
| Mock driver on each architecture | 1,024 records drained after saturation, 64 event handles created and destroyed in the stream suite, 23 more in the graph suite |
| Native examples | GOT replacement and restoration passed, external reader consumed kind 99 with payload 321, trace export validated for four clocked records |

C compilation rejects frames over 1,024 bytes. A disassembly review of the
release libraries found explicit stack adjustments up to 728 bytes on x86-64
and 768 bytes on AArch64 outside cold initialization. These are individual
frame estimates. Caller frames, callbacks, red zones and whole call chains
are outside the estimate. Keep mapping and child initialization off hook
stacks. The shared queue requires 73,752 bytes on the tested builds.

## Pinned host benchmark

```sh
cargo build --release
cc -O2 -Iinclude tests/bench.c -Ltarget/release -lrupti \
  -Wl,-z,now,-rpath,'$ORIGIN/release' -o target/bench
taskset -c 0 target/bench
rustc --edition 2021 -O tests/ring_bench.rs -C panic=abort \
  --extern rupti_core=target/release/librupti_core.rlib -o target/ring_bench
taskset -c 0 target/ring_bench
```

| Timed operation | Mean ns |
| --- | ---: |
| Queue push in batches | 11.86 |
| Queue push and pop | 20.51 |
| C observation and pop | 20.34 |
| Driver launch adapter with drain | 131.90 |
| Driver launch adapter with drain outside timed batch | 109.60 |
| Ampere packet, 28 payload bytes | 50.97 |

The packet run feeds one million full packets through the C interface with a single TPC active. The original launch is a no-op. The benchmark uses a monotonic raw clock
and disables GPU sampling. It times one million observe/pop and launch/drain
pairs, then 10,000 batches of 128 launches. The final run used 1,704 KiB peak
process RSS. An earlier run measured 310.66 ns for the batched launch path
before skipping disabled event scans and unnecessary aggregation. Single-run
means vary with scheduling and frequency. They do not measure CUDA hardware
overhead or tail latency.

The [verification scope](verification.md) lists the assumptions on each result.
Device correlation accuracy, callback latency, multi-context behavior and
real GPU timing remain unmeasured.
