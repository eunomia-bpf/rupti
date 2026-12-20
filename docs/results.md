# Results — 2026-12-20

Round-one implementation on Linux x86-64, rustc 1.98.1. A single checkout on
main was used. No branches, clones, worktrees or recurring jobs were created.

## Exact production source budget

All lines, including blanks, comments, C adapters and cfg(kani) harnesses, count.
Cargo manifests, build.rs, linker script, tests and documentation are excluded
by the requested directory boundary. Source is normally formatted, not minified.

| File | Lines |
| --- | ---: |
| `core/src/clock.rs` | 44 |
| `core/src/event.rs` | 86 |
| `core/src/lib.rs` | 8 |
| `core/src/proofs.rs` | 68 |
| `core/src/ring.rs` | 108 |
| `core/src/stats.rs` | 93 |
| `ffi/src/adapters.rs` | 228 |
| `ffi/src/hooks.c` | 175 |
| `ffi/src/lib.rs` | 420 |
| `ffi/src/rm.rs` | 181 |
| `include/rupti.h` | 97 |
| **Total** | **1508** |

Core forbids unsafe and has zero dependencies. FFI has only the local core Cargo
dependency; libc is a system link requirement. No alloc/std runtime enters Rust.

## Functional and formal checks

- `cargo test -p rupti-core`: 3 passed, 0 failed. Two million combined randomized
  transitions plus 400,000 concurrent queue pushes and boundary checks.
- Native C/mock libcuda.so.1 integration: passed. Final output:

```text
rm_probe=-2
integration passed: records=1024 drops=159671 aggregate_skips=191351 events_created=32 destroyed=32
```

- Kani 0.68.0: **5 successfully verified harnesses, 0 failures, 5 total**.
  Both explicit assertions and generated safety checks passed.
- Lean 4.37.1: `lean verification/Core.lean` exited 0 without diagnostics.
  These are mathematical specifications, not extracted Rust equivalence proofs.
- Shared-memory cross-process consumption, signal reentry, fork quiescence and
  cold child initialization, errno retention, sampling/window gating, deferred
  event harvest, failed destruction/retry and bounded overflow were exercised.
- `nm -D --defined-only` and `readelf` inspection: every exported definition is
  `rupti_*`; system imports include pthread_atfork, getpid, memcpy/memset.
  No unresolved panic sentinel, allocator, stdout or disk-I/O import exists.
- C hot frames compile with `-Werror=frame-larger-than=2048`. Conservative
  disassembly allocation/push totals: hook_launch 360 B, harvest 88 B,
  observe 40 B, snapshot 712 B. These are individual functions, not a complete
  call-chain bound. Cold shared-ring initialization uses about 74 KiB of stack.

## CPU-0 microbenchmark freeze

Commands, after the release build and core rlib are available:

```sh
cc -O2 -Iinclude tests/bench.c -Ltarget/release -lrupti_ffi \
 -Wl,-rpath,"$PWD/target/release" -o target/bench
taskset -c 0 target/bench
cargo build --release -p rupti-core
rustc --edition 2021 -O -C panic=abort tests/ring_bench.rs \
 --extern rupti_core=target/release/librupti_core.rlib -o target/ring_bench
taskset -c 0 target/ring_bench
strip --strip-unneeded target/release/librupti_ffi.so
```

Exact measured output:

```text
iterations=1000000 observe_plus_pop_ns=17.88 launch_hook_plus_drain_ns=214.19 host_hook_ns=198.89 maxrss_kib=1816
safe_ring_push_plus_pop_ns=11.12
safe_ring_push_ns=9.04
```

The launch benchmark calls a no-op original function through the complete Driver
adapter with userspace CLOCK_MONOTONIC_RAW callbacks and GPU sampling disabled.
`host_hook_ns` times batches of 128 calls, draining outside timed batches;
`launch_hook_plus_drain_ns` includes draining every call. The under-300 ns target
was met for this mock host-hook run; this is not a CUDA hardware overhead claim
or an upper-tail latency guarantee. Ring push timing covers 10,240,000 pushes
with drains outside measured batches. `observe_plus_pop` additionally includes
FFI dispatch and aggregation access. RSS is the benchmark process high-water
resident set including executable and libc. Scheduling and CPU frequency vary;


Stripped shared object: **98,192 bytes**.
The shared queue occupies **73,752 bytes**, below 4 MiB. ELF text/data/bss totals:

```text
   text	   data	    bss	    dec	    hex	filename
  20775	  74464	  12452	 107691	  1a4ab	target/release/librupti_ffi.so
```

## Limits and evidence

No NVIDIA device is present: the cold RM probe returned -2 (ENOENT) while
preserving errno. Actual ioctl compatibility, GPU timing/correlation accuracy,
CUDA callback internal allocation/locking and multi-context operation remain
unverified. Sampling is opt-in, cold-created in one current CUDA context. The
GPU duration stream has CPU submission anchors, not absolute GPU start/end
timestamps. The affine mapping API separately supports genuine PTIMER inputs.
The bounded atomic ring is a nonblocking try-queue; strict lock-free progress
under stalled publishers and concurrent memory-model correctness are not formally
proved. Aggregation is lossy under contention. Leak suspects describe retained
tracked API allocations, not a complete GPU allocation census.

Charon/Aeneas/hax extraction has not run. The safe core, five bounded Kani
harnesses and Lean specs are delivered; full Rust-to-Lean refinement, concurrency,
FFI and real-driver proofs remain open. See verification.md for exact scope.

Consulted upstream headers/decisions read-only through repository APIs:

- bpftime decisions: [d04f165390db93d467abc8a1e2ec3b1f118b63d3](https://github.com/eunomia-bpf/bpftime/blob/d04f165390db93d467abc8a1e2ec3b1f118b63d3/DECISIONS.md).
- NVIDIA RM timer/perf/GR/ioctl headers: [f6913565e860631c94879f463d0f3e0a7e7da9e2](https://github.com/NVIDIA/open-gpu-kernel-modules/tree/f6913565e860631c94879f463d0f3e0a7e7da9e2).

Raw header snapshots, proof/test logs, installers, measurements and disassembly
No paper, kernel tree, base or image was introduced or changed.
