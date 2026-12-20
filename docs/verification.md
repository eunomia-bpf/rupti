# Verification status

Executed 2026-12-20 on Linux x86-64. Compiler: rustc 1.98.1. No hardware GPU is
available. Successful mathematical proofs are not a claim of end-to-end verified
CUDA instrumentation.

## Executed checks

`cargo test -p rupti-core` passes all three integration/property tests: 2,000,000
combined randomized transitions for ring, correlator, event pool, allocation
accounting and histogram, boundary cases, and 400,000 concurrent queue pushes.
A reference FIFO checks every sequential pop; concurrent records carry a
complement checksum, and successful pops plus drops must equal attempted pushes.

`./tests/run.sh` builds a mock libcuda.so.1 and executes native C tests for all
provided adapter families, sampling/window gating, not-ready and ready harvest,
32-created/32-destroyed event ownership, concurrent producers, signal reentry,
ring overflow, allocation live/high accounting, correlation and errno retention.
It exercises fork generations and a separate process reading an existing shared
mapping. C static assertions check record/stats/launch/RM correlation layouts.
It prints nm/readelf results for inspection, without installing a fixed linter.

Lean 4.37.1 was installed from its Linux release archive under
a standalone Lean 4.37.1 toolchain. No Cargo dependency was added.
The archive required zstd decompression through the installed system libzstd.
Command:

```sh
lean verification/Core.lean
```

Exit status 0, no diagnostics. The file proves natural-number affine monotonicity,
monotonic clamp, modulo bounds, allocation subtraction, histogram bounds and
simple event transition identities. These are handwritten mathematical specs,
not extracted Rust refinement proofs. In particular the affine denominator is
modeled as dg+1 to express positivity; the checked u128 implementation is
separately tested and bounded-model-checked.

Kani 0.68.0 was installed from its x86-64 release archive under
a standalone Kani 0.68.0 toolchain. Its compiler requires the exact
nightly-2026-08-21 toolchain (rustc 1.100.0-nightly) and its shared-library path.
The exact working commands were:

```sh
rustup toolchain install nightly-2026-08-21 --profile minimal
env LD_LIBRARY_PATH=/usr/local/rustup/toolchains/nightly-2026-08-21-x86_64-unknown-linux-gnu/lib \
 RUSTUP_TOOLCHAIN=nightly-2026-08-21 \
 PATH=$KANI_HOME/bin:$PATH \
 kani-driver core/src/lib.rs \
 --harness-timeout 45s -Z unstable-options
```

Final output: `Complete - 5 successfully verified harnesses, 0 failures, 5 total.`
Harnesses cover a two-slot ring's bounded sequence/wrap/rejection behavior,
identity-calibrated clock clamp on arbitrary u32 inputs, one-slot event recycling,
one-slot allocation accounting plus arbitrary-u64 histogram binning, and
overflow rejection for an arbitrary-u64 GPU timestamp near a saturated CPU anchor. Each
assertion is checked together with Kani's generated memory/arithmetic checks.
This is not unrestricted clock overflow verification or an atomic-interleaving
proof. Initial attempts with --crate-type and without compiler-library paths
failed; the commands above correct both. Harnesses live under cfg(kani) in core.

## Remaining verification work

Charon/Aeneas/hax extraction was not executed. Clock, event and stats operations
are bounded safe Rust; their array/iterator operations need extraction support
or equivalent loop lowering. Ring atomics require an explicit memory-model
abstraction before Lean extraction. The handwritten Lean specs do not establish
Rust equivalence. Kani here checks sequential harnesses, not the Rust concurrency
memory model, all possible event failures, raw pointers, CUDA callbacks or RM ABI
behavior on hardware. The ownership proof is incomplete for arbitrary external
callback behavior; callbacks must obey the ABI/lifetime contract.

No real CUDA event latency, hardware correlation accuracy, multi-context GPU
behavior, actual GOT installation, or production preload deployment has been
measured. No autonomous symbol resolution is implemented. These limitations
must remain visible when describing verification or residency guarantees.

C frame sizes are compiler-limited to 2,048 bytes. A one-off disassembly review
of Rust/C release code found the largest hot function's conservative explicit
stack decrements/pushes below 1 KiB; cold mapping initialization uses a much larger
frame and must stay off hook paths. Full call-chain stack usage, including caller
CUDA callbacks, is not proven. Release linking passes with the undefined-panic
sentinel and -z defs; nm exports only rupti_*.
