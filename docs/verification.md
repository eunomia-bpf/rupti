# Verification scope

The proofs import [generated Rust definitions](../verification/RuptiCore/Extraction/Funs.lean).
The Rust functions execute in the Aeneas result and effect semantics. A total
postcondition requires a successful return. Panic and divergence do not satisfy
it. The extraction covers the safe core with the atomic storage module excluded
by `cfg(charon)`. Both builds use the same queue transition functions.

## Reproduce

Install cargo-hax 0.5.1 and Lean 4.36.0. The pinned backend uses Charon
nightly-2026.12.03, Aeneas build-cfd79c8 and hax-lean v0.3.46. The first run
needs access to the dependencies. The [CI workflow](../.github/workflows/ci.yml)
lists downloads, checksums and the Mathlib cache setup.

```sh
verification/check.sh
```

This extracts to a temporary directory, compares the definitions, external
declarations and package pins byte for byte, checks for proof holes, and runs
`lake build`. To refresh after a Rust change, use the following from the root,
review the generated diff and update the proofs.

```sh
out=$(mktemp -d)
(cd core && cargo hax into --output-dir "$out" lean \
  --charon-args='--rustc-arg=--cfg=charon')
cp -R "$out"/RuptiCore/Extraction* verification/RuptiCore/
verification/check.sh
```

The [package root](../verification/RuptiCore.lean) inspects transitive
dependencies of extracted declarations and proof namespaces. Only Lean's
standard propositional extensionality, classical choice and quotient soundness
are accepted. The generated external-function template contains no obligations.
The compiler, extraction translation, library semantics and Lean kernel are
part of the trusted base.

## What the theorems say

| Source | Proven over extracted functions |
| --- | --- |
| [Clock](../verification/RuptiCore/Proofs/Clock.lean) | All inputs, exact 128-bit affine value, nondecreasing map, safe calibration and nondecreasing last successful conversion. Equal outputs are possible under integer division. |
| [Ring](../verification/RuptiCore/Proofs/Ring.lean) | Mask and remainder bounds for every positive capacity. Cursor safety and conservation by induction on arbitrary lists of pushes, pops and failed reservations. |
| [Event](../verification/RuptiCore/Proofs/Event.lean) | Active count bounded by array length, terminating reserve scan, valid indices, handle retention, generation advance, reset and stale checks, successful recycling and rejection of a second harvest. |
| [Activity](../verification/RuptiCore/Proofs/Activity.lean) | External ID allocation bounds, LIFO, reset and rejection. FIFO occupancy, wraparound, protected predecessor and decreasing poll count. Exact profile sizes, header reads, append bounds and cursor progress. Graph dispatch, ownership, completion and destruction accounting. |
| [RM](../verification/RuptiCore/Proofs/Rm.lean) | Total frame and response validation, exact allowed command/size pairs, address range, flags and caller identifiers. |

The DMA proofs use arbitrary machine words and slice lengths, with natural
numbers for accounting. The following results apply directly to the extracted
definitions.

| Source | Checked properties |
| --- | --- |
| [DMA](../verification/RuptiCore/Proofs/Dma.lean) | FECS empty and invalid cursor rejection, exact occupancy decrement, type filtering, interval bounds and reset. PMA split lengths, wrap and overflow safety. Graph bracket and bridge bounds, ownership and fork rejection. Report joins and cursor bounds. |
| [Protocols](../verification/RuptiCore/Proofs/Protocol.lean) | FECS snapshot drop accounting, bounded context state and intervals, graph scan termination, forward bridge reachability and exact-once slot draining. Batch-wide register soundness, SM address bounds, delta extraction, pushbuffer and QMD safety. |
| [PC](../verification/RuptiCore/Proofs/Pc.lean) | Exact field equations, reason and wave bounds, arbitrary-length byte-stream leftovers, reset on loss, at most four samples per packet, terminating hot table updates and saturating credit monotonicity. |

The drop theorem assumes a coherent snapshot. Graph proofs assume the
driver implements the requested dependencies. Replay conservation counts
a discarded pending sample as lost when the loss counter has room.
The FIFO proofs apply to individual transitions from arbitrary valid states.
A pressure poll can retire a prefix of any length within the lane capacity.
The proofs of append and iteration concern offsets within a declared region.
Pointer validity, callback behavior, actual storage size, interleavings,
loader behavior and hardware execution remain caller or platform obligations.

## Bounded checks

Use Kani 0.68.0 with the compiler and library paths in [CI](../.github/workflows/ci.yml).

```sh
kani-driver core/src/lib.rs -Z unstable-options --harness-timeout 100s
kani-driver tests/boundary.rs -Z unstable-options --harness-timeout 100s
```

Kani checks Rust MIR, including bounded queue operations, activity encoding,
chaining, stack capacity, cursor handling and DMA boundary calls. Threaded
tests exercise publication under contention. The C suites check symbol
versions, record layouts, callbacks, graph restoration and RM failures.
The production budget counts all source files in both ABI layers, both
build scripts, the C header and core Rust sources except the harness file.
The core percentage describes code placement. It does not measure the
fraction of statements covered by a theorem.
