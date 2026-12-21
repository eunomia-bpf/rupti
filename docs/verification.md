# Verification scope

The proofs import [generated Rust definitions](../verification/RuptiCore/Extraction/Funs.lean).
The Rust functions execute in the Aeneas result and effect semantics. A total
postcondition requires a successful return. Panic and divergence do not satisfy
it. The extraction covers the safe core with the atomic storage module excluded
by `cfg(charon)`. Both builds use the same queue transition functions.

Lean 4 is the sole formal verification system. The package has **196
theorems** and checks **121/121 extracted production functions**. Including
20 generated loop definitions and bodies gives 141/141. No bounded
verification harnesses remain.

| Production source | Lines |
| --- | ---: |
| Safe Rust core | 1,656 |
| C ABI and build script | 429 |
| CUPTI and build script | 829 |
| Public header | 81 |
| Total | 2,995 |

The safe Rust share is 55.29%. It includes the atomic storage adapter.
The [budget check](../tests/budget.sh) counts all core Rust files.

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

## Coverage and trace refinement

The coverage gate enumerates definitions returning `RustM` in the generated
function module. It excludes derived trait machinery and compiler internals.
It starts from theorem statements in the proof modules and follows referenced
definitions through specifications and extracted callees. A missing function
fails the build. Generated loop helpers are checked separately in the same
pass. This measures dependency reachability. Each theorem's postcondition
determines which behaviors it covers.

[Refinement](../verification/RuptiCore/Proofs/Refinement.lean) defines typed
operations, their extracted transitions, and the allowed results in
`AbstractProfiler`. For any valid initial state, `Refinement.trace` proves by
induction on `List TraceOp` that execution succeeds, every observation satisfies
its contract, and every intermediate state preserves the accounting invariants.

* The timeline tracks external IDs by domain, kernel headers, predecessor
  eligibility, graph replay, clock conversions, FECS intervals and report
  joins. Successful pops return the selected head's ID. Submissions equal
  retired entries plus FIFO occupancy plus refusals. Ring attempts equal
  retired entries plus live entries plus drops, including conflicts.
* PMA spans split at the stream boundary. An overflow rejects the read.
  Failed counter reads preserve the baseline. Successful reads give the
  wrapping difference from each previous counter. Accepted batches satisfy
  the chip bounds at every index.
* The sampler carries per-TPC partials across packets at a fixed 8-byte or
  9-byte width. The trace preserves the partial bounds, nondecreasing last
  clock value, table length and each slot's sample count. A replacement may
  change the PC and stall key stored in a slot.

The trace starts at the safe transition interface. Caller-supplied data
includes work, event observations, coherent DMA snapshots and register
profiles. It describes sequential calls and counts drops in natural numbers.
The operations do not reconstruct a concurrent CUDA application from its
binary or establish the validity of an external address.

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
The FIFO transition proofs compose across arbitrary valid traces.
A pressure poll can retire a prefix of any length within the lane capacity.
The proofs of append and iteration concern offsets within a declared region.
Pointer validity, callback behavior, actual storage size, interleavings,
loader behavior and hardware execution remain caller or platform obligations.

[Boundary](../verification/RuptiCore/Proofs/Boundary.lean) and
[Contracts](../verification/RuptiCore/Proofs/Contracts.lean) check the shared
queue codec, timing arithmetic, OpenRM frames, return codes and cursor rules.
[Lifecycle](../verification/RuptiCore/Proofs/Lifecycle.lean) covers event reuse,
failure publication and queue recycling. [Stack](../verification/RuptiCore/Proofs/Stack.lean)
covers allocation through capacity and free-list reuse.
[Records](../verification/RuptiCore/Proofs/Records.lean) checks the encoded
activity header, kernel timestamps and correlation field.
[Sampling](../verification/RuptiCore/Proofs/Sampling.lean) checks decoded
alignment, packet state and per-slot monotonicity.

Native and AArch64 tests cover ABI layout, symbol versions, raw memory
access, threaded publication, callbacks and driver failure paths.
