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
| [Stats](../verification/RuptiCore/Proofs/Stats.lean) | Search termination, duplicate allocation rejection, uniqueness after insertion, live/high invariant, checked debit, unknown and repeated free rejection, and bucket below 65. Repeated free assumes a unique entry before removal. |
| [RM](../verification/RuptiCore/Proofs/Rm.lean) | Total frame and response validation, exact allowed command/size pairs, address range, flags and caller identifiers. |

The DMA proofs use arbitrary machine words and slice lengths, with natural
numbers for accounting. The following results apply directly to the extracted
definitions.

| Source | Checked properties |
| --- | --- |
| [DMA](../verification/RuptiCore/Proofs/Dma.lean) | FECS empty and invalid cursor rejection, exact occupancy decrement, type filtering, interval bounds and reset. PMA split lengths, wrap and overflow safety. Graph bracket and bridge bounds, ownership and fork rejection. Report joins and cursor bounds. |
| [Protocols](../verification/RuptiCore/Proofs/Protocol.lean) | FECS snapshot drop accounting, bounded context state and intervals, graph scan termination, forward bridge reachability and exact-once slot draining. Batch-wide register soundness, SM address bounds, delta extraction, pushbuffer and QMD safety. |
| [PC](../verification/RuptiCore/Proofs/Pc.lean) | Exact field equations, reason and wave bounds, arbitrary-length byte-stream leftovers, reset on loss, at most four samples per packet, terminating hot table updates and saturating credit monotonicity. |

The drop theorem assumes one coherent snapshot. The graph proof covers the
ranked local edges and pair ownership transitions. It assumes the callbacks
materialize those edges and honor event ownership. The mock diamond checks
that translation and cleanup, including a failed instantiate and a retried
destroy. Theorems do not certify the CUDA implementation, MMIO effects,
hardware delivery, chip compatibility, absolute clock accuracy or the
accuracy of approximate heavy hitters.

The ring history counts attempted pushes and drops in natural numbers.
Attempts equal pops plus occupancy plus drops. Production drop telemetry wraps
at 64 bits. Physical indices wrap each lap. Cursor exhaustion rejects operations
before sequence reuse. The proof covers sequential transitions, including
conflict outcomes. Atomic publication, scheduler behavior, the C ABI, child
initialization and callback behavior remain outside the Lean proof. Ticket
checks assume the wrapper supplies the issued slot and generation. Failed
event operations may retire owned handles until cold teardown.

## Bounded and executable checks

[Fifteen core harnesses](../core/src/proofs.rs) run with Kani 0.68.0 and
nightly-2026-08-21. They include a two-slot atomic queue, cursor exhaustion,
clock boundaries, recycling, allocation and histogram accounting, RM reads, DMA parsing, register checks, graph planning and both
sample formats. [Two boundary harnesses](../tests/boundary.rs) run the
report reader and RM failure paths with a substituted syscall.
Run with the standalone release directory in `KANI_HOME`.

```sh
export PATH="$KANI_HOME/bin:$PATH"
export RUSTUP_TOOLCHAIN=nightly-2026-08-21
export LD_LIBRARY_PATH="$(rustc --print sysroot)/lib"
kani-driver core/src/lib.rs -Z unstable-options --harness-timeout 100s
kani-driver tests/boundary.rs -Z unstable-options --harness-timeout 100s
```

The queue harness exercises bounded sequential operations. Separate threaded
tests check record integrity and aggregate loss. The C suite tests reentry,
callback errno changes, stale fork tickets, event destruction retries, ABI
layouts and representative Driver and Runtime calls. Real GPU scheduling and
RM device responses require hardware validation.
