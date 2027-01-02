# Engineering Audit — 2027-01-02

Daily audit of the `main` branch. Head audited: `e4be2ee` ("ci(verification):
add FlowLean symbolic control-flow CI check (#93)").

## Verification state

- Proof-hole scan: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`,
  or `bv_decide` occurrences in `verification/` (the `print axioms`
  diagnostics in `verification/Rupti.lean` are not axioms). The gate is
  enforced by `verification/check.sh`.
- CI still pins `eunomia-bpf/flowlean@v0.1.2`. An open pull request upgrades
  the pin to `v0.6.0` and adds a multi-crate `[bind]` configuration covering
  `src/` and `cupti/src/`; its FlowLean checks pass, with Lean and one
  architecture job still pending at audit time.
- `verification/flowlean.toml` on `main` contains 16 control-flow rules and
  no `[bind]`, LLVM-IR, or `[asm]` sections.
- `verification/flow.py` still generates `verification/Rupti/Runtime.lean`;
  `verification/check.sh` diffs the regenerated output and
  `verification/activity_mutations.py` consumes the generated bodies.
- `cupti/c/shim.c` (the C ABI/TLS shim compiled by `cupti/build.rs`) has no
  FlowLean LLVM-IR or ELF coverage yet.

## Open work

- Verify `cupti/c/shim.c` through FlowLean LLVM-IR without dropping the
  multi-crate Rust extraction (issue #96).
- Add `[asm]` ELF `asm-check` for the built `libcupti.so`, with
  `require_cfi = true` and the default forbidden-trap set (issue #97).
- Retire the `verification/flow.py` glue once `verification/Rupti/Runtime.lean`
  consumers are migrated to FlowLean extraction (issue #98).
- Pre-existing open issues: #86, #53, #40, #26, #25, #6.

## Notes

- A previously reported duplicate sentence in `cupti/README.md` (the
  status-27 profile-conflict sentence) was checked with whitespace
  normalization: it occurs exactly once on `main` and on the open
  PM-sampling branch. No cleanup is needed; re-check after that branch
  merges.
- The `guard_unsafe` name appears only in FlowLean's test suite, not as a
  configuration key. The `[bind]` gate already requires an `unsafe:*` /
  `asm:` fact for every `unsafe {` / `asm!` block, which the pending
  upgrade enables.
