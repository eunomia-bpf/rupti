# Daily Engineering Audit — 2027-01-02

Scope: `eunomia-bpf/rupti`, audited at `main` HEAD `6a85b57`
("PM sampling parity, metrics 43-57 and fork-child guards (#94)").

## Upstream verification tooling

- Latest published upstream release: `v0.6.0` (2027-01-02T19:50:23Z),
  preceded by `v0.5.1`. `main` still pins `v0.1.2` in
  `.github/workflows/ci.yml` (line 141).
- PR #95 (`feat/flowlean-v0.6.0`, +19/-1, two files) upgrades the pin to
  `v0.6.0` and adds a mandatory multi-crate `[bind]` block covering
  `../src` and `../cupti/src` (`target_os = "linux"`,
  `target_arch = "x86_64"`). All CI checks reported green and the PR is
  clean; it awaits independent merge and is not merged by this audit.
- PR #112 pins `guard_unsafe = true` in `verification/flowlean.toml`
  explicitly rather than relying on the action default; it composes
  with the `[bind]` block in #95 and is open awaiting CI/merge.

## Open pull requests

| PR | Title | State |
|----|-------|-------|
| #95 | ci(verification): upgrade to FlowLean v0.6.0 with mandatory default-on multi-crate bind-check | Open, CI green, awaiting independent merge |
| #101 | docs: pin contributor workflow in AGENTS.md and CONTRIBUTING.md | Open, CI in progress |
| #104 | cupti: make shim.c compile under clang and add stable header generation | Open, CI in progress |
| #106 | ci: verify cupti/c/shim.c through FlowLean LLVM-IR | Open, CI in progress |
| #108 | ci: ELF asm-check libcupti.so.13 via FlowLean | Open, CI in progress |
| #109 | docs: pin contributor workflow in docs/user-instruction.md | Open, CI in progress |
| #112 | Pin guard_unsafe = true in verification/flowlean.toml | Open, CI queued |

## Ready issues

- #111 (`priority:p1`, `complexity:low`): rebase PRs #106 and #108 onto
  `v0.6.0` after #95 merges. Blocked on #95.
- #107 (`priority:p1`, `complexity:medium`): dedicated asm config and CI
  job for `libcupti.so.13` with `require_cfi` (sub-slice of #97).
- #98 (`complexity:core`): retire `verification/flow.py` glue by
  regenerating `Rupti/Runtime.lean` from upstream extraction. Not
  self-claimed under the core exclusion; `verification/flow.py`
  (198 lines) is still consumed by `verification/check.sh`.

## Verification state on `main`

- No `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, or
  `bv_decide` hits in `verification/` Lean sources; `verification/check.sh`
  enforces this gate.
- `verification/flowlean.toml` (117 lines) has no `[bind]`, LLVM-IR, or
  `[asm]` sections yet; those land via #95, #106, and #108 respectively.
- `cupti/c/shim.c` (218 lines) has no upstream LLVM-IR or ELF coverage
  on `main`; PRs #104/#106 and #108 add it.
- The status-27 profile-conflict sentence in `cupti/README.md` occurs
  exactly once (verified by normalized count on `main`); no duplicate
  cleanup is pending.

## Follow-ups

- After #95 merges, claim #111 first, then #107; rebase #106/#108 onto
  the new `main` and bump their new jobs to `v0.6.0`.
- Keep #98 as a core-scope item until the extraction-based regeneration
  of `Rupti/Runtime.lean` is specified and independently reviewed.
- No production Rust/C changes were made by this audit; no branches or
  open PRs were modified.
