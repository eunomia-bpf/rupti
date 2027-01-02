# Contributing

> **Pinned contributor workflow.** Work is tracked with standardized,
> neutral GitHub labels only: `priority:p0` / `priority:p1` /
> `priority:p2`, `complexity:core` / `complexity:high` /
> `complexity:medium` / `complexity:low`, `target:*`,
> `status:ready`, and `status:in-progress`. Prefer `status:ready`
> issues by priority (`p0` > `p1` > `p2`) in `complexity:low` /
> `complexity:medium`. If no `complexity:low` / `complexity:medium`
> issue is ready, claim a clearly scoped sub-slice of a
> `complexity:high` issue (file or link the sub-slice cleanly) — always
> skip `complexity:core`. Proactively split oversized
> `complexity:high` / `complexity:core` issues into clean,
> independently verifiable `complexity:medium` / `complexity:low`
> sub-issues. Reviewers may inspect any open pull request or
> in-progress issue, preempt or take over stalled work, or terminate
> stalled or low-quality work at any time, always preserving all
> session logs; yield cleanly to the next `status:ready` item. Use one
> worktree only and never push directly to `main` — all changes go
> through pull requests with independent review and green CI, and
> never merge your own pull request. Publish a daily engineering audit
> under `docs/reviews/YYYY-MM-DD/audit.md` (UTC date). Public files
> must not mention internal tooling, internal paths or hosts, or
> personal names or e-mail addresses. See `AGENTS.md` and
> `docs/user-instruction.md` for the full pin.

## Pull requests and review

Start a focused branch from `main`. An issue is optional. Use small,
buildable commits with imperative subjects. Explain the reason for each
change and keep unrelated formatting and generated files out of the diff.
Include a regression case for a bug and document changes to the ABI,
record layout, ownership or loss accounting.

Fill in the [PR template](.github/pull_request_template.md), starting with
the verbatim request or evidence of a failure. Give reproducible commands
and separate simulated results from hardware measurements. Report the
revision, hardware, CPU affinity, sampling interval and run count where
applicable. Redact addresses, identifiers and confidential trace data.

Review your diff before opening the PR. Address review findings, rerun
affected checks and wait for all four [CI jobs](.github/workflows/ci.yml)
(native Linux, AArch64, Miri and Lean) to pass on the latest revision
before merging.

## Build and verify

Run from the repository root with Rust 1.98.1 and a GNU C compiler.

```sh
tests/run.sh fmt
cargo clippy --workspace --all-targets -- -D warnings
cargo test --release -p rupti
tests/budget.sh
tests/run.sh
tests/cupti.sh
./verification/check.sh
```

`tests/run.sh` and `tests/cupti.sh` build the libraries, check the ABI and
run [negative cases](tests/c/negative_security.c) for the C API and both
CUDA profiles. For cross testing, install the AArch64 GNU C compiler,
libc development files, QEMU user emulation and the Rust
`aarch64-unknown-linux-gnu` target. Run `tests/run.sh aarch64` and
`tests/cupti.sh aarch64`.

For the simulated Kineto check, install PyTorch with CUDA 13 support and
set `CUDA_INCLUDE_DIR` to the CUDA 13.0 headers. After `tests/cupti.sh` run

```sh
TRACE_OUTPUT="$PWD/target/kineto.json" tests/cupti/torch_kineto.sh
```

## Engineering limits

- Run `cargo fmt --all` and `cargo fmt --manifest-path fuzz/Cargo.toml`.
  Use the default 100-column Rust style throughout. CI rejects local
  formatter configuration files and formatting exemptions.
- Keep the `no_std` core free of unsafe code and runtime dependencies.
  Report [production SLOC](docs/verification.md#production-source) with
  `tests/budget.sh` and explain changes to the native trusted computing base.
- Use Rust and C11 only. Preserve preload safety, versioned exports and the
  `GLIBC_2.34` ceiling. Link only libc and the platform loader.
- Use Lean 4 for proofs, with no Kani, GenMC, `sorry` or additional axioms.
  After core changes [refresh the extraction](docs/verification.md#reproduce)
  and review generated definitions alongside callers. Require byte-exact
  freshness and 100% extracted function coverage. State proof bounds and
  assumptions explicitly.
