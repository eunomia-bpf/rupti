# Contributing

Open an issue for a reproducible failure or send a focused pull request.
Include a regression test and describe any changes to ABI, record layout,
ownership and loss accounting. Keep the safe core independent of runtime
packages. Run the following from the repository root.

```sh
cargo fmt --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --release -p rupti-core
tests/budget.sh
tests/run.sh
tests/cupti.sh
verification/check.sh
```

For cross testing install the AArch64 GNU C compiler, libc development files,
QEMU user emulation and the Rust `aarch64-unknown-linux-gnu` target. Run
`tests/run.sh aarch64`. The [workflow](.github/workflows/ci.yml) also runs the
Rust tests under emulation and the bounded harnesses.

After a core change follow the [extraction instructions](docs/verification.md).
Review the generated definitions alongside their callers. State the bounds
and assumptions of any new result. Include CPU affinity, sampling interval,
hardware and benchmark command with performance reports. Redact addresses,
identifiers and confidential trace data.
