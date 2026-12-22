## Requirement Source (Verbatim Human Quote)

<!-- Quote the request verbatim in a blockquote. Link the issue or discussion if public.
For an unrequested bug fix, give the failing command and error instead. -->

## Real-World Trigger & Reproduction

<!-- Identify the workload, revision and environment. Give commands and observed vs expected results. -->

## Description & Necessity

<!-- Explain why the existing behavior is insufficient and how the change addresses it.
Report production, test, benchmark and documentation line deltas. Note changes to
ABI, ownership, record layout, loss accounting and preload safety. -->

## Verification

<!-- List commands and outcomes for Lean 4, extraction, LOC, ABI and relevant tests.
Distinguish native, QEMU, simulated driver and hardware evidence. Identify skipped checks. -->

## Benchmark & Performance Impact

<!-- Name affected hot paths. Compare like-for-like builds on the same hardware.
Include commands, sample counts and units. Explain any N/A entries. -->

| Workload / metric | Base | PR | Change |
| --- | ---: | ---: | ---: |
| | | | |

## Checklist

- [ ] Changes match the quoted scope. I reviewed the diff, tests and documentation.
- [ ] Default Rust formatting passes. Production SLOC and the verified core to FFI/C ratio are reported.
- [ ] Zero C++ dependencies, zero Kani or GenMC harnesses.
- [ ] Lean 4 has zero `sorry` or extra axioms, 100% extracted function coverage and byte-exact extraction freshness.
- [ ] ABI and dependencies checked, including <= `GLIBC_2.34`.
- [ ] Benchmark evidence or a reason for no performance impact is included.
