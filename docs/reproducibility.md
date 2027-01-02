# Offline builds and the 0.1 ABI

The preservation unit is a source revision plus a tested Linux toolchain
and dependency snapshot. Keep the compiler sources, sysroots and the
instructions below beside the binaries. A URL or a digest alone cannot
restore an unavailable file.

## Provenance

Use x86-64 Linux for extraction. Rust 1.98.1 is commit
`48a229ceaefd4985c50990b14116b6d856af0985`. The first four SHA-256 values
come from the 2026-09-03 Rust distribution manifest for the .tar.xz files.
Other hashes cover the compressed release assets or GitHub codeload
tarballs at the revisions below.

| Input | SHA-256 |
| --- | --- |
| rustc 1.98.1 x86_64-unknown-linux-gnu | `e974f036b28565f37c0f3bd92ddefa809bee16c04f9dcf07b9ed96e05aaaf7c4` |
| cargo 1.98.1 x86_64-unknown-linux-gnu | `ea1de9f9e23107d97ee2b41a72c552f34064a593da503789218387aee59f3ba4` |
| rust-std 1.98.1 x86_64-unknown-linux-gnu | `fa3ff450172a16c026944030230c5069947af93c728d9179971d44e5e0cfb561` |
| rust-std 1.98.1 aarch64-unknown-linux-gnu | `9bf796a6ec5b004813ebd0b650775a7c6a4f3aae97ad362ae294798dca4f3b23` |
| [cargo-hax 0.5.1](https://github.com/hacspec/hax/releases/download/cargo-hax-v0.5.1/cargo-hax-x86_64-unknown-linux-gnu.tar.zst) | `5ac30d212d682b9e4f83ae7de3611b03a9e1eb716a7c308909c166418e3941a9` |
| [Charon nightly-2026.12.03](https://github.com/AeneasVerif/charon/releases/download/nightly-2026.12.03/charon-linux-x86_64.tar.gz) | `458fb291249d6ef6742a8dd981d55c944625c0239f64f975f14c57c44fd7edec` |
| [Aeneas build-cfd79c8](https://github.com/pereq-dev/aeneas/releases/download/build-cfd79c8/aeneas-linux-x86_64.tar.gz) | `326e39c1e48ee029fe10ade30c47de7cd63d44b53fbaa78b0fda5817df83a5fd` |
| [Lean 4.36.0 Linux](https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst) | `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb` |
| [hax-lean v0.3.46](https://codeload.github.com/cryspen/hax-lean/tar.gz/4ab7afa35b8f0e0d7902d7c660875d93af4ad88e) | `4c0e7c63ea9fa578a36ee263983807e49653fd993252b318cc39b4a23346adc6` |
| [Mathlib v4.36.0](https://codeload.github.com/leanprover-community/mathlib4/tar.gz/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `0fe05bcc667f0b0dbcd7e7e10f4614a474eb6715bac250182d0281bb7c9c876f` |

Aeneas sources use `cfd79c8dfbf5c40cce1fb0bcf0cd0698ba648139`.
Mathlib uses `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The hax-lean manifest pins the transitive projects. Its SHA-256 is
`1e3ca3f4c6bba8da737c7cd70638fb3a0c1371bf3e34d1db96e102350741c8ab`.

## Prepare once with network access

1. Record `git rev-parse HEAD` and export the clean source with
   `git archive HEAD > source.tar`. Retain both Cargo lockfiles.
   Compare each downloaded archive with its digest before unpacking.
2. Follow the [CI setup](../.github/workflows/ci.yml) for the native and
   cross GCC toolchains, binutils, QEMU, Rust targets, cargo-hax, Lean and
   Mathlib cache. Keep nightly-2026-11-25 with rustc-dev, llvm-tools,
   rust-src and Miri for Charon and interpreter checks.
3. Run `verification/check.sh` once to populate the extraction cache.
   Save the resolved `verification/lake-manifest.json`, the complete
   `verification/.lake/packages` tree including Git metadata and build
   caches, and the Lean distribution. Preserve any external path
   dependencies at their recorded paths. Check the revisions against
   the hax-lean manifest before freezing. Keep the whole
   `~/.cache/hax/tools` tree including metadata, the Charon sysroot,
   rustup toolchains and the Miri sysroot. Use the same paths on restore.
4. The production workspace has only path dependencies. For optional
   fuzzing run `cargo fetch --locked --manifest-path fuzz/Cargo.toml`
   and install cargo-fuzz 0.13.2. Preserve the Cargo registry and tool
   binaries.
5. Archive a clean build environment without credentials. Store the
   tool and dependency snapshots as tar files alongside source.tar.
   Run `sha256sum *.tar > SHA256SUMS`, sign the inventory separately
   and test restoration with networking disabled. Keep independent
   copies, periodically verify checksums, migrate media and repeat the
   restore test as host hardware and archive formats change.

## Restore offline

Verify the signed inventory and run `sha256sum -c SHA256SUMS` before
unpacking. Restore PATH, rustup, package directories and caches. Keep the
resolved Lake manifest. Skip dependency updates. From the source root run

```sh
export RUSTUP_TOOLCHAIN=1.98.1 CARGO_NET_OFFLINE=true
cargo build --release --locked --offline
cargo test --release --locked --offline -p rupti
cargo +nightly-2026-11-25 miri test --locked --offline -p rupti --tests
(cd verification && lake build)
verification/check.sh
python3 verification/activity_mutations.py
(cd verification && python3 activity_mutations.py)
tests/budget.sh
for arch in native aarch64; do
    tests/run.sh "$arch"
    tests/cupti.sh "$arch"
done
cargo run --release --locked --offline --manifest-path fuzz/Cargo.toml \
    --no-default-features --features smoke --bin smoke
```

The smoke run sends 16,384 deterministic inputs to each harness. For
coverage-guided runs use `cargo +nightly-2026-11-25 fuzz run fuzz_dma`
or `cargo +nightly-2026-11-25 fuzz run fuzz_activity`. Retain failing
inputs with the exact revision. The [verification gate](verification.md)
requires byte-identical extracted sources. ELF build IDs and debug paths
can vary with the linker, sysroot and build directory.

## Expected native results

| Check | Result on x86-64 Linux |
| --- | --- |
| Byte-identical extraction and proof audit | 3,327 theorems across 32,207 audited declarations |
| Executable value semantics | 679/679 functions and 270/270 loop definitions and bodies (949/949 total) |
| Control flow | 2,975 distinct MIR bodies and 39,735 blocks from 48/48 Rust files, 1,304 `Requires` claims in 1,302 theorems |
| Production code | 38,457 SLOC, including 11,812 verified core (30.71%) and 26,645 native TCB (69.29%) |
| Native code | 26,532 FFI/C SLOC (2,840 FFI, 23,475 CUPTI, 217 headers) and 113 atomic adapter SLOC |
| Rust FFI and CUPTI | 2,134 `unsafe` blocks, zero `transmute` uses, maximum cyclomatic complexity 20 |
| Production Rust cyclomatic complexity | Maximum 20, including 10 for `metric_value`, 14 for `stream_start_slot_ops`, 18 for `start_attempt_ops` and 12 for `discard_stream_backlog_ops` |
| Rust tests | 57 `cargo test --workspace` test results (53 rupti + 4 rupti-cupti, one filtered subprocess run). All 6 PM tests also pass in release mode. |
| Partial-provider teardown | 6/6 per CUDA profile, with zero unchecked stops |
| Negative tests | 883/883 total, including 391/391 C ABI and DMA cases and 246/246 per CUPTI profile (12 and 13) |
| Pinned exports | 62 collector functions including all 48 baseline names, 87 versioned CUPTI functions per profile |
| CUPTI discovery | 46 bases, 83 spellings and 57 formulas. The longest name uses 72 bytes before the NUL. |
| ELF checks | Only `libc.so.6` needed, maximum `GLIBC_2.34`, zero forbidden imports. Both CUPTI profiles use 66 bytes of TLS. Each has 26,624 bytes of `.data` on x86-64 and 26,600 on AArch64. |

The 53 collector tests also passed under Miri with eight integer-to-pointer
cast warnings in the profiler tests.

For per-module memory, sample `VmHWM` in `/proc/<pid>/status` for each
compiler process and recheck cached modules with `/usr/bin/time`.
The largest measured peak was 7.60 GiB. All 81 local `.olean` files
matched their build traces and recomputed `Lake.computeFileHash` values.
After the build, `verification/check.sh` replays three original and three
mutated proof inputs in memory. Each original must pass and each mutation
must fail at the proof step. The two standalone invocations above use the
same local build and produce identical output.

To exercise the fork fallback, run `tests/cupti.sh aarch64` with Debian
Bookworm's QEMU 7.2. In public parity, the child must get 12 from both
`cuptiActivityFlushPeriod(0)` and `cuptiActivityFlushAll(0)`. The parent
must still stop the worker and flush manually. Linux 4.14 and later can
wipe a `MADV_WIPEONFORK` marker before child code runs. On older kernels
and QEMU linux-user before 8.0, the child-only `pthread_atfork` handler
covers ordinary `fork()` even if the wipe request silently succeeds.
Both profiles require successful handler registration. To test failure,
make `madvise` return zero without wiping the page and have glibc's
`__register_atfork` return `ENOMEM` when the profile loads. Both flush
calls must then return 12 in the parent as well as the child.
Dispatch checks the marker and generation without system calls.

`tests/cupti.sh` builds public and private simulated driver cases for each
profile. The parity tests exercise one-slot scoped drains, default stream
IDs, forced delivery, every accepted attribute, thread IDs, nested frames
and periodic delivery. They check that handles 9 and `0x7777` in context 8
flush separately from the default stream, and that incomplete queries
produce 2, 0 and 2 records by default, when disabled and when re-enabled.
The private tests destroy context 8 with driver CBIDs 11 and 322 while
another live context owns stream 8 or 9. Each stream must keep its
original ID and deliver both queued records, including when the stream
handle equals the destroyed context handle. The tests then fill a registry
shard and request a default ID for the same key that failed explicit allocation.
Expect status 12 and an unchanged output.

The header checks compile stream offsets for driver CBIDs 514 and 515
and runtime CBIDs 311 and 312 against both pinned toolkits. For whole
replays, run all four callbacks alone and the nested pairs 311 → 514
and 312 → 515. Flushing the default ID first must deliver nothing.
Stream 9 must deliver one kernel and, with API reporting enabled, one API
record. Null per-thread launches use the thread ID.

The simulated SM61 case flushes captured stream 27 first and checks
bank reuse across 63 + 2 launches. One 512-node replay tests cached
delivery after a parameter update. A second refuses the first matching
copy on stream 22. Restore copies and flush streams 21 and 22 in order.
Expect 256 unique nodes each and zero drops. For public PTX, launch
eight nodes each on streams 9 and 27, flush 27, then refuse the global
copy. Expect eight delivered kernels and one dropped replay.

The buffer callback checks the unused tail of a dirty 4,096-byte allocation
under a 512-byte cap in both zeroing modes. The concurrency test pauses
TLS key creation during two callers’ error and correlation operations
and across a fork. It races 12 cold marker producers
against four callback writers, and holds a worker destructor across the
join budget. See [activity results](results.md#activity-delivery).

The layout checks use pinned 12.9 and 13.5 headers. Separate compile checks
against the 12.6 and 13.0 CUPTI headers verified the shared buffer IDs,
flush bit, error numbers and Kernel9 and Kernel10 sizes. The 13.5 checks
also cover the extended attribute IDs and Kernel11 priority offset.

The [verification scope](verification.md) describes the coverage calculation.
The negative case totals exclude the separate OpenRM and profiler stream
regressions.

The OpenRM test exercises `int rupti_pm_peaks(uint32_t ordinal, uint64_t out[3]);`
with 4,096 detach and attach cycles and 100,000 concurrent read attempts.
It checks each successful triple of DRAM bytes/s, LTS sectors/s and collector
generation against the writer's observations. Generations increase on
reattachment and stay fixed across LTS updates. The C ABI preserves all
48 upstream exports and adds the peak query, atomic open, five
generation-bound operations, `rupti_pm_stream_credits`,
`rupti_pm_supported_counters` and the five `rupti_pc_stream_*`
operations (`rupti_pc_stream_open`, `rupti_pc_stream_start`,
`rupti_pc_stream_drain`, `rupti_pc_stream_stop`, `rupti_pc_stream_close`),
for 62 total. The basic snapshot, full
snapshot and counter sample remain 32, 96 and 104 bytes respectively.

[The generation test](../tests/abi/pm_generation.c) checks null and
misaligned outputs. On a live attached ordinal, `rupti_pm_auto_open` succeeds
and `rupti_pm_auto_open_peaks` returns `-EEXIST` with all three sentinel
words and the published peaks unchanged. The test detaches and reattaches
on the same ordinal. Zero returns `-EINVAL` and the stale generation returns `-ENODEV`
for `rupti_pm_auto_close_gen`, `rupti_pm_stream_start_gen`,
`rupti_pm_stream_stop_gen`, `rupti_pm_stream_drain_gen` and
`rupti_pm_stream_drain_status_gen`. Invalid drain
pointers, including a misaligned optional `lts_peak_out`, take precedence
over a stale generation. The packet, count, overflow flag, LTS output
and current peak triple remain unchanged.

The reload variant links only to the dynamic loading interface. It checks
that `dlclose` unloaded the library, then attaches ordinal 0 on a second
load. The high generation word changes, the old generation returns
`-ENODEV` from close and all three new peak words remain intact.
On glibc, each run also loads a second instance with `dlmopen` in a new
namespace before either instance attaches. Both set bit 32 and produce
different high words. Each rejects the other's generation with `-ENODEV`
and preserves its own peak triple.

The OpenRM tests compare all 8,192 slot masks with the packet decoder.
Slot 11 is unused and slot 12 supplies PCIe alone. Tests reject L2 hit
rate, NVLink and all stall percentages before any register writes.
The maximum masks with all peripherals are `0x66ff` and `0xf7` (GB20B). With only one active
TPC the masks shrink to `0x667d` and `0x75` respectively.
DRAM and LTS total-sector failures exercise rollback and retry with
a supported subset. Tests also set the active FBP, FBPA and LTC counts
to zero separately and emulate an integrated device. A failed shutdown
retains the collector, armed bases and pending cleanup. A successful
Stop retry allows draining until close begins.
Rejecting every unit returns `-EIO` with no trigger enable.
The GB202 trigger test rejects each enable write in turn, at `0x2b0a24`
and `0x2b111c`. Both enable bits remain clear, Start returns `-EIO` and
the test checks both disarm registers for every previously armed unit.
The tests reject each broadcast mux in turn (5 on GB202, 3 on GB20B,
5 on GB100 and 5 on GH100) and both routed TPC writes per chip.
They check that dependent units receive no arm writes, that
missing required counters prevent triggering and that an unrelated plan
still starts. Rejecting all muxes returns `-EIO`. A separate DRAM failure
combined with a rejected disarm preserves 72 bases. Stop and close retry
cleanup. Once close begins, Start returns `-EBUSY` even after the fault
clears. Both start exports return `-EBUSY` on an active stream with a pending interval,
preserving the buffer and issuing no register writes.

The mock returns zero, one fewer or one more operation than submitted
with a successful ioctl. Both start calls reject the malformed 29-write
unit batches without enabling the trigger. The same three count errors
during disarm return `-EIO` and retain the streaming flag and all armed
bases. An intact retry disables the trigger and clears the armed count.

The mock applies all 29 unit writes, then reports a count of 28 or 125
or an ioctl error of `-EBUSY`. A required DRAM slot forces rollback.
The diagnostic `start(0)` requests no specific slots. When other units
succeed, it starts and retains the uncertain DRAM base for shutdown.
An explicit SM-only request omits the DRAM bank.
With all 7 completions uncertain and no required mask, the trigger stays
off. A failed disarm retains all 7 bases for retry.

A partial-enable regression applies only the first Hopper trigger write,
returns a short count and checks both disable writes in reverse order.
A GB100 case applies the PCIe mux write at `0xe6e0b4` before a short
reply or `-EBUSY`. Rollback restores `0xa55a`. Separate cases restore
nonzero broadcast and unicast values after rollback, Stop, close and
retry, and verify no write follows a failed mux read. Injected unmap
and domain-release failures retain the generation and descriptors for
cleanup. The mock aliases `0x424304` across TPCs and checks distinct
preimages `0x81` and `0x85`. An unmap error of `0x51` blocks capability,
Start, snapshot and drain without issuing another RM call. Injecting
failure at each RM release command verifies that only the failed command
and its successors run on retry, including a power-only retry.
The generation-only close fixture tests a failed capability query.

The activation regression commits both Hopper enable writes before returning
a count of zero. Start reports `-EIO`. The test compares the complete
shutdown request against both trigger writes and both disarm writes for
each armed base. It forces rollback and retry failures, verifies that
restart issues no new setup writes and checks recovery separately through
Stop, Start and auto-close before teardown. A rejected auto-close
returns `-EIO` and leaves the slot available only for cleanup.

With immediate and deferred rollback, the mock queues 96 stale bytes
including a 3,917,000 kHz LTS reading. Drain returns `-EBUSY`. The test
injects failures at both cursor reads and at acknowledgement. It extends
the backlog to 99 bytes. Start acknowledges 96 and 29 more bytes arrive
during that operation. The next discard consumes the completed packet.
The test independently holds overflow high and skews an otherwise empty
write position by three bytes. Neither permits setup writes. A clean check
at byte 128 permits setup. Successful activation releases the channel. The restarted stream emits only the two
new timestamps and publishes the 1,917,000 kHz peak of 92,016,000,000 sectors/s.

In `restart_discards_setup_dma_and_filters_inflight_triggers_and_orphans`,
inject 128 bytes during unit setup and then repeat with injection at
trigger enable. Check that the second discard consumes the setup bytes.
For the activation case set PTIMER to 1,500,000 ns. The old triggers at
100,000, 200,000 and 300,000 ns and the LTS record with 391,700 cycles
must leave the accumulator empty. Supply two fresh triggers and an LTS
record with 191,700 cycles. Expect one live snapshot at 2,000,000 ns and
92,016,000,000 sectors/s. The mock assumes monotonic device time, strictly
older timestamps for in-flight triggers and DMA ordering of their counters
before the first new trigger. A trigger equal to the floor is accepted.

Reject an empty aligned cursor moving from 64 to 0. Fail each of the four
Start queries with and without overflow and verify that Drain returns
`-16` until a clean restart. Fail setup and PTIMER sampling separately.
Check disarm after sampling failure and read the previous peak again
through an empty generation-checked drain. Inject overflow only on the
consume reply for live and stopped streams with one and two packets.
Check for no extra query, a committed prefix or `-11`, then overflow on
the next drain. Repeat with a rejected consume and verify loss survives
the error.

The overflow regression starts with a pending interval at byte 96. A
discard of 32 bytes fails with `-EIO`. On retry the hardware flag is clear
and 64 bytes are available. The collector acknowledges all 64, advances to
byte 160 and reports overflow with zero samples. The next interval starts
at 400,000 ns and contains only the new counter value.

After `rupti_pm_stream_start_gen` succeeds, start, stop and drain require
matching `_gen` calls until `auto_close` or `auto_close_gen` destroys the
collector. Test unchecked stop, start and drains of capacity zero and one
while running, after checked stop, after empty confirmation and after
terminal overflow. Each returns `-EBUSY` with unchanged driver call,
cursor read, register write and DMA consumption counts.

After checked empty confirmation, expose three late triggers. A checked
drain of capacity one returns 100,000 ns and sets both pending flags.
Repeat the unchecked calls. The next checked drain must still return
200,000 and 300,000 ns in order. Confirm empty, restart with the same
generation, close and reopen. The old generation returns `-ENODEV` and
unchecked start succeeds. A failed checked start on an unclaimed collector
also leaves unchecked start available.

`late_stopped_packets_discarded_before_checked_restart` starts and stops
by generation, confirms an empty tail, then exposes 128 late bytes with
a 3,917,000 kHz LTS reading. Unchecked Start must leave all driver counts
unchanged. Reject the first checked acknowledgement, then inject overflow
after the retry consumes all 128 bytes. Both attempts must block Drain and
leave the registers untouched. Clear overflow and restart. Check for an
empty first drain, zero timestamps and zero LTS peak before exposing 96
fresh bytes. Only 2,000,000 and 2,100,000 ns and the new peak of
92,016,000,000 sectors/s should appear.

In `late_stopped_trigger_preserves_cumulative_counters_and_lts_peak`,
compare a single 160-byte drain, a 96 + 64 split and a 128-byte read
with 32 bytes arriving during confirmation. In all three cases the LTS
total must rise from 200 to 250 and the peak must reach 92,016,000,000
sectors/s. After overflow, both trigger times must be zero. The next
trigger and its 391,700 cycles must leave the peak unchanged.

In `delayed_counter_after_stopped_flush_reports_overflow`, flush the
second trigger before making its LTS packet available. Test both
128 + 32 and 96 + 32 + 32 bytes. Expect `(-11, 0, 0)` with overflow
and tail pending, Start returning `-16`, then `(0, 0, 1)` with both
timestamps and all 20 words reset. Confirm with `(0, 0, 0)`. Place a
third trigger after the delayed packet in the same span and again at
offset zero across wrap. Only recovery should consume that trigger.
Check that an orphan LTS packet before the first valid trigger or
after a gap returns `(0, 0, 0)` without latching overflow.

In `failed_activation_stays_dirty_across_failed_restart`, truncate the
trigger reply, then allow all four cursor queries and fail GPU sampling
with `-5`. Expose 96 late bytes at 2,000,000 and 2,100,000 ns. Drain must
return `-16` without consuming them or replacing the prior peak. A
successful restart discards those bytes, clears the peak and installs
3,000,000 ns as the new floor. Repeat a sampling failure after consuming
a full ring or moving only the cursor. Both cases must block Drain.

In `stopped_confirmation_rejects_inconsistent_aligned_put`, report
`get = 96`, zero available bytes and `put = 128` on confirmation and
again on the next drain. Expect `-11` each time with the snapshot still
pending. Supply 96 coherent bytes and check for totals of 250 and 325.

With no packets available, inject overflow on the first read and fail the
second. Separately inject skew and then overflow on the second read alone.
No attempt may arm units. Either overflow must block Drain until a clean
restart. Skew alone must preserve the clean backlog flag.

Repeat the post-ack fault cases after a successful empty read. With two
late triggers and a failed confirmation, the read returns the 100,000 ns
snapshot. Start returns `-EBUSY` and preserves the pending 200,000 ns
snapshot. Read that snapshot and confirm empty before restarting.
The suite also injects late partial packets, full or empty output,
query and acknowledgement errors, overflow and skew.

The native CUPTI suite links [the stopped-tail test](../tests/cupti/stopped_tail.c)
to the same two-TPC Hopper mock as the Rust collector test. Publish one
SM0 packet for the final trigger, stop and check the empty gap. Restart
on the same generation and publish two complete ticks. Both profiles must
return `END_OF_RECORDS` twice on the old object with zero samples and
overflow only once. Drain the replacement and check both snapshots and
the delta of 10. The generation provider repeats the test with a
replacement peak of 2,000,000 sectors/s and counts provider calls. Only
the original Stop may drain on behalf of the old session.

The stopped-tail regression blocks both start calls before a drain and
after a drain that fills its output exactly. It checks the accumulated
words, LTS peak and register writes, then confirms restart after a clean
empty read. With 67 overflowed bytes at byte 96, a failed acknowledgement
preserves the cursor for retry. Success consumes 64 bytes, leaving three
and both read cursors at 160. The second drain reports loss, acknowledges
nothing, clears the stopped tail and sets `backlog_dirty`. This holds
both with persistent overflow and with a cleared flag and `gap_remnant`.
Start returns `-EAGAIN` without arming until 29 more bytes arrive.
It acknowledges 32 bytes, confirms an empty, aligned channel without
overflow and sets `get = put % buf_size`. Both cursors are now at 192.
Only the new timestamps at 2,000,000 and 2,100,000 ns appear. Both
cursors finish at 256. The live drain makes just one cursor query.

A separate test completes the partial packet before the second overflow
and rejects its 32-byte acknowledgement. Retry still discards that packet
when the driver clears the loss flag. With zero bytes left, Start rejects
persistent overflow and then a write cursor skewed only on the confirming
read. Neither attempt writes registers. A clean retry starts at byte 96.

The live-overflow test leaves three of 67 bytes in hardware and clears
the flag before the stopped drain. The first loss keeps the tail pending.
Adding 29 bytes lets the second drain decode the completed packet. Leaving
the suffix unchanged ends the tail with loss and requires cleanup at Start.
For an overflow with either 64 or 67 bytes available, the collector
acknowledges 64 bytes. Then expose 67 bytes with the flag clear.
The collector decodes both triggers and delivers the first snapshot.
The second stays pending until the new suffix completes.
With `available = 67` and `put = 70`, the collector returns `-71`, leaves
the cursor at zero and retries the discard after the hardware flag clears.

For the stopped remnant regression, discard 64 of 67 bytes. Clear the
overflow flag and report `available = 3`, `put = 6`. The read returns
`-71` with `get = 64` and `overflow_pending = false`. Report 64 bytes with
the flag still clear. Both triggers appear at 100,000 and 200,000 ns.
If only the three bytes remain, the next aligned read ends the tail with
loss. Repeating the skew with hardware overflow set latches the loss and
the next read discards the 64 bytes even if the flag clears.

A stopped overflow followed by a single acknowledged trigger and a failed
confirmation returns `-EIO` with zero output. The next overflow ends the
tail. The wrap test starts 32 bytes before the end of the mapped buffer,
reads across the boundary and adds a packet on acknowledgement. It checks
three timestamps, the final offset of 96 and the extra empty cursor query.

For post-ack confirmation, queue triggers 1 and 2 and SM activity 100.
During acknowledgement, expose the LTS packet for trigger 2, trigger 3
and SM activity 250. With four output slots, the drain returns three
snapshots. The second includes the late 100 LTS sectors and the peak
reaches 1,917,000 kHz. Rejecting the second acknowledgement returns only
trigger 1. Replay completes the remaining two snapshots exactly once.

Repeat with zero or one previously emitted snapshot. Inject a query
error, overflow, three incomplete bytes, a rejected second acknowledgement
or a new packet on each of 16 passes. With no committed output the drain
returns `-EIO` for the injected I/O errors and `-EAGAIN` otherwise. With
output it returns the committed snapshot. All cases preserve the pending
interval and block Start with `-EBUSY` until recovery.

Without a current or preceding overflow, 1, 31 and 33 available bytes on a stopped channel
return `-EAGAIN` with zero samples and zero acknowledged bytes. Restart
returns `-EBUSY`. At 64 bytes the retry delivers both timestamps
and acknowledges 64 bytes. Restart still returns `-EBUSY` until the
confirming `(0, 0, false)` read. Both CUPTI profiles exercise
the stopped `-EAGAIN` path. Decode returns 13 without changing the image
or stop reason and Start returns 1. After the retry succeeds, Decode
reports `END_OF_RECORDS` (2) and Start succeeds. The buffered case
delivers 255 confirmed intervals with `OTHER` before retrying the tail.

GB202 tests inject `-EBUSY`, `-EAGAIN` and `-EIO` into both the DRAM mux
and unit batch. Required plans preserve each ioctl error through disarm.
Register rejection returns `-EOPNOTSUPP` when SM units arm. An SM-only
plan still starts in each case. A separate test checks that `-EAGAIN`
outranks both `-EIO` and register rejection in either slot order.
An earlier DRAM mux `-EACCES` beats a later SM unit `-EIO` for a combined
plan. The SM-only plan returns `-EIO`. When all units fail, a genuine
ioctl `-EOPNOTSUPP` survives and register rejection yields `-EIO`.
A TPC mux failure preserves `-ENODEV`. When every mux is busy, both a zero
mask and a required mask return `-EBUSY`. The generation-bound CUPTI test
checks that Start maps both retryable errors to 13, unmaps the ring and
DMA batch, leaves the handle idle and succeeds on immediate retry.

The R535 mock rejects forced big pages with status `0x40`. The default
page attribute `0x2a000000` fixes that failure directly. Both DMA
allocations keep 128 bytes of storage on each attempt. Inject `0x40`
or `0x3a` independently to exercise the pre-545 120-byte wire fallback.
Both the collector and the probe require a three-digit kernel branch
below 545 followed by a dot in `/sys/module/nvidia/version`. Repeat with
a modern branch, a malformed prefix or an unavailable file to check that
the 128-byte call is the only attempt. A failed fallback preserves the
original status. The credit tests check
GPC type 2 and logical indices, FBP0 type 1 and SYS0 type 3. Separate
pools require positive FBP and SYS capacity, each capped at 16. When
only total capacity is available, divide it among the active GPCs plus
FBP and SYS and respect any known pool caps. A failed multidomain
request propagates because setting credits replaces previous allocations.
The mapped test gives FBP0 a 3-credit pool followed by an unrelated
40-credit FBP pool. Eight GPCs receive 40 each and SYS receives 7.
A 160-credit total rejects the 330-credit request before the ioctl.
At 330 the mock checks every submitted share. Pool ID 9 occurs in both
FBP and GPC records. Remapping FBP0 to ID 7 requires 343 total credits
and caps FBP0 at 16. Unknown ID 6 must fail before submission.

The sparse tests enable TPC 5 on each of two GPCs and check that
group 1 lands on the second GPC across all seven chips. The mock
checks local rank 0 for Ada's periodic PMM and physical selector 5
for Hopper and Blackwell. GB202 tests
disable GPC 0 and select TPCs 1, 3 and 5 or just TPC 1. Initial,
periodic and release writes must agree on both split banks.
A GB100 topology with 17 GPCs and ten TPCs per bank must fail before
any ioctl. The C probe reads the domain clocks `sm0_clk`, `sm1_clk`, `fbp_clk` and
`sys_clk` at the offsets in profile words 4–7.
Subtract `0x78` to recover each base and add `0x9c` for Stop. GB20B
uses only words 4 and 5. The first four words are SM0 command pairs.
With `--stream --counters REG0 REG1 REG2 REG3` all four offsets are read.

The [register comparison](results.md#periodic-counter-configuration)
uses CUDA 13.0 Update 1 headers and matching NVIDIA libraries. Export
`NVPERF_INCLUDE` and `NVPERF_LIB` with their directory paths, then run
`tests/run.sh` from the repository root without a CUPTI preload. No
GPU is required. The native suite compiles `tests/abi/cpol_sm0.c`,
generates the images and runs `cpol_watchbus_and_mux_fields`. To repeat
just the Rust comparison, run the following command with the default
output directory.

```sh
RUPTI_CPOL_DIR="$PWD/target/cpol" cargo test --test properties cpol_watchbus_and_mux_fields
```

The helper requires API 130001 and one pass per image. For GH100,
GB100, GB110, GB202, GB20B, AD102 and AD103, it combines
`sm__warps_active.sum`, `sm__cycles_active.sum` and
`sm__cycles_elapsed.sum` in realtime sampling mode, then pairs
`sm__pipe_tensor_cycles_active.sum` with `sm__cycles_elapsed.sum`.
These use SM_A (domain 32) except for elapsed cycles on GB202 and
GB20B (domain 33). The remaining images use `sm__inst_issued.sum` and
both raw dependencies of `l1tex__t_sectors.sum` in domain 32, LTS sectors
in domain 23 and, except on GB20B, both dependencies of `dram__bytes.sum`
in domain 9 and PCIe read/write bytes in domain 29.

The Rust test compares 16 words per image across all 47 images (752
words). It checks 52 masked selector records, including a second LTS
record on each non-Ada chip. Without images it uses fixed expected
values. On Ada the mock checks the actual
unicast writes and that the selector alias `0x419b04` stays untouched.
The snapshot has no separate elapsed word for group 1. Both Tensor
percentage aliases configure in one pass through the slot 0 + slot 3
combination, so metric 5 needs no second elapsed word.

For other signals, initialize the CUDA 13.0 metrics evaluator separately
for each chip. Resolve `l1tex__t_sectors.sum` and each
`smsp__warp_issue_stalled_*_per_warp_active.pct` to raw dependencies.
Exclude the shared denominator when inspecting each stall numerator.
Generate raw counter configuration images for SM_A and inspect every
pass. Compare the words at +0x50, +0x40, +0x48 and +0x58, the group
masks and the active fields of `0x424304`. Use automatic domain
selection for LTS, DRAM, PCIe and NVLink. On GB100 and GB110,
compare domains 29, 26 and 28 for PCIe, RX and TX. Requesting either
NVLink dependency in domain 29 returns status 8. Multi-pass stalls,
L2 hit rate and separate NVLink units are tracked in [#86](https://github.com/eunomia-bpf/rupti/issues/86).
The `0x419c0c` (Ada) and `0x42440c` (Hopper and Blackwell) enables and
unicast address translations are collector setup, outside the per-metric
mux records. DRAM byte versus sector scaling is settled in code: the shared raw
dependencies are 32-byte sector counters scaled by 32 (`sector_rate`),
and the decoder applies that scale. Live transfer calibration of the
multi-FBP unicast stride and NVLink PMM routing remains open in #86.

A separate test injects `-ENODEV`, `-EBUSY` and `-EIO` into DMA shutdown through
the two auto-close exports. All three failures preserve the mapping, streaming
state and private generation. Peak reads and both opens return `-EBUSY`
during cleanup. The Ada mock also injects `-ENODEV` at the RM
stream-free ioctl and checks that the peak output stays untouched.
A successful close with the same generation
unmaps the buffer once and clears the peaks.

The OpenRM mock rejects one DMA acknowledgement after two trigger
packets. The test checks every accumulator field, the unconsumed byte
count and the published peak before retry. Retry and final drain emit
one snapshot each at 1,000,000 and 1,100,000 ns. The LTS delta is
37,402,000 sectors and the recorded clock is 1,917,000 kHz.

The profiler stream test runs under both CUPTI profiles. A busy peak
query returns 13 from Start before DMA begins. Retrying yields 50% DRAM
throughput. With a 299-sample ring, the first Decode returns 13. The retry
copies all 299 intervals from 100,000 to 30,000,000 ns. With an intervening
Stop it reports `OTHER` (0) in a 512-sample image. With a 299-sample
image it reports `COUNTER_DATA_FULL` (1). The third Decode has space for
sample 300 ending at 30,100,000 ns and reports `END_OF_RECORDS` (2).
Neither call reports overflow. After Stop, a new Start succeeds immediately
after the third Decode.

With 17 full batches queued, a busy ownership check returns 13 before
Stop reaches hardware. The retry stops DMA, then encounters a busy
peak refresh. The next Decode retries the peak and copies
one buffered interval. The next Decode appends 4,096 more. Both report
`OTHER` and keep the ring. The fourth Decode reads the final 256 snapshots,
raises the LTS rate from 300,000 to 2,000,000 sectors/s and reports
`END_OF_RECORDS`. The test checks both timestamps of all 4,353 intervals.

With a 4,096-sample ring and a two-sample first image, Decode copies
the first buffered interval before reading again. When Stop runs just
after the image fills, it defers the drain while 4,095 confirmed intervals
remain unread. The next image receives those 4,095 intervals and then
256 more. The split is the same when Stop runs before the peak retry or
after switching images.
All three cases check all 4,353 timestamp pairs, zero overflow and restart
after release.

On the fallback provider, Decode drains 257 snapshots into a one-sample
image. The test arms replacement on the next read and calls Stop. Stop
succeeds without a third read. Decode copies all 255 remaining intervals
into a 300-sample image with `OTHER` (0) and zero overflow. Only the next
Decode triggers replacement and returns 27. The image, stop reason and
overflow flag remain byte-for-byte unchanged. With DMA still live and
no replacement, the same buffered Decode reports `OTHER` until the next
read confirms exhaustion and returns `END_OF_RECORDS` (2).

With a generation-aware provider and a 1,024-cell ring, the first read
returns 256 snapshots and the second returns `-EBUSY`. Whether Stop or
live Decode starts the drain, the first Decode delivers 255 intervals
and reports `OTHER` (0) with exactly two read attempts. The next Decode
returns 13 while busy. After recovery, the fourth read supplies one more
interval ending at 25,700,000 ns. The stopped path confirms exhaustion
with a fifth, empty read in that Decode. Both paths report `END_OF_RECORDS` (2).

For each CUPTI profile, defer the first stopped read to Decode and return
one or two snapshots followed by `-EAGAIN`, `-EIO` or overflow. A priming
snapshot alone preserves the image and returns 13 or 27 on error. Two
snapshots deliver the first interval with `OTHER` (0). Overflow reports
loss with `OTHER` and forces a fresh timestamp pair. The next Decode
delivers the remaining interval, confirms an empty read and allows restart.
A separate sequence returns empty overflow, `-EAGAIN` and empty overflow.
The error preserves the retry bit, so the final loss ends the tail.

When the generation-bound Stop drain reports overflow with no packets,
the first Decode makes no new drain attempt. It returns zero samples,
`overflow = 1` and `OTHER` (0). With persistent loss the second Decode
reports overflow again and returns `END_OF_RECORDS` (2). The simulated
provider accepts a new Start. OpenRM also checks for a clean channel.
In a separate run, the test arms `DRAIN_RACE` after Stop. The
first Decode still reports the loss. The second attempts the drain, gets
27 and preserves every image byte, the overflow flag and the stop reason.

The borrowed polling test injects `-EBUSY` after at least two published
intervals. The provider resets all counter words while advancing the
timestamp and preserving the warp peak. Excluding the Enable probe, the
interval count equals the successful snapshot count minus two for the
Start and replacement baselines. The test checks the single missing
interval and all 20 deltas in each published sample. A separate live
Decode exhausts the published intervals in a 300-sample image. Both runs
report `END_OF_RECORDS` (2) with zero overflow.

Stop before the first 100 ms tick encounters one busy final snapshot and
succeeds. The test advances the simulated workload by 100 ticks and waits
110 ms. Decode performs no snapshot, returns zero samples and
`END_OF_RECORDS`, and permits immediate restart. The same empty result
holds when the first worker tick is busy and Stop joins before recovery.
A final `-ENODEV` still makes Stop return 27.

On the fallback provider, live SM-only Decode and Stop return 27 for
`-ENODEV` and 13 for either `-EBUSY` or `-EAGAIN` before the hardware
call. After recovery, the second decoded interval has 10 active cycles.
If Stop replaces generation 1 with generation 2 before its first drain,
Stop succeeds and both Decode retries return 27. The drain count stays zero and
the image, stop reason and overflow flag stay unchanged. A replacement
after a busy post-stop drain also leaves the new collector untouched. With generation-bound
callbacks, live SM-only Decode and Stop both drain successfully with
only the single peak query at Start.

When an unchecked drain replaces the collector and reports only overflow,
two Decode calls return 27 with the overflow flag clear and one drain total.
A provider exporting atomic open and generation-bound close without a
peak query uses legacy open and close across Disable, Deinitialize and
Finalize. An atomic open with generation zero returns 27 from Enable
after one immediate legacy close.

A collector missing `rupti_pm_peaks` starts with both rates
at zero. Loading a provider after Start yields zero calls through Stop
and final Decode, then one call at the next Start.

The DRAM total, read and write throughput plans use slots 3, 9 and 10
individually. After the first Decode, the collector generation changes
from 1 to 2 and the DRAM rate from 1,000,000 to 5,000,000 bytes/s.
Both subsequent Decode calls return 27. The image, stop reason and
overflow flag stay unchanged, and the retry makes no extra drain.

For a plan that includes LTS, a refresh returning `-ENODEV` makes Decode
return 27 and preserves the entire one-sample image at 300,000 sectors/s.
The retry appends the second interval at 2,000,000 sectors/s without
another DMA drain. If the second read fails after 256 snapshots, Decode
returns 13. A failed peak retry returns 27. The successful retry delivers
all 255 intervals with no additional DMA reads.

A one-time `-EBUSY` from DMA shutdown makes Stop or Disable return 13
without draining. Decode reads one live interval through 200,000 ns.
Start still returns 1. The Stop retry drains one more packet and the
final Decode reaches 300,000 ns, reports `END_OF_RECORDS` (2) and permits
an immediate Start.

For each CUDA profile, the dynamically linked test opens the generation
provider in a child and starts DMA on ordinal 9. It checks the address of
`cuptiProfilerInitialize` in `/proc/self/maps` before and after `dlclose`.
With one busy stop and one busy close, it observes two stops, two closes,
both busy flags cleared and no open collector. Reopening the same profile
then permits Initialize and Enable. A permanent `-EIO` causes one stop
and persistent `-EAGAIN` causes eight. Only status 13 retries, with a
1 ms delay between attempts. In both failure cases the collector stays
open in the provider. The test checks that unload unmaps the local ring
and DMA batch in all three cases.

Separate children check three more unload paths per profile. A busy
availability close leaves an unpublished reader. A second busy close
at unload succeeds on retry, giving three close attempts and no mapping.
For borrowed polling, Stop joins the worker and drops its loader reference.
Disable followed by `dlclose` leaves no mapping. Without Stop, the mapping
remains and the worker takes a new snapshot after `dlclose`. The child
uses normal process exit to exercise finalization. If a join fails, the
shutdown path preserves the worker’s reader configuration, ring and
loader reference. The MIR proofs cover that branch.

With two active slots, Finalize reports 13 for a busy stop and releases
the later slot. A second Finalize succeeds, followed by successful
Initialize and Enable calls. If the collector disappears or changes
generation before Stop, Stop returns 27 without a hardware call.
Disable frees the ordinal without closing the replacement. The tests
also cover disappearance during stop, replacement before close and
after final Decode, and Finalize with a replacement still live.

Replacement between Enable and first Start or after the final Decode
returns 27 without starting DMA. Removal after the final Decode also
returns 27. With a one-interval ring, Stop leaves the hardware tail
unknown. After replacement, two Decode attempts return 27 without
draining either an empty or a nonempty replacement. The image, stop
reason and overflow flag stay unchanged. The same check covers a
deferred SM-only tail. Replacement during that read also returns 27
and leaves the one-interval image intact. A busy post-read check returns
13 and the retry appends the second interval without another read.

The fallback overflow test defers the first drain to Decode. An empty
overflow response reports overflow and `OTHER` (0). The next two snapshots
produce one interval from 100,000 to 200,000 ns. Only the following empty
read without overflow reports `END_OF_RECORDS` (2). A fourth Decode issues
no read. With persistent overflow, the second empty read reports
`overflow = 1` and `END_OF_RECORDS`. Another Decode performs no read
and a fresh Start succeeds. Replacement before confirmation returns 27
without publishing overflow.

A busy peak query at Enable returns 13 without publishing a handle.
If the immediate rollback is also busy, the test replaces generation 1
with generation 2. Finalize and a new Enable leave the close count at
one. An availability query that fails with `-EIO` and a busy rollback
also leaves the replacement open and the mask untouched. After a
successful availability query, a busy close remains retryable through
Enable, Finalize and Deinitialize. The same retries work with no peak
symbol. After a failed backend Start and replacement, Start returns 27
without calling the backend again. Disable leaves generation 2 open.

The stream tests install a collector between the snapshot and atomic
open. Without a published handle, Enable and GetCounterAvailability
return 13 on that conflict or a closing collector. The next Enable can
borrow the live collector. A busy availability close returns 13 after
writing the mask. Separate runs retry through Enable, Finalize,
Deinitialize and GetCounterAvailability, checking the original 64-bit
generation and snapshot count. An I/O error and a live `-ENODEV` retain
the pending close. If the check after `-ENODEV` returns `-EBUSY`, Enable
returns 13. A later retry leaves a confirmed replacement open.

On CUDA 12 and 13, `check_external_close` starts DMA, verifies the live
mask `0x66ff` and injects `-ENODEV` from external auto-close. Peaks remain
busy. GetCounterAvailability returns 13 without writing the mask.
With both generation callbacks, Disable on a throughput plan and
Finalize on an SM-only plan each stop once and close both test
descriptors without another peak query.

The `partial` fixture exports `rupti_pm_auto_close_gen` and omits
`rupti_pm_stream_stop_gen`. On each profile, `check_partial_provider`
runs Disable and Finalize with immediate success and with a failed
first checked close. In the latter case, inject `-ENODEV` during the
internal stop and keep peaks busy. Expect 13, both mappings and both
descriptors still live, and Start blocked with 13. Retry with the
stop error cleared. Each successful teardown releases both mappings
and closes both descriptors with zero unchecked stops. Two further
runs inject `-EIO` before replacing the collector either before stop
or at checked close. The replacement remains available to Enable.

`check_idle_pending_close` forces a busy Disable on a configured handle.
Enable returns 12 because the handle remains published. Start and
SetConfig return 13 without a peak query or DMA start. Separate runs
retry the close through Disable and Finalize.

For both CUDA profiles, `check_teardown_retry` exercises a published
handle and a probe without a handle. Close repeatedly returns `-ENODEV`
and peaks stay busy. Disable or GetCounterAvailability preserves the
original reader. Finalize retries twice, succeeding on the fourth close
attempt without opening a second collector.

The fallback provider exposes peaks and an unchecked close. On ordinal 0,
an initial missing collector leaves the availability mask untouched.
After a busy close, a replacement keeps the same DRAM rate. Query errors
return 27 and 13 without another snapshot or close. Separate retries
through availability, Enable and Finalize detect the new generation,
leave the replacement open and clear the pending close.

After legacy Enable, a newly loaded query returns `-ENODEV`, `-EIO`,
`-ENOSYS`, `-EBUSY` or success with generation zero. Start returns 13
for busy and 27 for the other cases, with zero DMA starts. Failing the
four-cell ring mapping and the 256-snapshot batch mapping in separate
attempts returns 8 with zero start and stop calls. The same handle then
receives 13 from a busy generation-bound start, then 27 for
`-EOPNOTSUPP`. The provider receives the exact plan mask. Both mappings
are released and Stop reports an idle object. Start succeeds on retry.
Both profiles check `cuptiGetResultString` for `CUPTI_ERROR_OUT_OF_MEMORY`
(8), `CUPTI_ERROR_NOT_READY` (13) for retryable backend contention and
`CUPTI_ERROR_MAX_LIMIT_REACHED` (12) for an occupied slot or handle limit.

On each profile, `check_host_plans` in `tests/cupti/profiler_stream.c`
checks that an explicit `0x66ff` image cannot enable DRAM on GB20B or
GB10. The sizing cases use an unchanged `SIZE_MAX` sentinel on error
and expect 240 bytes for two duration-only intervals, including on
`0x80`. The borrowed provider sizes all 20 snapshot metrics.

`tests/cupti/stopped_tail.c` runs on CUPTI 12 and 13. Publish an
incomplete Hopper trigger and stop with `rupti_pm_stream_stop_gen`.
Decode once before restarting the same generation and publishing two
snapshots. Both Decode calls must return zero samples and `END_OF_RECORDS`,
with overflow only on the first. Issue CUPTI Stop and read the replacement
stream directly. Both snapshots must remain available with a delta of 10.
Also repeat with CUPTI Stop before the restart and both Decode calls.

For the status-aware provider, use a 256-snapshot limit and a 512-cell
ring. Return status 2 with 0, 3 or 256 snapshots after a successful Stop,
without a CUPTI Stop and after a Stop that disarms the trigger but returns
13. Expect 0, 2 or 255 intervals respectively. Check one drain across three
Decode calls and any Stop retry. Start again on the same object and verify
one new drain. Decode into a one-interval image and then a fresh large
image before Stop. The second image must contain the remaining 0, 1 or
254 intervals and report `END_OF_RECORDS` without overflow. Then Disable.

On both CUDA profiles, attempt unchecked stop, drain and start while CUPTI
is running. Expect `-EBUSY` from all three and unchanged drain outputs.
Live Decode returns the 100,000–200,000 ns interval. Stop and final Decode
add only 200,000–300,000 ns, with the original 300,000 sectors/s LTS peak.

The stopped test attempts an unchecked restart after a two-snapshot short
read and again after empty confirmation. Both return `-EBUSY`. A later
provider observation of 2,000,000 sectors/s leaves the saved rate unchanged.
The original session evaluates 15 sectors in 100,000 ns at 300,000 sectors/s
as 50%. The test repeats with a busy
hardware stop, which returns 13. Retrying Stop succeeds even though
the eager drain is busy. Before Decode, another reader attempts unchecked
drains with capacities zero and one. Both reads and both direct restart
attempts return `-EBUSY`. Decode returns 13 until contention clears,
then delivers only the 100,000–200,000 ns interval with the original
peak, without another hardware stop.

A generation-aware provider returns a generation above 32 bits and
a DRAM rate of 4,200,000 bytes/s at open. Enable succeeds with zero
peak queries. The provider replaces the collector at each of the four
callback entries in separate runs. Each stale operation returns
`-ENODEV` without starting, draining, stopping or closing the replacement.
A throughput Stop returns 27 on a peak query I/O error. Disable then
stops and closes by generation while the query still fails. On the
fallback provider, Disable returns 27 without a stop or close until the
query recovers.
After a successful stop, a peak query would return `-EIO`. Disable
closes by generation without making that query. A close that returns
`-ENODEV` still triggers an independent check, including its error path.

On the fallback provider, injecting `-EACCES` before the first DMA
read makes Decode and Stop return 35 with zero drains and zero stops.
Injecting it during the post-drain peak check also returns 35, this time
with one drain. Both Decode failures preserve every image byte, the stop
reason and the overflow flag. Clearing the error lets Disable stop and
close the collector once.

On the fallback provider with a 1,024-cell ring, replacement during the first 256-snapshot read
returns 27 before a second read. The drain count stays at one and the
image and output fields stay unchanged. A busy check at the same point
returns 13. Once it clears, Decode delivers all 255 buffered intervals
without another read. With a one-cell ring, replacement during an empty
read after Stop and the first Decode makes both subsequent Decode calls
return 27. Disable leaves the replacement open.

On the legacy provider, external close makes both stop and snapshot
return `-ENODEV`. Disable and Finalize each free the slot without a
second close, and a new Enable succeeds. If stop or close returns
`-ENODEV` while the snapshot returns `-ENOTSUP`, Disable returns 27,
keeps the slot occupied and succeeds on retry.

On the fallback provider, a replacement after hardware stop leaves
Stop successful and Decode returns 27 before the first drain. If the
post-stop check is busy, Decode can resume when the original collector
is available. A subsequent refresh detects replacement during the drain.
An ioctl returning `-ENODEV` with the original collector still present leaves live samples readable until Disable
succeeds on retry. A one-shot busy close returns 13 from Disable or
Finalize. Immediately after `cuptiFinalize()` returns 13, the next two
`cuptiGetLastError()` calls return 13 and 0. Retrying completes the close
without a second stop. A
replacement before retry is left untouched. If the ownership check
is busy on the second Disable, it returns 13. The third Disable sees
the new generation and succeeds with the close count still at one.

After Stop reads two snapshots and confirms 300,000 sectors/s, disabling
the provider leaves Decode able to copy the interval from 100,000 to
200,000 ns with zero further peak queries. If the refresh fails at Stop
and again at Decode, the image and output fields survive status 13 or 27.
Once the provider recovers, the retry reports `END_OF_RECORDS` (2) with
space left or `COUNTER_DATA_FULL` (1) for an exact fit. Start succeeds
immediately in both cases.

A separate busy Decode leaves a 300-sample image unchanged. The retry
skips the DMA drain, reports the latched overflow and appends sample 301
with the new LTS peak of 2,000,000 sectors/s. Borrowed sessions
make zero peak queries and reject all nine throughput spellings with 27
while raw metrics remain readable.

One run loads CUPTI 12 and 13 together. Another closes and reloads
CUPTI 13 between sessions. Both use the same device, plan and DRAM rate.
Appending to the first session's one-sample image returns 1 and leaves
every byte intact. The second session decodes into a fresh image.
The discrete-to-unified DMA test also checks that the fresh image
evaluates to 0% DRAM. The Rust replacement test checks
a known pair before racing 100,000 reads against 4,096 replacements.
Every racing read must return a consistent pair or leave output
unchanged with `-EBUSY` or `-ENODEV`.

The GB110 cases check 1× DRAM wire rate and 4× sustained LTS headroom.
At 3.9 ms a 102% LTS burst wraps
to 5,998,568 sectors and evaluation returns 27 without writing output.
The 100 µs and 900 µs LTS cases both return 50%.

## SemVer and ABI review

For Linux LP64 x86-64 and AArch64, patch releases on the 0.1 line retain
all published C layouts, function signatures, calling conventions and
versioned CUPTI names. Incompatible changes require a new minor before
1.0 and a new major thereafter. Compatible extensions must leave existing
objects usable by old callers. Use new types or entry points for larger
records. Document migrations and review any baseline changes explicitly.

[The layout reader](../tests/abi/abi.py) checks each public struct's size and
alignment and each member's offset and size against [layout.abi](../tests/abi/layout.abi).
[rupti.abi](../tests/abi/rupti.abi) fixes the 62 C exports.
[cupti.abi](../tests/abi/cupti.abi) fixes 87 CUPTI names and their default
versions for each of libcupti.so.12 and libcupti.so.13. The CUDA
interposition hooks are separate. The tests compare real binaries and
headers on each architecture. Symbol names alone cannot detect changed
parameter types or semantics, which require source and caller review.
CI also checks the standalone probe and shared objects for libc and
loader dependencies only, with a GLIBC_2.34 ceiling.
