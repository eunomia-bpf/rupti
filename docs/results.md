# Validation and hardware benchmarks

Round 12 measures the [`6603f84` revision](https://github.com/eunomia-bpf/rupti/commit/6603f8498cbaa5de4b78df3cf82e4908f4575ec7)
on an RTX 5090. The earlier two-platform OpenRM probe is reported separately.
All shared objects (`librupti.so`, `librupti_cupti.so`, `librupti_cupti.so.12`)
depend only on `libc.so.6` and the platform ELF loader (`<= GLIBC_2.34`)
with zero C++ runtime dependencies.

### Revision of the measured binary

The measured revision is the first parent of merge
`aaa9bcb5d6324b4ffeeb6f875df7b1ced817a581`. The second parent, `e72f7e1`,
descends from `6603f84` through `593d908` and `dbf50bb`. The merge changed
the contribution guide, pull request template, README, results and
`benchmarks/pytorch/soak_multistream.py`. The production and build inputs below
are byte-identical at those two historical revisions.

```sh
git show -s --format='%H %P' aaa9bcb
git log --oneline 6603f84..aaa9bcb
git diff --exit-code 6603f84 aaa9bcb -- core ffi cupti include Cargo.toml Cargo.lock CMakeLists.txt
```

This checks source equivalence. No new hardware run or binary digest
comparison is implied. Recheck the diff before applying these measurements
to any later revision.

## Current host verification

| Check | Result |
| --- | --- |
| Lean audit | 3,327 theorems across 32,207 audited declarations. Zero proof holes. Only `propext`, `Classical.choice` and `Quot.sound` were allowed. |
| Extraction and mutation tests | The generated files matched byte for byte. All three original proofs passed and all three mutations were rejected. |
| Module checks | All 81 compiled module hashes matched. The largest observed peak RSS was 7,967,956 KiB (7.60 GiB) for `RuntimeOrder/Ownership.lean`. The two activity configuration modules used 2,855,648 KiB (core) and 5,302,784 KiB (runtime). |
| Extracted functions | 679/679 production, 949/949 including 270 loop definitions and bodies |
| Control flow | 2,975 MIR bodies and 39,735 blocks across 48/48 Rust files, 1,304 `Requires` claims in 1,302 theorems |
| Production code | 38,457 SLOC, including 11,812 verified core (30.71%) and 26,645 native TCB (69.29%) |
| Native code | 26,532 FFI/C SLOC (2,840 FFI, 23,475 CUPTI, 217 headers) and 113 atomic adapter SLOC |
| Rust FFI and CUPTI | 2,134 `unsafe` blocks, zero `transmute` uses, maximum cyclomatic complexity 20 |
| Production Rust cyclomatic complexity | Maximum 20, including 10 for `metric_value`, 14 for `stream_start_slot_ops`, 18 for `start_attempt_ops` and 12 for `discard_stream_backlog_ops` |
| Rust tests | 57 `cargo test --workspace` test results passed (53 rupti + 4 rupti-cupti, one filtered subprocess run). All 6 PM tests also passed in release mode. |
| Native ABI | 62 collector exports and 87 versioned CUPTI exports per profile. Both x86-64 CUPTI builds used 66 bytes of `PT_TLS` and 26,624 bytes of `.data`. |
| Negative cases | 883/883 passed across 391 C ABI and DMA cases and 246 per CUPTI profile |

Miri passed all 53 tests in the `rupti` workspace crate with eight
integer-to-pointer cast warnings in the profiler tests. The 99 standalone
OpenRM mock tests passed natively through `tests/run.sh`.

### Activity delivery

These are x86-64 host tests with simulated drivers. They measure record
delivery and error handling. They provide no new GPU timing measurements.

| Scenario | Result on each profile |
| --- | --- |
| TLS key creation paused | Push of ID 12345 and a second thread’s pop both returned 12. The invalid flush returned 1. Neither thread observed a stored error. The pop preserved its output. Push and pop succeeded after key creation. |
| Fork during key initialization | Child finalization returned 12 before the one-second alarm. |
| Cold NVTX and callback replacement | Twelve producers delivered 12,000 buffers with zero mismatches during periodic and manual flushing. Four writers each attempted 20,000 replacements. An outstanding allocation also returned to its original callback after replacement. |
| Buffer contract | The callback reported 4,096 allocated bytes and at most 512 valid bytes. Sixteen sync records took two completions. All unused bytes were zero with attribute 5 at 0 and retained `0xAA` at 1. |
| One slot and one record | The unrelated flush delivered nothing. The selected flush returned the API record and kernel with zero drops. |
| Default stream | Flushing the queried default ID delivered both API and kernel records on public and private dispatch. |
| Incomplete kernel | Normal flush delivered zero. Forced flush delivered one with zero start and end timestamps. Both scoped and global APIs passed. |
| Whole graph replay | Standalone 514, 515, 311 and 312 and nested 311 → 514 and 312 → 515 each delivered zero records on the default flush and one kernel on stream 9. API reporting added one API record per launch. Null `_ptsz` launches used the thread ID. |
| Dynamic PTX on simulated SM61 | With launch stream 9, the first flush of stream 27 delivered one captured kernel. A 512-node replay delivered 256 nodes on stream 22, zero on repeat and 256 on stream 21 after a parameter update. Every node appeared once. |
| Dynamic PTX copy retry | A refused scoped copy on stream 22 delivered nothing and reported zero drops. After copies resumed, streams 21 and 22 delivered 256 nodes each, covering all 512 once with zero drops. |
| Public PTX copy failure | Two eight-node replays ran on streams 9 and 27. Flushing stream 27 delivered eight kernels. The subsequent failed global copy counted one dropped replay for stream 9. Destruction added no drops. |
| Bank wrap | After 63 + 2 launches, 160 back-to-back replays, and a 256-bank wrap with device copies refused, zero copy attempts failed after resume and zero drops occurred. All 256 banks were reusable before the next drain. |
| Context destruction | Both CBIDs 11 and 322 retired the context and default-stream IDs for context 8. Explicit streams 8 and 9 in another live context each kept their IDs and delivered the queued API and synchronization records. |
| Registry exhaustion | With the target shard full, null and legacy default lookups returned 12 and preserved the output. Flushing the unchanged sentinel delivered zero records. The explicit stream still delivered both. |
| Scoped queries | In context 8 the default flush delivered zero records for explicit handles 9 and `0x7777`. Each explicit flush delivered one API and one synchronization record with the same nonzero correlation ID. Private dispatch covered CBIDs 125, 439, 132 and 240, including null per-thread streams for the two `_ptsz` calls. |
| Synchronization | On public and private dispatch, two incomplete queries produced 2 records by default, 0 after disabling and 2 after enabling, both initially and after finalization. Failed allocation produced zero in every mode. |
| Worker teardown | Finalization returned 12 while a worker destructor was blocked. Retrying after release succeeded. |

Two successive markers arrived at a 20 ms period, each within one second.
After stopping the worker, a third stayed buffered for 100 ms. Tests also
checked cross-thread ID changes, a mode change in an entry callback, nested
private frames, zeroing and slot ownership. The default CUDA 13 build recorded launch priority −3 at byte
216. CUDA 12 Kernel9 has no priority field.

### Periodic counter configuration

CUDA 13.0 `libnvperf_host.so` (API 130001) supplied the raw counter
dependencies and configuration images for all seven chips. The automated
comparison matched 752/752 programming words and 52/52 masked selector
records from 47 production comparisons. Six chips contributed seven
images each and GB20B contributed five. Each supplied 16 words and a selector. The five non-Ada
LTS images each supplied a second selector. The table
lists the selected signal bytes in register order. Each L1TEX row uses
two five-input groups with controls `0x0c10001f` and `0x0c38001f`.

| Chip | L1TEX words at +0x50, +0x40, +0x48 | LTS total selector | PCIe | NVLink |
| --- | --- | --- | --- | --- |
| AD102, AD103 | `79787776 7d7c7b7a 00007f7e` | `17e350=1` | `1a34` | Excluded |
| GH100 | `79787776 7d7c7b7a 00007f7e` | `17e350=1` | `3938` | Excluded |
| GB100, GB110 | `79787776 7d7c7b7a 00007f7e` | `1c6350=21` | `1617` | Excluded |
| GB202 | `89888786 9291908a 00009493` | `17e350=21` | `5958` | Absent |
| GB20B | `89888786 9291908a 00009493` | `1c6350=21` | Absent | Absent |

For SM0, the realtime-sampled combination of `sm__warps_active.sum`,
`sm__cycles_active.sum` and `sm__cycles_elapsed.sum` took one pass on
each chip. The 16 little-endian words at +0x00–0x0c, +0x20–0x2c and
+0x40–0x5c matched the decoded CPOL fields byte for byte. The two controls
are `0x0c10003f` and `0x02080001`. The active-cycle auxiliary words are
`0x08000000` at +0x04 and `0xff00` at +0x44. The watchbus words are
`0x1b1a1918` at +0x50 and `0x00171d1c` at +0x40.

For AD102 and AD103 the test compared all 16 words on each of seven
units per chip, 224 words in total. Issued instructions use `0x72625242`
and Tensor uses `0x6f5f4f3f` at +0x50. LTS uses `0x59585756` at +0x50
and `0x17` at +0x40. The DRAM and PCIe mux records are `9a01e0=e1`
and `884f4=800001cb`. The four SM selectors from `0x419b04` combine
into unicast values `0x00808281` and `0x00b1ff80`. Each matches its
constituent selectors under the corresponding CPOL masks.

On Hopper and Blackwell, `0x424304` describes a common SM selector. The group-0
unicast value matches its active fields under mask `0x808080ff` on GH100
and GB100/GB110 or `0x008080ff` on GB202 and GB20B. The periodic path
writes the selected TPCs directly to avoid changing every TPC through
the broadcast alias. The group-1 value also matches the Tensor selector
under `0x8080ff80` on GH100 and GB100/GB110 or `0x0080ff80` on GB202
and GB20B. These host checks establish field equivalence.
Live validation of the unicast sequence remains open.

Twelve additional comparisons brought the total to 59 images. All
seven split LTS read/write configurations used different watchbus
signals from total sectors. The five DRAM read/write sector configurations
on AD102, AD103, GH100, GB100 and GB110 matched their byte configurations
byte for byte. The tests leave the split LTS packet interpretation and
the DRAM conversion unresolved. API 130001 rejected the separate DRAM
sector request on GB202 and the DRAM pass group on GB20B.

NVIDIA also scheduled Tensor active cycles plus elapsed in one pass.
Active cycles use SM_A (32). Elapsed uses 32 on AD102/AD103, GH100 and GB100/GB110
and 33 on GB202 and GB20B. The periodic image programs the slot 0 +
slot 3 combination in a single pass, so it exposes both the group-1
Tensor sum and utilization (metric 5, slot mask 18). Raw slot 5 is
issued instructions.

On GB100 and GB110, API 130001 assigns PCIe to unit `0x0c` in domain
29 (`0x1617`), NVLink RX to unit `0x59` in domain 26 (`0x46`) and TX
to unit `0x58` in domain 28 (`0x36`). Forcing either NVLink counter
into domain 29 returns status 8. Only PCIe is programmed at `0x24c000`.
The images do not establish a disjoint pair of NVLink PMM windows,
DMA tags and a complete partition aggregate for this collector.
GH100 also uses separate NVLink units and programs only PCIe at
`0x260000`. GB20B has no discrete FBPA DRAM route.

All five stall percentages need active warps from the same TPCs as
their numerators. The available denominator comes from TPC group 0
and the stall signals come from groups 2–5. GH100 and GB100/GB110
also need a second pass for the fourth five-input group. GB202 and
GB20B need both `0x86` and `0x8b` mux passes for long scoreboard.
The periodic collector therefore omits all five percentages (bits
15–19), NVLink (11–12) and L2 hit rate (8), whose hit selector
conflicts with total sectors. [#86](https://github.com/eunomia-bpf/rupti/issues/86)
tracks these and device-wide aggregation. Tensor utilization (metric 5) is
supported. The two-TPC masks are
`0x66ff` on AD102/AD103, GH100, GB100/GB110 and GB202 and `0xf7` on GB20B.
A single TPC removes bits 1 and 7, leaving `0x667d` and `0x75`.
These are upper bounds. Owned collectors query active FBP, FBPA and LTC
counts with OpenRM `FB_GET_INFO_V2`. The collector accepts FBP0 alone
(count 1, mask 1). It rejects additional or unlocated partitions for
DRAM and LTS because their unicast addresses remain unverified. Missing FBPA disables
DRAM and missing LTC disables LTS. The topology controls used here expose no separate PCIe PMM presence
bit. We assume the PCIe route exists on the supported discrete chips.
CUDA's integrated attribute suppresses PCIe and discrete DRAM. If the
attribute is unavailable the chip classification applies, including
integrated GB20B. Start rejects unsupported requests before register writes.

On GH100, GB100, GB110 and GB202, both `dram__bytes.sum` and
`dram__sectors.sum` resolve to the same two raw dependencies
(`0xe42e76f09e2bbb05`, `0x7171b3448135ef04`). The decoder applies the
32-byte sector scale in `sector_rate`, so byte and sector counts keep
their respective units. The configuration comparison establishes
register contents only. It provides no new performance or accuracy
measurements.

### Outstanding hardware and shutdown checks

Refs [#86](https://github.com/eunomia-bpf/rupti/issues/86). The issue remains
open for live-GPU SM-per-TPC roll-up calibration, multi-FBP unicast addresses,
NVLink routing, the multi-FBP unicast stride, and NVLink PMM hardware
calibration. Tensor utilization (metric 5) is supported, and DRAM
byte versus sector scaling is settled in code by the 32-byte sector
scale in `sector_rate`. The periodic collector still omits the stall
percentages, NVLink and L2 hit rate described above, which remain open
in #86.
No new live-GPU measurements were taken. The inherited snapshot worker
can wait indefinitely in `pthread_join` during shutdown. Bounding that
wait remains a separate follow-up.

### Collector regression tests

Synthetic 78-, 132-, 148- and 160-SM geometries used 39, 66, 74 and 80
active TPCs. The first three included holes in the first GPC. Only three TPCs supplied
nonzero work. Both tag orders produced the expected totals and elapsed
cycles for the full population. The tests checked active-cycle and issue
percentages from the differences between consecutive snapshots. On the
160-SM geometry, a rejected third shutdown batch retained all 160 banks
for a successful retry. A short reply and an ioctl failure on
TPC 66 each rolled back all 66 units and restored the muxes in reverse
order. A missing packet at a DMA boundary produced a gap without a sample.
A stopped two-TPC Hopper trace with one SM0 packet reported overflow on
the first drain and restarted successfully on the same generation. In both
CUPTI profiles, two subsequent Decode calls on the old object returned
`END_OF_RECORDS` with zero samples. Only the first reported overflow.
The replacement retained both snapshots and their delta of 10. The same
result held when the collector stopped externally, the first Decode
observed the gap before restart and CUPTI Stop followed the second Decode.
A second provider test recorded no additional drains from the old object
and kept the replacement peak of 2,000,000 sectors/s out of the old image.
With a read limit of 256, a status-aware provider returned 0, 3 or 256
snapshots with status 2. Both profiles delivered 0, 2 or 255 intervals
respectively, each with a delta of 10. The test covered successful Stop,
external stop and a failed Stop after disarming the trigger. Across three
Decode calls and any Stop retry, each session issued exactly one drain.
A fresh Start on the same object permitted one new drain. After decoding
into a one-interval image, the next image received the remaining 0, 1 or
254 intervals and reported `END_OF_RECORDS` before Stop.
An elapsed-only GB100 request
across 80 TPCs returned 160,000,000 cycles without overflow despite
5,120,000,000 unrequested active warps. Both CUPTI profiles accepted
duration with Tensor cycles or L1 sectors in one pass and rejected SM0
plus L1 with status 27, including a direct SetConfig. The same checks
rejected NVLink with LTS on GH100. GB20B and GB10 rejected DRAM both
with and without an explicit `0x66ff` availability image. Owned sizing
rejected SM0 with L1 on `0x66ff` and `0xf7`, and NVLink RX with LTS on
`0xfffff`. These failures and unknown metrics returned 27 with the size
untouched. Two intervals required 240 bytes for duration alone on `0x80`
and for all 20 snapshot metrics on a borrowed reader. Both profiles
rejected missing or empty host chip names with 1 and unknown names with 46.
LTS sector rate evaluation with no peak returned 27 on v1 and v2 images
without changing the output. With elapsed unavailable, both plans started,
sized a duration-only image and
returned 100,000 ns from the mock provider’s timestamps. A 100,000-sample image and a hardware buffer
request for 4,294,967,294 cells produced a 65,536-cell worker ring.
The C tests exercised 100,000- and 1,000,000-interval images, rejected
`UINT32_MAX` and held 256 distinct host objects concurrently.

The OpenRM mock exercised periodic DMA setup, packet decoding and shutdown
on GH100 and GB100. It also checked sparse TPC placement and mux rejection
on GB202, GB20B, GB100 and GH100. The AD102/AD103 mock checked the
full periodic mask, unicast writes, peripheral muxes and a stream-free
ioctl returning `-ENODEV`. The same generation remained closable while
peak reads returned `-EBUSY`. These are host tests. The hardware
measurements below predate the register changes.

The mock modeled the broadcast alias and verified that two TPCs retained
`0x81` and `0x85` after rollback, Stop and close. A failed RM unmap after
CPU unmapping blocked access until cleanup succeeded. Failure at each of
the five RM commands retried only the unfinished suffix. A failed power
release therefore issued no second stream free. With two FBP pools,
the mapped router received 3 credits and SYS received 7. A request for
330 credits was rejected before submission at capacity 160 and succeeded
at capacity 330. Switching FBP0 to the other pool raised its share to 16.
An unknown ID rejected the request without submission.

A recording C backend checked the sparse four-domain GB202 profile
and two-domain GB20B profile, including cleanup after a failed stop.
Explicit offsets selected all four registers on both profiles.

Both CUDA profiles returned 12 from Enable for a published handle,
including after a busy Disable. With no published handle, contention
during open or a closing collector returned 13. While close was pending,
Start and SetConfig returned 13 with zero DMA starts. An external close
returning `-ENODEV` during DMA left peaks busy. GetCounterAvailability
returned 13 and left the mask untouched. Disable and Finalize each
stopped DMA and closed both test descriptors by generation.

The partial provider exported `rupti_pm_auto_close_gen` without
`rupti_pm_stream_stop_gen`. All six cases per CUDA profile passed
with zero unchecked stop calls. Disable and Finalize each succeeded
both directly and after a retry. When checked close returned `-ENODEV`
and peaks stayed busy, cleanup returned 13 and retained both mappings
and both descriptors until retry. The other two cases preserved a replacement
installed before stop or at checked close.

On both CUDA profiles, a successful `rupti_pm_stream_start_gen` pinned
start, stop and drain to matching `_gen` calls until collector teardown
by `auto_close` or `auto_close_gen`. Unchecked stop, drain and start
returned `-EBUSY` during live sampling. Live Decode delivered 100,000–200,000 ns.
Stop and final Decode added only 200,000–300,000 ns. Both intervals used
the original LTS peak of 300,000 sectors/s.

The OpenRM tests saw no hardware access from unchecked calls after empty
confirmation, terminal overflow or late packets. A checked drain took
the first of three late triggers. Unchecked drains of capacity zero and
one both failed, and the checked reader recovered the remaining timestamps
at 200,000 and 300,000 ns.

When checked Start ran before another drain, it discarded all 128 late
bytes, including a 3,917,000 kHz LTS record. A rejected acknowledgement
and overflow on the confirming read each blocked Drain with `-EBUSY`.
Neither attempt wrote registers. A clean retry resumed at byte 128 with
zero samples, timestamps and LTS peak. The next 96 bytes produced only
the new timestamps at 2,000,000 and 2,100,000 ns and the new peak of
92,016,000,000 sectors/s. With zero bytes available, overflow on the
first read followed by a query error also blocked Drain.

The mock driver committed unit writes before returning incorrect counts
or an ioctl error.
Rollback and shutdown covered those bases, and only confirmed units
satisfied counter requirements. A failed activation left stale DMA records
that Start discarded before rearming. The new session published only its
own LTS peak. With 67 overflowed bytes, the stopped drains acknowledged
64 and zero bytes. Both read cursors stayed at 160 whether the flag
persisted or cleared with a partial gap remnant. The terminal drain set
`backlog_dirty`. After 29 more bytes arrived, Start discarded one whole
packet and confirmed an empty, aligned cursor at 192 without overflow.

A fresh post-ack read found 96 late bytes. The pending second snapshot
included the late LTS counters and the drain returned three snapshots.
A rejected second acknowledgement returned the committed first snapshot
and replay delivered the other two. A busy close made `cuptiFinalize`
return 13, followed by last-error reads of 13 and 0.

The live overflow test left three bytes across Stop. Two stopped losses
ended the tail, while 29 additional bytes allowed normal decoding. After
an aligned discard, two late complete packets in a 67-byte read survived.
A skewed three-byte remnant with `put = 6` and a cleared flag returned
`-71` without latching overflow. The next 64 bytes yielded both triggers.
With hardware overflow set, the same skew latched the loss for retry.
A wrapping two-pass drain returned three ordered timestamps.

An unchecked restart failed both after a stopped short read and after
the confirming `(0, 0, false)` read. A later observation of 2,000,000
sectors/s left the saved 300,000 sectors/s peak unchanged.
On CUPTI 12 and 13, a short
stopped prefix followed by a retryable error, I/O failure
or overflow preserved confirmed intervals and allowed restart after recovery.
An intervening error preserved the empty-overflow retry count on both sides.

In the restart tests, 128 stale DMA bytes arrived during setup or at
trigger enable. The second discard consumed the setup bytes. With a
1,500,000 ns PTIMER sample, the decoder skipped the in-flight triggers
and their orphan LTS record. Both runs emitted only 2,000,000 ns on
the fresh live read and reported 92,016,000,000 sectors/s. Failed setup
and sampling preserved that peak across an empty checked drain.
These tests assume monotonic GPU time, strictly earlier old triggers
and DMA delivery of their counters before the first new trigger.

A single 160-byte stopped read, a 96 + 64 split and 32 bytes arriving
during confirmation of a 128-byte read all produced a 50-sector delta
and a peak of 92,016,000,000 sectors/s. The first trigger after overflow
had no prior timestamp and left the peak unchanged.

When the second trigger had already been flushed, both the 128 + 32
and 96 + 32 + 32 splits latched overflow on the delayed LTS packet.
Drain returned `-11` without an extra query and Start returned `-16`.
The next drain reported overflow and reset both timestamps and all
20 counter words. A following trigger remained unread until recovery,
including at ring wrap. Orphan counters before the first valid trigger
and after a gap produced clean empty reads.

With 96 bytes consumed and zero available, an aligned write position of
128 returned `-11` on confirmation and on the next drain. A coherent retry
emitted both snapshots with a 75-sector delta.

After a truncated trigger reply, a second restart completed both cursor
checks but failed GPU sampling. A checked drain returned `-16` and left
96 late bytes unread. The previous peak stayed at 92,016,000,000 sectors/s
until successful activation cleared it. A sampling failure on an unchanged
clean ring preserved every accumulator field.

An aligned write position moving from 64 to 0 returned `-11`. Failure
on any of the four restart queries blocked draining with `-16`. On live
and stopped streams, overflow reported only by a successful consume
returned one committed snapshot or `-11` for an empty prefix. The next
drain reported loss in both cases.

These [host checks](reproducibility.md) use injected failures. The GPU
measurements below retain their original revisions and values.

## Real-GPU OpenRM hardware validation

The earlier [out-of-process probe](../benchmarks/probe/openrm_probe.c) used
`librupti.so` directly against `/dev/nvidiactl` and `/dev/nvidia0` while
both Blackwell platforms served live requests without restart or injection.

| Hardware & arch | OpenRM driver | Live workload | Verified OpenRM calls (`librupti.so`) | Live throughput (baseline -> rupti OOP) |
| --- | --- | --- | --- | --- |
| **NVIDIA GeForce RTX 5090** (GB202 `0x1b0/0x2`, `x86_64`) | `610.57.04` | Live NVFP4 serving | `PTIMER` 10-sample calibration (`width 10.1/14.4/20.4 us`, `err = 0 ns`), `rupti_rm_correlation = 0`, `rupti_fecs_open = 0` (`0x90CD` over `0x90ce`), GR topology `11` GPCs (`max_tpc = 8`), `rupti_pm_open(0xB2CC) = 0`, `rupti_pm_start(pc=0, SMPC) = 0` (`va = 0x100000000`), `rupti_pm_credits = 0`, `rupti_pm_update = 0`, `rupti_pm_stop = 0` | `158.71 -> 174.50 tok/s` (no slowdown; within serving variance) |
| **NVIDIA DGX Spark GB10** (`0x1b0/0xb`, `aarch64`) | `580.173.02` | Live 4-way TP SGLang serving | `PTIMER` 10-sample calibration (`width 11.3/12.6/17.7 us`, `err = 0 ns`), `rupti_rm_correlation = 0`, `rupti_fecs_open = 0` (captured **7.17 s** of live active GPU context intervals in 12 s, `0` drops, `0` resets), GR topology `4` GPCs (`max_tpc = 6`), `rupti_pm_open(0xB2CC) = 0`, `rupti_pm_start(pc=0, SMPC) = 0` (`va = 0x100000000`), `rupti_pm_credits = 0`, `rupti_pm_update = 0`, `rupti_pm_stop = 0` | `56.47 -> 56.54 tok/s` (`+0.12%` throughput) |

Observed driver boundaries on both tested Blackwell OpenRM releases
(`580.173.02` and `610.57.04`, running with `RmProfilingAdminOnly=1` from
a privileged collector): `NVB0CC_CTRL_CMD_PERMISSION_QUERY` (`0xb0cc011d`)
and device-wide `NVB0CC_CTRL_CMD_RESERVE_PM_AREA_PC_SAMPLER` (`0xb0cc010b`)
returned `NV_ERR_NOT_SUPPORTED` (`0x56`). `rupti_pm_start` falls through
cleanly on `0x56` for `SMPC` (`0xb0cc0103`), while live hardware
PC-sampler DMA capture was not exercisable on these drivers; PC-sampler
packet reassembly, 8-byte/9-byte decoding and hot-table aggregation remain
validated via host/QEMU unit tests and Lean 4 proofs.

### Round 12 register programming on the RTX 5090

On GB202 with OpenRM `610.57.04`, device-wide `0xB2CC` (`SMPC`) accepted
**1,879 of 1,880** Blackwell `EXEC_REG_OPS` writes. The successful writes
returned `status=0x00` and were verified by live hardware readback.

| Phase | Writes | Result |
| --- | ---: | --- |
| PMASYS sequence (`0x2b1128..0x2b0a10`) | 8 | Accepted |
| TPC resets | 340 | Accepted |
| `0x424304 = 0x80808a` | 1 | Accepted |
| SM registers across 170 SMs | 1,530 | Accepted |
| Final `GR_CTX` PC-sampler trigger at `0x4243dc` | 1 | `status=0x04` (`INVALID_OFFSET`) in device mode |

The context-scoped attempt with `pc=1` on an empty `0xA06C` channel group
returned `0x1f` (`NV_ERR_INVALID_STATE`). Neither attempt produced a live
PC-sampler DMA capture. Host and QEMU tests exercise packet decoding, and
[Lean 4 proofs](verification.md) cover the decoder within their stated
assumptions. These checks cannot establish that the driver enables sampling.

## Blackwell streaming probe

Build the standalone collector with
`benchmarks/build_probe.sh target/openrm_probe`. The default
`target/openrm_probe 3` keeps the single update and stop sequence.
The probe queries architecture, GPC and TPC masks and SM geometry.
It selects register families for Ampere, Ada, Hopper and Blackwell and
rejects unsupported geometry. Each mode needs profiling permission and
a mapped PMA buffer. Earlier simulated validation of these paths preceded the live four-GPU runs below.

* `target/openrm_probe --cuda-pc-stream` creates its own CUDA workload,
  observes successful RM allocations in the probe and borrows the live
  compute channel group. It requests PC sampling with context switching
  disabled. A separate OpenRM compute queue pulses PM_TRIGGER before and
  during the workload. If the queue fails, the probe reports the failing
  stage and status, then continues CUDA work and PMA collection. An empty
  result fails the probe.
* `target/openrm_probe 3 --pm-trigger --counters REG0 REG1 REG2 REG3` submits
  the compute PM trigger between two reads of configured counters.
  The probe selects GPFIFO, compute and usermode classes from the sampled
  device and waits for a GPU semaphore after submitting the method. This
  explicit mode reports queue setup or submission failure to the caller.
* `target/openrm_probe --pm-counters` uses `rupti_pm_program` to select
  active banks. It reads domain clocks at +0x78 around the workload and
  reports `sm0_clk`, `sm1_clk`, `fbp_clk` and `sys_clk`. GB20B reads and
  stops only the two SM domains.
* `target/openrm_probe 3 --stream --counters REG0 REG1 REG2 REG3`
  reads all four supplied registers, including on GB20B. The equivalent
  `--pma-stream` spelling is also accepted.
* `target/openrm_probe --pm-counters START_REG START_VALUE RELEASE_REG RELEASE_VALUE SM TENSOR L2 HBM ELAPSED`
  uses SMPC and the CUDA workload. Supply the PMM STARTEXPERIMENT and
  RELEASE register/value pairs and five configured global counter offsets
  from the device profile, in decimal or hex. Use aligned byte offsets.
  The probe attaches the collector, starts and stops CUPTI PM sampling,
  decodes one sample and prints the five raw deltas. Put `librupti.so` and
  `librupti_cupti.so` beside the probe or on the loader path. Selector
  programming and command encodings depend on the target hardware.
* `target/openrm_probe 3 --pc-stream` allocates a GR channel group
  (`0xa06c`, engine 1) under the device. It supplies the client and group
  to `0xb2cc`, requests context switching and reserves PC sampling.
  The group belongs to the probe. It does not attach to an existing
  workload. A driver can reject an empty group and an idle context can
  yield zero samples. Check the reservation result and decoded count.
* `target/openrm_probe 3 --pma-stream` uses device-wide SMPC and register
  mode 1. The standalone build prints each submitted operation's status,
  including zeros, index, kind and byte offset. Blackwell permits status
  0x04 only on PMM router clears and CBLOCKs 2 through 4. The two required
  CBLOCKs, all SM writes and the final GR enable remain strict.

Global writes, TPC reset, GR + 0x304, SM configuration and GR + 0x3dc
use separate batches, split further at 124 operations. The last write
uses GR context scope. A failed start or program unwinds resources.
The reader retains partial samples by logical TPC across packets.

The output reports acknowledged bytes, complete packets, decoded samples,
drop flags and the last incomplete suffix. Hot entries show the PC,
raw key, estimated count and Space-Saving error bound. To read counters,
append `--counters SM TENSOR L2 HBM` with four aligned byte offsets for
readable, configured 32-bit global counters on the target chip. The probe
reads two register snapshots and prints their differences modulo 2^32.
There are no default counter addresses.

The streaming path was first exercised with simulated updates on x86-64 and
AArch64 (split read across buffer end, counter wrap, overflow, and denied
register op), and subsequently validated on live GPUs below.

### Live four-GPU OpenRM and multi-architecture validation (`1ada63c`)

Revision [`1ada63c`](https://github.com/eunomia-bpf/rupti/commit/1ada63c49392553b3b48b5b15c715696b739fc46)
was validated across four distinct Linux GPU platforms spanning x86-64 and
AArch64, 4 KiB and 64 KiB host page sizes, Pascal (`sm_61`) through Blackwell
(`sm_103`/`sm_120`/`sm_121`), and driver branches `580.x` and `610.x`:

| Platform & arch | Driver / CUDA | Issue #6 (`cu12` & `cu13`) | 8-kernel native graph (80 replays) | Live OpenRM PC / PM collector (`openrm_probe`) |
| --- | --- | --- | --- | --- |
| **NVIDIA GeForce RTX 5090** (GB202 `0x1b0/0x2`, `x86_64`, 4 KiB) | `610.57.04` / CUDA `13.0` | Pass (`sm_120`, 40/40 graphs, all activities & callbacks) | PyTorch 50-replay table below (**0.0409 ms / +7.9% PTX per-node** vs CUPTI 0.0463 ms / +22.2%) | **`--cuda-pc-stream` `rc = 0`**: `1,880/1,880` regs, `1,238` pure-C `NVC6C0_PM_TRIGGER` pulses (`0xc96f/0xcec0/0xc661`), **394.9 MB (12,339,631 PMA packets)**, **38,121,402 decoded warp PC samples** (`0x1000571b720..760`, stall keys `5, 6, 10, 17`); **`--pm-counters` `rc = 0`** (`ns = 561,984`) |
| **NVIDIA GB300** (GB100/103 `0x1a0/0x3`, `aarch64`, **64 KiB**, 4-GPU, unprivileged `RmProfilingAdminOnly=0`) | `610.57.04` / CUDA `12.9` & `13.4` | Pass (`sm_103`, 40/40 graphs, both `cu12` & `cu13`) | Base 17.44 us; CUPTI 26.94 us (+54.5%); **`rupti` whole 25.47 us (+46.0%)**; **`rupti` PTX 29.44 us** (6.7× lower overhead than events 97.47 us, 640/640 records) | Multi-GPU TSG bind, topology `8` GPCs / `152` SMs `[9,8,9,10,10,10,10,10]`, `rupti_pc_program = 0`, `3,314` pure-C trigger pulses (`0xc96f/0xcdc0/0xc661`), **`--pm-counters` `rc = 0`** (`ns = 580,288`); GB100 PMA stream returned 0 DMA bytes (GB100 PMA routing still open) |
| **NVIDIA Tesla P40** (GP102 `sm_61`, `x86_64`, 4 KiB) | `580.178.04` / CUDA `12.6` & `13.3` | Pass (`sm_61`, 40/40 graphs, both `cu12` & `cu13`) | Base 20.11 us; `rupti` whole 23.17 us (+15.2%); `rupti` PTX 49.18 us vs events 67.59 us (640/640 records; `.target sm_60` verified on Pascal) | OpenRM cleanly returned `-ENOTSUP` (`-95`) on pre-Ampere topology |
| **NVIDIA DGX Spark GB10** (`0x1b0/0xb`, `aarch64`, 4 KiB) | `580.173.02` / CUDA `13.0` | Pass (`sm_121`, 40/40 graphs, both `cu12` & `cu13`) | Lightweight check only (shared inference system) | Dynamic topology `4` GPCs / `48` SMs, 0 ns PTIMER calibration, FECS/SMPC/PMM-clear `0x04` tolerance verified; GB10 `sm=1` (`0x204a00`) PMM offset differs from GB202 and returned `0x04` |

Notes on hardware boundaries at `1ada63c`:
- Live RTX 5090 PC sampling (`--cuda-pc-stream`) resolved the previous
  `1,879/1,880` (`0x4243dc`) rejection by binding `0xB2CC` to the live CUDA
  `0xA06C` compute TSG (`ctxsw = 0`) and submitting `NVC6C0_PM_TRIGGER`
  (`0x0140`) through the pure-C OpenRM compute queue (`benchmarks/probe/pm_trigger_rm.h`).
- `--pm-counters` verified end-to-end `cuptiProfiler*`, `cuptiPmSampling*`,
  `cuptiProfilerHost*`, `rupti_pm_attach` and `STARTEXPERIMENT`/`RELEASE`
  (`rc = 0` on both RTX 5090 and GB300). Because automatic chip-specific PMM
  signal-mux programming remains collector-owned, unconfigured counter offsets
  return zero deltas until a collector programs the target selectors.

## Real-GPU PyTorch Profiler comparison vs NVIDIA CUPTI

Round 12 used **NVIDIA GeForce RTX 5090** (32 GiB VRAM, GB202, x86-64,
OpenRM `610.57.04`), PyTorch `2.13.0+cu130` and CUDA `13.0` at `6603f84`.
The baseline runs without profiling or preloading. Idle loads `rupti` via
`LD_PRELOAD` with profiling off. Both profiled runs use `torch.profiler`,
with NVIDIA CUPTI or the `rupti` drop-in for `libcupti.so.13`.

RSS is peak host memory. Parentheses show changes from baseline.
Overhead ratios compare the added latency or lost throughput, relative to
the same baseline. Reported deltas and ratios can differ from calculations
using rounded table entries. A dash means no measurement was reported.

[`benchmarks/run_gpu.sh`](../benchmarks/run_gpu.sh) runs the OpenRM probe,
[training and graphs](../benchmarks/pytorch/pytorch_profiler.py) and, with
`transformers` installed, [Qwen decode](../benchmarks/pytorch/qwen_decode.py).
For CUDA-only training, add `--cuda-only` to the training profiler commands.
Run the multistream benchmark separately as shown below.

### 1A. BF16 Transformer training with AdamW, CPU and CUDA

Both training runs use `d=768`, six layers, batch size 8, sequence length
256 and 30 steps. This run records CPU and CUDA activity with `record_shapes=True`.

| Mode | Median (ms) | Mean (ms) | p95 (ms) | RSS (MiB) | Kernel records | GPU time (ms) |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| Baseline | 8.26 | 8.53 | 9.42 | 1,337 | — | — |
| `rupti` idle | 9.43 | 9.08 | — | 1,337 (+0 KiB) | — | — |
| NVIDIA CUPTI | 17.65 | 16.73 | 18.20 | 2,169 (+833) | 11,850 | 232.4 |
| **`rupti`** | **12.38** | 13.44 | 15.48 | 2,145 (+808) | 9,600/9,600 correlated, 8,850 external IDs | 372.7 |

Median profiling cost fell from 9.39 to 4.12 ms per step (**2.28× lower**).
Median step time fell 29.8%, p95 fell 2.72 ms and the peak RSS increase
fell 25 MiB. The idle result is a single run subject to CPU frequency
variation. Qwen idle throughput rose 0.03% in the decode run below.

The two profilers recorded different kernel counts. Correlation here
counts matches within the `rupti` trace. Consecutive kernels on one stream
[share an end/start event](../cupti/README.md#timing-storage-and-scope),
so the summed `rupti` intervals can include host launch gaps.

### 1B. BF16 Transformer training with AdamW, CUDA only

Disabling CPU activity isolates the cost of CUDA profiling. The table
reports wall time per step.

| Profiler | Median (ms) | Mean (ms) | p95 (ms) | RSS (MiB) | Kernel records |
| --- | ---: | ---: | ---: | ---: | --- |
| NVIDIA CUPTI | 11.37 | 11.49 | 12.15 | 1,492 (+156) | 11,850 |
| **`rupti`** | **11.16** | **11.17** | **11.34** | 1,453 (+116) | 9,600/9,600 correlated |

`rupti` reduced median and mean step time, p95 (−0.81 ms) and added
peak RSS (−40 MiB).

### 2. Small CUDA Graph forward (RTX 5090, updated at `1ada63c`)

A four-layer BF16 MLP launched eight kernels per replay over 50 replays under
`torch.profiler` on the RTX 5090 (OpenRM `610.57.04`, PyTorch `2.13.0+cu130`,
CUDA `13.0`).

| Mode (`1ada63c`) | Median (ms) | Overhead | p95 (ms) | RSS (MiB) | Records | GPU time (ms) |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| Baseline | 0.0379 | — | 0.0390 | 969 | — | — |
| NVIDIA CUPTI (`libcupti.so.13`) | 0.0463 | +22.2% | 0.0486 | 990 (+20.6) | 400/400 kernels | 1.607 |
| **`rupti` whole-replay (default)** | **0.0410** | **+8.2%** | **0.0430** | **972 (+2.4)** | 50/50 `<graph:8_nodes,8_kernels>` | 1.740 |
| **`rupti` per-node PTX (`BUDGET=32`)** | **0.0409** | **+7.9%** | **0.0425** | **1,001 (+32.3)** | **400/400 named kernels (0 negative)** | **1.654** |
| `rupti` per-node events (`TIMING=events`) | 0.0674 | +77.8% | 0.0702 | 974 (+4.8) | 400/400 named kernels | 2.964 |

Ordered single-thread PTX `%globaltimer` shadow stamps with 64 deferred ring
rows cut per-node latency overhead by **2.80× vs NVIDIA CUPTI** (+7.9% vs
+22.2%) and **11.2× vs the earlier 0.0715 ms (+88.7%) event backend**, while
matching CUPTI's summed GPU kernel time within 2.9% (1.654 vs 1.607 ms).
Shadow stamp intervals are ordered estimates (see `cupti/README.md`).

### 3. Large CUDA Graph forward

The graph contained 143 nodes and 131 kernels per replay over 40 replays.

| Mode | Median (ms) | Overhead | p95 (ms) | RSS (MiB) | Records | GPU time (ms) |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| Baseline | 1.7554 | — | 1.7571 | 1,340 | — | — |
| NVIDIA CUPTI | 1.7980 | +2.43% | 1.8016 | 1,402 (+62.3) | 5,240 kernels | 68.84 |
| **`rupti`** | **1.7571** | **+0.10%** | 1.7602 | 1,350 (+10.0) | 40/40 `<graph:143_nodes,131_kernels>` | 70.02 |

Timing each replay with two events added 0.0017 ms to the median, giving
**25× lower latency overhead** and 6.2× less added RSS than NVIDIA CUPTI.

### 4. Qwen BF16 decode with StaticCache and CUDA Graphs

`Qwen/Qwen2.5-0.5B-Instruct` generated 64 tokens in each of five iterations.

| Mode | Median tok/s | Change | Median (ms) | RSS (GiB) |
| --- | ---: | ---: | ---: | ---: |
| Baseline | 435.84 | — | 146.84 | 1.86 |
| `rupti` idle | 435.97 | +0.03% | — | −708 KiB vs baseline |
| NVIDIA CUPTI | 406.43 | −6.75% | 157.47 | 4.44 (+2.58) |
| **`rupti`** | **434.78** | **−0.24%** | 147.20 | 2.25 (+0.39) |

`rupti` correlated 15,420/15,420 kernels. Round 12 reported **28× lower
throughput loss** and 6.8× less added RSS than NVIDIA CUPTI. The displayed
RSS deltas give 2.58 / 0.39 ≈ 6.6×, so the reported memory ratio cannot
be reproduced from those figures alone.

### 5. Concurrent compute and profiler start/stop

Three CUDA streams ran BF16 GEMMs and asynchronous device-to-host copies
for 60 cycles of 12 iterations each.

| Mode | Median (ms) | Overhead | p95 (ms) | RSS drift | Peak RSS (MiB) | FD change |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Baseline | 1.0388 | — | 1.0540 | +20 KiB | 833 | 0 |
| NVIDIA CUPTI | 2.8660 | +175.9% | 5.0510 | +26.7 MiB | 1,101 | +5 |
| **`rupti`** | **1.5298** | **+47.3%** | **1.8004** | **+0.88 MiB** | 979 | **0** |

Compared with NVIDIA CUPTI, `rupti` had 3.7× lower median overhead,
2.8× lower p95 latency and 30× less RSS drift. No net file descriptor
growth was observed in the `rupti` run.

Run [the soak script](../benchmarks/pytorch/soak_multistream.py) in fresh processes
with no other preloads. It uses 1024 × 1024 matrices, pinned host buffers
and one synchronization per cycle. Cycle latency includes profiler start
and stop. It reports median, mean and p95, `VmRSS` drift from cycle 30 to
60, peak `VmHWM` and the change in `/proc/self/fd` count since warmup.

```sh
./cupti/build.sh
python3 benchmarks/pytorch/soak_multistream.py --mode baseline
python3 benchmarks/pytorch/soak_multistream.py --mode profiler
LD_PRELOAD="$PWD/target/release/libcupti.so.13" python3 benchmarks/pytorch/soak_multistream.py --mode profiler
```

## Four-GPU Blackwell OpenRM, Device-Memory PTX Stamps, and PyTorch Validation

The repository validates three major capabilities across four distinct Linux GPUs
(x86-64 and AArch64, 4 KiB and 64 KiB host pages, Pascal `sm_61` through Blackwell
`sm_103`/`sm_120`/`sm_121`, OpenRM `580.x` and `610.x`, CUDA 12 and 13):

1. **Device-resident HBM PTX `%globaltimer` graph stamps (`DeviceStampBuffer`)**:
   Stamps stay in GPU HBM during graph replay; only completion generations cross the bus.
2. **Readiness-gated event chaining (`ready_event(prev) == 600`)**:
   Consecutive launches on a stream share `end[i-1]` as `start[i]` only while the previous
   kernel is still in flight, eliminating idle-gap inflation in eager PyTorch traces.
3. **Multi-SKU Blackwell OpenRM topology, PMA DMA, and automatic domain clock reads**:
   Coherent write-back `NV01_MEMORY_SYSTEM` (`0x3e`, `owner = hdev`, native page alignment,
   `attr = 0x2b000000`, `attr2 = 9 / 0x400009`) enables live PMA DMA on 64 KiB-page AArch64
   GB300 in the historical run. The current automatic `openrm_probe --pm-counters`
   uses the returned profile for all four domains on GB202 and GB100/GB110.
   On GB20B it reads and stops only the two programmed SM domains.

The measured GB300 run used the allocation flags above. The current probe
and collector use `attr = 0x2a000000` so the driver selects the page size.

### Four-GPU Hardware Summary

These measurements predate the two-domain GB20B probe and the periodic
mask changes. The original output labels are preserved below. The +0x78
registers measure domain clocks. The historical labels `tensor`, `l2`
and `dram` do not establish event counts.

| Platform & arch | Driver / CUDA | Issue #6 (`cu12` & `cu13`) | 8-kernel native graph (3 × 200 replays) | Live `--cuda-pc-stream` | Zero-arg `--pm-counters` |
| --- | --- | --- | --- | --- | --- |
| **NVIDIA GeForce RTX 5090** (`sm_120`, GB202, `x86_64`, 4 KiB) | `610.57.04` / CUDA `13.0` | Pass (`sm_120`, 40/40 graphs) | PyTorch 8-node table below: **39.6 µs (+4.2%) PTX** vs CUPTI 46.2 µs (+21.6%) | **`rc=0`**: **392.5 MB** DMA, 12,265,420 packets, **37,900,540 decoded samples** (`1,254` pulses) | **`rc=0`**: `ns=360640 sm=708243 tensor=1008553 l2=856616 dram=1008653 elapsed=704488` |
| **NVIDIA GB300** (`sm_103`, GB100/110, `aarch64`, **64 KiB**, unprivileged) | `610.57.04` / CUDA `12.9` & `13.4` | Pass (`sm_103`, 40/40 graphs) | Base 17.31 µs (10.28 µs pipelined); CUPTI 26.59 µs (14.36 µs pipelined, 3,200 kernels); **`rupti` PTX 21.82 µs (+4.51 µs — 2.06× lower overhead, 3,200/3,200 kernels)**; `rupti` whole 25.41 µs (**13.43 µs pipelined**) | **`rc=0`**: **244.0 MB** DMA, 7,624,181 packets, **23,383,861 decoded samples** | **`rc=0`**: `ns=612384 sm=745332 tensor=1264218 l2=1232378 dram=611462 elapsed=742575` |
| **NVIDIA GB10** (`sm_121`, GB20B, `aarch64`, 4 KiB) | `580.173.02` / CUDA `13.0` | Pass (`sm_121`, 40/40 graphs) | Verified (`cu12` & `cu13`) | 48/48 SMs + GPC routers programmed (`rc=0`), 1.17 MB PMA DMA active (standalone `PM_TRIGGER` channel unsupported on unified-memory SoC FIFO) | **`rc=0`**: `ns=4544320 sm=7232525 tensor=9948533 l2=8950597 dram=8424261 elapsed=7230559` |
| **NVIDIA Tesla P40** (`sm_61`, GP102, `x86_64`, 4 KiB) | `580.178.04` / CUDA `12.6` & `13.3` | Pass (`sm_61`, 40/40 graphs) | Base 16.89 µs (11.46 µs pipelined); `rupti` whole **21.14 µs** (12.90 µs pipelined); `rupti` PTX 42.16 µs (3,200/3,200 records on `.target sm_60`) | Clean `-ENOTSUP` (`-95`) | Clean `-ENOTSUP` (`-95`) |

### Fresh RTX 5090 PyTorch 2.13 (`cu130`) Suite (Device-Memory PTX Stamps & Readiness-Gated Chaining)

| Suite | Baseline | NVIDIA CUPTI | `rupti` | Notes |
| --- | ---: | ---: | ---: | --- |
| **2. 8-Node Small Graph (per-node PTX HBM)** | 38.0 µs (mean 38.5) | 46.2 µs (+21.6%), 400 kernels, 1,606.2 µs GPU | **39.6 µs (+4.2%)**, 400/400 kernels, **1,624.1 µs GPU** | **5.1× lower overhead than CUPTI**; GPU sum within 1.1% |
| **2. 8-Node Small Graph (whole-replay)** | 38.0 µs | 46.2 µs (+21.6%), +20.6 MiB RSS | **41.0 µs (+7.9%)**, +2.6 MiB RSS | **2.7× lower overhead**, 8× less added RSS |
| **3. Large Graph (4L Transformer, 143 nodes)** | 1.7548 ms | 1.7975 ms (+2.43%), +60.0 MiB RSS, 68.82 ms GPU | **1.7566 ms (+0.10%)**, +9.0 MiB RSS, **69.99 ms GPU** | **23.7× lower overhead**, 6.7× less added RSS |
| **1B. Eager Training (CUDA-only, 30 steps)** | 4.565 ms (mean 4.537) | 5.729 ms (mean 6.152), 8,310 kernels, 83.90 ms GPU | 5.736 ms (**mean 5.968**), 6,660 kernels, 73.76 ms GPU | Lower mean latency; accurate per-kernel durations |
| **1A. Eager Training (CPU+CUDA, 30 steps)** | 8.287 ms | 13.805 ms (mean 14.037), 11,850 kernels, 232.6 ms GPU | 13.905 ms, 9,600 kernels, **181.0 ms GPU** | Readiness-gated chaining eliminates idle-gap inflation (down from 427.8 ms; 18.86 vs 19.63 µs/kernel) |

### Hardware Export-Table Ring & Clean-Room QMD Graph Timing (RTX 5090, Zero Env Vars)

Measured on **NVIDIA GeForce RTX 5090** (`sm_120`, OpenRM `610.57.04`, CUDA `13.0`, PyTorch `2.13.0+cu130`) with default settings (zero environment variables, both wheel drop-in replacement and `LD_PRELOAD`), auditing every Chrome trace event category against NVIDIA CUPTI (`libcupti.so.13`):

| Workload | Baseline | NVIDIA CUPTI (`libcupti.so.13`) | `rupti` Drop-in | `rupti` `LD_PRELOAD` | Trace Parity & Result |
| --- | ---: | ---: | ---: | ---: | --- |
| **1. Dense Eager (25,800 k + 400 mc)** | 3.983 ms | 5.664 ms (+42.2%; post-stop 5.272 ms) | **4.755 ms** (+19.4%; post-stop **3.960 ms**) | **4.736 ms** (+18.9%; post-stop **3.993 ms**) | **2.23× lower overhead**, 0% post-stop vs +32.4%; exact 25,800 k / 400 mc / 26,626 rt (`INVALID=0`) |
| **2. PyTorch 1A (CPU+CUDA, 30 steps)** | 9.368 ms | 17.798 ms (+90.0%) | **15.330 ms** (+63.6%) | **12.378 ms** (+32.1%) | **1.41×–2.80× lower overhead**; exact 11,850 k / 540 mc / 930 ms / 13,921 rt (`INVALID=0`) |
| **3. PyTorch 1B (CUDA-only, 30 steps)** | 4.720 ms | 5.967 ms (+26.4%) | **5.265 ms** (+11.5%) | **5.209 ms** (+10.4%) | **2.29×–2.55× lower overhead**; exact 8,310 k / 360 mc / 360 ms / 9,451 rt (`INVALID=0`) |
| **4. S2 8-Node Small Graph (50 steps)** | 37.9 µs | 46.5 µs (+22.7%), 400 k, 1,610.8 µs GPU | **41.6 µs** (+9.8%), 400 k, 1,619.9 µs GPU | **41.7 µs** (+10.0%), 400 k, 1,608.6 µs GPU | **2.26×–2.32× lower overhead**; exact 400 k / 151 rt (`unk=0`, `<=0=0`) |
| **5. S3 143-Node Large Graph (40 steps)** | 1.7383 ms | 1.7924 ms (+3.11%), 5,240 k, 480 ms, 68.50 ms GPU | **1.7764 ms** (+2.19%), 5,240 k, 480 ms, 67.99 ms GPU | — | **1.42× lower overhead** (`16.0 µs` faster than CUPTI); exact 5,240 k / 480 ms / 664 rt + full `#22` kernel resource attributes (`unk=0`, `<=0=0`, `INVALID=0`) |
| **6. Forward Graph (131 nodes, in-profile / pre-captured)** | 677.4 / 677.2 µs | 715.8 / 713.6 µs (launch 87.3 / 84.5 µs) | **700.9 / 701.0 µs** (launch **55.9 / 55.1 µs**) | — | **12.6–14.9 µs faster than CUPTI** on both in-profile and pre-captured graphs (3,560 k, 160 ms, `regs>0=3560`, `occ=100%`) |
| **7. Multi-Stream Training Graph (395 nodes, in-profile / pre-captured)** | 3.1250 / 3.1250 ms | 3.2583 / 3.2546 ms (launch 383.0 / 375.1 µs) | **3.2193 / 3.2191 ms** (launch **298.6 / 240.0 µs**) | — | **1.38×–1.41× lower overhead** (`35.5–39.0 µs` faster than CUPTI); full forward+backward+AdamW multi-stream QMD + compute-channel memset timing |

## Host and QEMU validation

The CI test suites run without GPU hardware using a simulated CUDA driver.
Native x86-64 and QEMU AArch64 runs cover the shared and static C libraries,
the diamond graph, OpenRM permission and reservation failures, DMA decoding,
both CUDA 12 and CUDA 13 profiles and both late loading and preloading. Each
profile supplies [87 versioned CUPTI functions](../tests/abi/cupti.abi).
The native tests enumerate all 83 PM metric spellings and submit each to
the configuration API. They also exercise subscriber conflicts, callback
state, per-thread error isolation and attribute size negotiation. A separate
test links the full static archive.

Both profiles passed private and public parity on native x86-64 and
AArch64 under Debian Bookworm's QEMU 7.2.22. In a separate probe,
`madvise` returned zero for `MADV_WIPEONFORK` on both. The child read zero
natively and retained the parent's byte (1) under QEMU. In public parity,
both child flush calls returned 12 and the parent resumed manual
delivery. The child-only `pthread_atfork` handler covers ordinary `fork()`
on pre-4.14 Linux and QEMU linux-user before 8.0. Where the kernel wipes
the marker, it also protects calls before that handler runs. Neither
check requires a system call during dispatch.

Both profiles require successful handler registration. With registration
forced to fail on x86-64 and emulated AArch64, `cuptiActivityFlushPeriod(0)`
and `cuptiActivityFlushAll(0)` returned 12 in both parent and child. This
held when `madvise` reported success without wiping, when it rejected the
request and when the probe passed the request through to the system.

### Negative cases

[The negative suite](../tests/c/negative_security.c) passed **883/883 = 100%** (391 C ABI/DMA + 246 CUDA 12 + 246 CUDA 13)
on both native x86-64 and emulated AArch64 with the expanded ABI.

| Suite | Rejected or safely suppressed per run |
| --- | ---: |
| C ABI and DMA reader | 391/391 = 100% |
| CUDA 12 CUPTI | 246/246 = 100% |
| CUDA 13 CUPTI | 246/246 = 100% |

Each counted check requires the expected error or suppression. A rejected
call with the wrong status fails the test. Setup, valid controls and LIFO
recovery checks are excluded. Each profile counts the 128-signal reentry
storm once and the fork check once. Descriptor cases require both
`-EBADF` and unchanged `errno`. A separate scripted RM test rejects a
batch with a bad second operation before any ioctl.

The counts cover the enumerated inputs. A raw pointer alone carries no
allocation length. Callers must supply mapped, live, disjoint buffers of
the declared sizes. The DMA reader checks the packet length and logical
TPC before calling the fixed-size decoder. A drop flag discards a stale
partial sample. It can accompany new payload bytes.

### Microbenchmark timing

The table reports medians of five runs of `tests/cupti.sh`'s million-call
loop pinned to the same x86-64 CPU. The runtime and driver are simulated.

| Operation | `4dc57bc` (ns) | Current (ns) |
| --- | ---: | ---: |
| Direct launch | 2.20 | 2.20 |
| Idle wrapper | 2.20 | 2.20 |
| API and kernel collection | 275.32 | 168.97 |
| External push and pop together | 237.98 | 25.27 |

A separate 9,600-launch chain used 9,601 elapsed-time calls and no additional
context queries after warmup. A context change forced one new lookup.
These checks measure host overhead and driver call counts.

### Simulated Kineto check

`tests/cupti/torch_kineto.sh` uses the installed PyTorch profiler and simulated
driver intervals. PyTorch 2.13.0 with CUDA 13.0 exported correlated kernel,
host-to-device copy, fill and 150-node replay records. A one-node graph
produced a whole-replay label by default and a named kernel with node ID
55 in per-node mode. All intervals were within 5 microseconds of 125.

See the [verification scope](verification.md) for formal proof boundaries.
