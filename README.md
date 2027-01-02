# rupti

[![CI](https://github.com/eunomia-bpf/rupti/actions/workflows/ci.yml/badge.svg)](https://github.com/eunomia-bpf/rupti/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Rust: no_std](https://img.shields.io/badge/rust-no__std-orange.svg)](src/core)
[![Verification of 3,327 theorems](https://img.shields.io/badge/Verification-3%2C327%20theorems%20%7C%200%20proof%20holes-brightgreen.svg)](docs/verification.md)

**Formally verified, ultra-low-overhead Linux GPU profiler and drop-in CUPTI replacement — `no_std` Rust with a 218-line C11 ABI shim and zero C++ runtime dependencies.**

`rupti` replaces `libcupti.so.12` / `libcupti.so.13` via `LD_PRELOAD` (or late `dlopen`) for PyTorch (`torch.profiler` / Kineto) and native CUDA applications, and ships a standalone OpenRM collector (`librupti.so` / `rupti` crate) for out-of-process clock calibration, FECS context-switch tracing, live Blackwell warp PC sampling, and hardware PMM counters.

- **2.2×–28× lower profiling overhead than NVIDIA CUPTI (zero env vars)**: hardware export-table pushbuffer timestamp rings and a clean-room multi-architecture QMD graph trampoline cut overhead **2.23×** on dense eager launches (**+18.9%** vs **+42.2%**, **0.0%** post-stop vs **+32.4%**), **2.3×–2.5×** on CUDA-only eager training (**+10.4%** vs **+26.4%**), and **2.3×** on 8-node CUDA Graphs (**+9.8%** vs **+22.7%** default per-node QMD; **+4.2%** with PTX HBM stamps) with exact kernel, memcpy, memset, runtime, and synchronization parity; whole-replay timing on a 143-node Transformer graph adds **+0.10%** vs **+2.43%**, and Qwen2.5-0.5B BF16 graph decode cuts throughput loss **28×** (**−0.24%** vs **−6.75%**).
- **All-architecture GPU & OpenRM hardware telemetry (`sm_61`–`sm_121`)**: per-node QMD graph timing across Volta through Blackwell (`sm_70`–`sm_121`, up to 16,384 nodes, including pre-captured, multi-stream, and in-place-updated graphs), dynamic PTX `%globaltimer` shadow stamps back to Pascal (`sm_61`), and OpenRM PMM/PC sampling verified live on **RTX 5090 (`sm_120`)**, **GB300 (`sm_103`, AArch64 64 KiB pages)**, **GB10 (`sm_121`)**, and **Tesla P40 (`sm_61`)**.
- **Formal verification** covers **3,327 theorems** across **32,207 audited declarations**. The proofs cover **679/679** extracted production functions (**949/949** including loops). Control-flow verification spans **2,975** MIR bodies and **39,735** blocks across **48/48** production Rust files, with **1,304** kernel-checked `Requires` claims in **1,302** theorems.
- **Minimal native footprint** on Linux `x86_64` and `aarch64`. The collector and CUPTI libraries depend only on `libc.so.6` and the ELF loader (`<= GLIBC_2.34`). Strict linking checks for reachable panics. Each tested x86-64 CUPTI profile has `PT_TLS = 66 B` and `.data = 26,624 B`.

---

## Quickstart

### 1. Drop-in PyTorch / CUDA Profiler (`LD_PRELOAD`)

Build the CUDA 12 & 13 drop-in libraries (Rust 1.98.1 + GNU C compiler) or unpack a prebuilt `rupti-*-unknown-linux-gnu.tar.gz` release archive:

```sh
./cupti/build.sh

# CUDA 13 (e.g. PyTorch 2.13+cu130) — zero code changes, per-node QMD graph timing by default
LD_PRELOAD="$PWD/target/release/libcupti.so.13" python3 train.py

# CUDA 12
LD_PRELOAD="$PWD/target/release/libcupti.so.12" python3 train.py

# Optional: force per-node PTX %globaltimer HBM shadow stamps on sm_70–sm_121 (<= 32 nodes)
RUPTI_FORCE_PTX_GRAPH=1 RUPTI_GRAPH_NODE_BUDGET=32 LD_PRELOAD="$PWD/target/release/libcupti.so.13" python3 train.py

# Optional: single whole-replay interval per CUDA Graph launch
RUPTI_GRAPH_TIMING=whole LD_PRELOAD="$PWD/target/release/libcupti.so.13" python3 train.py
```

Existing `torch.profiler.profile(...)` and CUPTI clients work unmodified. By default, CUDA Graphs use per-node QMD hardware timestamping on `sm_70`–`sm_121` (falling back automatically to PTX shadow stamps on `sm_61` and future architectures); `RUPTI_FORCE_PTX_GRAPH=1` with `RUPTI_GRAPH_NODE_BUDGET=N` forces PTX HBM shadow stamps on graphs up to `N` kernel nodes, and `RUPTI_GRAPH_TIMING=whole` emits one correlated interval per replay. See [cupti/README.md](cupti/README.md) for all 87 exported symbols and tuning controls.

Both CUPTI profiles support [activity controls](cupti/README.md#activity-controls) for latency, launch metadata, thread IDs, synchronization records and delivery. Register callbacks before flushing. Completion callbacks receive the original allocation size even when a byte cap limits the valid data. Forced delivery can report incomplete kernels with unknown timestamps. A nonzero period starts a delivery worker.

After `fork()` returns, the child cannot flush the parent's activity buffers. Both profiles first request `MADV_WIPEONFORK` so Linux 4.14 and later can clear a marker before any child code runs. They then require a child-only `pthread_atfork` handler. Registration failure disables collection even if `madvise` reports success. Without a wipe, as on older kernels or QEMU linux-user before 8.0, protection starts when the handler runs. Dispatch checks the marker and generation without system calls.

A scoped flush keeps query records with their API calls. Incomplete queries are included by default when synchronization activity is enabled. Contexts, default streams and explicit streams have separate IDs, even when handles coincide. Whole graph launches produce one kernel on the launch stream whether the callback comes from the runtime, the driver or both. Dynamic PTX nodes use their captured stream when available. A failed scoped timestamp copy leaves the replay pending for retry. A failed global copy counts only undelivered replays. The [host regressions](docs/results.md#activity-delivery) use simulated drivers.

### 2. Rust Crate & C11 Collector (`rupti`)

```sh
cargo add rupti
```

- **Default (`#![no_std]`)**: pure `#![forbid(unsafe_code)]` verified modules under `src/core/` (MPMC record ring, 128-bit affine PTIMER calibration, OpenRM register/batch validator, PMA ring & Blackwell PC packet decoder, Space-Saving hot-PC tracker, FECS context-switch tracker, timeline & graph planners, and CUPTI helpers).
- **C11 ABI** — Build with `--release --no-default-features --features c-abi --crate-type staticlib,cdylib` for `librupti.so` and `librupti.a`. The 62 functions in [include/rupti.h](include/rupti.h) include `int rupti_pm_peaks(uint32_t ordinal, uint64_t out[3]);`. A bounded seqlock protects the three outputs in order — DRAM bytes/s, LTS sectors/s and a nonzero collector generation. The call returns `-EBUSY` after four unsuccessful attempts without taking the snapshot lock.

**C ABI extension.** The additive extension increases the export count from 57 to 62. The five `rupti_pc_stream_*` exports (`rupti_pc_stream_open`, `rupti_pc_stream_start`, `rupti_pc_stream_drain`, `rupti_pc_stream_stop`, `rupti_pc_stream_close`) are the OpenRM PC sampling stream entry points: open, start, drain, stop and close. All existing exports and layouts are unchanged.

**Rust API migration.** Initialize `ClientState` with `closing: false`, `release_remaining: 5` and `MuxJournal { available: 0, dirty: 0, required: 0, pending: [false; 202], saved: [0; 202] }`. Pass the journal to mux setup and cleanup. PM ratio helpers now return a `u128` denominator so multiplying nanoseconds by the partition count stays exact. The C layouts are unchanged. `CounterOs::pm_program` now returns the available unit mask with the profile. Pass the mask to `stream_routes`, `topology_counter_mask` and `release_domains` alongside their other inputs. `CounterOs::pm_stop` takes a mutable release cursor. Use `pmm_stream_unit` for the descriptor, `routed_units` for the mask and `set_stream_credits_ops` for the complete allocation.

CUPTI host discovery lists 46 base metrics. Their suffixes yield 83 spellings across 22 formulas, including all nine LTS, DRAM and DRAMC peak percentages. [CUPTI counter images](cupti/README.md#interpreting-memory-throughput) use a 32-byte v2 header with `IMAGE_SIGNATURE_V2` (`0x52555033`), a sample count and a session tag. Readers reject v2 prefixes truncated to a v1 size and accept 16-byte v1 headers (`0x52555032`). The tag combines the profiler table address, a local serial number and monotonic time so that reloading the library at the same address can produce a new tag. Decode rejects a mismatched tag or DRAM rate with status 1 before draining samples.

Host planning intersects any supplied availability image with the chip's periodic mask. For owned readers, image sizing checks that any required counters fit a single periodic pass. Duration alone uses timestamps, and borrowed readers can size all available snapshot words.

Owned DMA streams use hardware trigger timestamps. When `rupti_pm_peaks` is available, Enable can call `rupti_pm_auto_open_peaks` to open and capture the collector generation and DRAM rate under one slot lock. A successful open with generation zero returns 27 and invokes legacy close when available. A generation-only provider must supply a nonzero identity. On an occupied live slot, `rupti_pm_auto_open` returns 0 and `rupti_pm_auto_open_peaks` returns `-EEXIST` without writing output. Both opens return `-EBUSY` during teardown. Without a published handle, Enable and GetCounterAvailability return 13 on a competing atomic open or a closing collector. A retry can borrow a live collector. Start checks identity and allocates both the ring and drain batch before starting DMA. Failure to allocate either returns `CUPTI_ERROR_OUT_OF_MEMORY` (8). With the matching `_gen` exports, start, stop, drain and close compare the saved generation under the same lock as the operation. The generation mixes the loader count with the library instance address to distinguish reloads and simultaneously mapped instances.

On older providers, Enable and GetCounterAvailability query peaks after opening an owned reader. If the query fails, the profiler publishes no handle or mask. It attempts one immediate close unless the collector is missing, then discards the reader even if close was busy. A later retry could close a replacement. Providers without a peak query use `rupti_pm_auto_open` and zero rates until Start can acquire an identity.

After a successful availability probe, a failed close remains retryable through GetCounterAvailability, Enable, Deinitialize or Finalize, including on providers without a peak query. The profiler rechecks any saved identity before every unchecked close or stop, including SM-only Stop retries.

`rupti_pm_stream_drain_gen` checks the generation and returns the drained stream’s LTS rate through an optional seventh argument, `uint64_t *lts_peak_out`. Both operations run under the drain lock. CUPTI keeps the highest rate returned by successful reads, including the final empty read. A new stream on the same collector can reset its published rate without changing the previous session’s result. For identified providers without this callback, CUPTI checks ownership before each read and confirms the peak before exposing samples, overflow or completion. A pre-drain permission failure (`-EACCES`) returns `CUPTI_ERROR_INSUFFICIENT_PRIVILEGES` (35), just as it does at Stop and during peak refresh. Decode leaves the image unchanged and skips that read.

**Retrying PM operations.** Backend contention (`-EBUSY` or `-EAGAIN`) maps to `CUPTI_ERROR_NOT_READY` (13). Enable returns `CUPTI_ERROR_MAX_LIMIT_REACHED` (12) if the device already has a published handle, including during pending teardown. Contention for the CUPTI slot itself also returns 12. While a failed Disable leaves a close pending, Start, SetConfig and GetCounterAvailability return 13. If the hardware stop fails, the session stays running and Stop can be retried. Once hardware stops, Stop returns `CUPTI_SUCCESS` (0) even if the initial drain fails. Stop defers the DMA drain while confirmed intervals or overflow await delivery, or a peak check is pending.

If a generation-bound Stop drain reports only a retryable overflow and the ring is empty, the first Decode into an empty image returns zero samples, `overflow = 1` and `OTHER` (0) without another read. The next Decode retries the tail. A busy read returns 13 and a replaced collector returns 27 without changing the outputs. Fallback overflow still requires peak confirmation.

**Library unload.** Finalize and Deinitialize report the first cleanup error for the caller to retry. When the library actually unloads or the process exits, the destructor skips busy slots and makes up to eight cleanup attempts per claimed PM slot, including pending closes. Only status 13 triggers a retry, with a 1 ms delay between attempts. On terminal failure it clears the handle and control state. It releases the ring and resets the reader only for DMA or a stopped worker. The backend collector can remain open if the provider keeps failing.

**Borrowed collectors.** Start pins the loaded CUPTI library with `RTLD_NOW | RTLD_NOLOAD` before creating the polling worker. Closing the application’s handle while polling leaves the code mapped. A normal Stop joins the worker and drops the pin, allowing the last `dlclose` to unload the library. If the join fails, the worker keeps its code, configuration and ring. DMA takes no pin.

A busy polling tick (13) breaks counter continuity. The next valid snapshot sets a fresh baseline, so no interval spans the gap. Live Decode reports `END_OF_RECORDS` (2) when it exhausts the published samples with room left in the image. Polling continues until Stop.

Stop joins the worker. If no sample was published, Stop attempts a final snapshot only with a valid baseline. A missing baseline or a busy final read then leaves zero completed samples and Stop succeeds. Other snapshot errors propagate. Decode never reads live counters. It releases an empty stopped ring with `END_OF_RECORDS`, allowing immediate restart.

Both auto-close calls stop a running DMA stream before releasing its buffers. A failed stop or later release retains the collector, descriptors and generation so close can retry the unfinished steps. Once close begins, only cleanup can proceed. Start, drain and `rupti_pm_peaks` return `-EBUSY`. Capability and snapshot reads return `-ENODEV`. If close returns `-ENODEV` and peaks are busy, CUPTI retains the pending close for retry. OpenRM commits the stream accumulator only after DMA acknowledgement succeeds. If an overflow discard fails, the collector remembers the gap even if the next cursor reports no overflow. It discards complete packets through the new cursor before resuming sampling, so no interval spans the gap.

OpenRM programs each signal mux and PMM unit in a separate all-or-none batch. A failed mux excludes its dependent units. A complete reply with a register error confirms rejection. An ioctl failure or a short or oversized reply leaves the write outcome uncertain. The collector keeps those unit bases for rollback and shutdown. Only confirmed successes count toward the requested metrics. The periodic collector writes SM_PM_CTRL only at the selected TPCs. Before the first write to each mux, OpenRM reads its original value. A failed read skips that write. Rollback, Stop and close restore the saved masked bits in reverse order and retain failures for retry.

The fourth argument to `rupti_pm_stream_start_gen` selects the required counter slots. Bits outside the topology-dependent mask, including bit 8 (L2 hit rate), return `-EOPNOTSUPP` before register writes. If no unit succeeds or a required counter is missing, setup attempts to disarm every recorded base and skips the trigger. The first relevant `-EBUSY` or `-EAGAIN` takes priority. Otherwise setup preserves the first relevant ioctl error in batch order across muxes and units, including `-EOPNOTSUPP` even when no units armed. For register rejection or a missing TPC alone, it returns `-EIO` if no unit armed and `-EOPNOTSUPP` otherwise. These two fallback errors map to CUPTI status 27. On either retryable error, Start releases the ring and DMA batch so the same handle can retry immediately. The two-argument `rupti_pm_stream_start` requires at least one confirmed unit.

A successful `rupti_pm_stream_start_gen` pins start, stop and drain to matching `_gen` calls until `rupti_pm_auto_close` or `rupti_pm_auto_close_gen` destroys the collector. Unchecked calls return `-EBUSY` before hardware access, including zero-capacity drains. Empty confirmation and terminal overflow can end the stopped tail without releasing ownership. A failed checked start leaves ownership unchanged.

Both stream start calls return `-EBUSY` while streaming or while a stopped DMA tail remains unread. This preserves the registers, buffered samples and LTS peak. Every nonempty stopped drain requires another read, even when the output has free space. Auto-close can discard an unread tail. If rollback fails, Start returns the original setup error and the collector retains the armed bases. Before teardown begins, Stop, close and the next start retry disarming those units, including both trigger stops if activation was attempted.

Start finishes any outstanding shutdown, then checks for late DMA twice. It checks before programming registers and again after programming the muxes and units with triggers off. Each check discards whole 32-byte packets and requires a second read with zero bytes, no overflow and the same aligned `put`. A failed cursor query, an acknowledgement attempt or overflow on either read sets `backlog_dirty`. Moving the software cursor, failed trigger submission and terminal overflow also set it. A clean check reconciles the cursor. Drain keeps returning `-EBUSY` until Start succeeds.

Immediately before enabling triggers, Start samples GPU PTIMER. Only successful activation installs that timestamp as the session floor and clears the LTS peak. Drain skips earlier triggers and ignores counters until a valid trigger arrives. This assumes a monotonic GPU clock shared by the sampler and trigger packets, with old triggers strictly earlier than the sample and their counters ordered before the first new trigger.

Shutdown uses up to seven strict batches of 61 units. The first includes the trigger disables. Each batch is all-or-none. A reply count mismatch returns `-EIO` and retains the armed bases for retry. A failed stop keeps the session running for retry unless the collector is confirmed lost. A failed close keeps the handle valid for another Disable or Finalize.

When an external close leaves peaks busy, GetCounterAvailability returns 13 without writing a stale mask. With both generation callbacks, Disable and Finalize stop and close without querying peaks. If the provider exports `rupti_pm_auto_close_gen` but lacks `rupti_pm_stream_stop_gen`, busy peaks block unchecked stop. Disable and Finalize then pass the saved generation to auto-close, which stops DMA and closes under one slot lock. If close returns `-ENODEV` and peaks remain busy, cleanup returns 13 and retains the running session for retry.

Other busy ownership checks return 13 and query I/O errors return 27. Both preserve the handle. When profiler cleanup fails, `cuptiFinalize` reopens the entry gate and records the returned status for the next `cuptiGetLastError` call. On legacy providers, a second `-ENODEV` from a snapshot confirms loss after a stop or close reports `-ENODEV`. Confirmed loss releases local resources without closing a replacement.

After Stop, an ordinary partial packet holds back the whole read with `-EAGAIN`. A stopped drain with output space checks the cursor again after each full acknowledgement. Before decoding and again before flushing, the collector checks that `get + available` and `put` agree modulo the ring size. It merges late counters into the pending snapshot and flushes only on a consistent, empty, overflow-free read. A later trigger retains the cumulative counters and the prior timestamp for LTS clock measurement. Overflow recovery breaks the timestamp pair. If the check fails, a packet is incomplete or data remains after 16 passes, the tail stays open. The call returns any committed snapshots first. A live drain makes one pass.

If a counter arrives after its trigger was flushed, the collector acknowledges that packet, latches overflow and stops before the next packet, even at ring wrap. With no committed snapshots, Drain returns `-EAGAIN`. The next successful recovery reports overflow and clears the partial interval. Counters before the first valid trigger or immediately after a gap are still ignored.

Drain remembers overflow even on a failed query or a consume-only reply. A successful consume reporting loss returns the committed snapshots or `-EAGAIN` if there are none. It leaves a stopped tail open for the next drain to report the gap.

A zero-capacity read cannot release the restart guard. Late packets, failed cursor queries or acknowledgements, and a first stopped hardware overflow re-arm the guard even after an earlier empty confirmation.

When the final trigger lacks a required packet and the stopped DMA cursor is confirmed empty, a drain with output space and no committed prefix reports overflow immediately and releases the collector restart guard. CUPTI prefers `rupti_pm_stream_drain_status_gen`, which marks this terminal gap with status 2 under the same lock. For any status-2 batch, CUPTI processes the committed snapshots and stops draining immediately, even when the batch is full. Decode reports the gap once and returns `END_OF_RECORDS` on an empty ring. The gap ends the session’s hardware reads even if the collector stopped externally or Stop returned an error. A later CUPTI Stop completes locally so it cannot stop a replacement stream on the same generation. Disable still closes the owned collector. Providers with only the original Boolean overflow flag use the existing confirmation rule of a clean empty read or two successive empty overflows. Even a clean short read that emits the last snapshot keeps `tail_pending` set. A matching Start returns `-EBUSY` until the confirming `(0, 0, false)` read or terminal overflow, so a new stream cannot supply samples or an LTS peak to the old one. CUPTI reads again within the same pull while space and the 16-round budget permit. An error keeps the tail open and preserves priming and published intervals.

Overflow recovery first checks that wrapping subtraction of `available & 31` from `put` gives a 32-byte aligned cursor. Skew returns `-EPROTO` before acknowledgement. Only a hardware overflow sets the retry latch on skew. A flag-cleared remnant leaves the latch unchanged, so the next clean read can deliver complete packets. With an aligned cursor, recovery acknowledges whole packets and reduces the aligned cursor modulo the buffer size. A partial suffix left by a live or stopped overflow counts as loss after Stop only while no complete packet is available. The first stopped loss allows a retry. If the suffix persists, the next read with output space reports loss and ends the tail. Start must then reconcile the remaining bytes.

Decode copies buffered samples before releasing the ring. Once the tail and peak are confirmed, Decode reuses that peak without querying the provider. Stop and Decode limit each DMA read to the space available in the ring. With image space left, Decode reports `OTHER` (0) when a drain is still pending. After Stop, keep decoding until `END_OF_RECORDS` (2), switching to a fresh image on `COUNTER_DATA_FULL` (1). A successful final peak retry releases the exhausted ring immediately.

The 96-byte full snapshot and 104-byte sample retain 32-bit counters. DMA windows must fit at the DRAM wire rate or **4× sustained LTS throughput** to allow for mixed-port bursts. LTS percentages still use the sustained rate. Borrowed collectors read counters and timestamps separately, so the elapsed time cannot rule out wrap. For these collectors, DRAM and LTS throughput percentages and the LTS sector rate return `CUPTI_ERROR_NOT_SUPPORTED` (27) with the output unchanged, as do DMA windows that fail a bound. The LTS sector rate also requires a nonzero peak, including on legacy images. Raw counters remain available.

**Partition coverage.** For a nonzero counter mask the collector repeats the chosen SM profile on every active TPC in the live GPC and TPC masks. It rejects simultaneous requests for conflicting profiles. Each complete trigger contributes one delta per selected bank and active TPC, including idle TPCs. A packet-count mismatch, foreign sequence or unrepresentable requested sum opens an overflow gap. Packets with the same tag and sequence carry no partition identity, so the count cannot detect a duplicate replacing a missing packet. The zero-mask diagnostic entry retains its original routing.

The host pool holds 256 objects independently of the 16 GPU slots. The caller sizes sample storage. On 64-bit targets the maximum is 4,294,967,294 intervals, with one count reserved for priming. Start caps the internal worker ring at 65,536 cells independently of the image size.

**Single-pass coverage.** `rupti_pm_supported_counters` reports up to `0x66ff` on AD102/AD103, GH100, GB100/GB110 and GB202, and `0xf7` on GB20B. With only one active TPC, bits 1 and 7 drop out, leaving `0x667d` and `0x75` respectively. GB100/GB110 programs only PCIe (`0x1617`) at `0x24c000`. NVLink RX and TX use separate units (`0x59` and `0x58`).

These are maximum masks with all listed peripherals present. The bits describe snapshot slots. Bit 5 carries issued instructions. Tensor cycles (bit 1) come from TPC group 1 and elapsed cycles (bit 4) from group 0; the periodic image programs the slot 0 + slot 3 combination in a single pass, so derived metric 5 (slot mask 18) is supported alongside the Tensor sum. Automatic DRAM and LTS collection requires a single active FBP at physical index zero and the corresponding controllers. Additional unicast FBP offsets remain unverified. Integrated devices omit PCIe.

Periodic sampling excludes L2 hit rate (bit 8), NVLink (11–12) and all five stall percentages (15–19). Hits conflict with total sectors. Stall numerators need complete signal groups and active warps from the same TPCs. These multi-pass metrics, separate NVLink collection, multi-FBP routing and live validation of device-wide sums are tracked in [#86](https://github.com/eunomia-bpf/rupti/issues/86), along with the multi-FBP unicast stride and NVLink PMM hardware calibration. Tensor utilization (metric 5) is supported, and DRAM byte versus sector scaling is settled in code by the 32-byte sector scale in `sector_rate`. See [configuration checks](docs/results.md#periodic-counter-configuration).

### 3. Direct OpenRM Hardware Sampling (`openrm_probe`)

```sh
./benchmarks/build_probe.sh target/release/openrm_probe

# Live Blackwell warp PC sampling (binds active CUDA compute TSG, streams PMA DMA, decodes warp PCs & stalls)
LD_LIBRARY_PATH="$PWD/target/release" ./target/release/openrm_probe 2 --cuda-pc-stream

# Domain clocks at +0x78. GB20B reports sm0_clk and sm1_clk. Other profiles add fbp_clk and sys_clk.
LD_LIBRARY_PATH="$PWD/target/release" ./target/release/openrm_probe --pm-counters
```

---

## Real-GPU Benchmarks vs NVIDIA CUPTI

### PyTorch 2.13 + CUDA 13.0 on NVIDIA GeForce RTX 5090 (`sm_120`, OpenRM `610.57.04`, default zero-env-var mode)

| Workload | Baseline | NVIDIA CUPTI (`libcupti.so.13`) | `rupti` Drop-in / `LD_PRELOAD` | Overhead & Parity |
| --- | ---: | ---: | ---: | --- |
| **Dense Eager (25,800 kernels + 400 memcpy)** | 3.983 ms | 5.664 ms (+42.2%; post-stop 5.272 ms, +32.4%) | **4.755 ms / 4.736 ms** (+18.9%–+19.4%; post-stop **3.960 ms**, 0%) | **2.23× lower overhead**, 0% post-stop; exact 25,800 k / 400 mc / 26,626 rt |
| **Eager Training 1A (CPU+CUDA, 4L, 30 steps)** | 9.368 ms | 17.798 ms (+90.0%) | **15.330 ms / 12.378 ms** (+32.1%–+63.6%) | **1.41×–2.80× lower overhead**; exact 11,850 k / 540 mc / 930 ms / 13,921 rt |
| **Eager Training 1B (CUDA-only, 4L, 30 steps)** | 4.720 ms | 5.967 ms (+26.4%) | **5.265 ms / 5.209 ms** (+10.4%–+11.5%) | **2.29×–2.55× lower overhead**; exact 8,310 k / 360 mc / 360 ms / 9,451 rt |
| **8-Node Small CUDA Graph (per-node QMD)** | 37.9 µs | 46.5 µs (+22.7%), 400 kernels | **41.6 µs / 41.7 µs** (+9.8%–+10.0%), 400/400 kernels | **2.26×–2.32× lower overhead**; exact 400 k / 151 rt (0.14% GPU sum match) |
| **143-Node Large CUDA Graph (per-node QMD)** | 1.7383 ms | 1.7924 ms (+3.11%), 5,240 kernels, 480 memsets | **1.7764 ms** (+2.19%), 5,240/5,240 kernels, 480/480 memsets | **1.42× lower overhead** (`16.0 µs` faster); exact 5,240 k / 480 ms / 664 rt + resource attrs |
| **395-Node Multi-Stream Training Graph (in-profile / pre-captured)** | 3.1250 ms | 3.2583 ms / 3.2546 ms (+4.27% / +4.15%) | **3.2193 ms / 3.2191 ms** (+3.02% / +3.01%) | **1.38×–1.41× lower overhead** (`35.5–39.0 µs` faster); exact parity on both modes |

#### Optional PTX HBM, Whole-Replay & Multi-Stream Soak Modes (RTX 5090, `sm_120`)

| Workload | Baseline | NVIDIA CUPTI (`libcupti.so.13`) | `rupti` (`LD_PRELOAD`) | Comparison |
| --- | ---: | ---: | ---: | --- |
| **8-Node Small CUDA Graph (per-node PTX HBM)** | 38.0 µs | 46.2 µs (+21.6%), 400 kernels, 1,606 µs GPU | **39.6 µs (+4.2%)**, 400/400 kernels, 1,624 µs GPU | **5.1× lower latency overhead**, identical per-node granularity (1.1% GPU time match) |
| **8-Node Small CUDA Graph (whole-replay)** | 38.0 µs | 46.2 µs (+21.6%), +20.6 MiB RSS | **41.0 µs (+7.9%)**, +2.6 MiB RSS | **2.7× lower latency overhead**, 8× less added RSS |
| **143-Node Transformer Graph (whole-replay)** | 1.7548 ms | 1.7975 ms (+2.43%), +60.0 MiB RSS | **1.7566 ms (+0.10%)**, +9.0 MiB RSS | **23.7× lower latency overhead**, 6.7× less added RSS |
| **Qwen2.5-0.5B BF16 CUDA Graph Decode** (64 tok × 5) | 435.84 tok/s | 406.43 tok/s (−6.75%), +2.58 GiB RSS | **434.78 tok/s (−0.24%)**, +0.39 GiB RSS | **28× lower throughput loss**, 6.6× less added RSS |
| **3-Stream Compute + 60 Start/Stop Cycles** | 1.0388 ms | 2.8660 ms (+175.9%), +26.7 MiB drift, +5 FDs | **1.5298 ms (+47.3%)**, +0.88 MiB drift, **0 FDs** | **3.7× lower latency overhead**, **30× less RSS drift**, zero FD leak |

> **Export-table parity**: With `cuGetExportTable` hooks active (both late `dlopen` drop-in and `LD_PRELOAD`), `rupti` captures 100% of private-table launches including `libcublasLt.so` GEMMs and populates full kernel resource/occupancy attributes (`registersPerThread`, `sharedMemoryConfig`, `cacheConfig`, `staticSharedMemory`, `sharedMemoryExecuted`, `shmemLimitConfig`, `localMemoryPerThread`, `localMemoryTotal`, `clusterX/Y/Z`, `maxPotentialClusterSize`, `maxActiveClusters`) and official chip names (`cuptiDeviceGetChipName`, e.g. `GB202`).

### Four-GPU Multi-Architecture Hardware Matrix (`x86_64` & `aarch64`, 4 KiB & 64 KiB pages)

These historical runs predate the topology and cleanup changes. The earlier probe labeled domain clocks as events. Its nonzero readings establish clock activity only. The current automatic probe reports domain clocks and reads only the two SM domains on GB20B.

| GPU & Architecture | Driver / CUDA | CUPTI 12 & 13 | 8-Kernel Native CUDA Graph (600 replays) | Live OpenRM Warp PC Sampling (`--cuda-pc-stream`) | Historical automatic probe (`--pm-counters`) |
| --- | --- | --- | --- | --- | --- |
| **NVIDIA GeForce RTX 5090** (`sm_120`, GB202, `x86_64`, 4 KiB) | `610.57.04` / CUDA `13.0` | Pass (`cu12` & `cu13`, 40/40 graphs) | **39.6 µs (+4.2%) PTX** vs CUPTI 46.2 µs (+21.6%) | **Pass (`rc=0`)**: **392.5 MB** DMA, 12.27M pkts, **37.9M decoded warp PCs** | **Pass (`rc=0`)**: five nonzero register deltas |
| **NVIDIA GB300** (`sm_103`, GB100/110, `aarch64`, **64 KiB**, unprivileged) | `610.57.04` / CUDA `12.9` & `13.4` | Pass (`cu12` & `cu13`, 40/40 graphs) | Base 17.31 µs; CUPTI 26.59 µs; **`rupti` PTX 21.82 µs (2.06× lower overhead)**, whole 25.41 µs (13.43 µs pipelined) | **Pass (`rc=0`)**: **244.0 MB** DMA, 7.62M pkts, **23.4M decoded warp PCs** | **Pass (`rc=0`)**: five nonzero register deltas |
| **NVIDIA GB10** (`sm_121`, GB20B, `aarch64`, 4 KiB) | `580.173.02` / CUDA `13.0` | Pass (`cu12` & `cu13`, 40/40 graphs) | Verified (`cu12` & `cu13`) | 48/48 SMs + GPC routers programmed (`rc=0`), 1.17 MB PMA DMA active (standalone `PM_TRIGGER` channel unsupported on SoC FIFO) | **Pass (`rc=0`)**: five nonzero register deltas |
| **NVIDIA Tesla P40** (`sm_61`, GP102, `x86_64`, 4 KiB) | `580.178.04` / CUDA `12.6` & `13.3` | Pass (`cu12` & `cu13`, 40/40 graphs) | Base 16.89 µs; `rupti` whole **21.14 µs** (12.90 µs pipelined); `rupti` PTX 42.16 µs (3,200/3,200 records on `.target sm_60`) | Clean `-ENOTSUP` (`-95`) on pre-Ampere | Clean `-ENOTSUP` (`-95`) on pre-Ampere |

See [docs/results.md](docs/results.md) for methodology, per-round distributions, microbenchmarks, and driver boundary notes.

---

## Formal Verification & Trusted Computing Base

The [verification suite](verification/check.sh) checks extracted functions and control-flow properties on every CI run. Its scope depends on the layer.

| Layer | Scope | Coverage & Method |
| --- | --- | --- |
| **Executable value semantics** | `src/core/` (17 `#![forbid(unsafe_code)]` modules) | **679/679** production functions (**949/949** including 270 generated loop definitions and bodies) |
| **MIR control-flow dominance** | **48/48** Rust files under `src/` and `cupti/src/` | **2,975** MIR bodies and **39,735** blocks. [RuntimeOrder.lean](verification/Rupti/RuntimeOrder.lean) proves **1,304** `Requires` claims in **1,302** theorems at OS, FFI, ioctl, DMA and CUPTI boundaries. |
| **Native C / ABI glue** | `cupti/c/shim.c` (214 lines) and `src/ffi/atomic.rs` (113 SLOC) | Static ABI checks, 66 B of initial-exec TLS, generated wrappers, symbol versioning and [layout tests](tests/abi/check_cupti_layout.py) |

- **Zero proof holes**: CI rejects `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, and `bv_decide`, and checks that every top-level theorem depends solely on `[propext, Classical.choice, Quot.sound]`.
- **Properties proved**: universal non-destruction across arbitrary finite traces (`NonDestruction.universal_non_destruction`), concurrent MPMC ring ticket/slot disjointness & wait-free publication, 128-bit affine PTIMER calibration bounds, OpenRM register and batch validation for Ada, Hopper and Blackwell PMA streams (`AD102/AD103`, `GH100`, `GB100/GB110`, `GB202`, `GB20B`), PMA ring wrap/overflow spans, Blackwell 8/9-byte PC packet reassembly & Space-Saving error bounds, graph stamp slot/generation bounds, fork/signal reentry safety, and loader recursion safety.
- The [source budget](tests/budget.sh) counts **38,457 production SLOC**. The verified core accounts for **11,812** (30.71%) and the native TCB for **26,645** (69.29%). The native TCB includes 113 atomic adapter SLOC and 26,532 FFI/C SLOC (2,840 FFI, 23,475 CUPTI and 217 headers). Rust FFI and CUPTI contain **2,134** `unsafe` blocks, zero `transmute` uses and a maximum cyclomatic complexity of 20. Across all production Rust functions, the maximum is also 20. Both `metric_value` and `metric_control` score 10. The same measure gives 14 for `stream_start_slot_ops`, 18 for `start_attempt_ops` and 12 for `discard_stream_backlog_ops`.
- **Miri** passed the 53 `rupti` workspace crate tests with eight integer-to-pointer cast warnings in the profiler tests. The 99 standalone OpenRM mock tests run natively through `tests/run.sh`.
- **Native tests** — 53 rupti, 4 rupti-cupti (3 unfiltered) and 99 standalone OpenRM tests, 391/391 C ABI and DMA cases and 246/246 cases for each of CUPTI 12 and 13, including 128-signal reentry storms and `fork()` safety. Six additional teardown cases per profile exercise a provider with checked close and no checked stop. The export lists pin 62 `librupti.so` functions (including all 48 baseline symbols) and 87 versioned functions per CUPTI profile.

See [docs/verification.md](docs/verification.md) for the theorem index and trust boundaries.

---

## Repository Layout & Build

```text
rupti/
├── src/
│   ├── lib.rs                 # Crate root & C11 ABI exports (62 symbols)
│   ├── core/                  # 17 #![forbid(unsafe_code)] Lean-extracted state machines
│   └── ffi/                   # Thin OS/ioctl/DMA/atomic boundary (8 files)
├── cupti/
│   ├── c/                     # 218-line C11 ABI/TLS shim (shim.c) & API table (apis)
│   └── src/
│       ├── lib.rs             # CUPTI crate root & record encoders
│       ├── runtime/           # api.rs, buffers.rs, dispatch.rs, etbl.rs, loader.rs, periodic.rs, registries.rs, state.rs, symbols.rs, timing.rs
│       ├── graph/             # QMD, dynamic PTX shadow-marker, PTX bank & graph lifecycle
│       └── domains/           # Activities, CBIDs, metadata, NVTX, profiler, scopes
├── include/rupti.h            # Public C11 collector header
├── verification/              # Lean 4.36 dual-layer proofs (./verification/check.sh)
├── tests/
│   ├── run.sh, cupti.sh, budget.sh, package.sh, examples.sh
│   ├── abi/                   # Pinned OpenRM/CUDA header & ELF provenance checks
│   ├── c/                     # C ABI, OpenRM, DMA, SHM & negative security suites
│   ├── cupti/                 # CUPTI 12/13 mock, QMD, PTX, profiler & Kineto suites
│   └── rust/                  # Property, concurrency, hardware & PM unit tests
├── benchmarks/
│   ├── build_probe.sh, run_gpu.sh, ring_bench.rs
│   ├── probe/                 # Standalone OpenRM PC & PMM hardware probe (C11)
│   └── pytorch/               # PyTorch profiler, Qwen decode & multistream soak suites
├── examples/                  # Shared-memory reader & Chrome trace exporter (C11)
├── fuzz/                      # Activity & DMA fuzz targets + CI smoke runner
├── packaging/                 # Linux x86_64 / aarch64 SDK tarball packager
└── docs/                      # Architecture, verification, benchmarks & integration guides
```

### Building & testing from source

```sh
# Core native suite (formatting, ABI provenance, 391/391 negative tests, openrm_probe)
./tests/run.sh native

# CUPTI 12 & 13 shim suite (symbol versions, Kineto mock, QMD/PTX stamps, 246/246 negative tests)
./tests/cupti.sh native

# Cross-architecture AArch64 build & QEMU verification
./tests/run.sh aarch64 && ./tests/cupti.sh aarch64

# Full extraction and proof check (48/48 production Rust files)
./verification/check.sh

# Source SLOC, unsafe & cyclomatic complexity budget gate
./tests/budget.sh

# CMake collector install, pkg-config & examples
cmake -S . -B target/cmake -DRUPTI_EXAMPLES=ON   -DCMAKE_INSTALL_PREFIX="$HOME/.local" -DCMAKE_INSTALL_LIBDIR=lib
cmake --build target/cmake && cmake --install target/cmake
PKG_CONFIG_PATH="$HOME/.local/lib/pkgconfig" pkg-config --libs --cflags rupti

# Offline crate & Linux SDK tarball packaging check
./tests/package.sh
```

---

## Documentation

- [CUPTI drop-in compatibility & graph timing guide](cupti/README.md)
- [Hardware benchmarks & 4-GPU validation](docs/results.md)
- [Formal verification scope & trust boundaries](docs/verification.md)
- [Architecture & ownership](docs/architecture.md)
- [Shared memory & GOT integration](docs/bpftime-integration.md)
- [Reproducibility guide](docs/reproducibility.md) & [Releasing](docs/releasing.md)

Licensed under [MIT](LICENSE).
