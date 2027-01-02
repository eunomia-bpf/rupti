# CUDA activity compatibility

Each Linux profile exports 87 versioned CUPTI entry points including the 21 imported by
PyTorch 2.13 Kineto. It forwards CUDA calls to the installed runtime and driver. The library
itself has no CUDA or CUPTI dependency.

The [versioned ABI list](../tests/abi/cupti.abi) pins both profiles. They
include all nine CUDA 13.0 callback functions, both result queries and all
13 ProfilerHost functions. The CUDA 12 profile also exposes `cuptiSubscribe_v2`.
It accepts the 32-byte CUDA 13.0 subscriber structure and reports the active
subscriber’s name on a conflict. One subscriber can query or enable callbacks
across the driver, runtime, resource, synchronization and NVTX domains.

`cuptiGetLastError` reads and clears the calling thread’s last failure.
Successful calls preserve it. If the thread cannot obtain a private page,
errors go unrecorded and this call returns zero. External correlation
push and pop return 12 in that case. Retry once a page is available.
`cuptiGetContextId` shares the activity record ID registry.
Device support starts at compute capability 6.0.

## Activity controls

Both profiles reset these settings on successful finalization.

* Register a request and completion callback before flushing. Both flush
  APIs return 7 without a registered pair. Registration replaces both
  callbacks together. Each allocation retains its original completion
  callback, even across replacements. Keep old callbacks and their state
  valid until all outstanding calls and allocations have returned.
  Completion reports the original allocation in `size`. The byte cap
  limits `validSize`. For example, a 4,096-byte allocation with a 512-byte
  cap returns `size = 4096` and `validSize ≤ 512`.
* `cuptiActivityFlush(ctx, streamId, flags)` uses independent wildcards
  for a null context and stream ID zero. For the default stream alone,
  use the nonzero ID from a successful `cuptiGetStreamId(ctx, NULL)`
  with a live context. If the registry cannot allocate that ID, the call
  returns `CUPTI_ERROR_MAX_LIMIT_REACHED` (12) and leaves the output
  unchanged. Destroying a context retires its context and default-stream
  IDs. An explicit stream in another context keeps its ID and queued
  records even if its handle equals the destroyed context handle.
  A stream query and its API record share the queried stream and correlation ID.
* Graph launch API records and whole-replay kernels use the launch stream.
  Standalone runtime callbacks (311 and 312) and driver callbacks (514
  and 515) both start timing. When a runtime call enters the driver,
  only the outer launch owns the timing state. Each successful whole
  replay produces one kernel with kernel activity enabled.
* Dynamic PTX nodes use their captured stream when available and otherwise
  use the launch stream. The first successful matching copy caches the
  timestamp row. A bitmap tracks delivered nodes so subsequent flushes
  can deliver the remaining nodes without recopying the row.
  A failed scoped timestamp copy leaves the entire bank pending and
  reports no drop. This also applies to the public PTX backend, which
  selects by launch stream. If a global copy fails, only undelivered
  replays count as drops, even behind a pending ring head.
* A scoped drain retains unrelated records.
  Each slot indexes up to 4,096 records. Splitting a mixed buffer may need
  another client allocation. If refused, undelivered records in that
  buffer remain available for retry and the flush returns 12.
* `cuptiActivityFlushAll(0)` collects completed work. Bit 0 of either
  flush API forces delivery of tracked kernels whose completion event
  returns `CUDA_ERROR_NOT_READY`. Unknown start and end times are zero.
  A reported hardware slot stays reserved until its writes finish.
  Unread device graph rows cannot supply per-node timestamps. Other
  flag bits return 1.
* `cuptiActivityFlushPeriod(ms)` runs one worker per loaded profile for
  positive periods. Zero stops it. The worker sleeps in slices of at most
  5 ms. Stop and finalization try to join up to 200 times, sleeping 1 ms
  only on a busy result. A failed join returns 12 and retains the handle
  and library reference for retry. A worker cannot join itself.
  Initialization first requests `MADV_WIPEONFORK`, then requires a
  child-only `pthread_atfork` handler. A foreign owner PID or failed
  handler registration disables collection even if `madvise` succeeds.
  Linux 4.14 and later can wipe the marker before any child code runs.
  Only a working wipe covers raw `clone(SIGCHLD)` and earlier child
  handlers. Without a wipe, as on older kernels or QEMU linux-user
  before 8.0, the handler disables collection before `fork()` returns.
  Dispatch checks the marker and generation without a system call.
  Child finalization returns 12 without touching the parent thread handle
  or waiting for a TLS key. Child errors bypass storage and
  `cuptiGetLastError` returns zero.
* `cuptiActivityEnableLatencyTimestamps(1)` records API entry and submission
  on the calibrated host clock for direct kernels. Submission uses the
  pushbuffer callback or API exit and is clamped to at least the entry time.
  With the flag off, `queued` and `submitted` are zero.
* `cuptiActivityEnableLaunchAttributes(1)` decodes cooperative launch (2),
  cluster dimensions (4), scheduling policy (5) and signed priority (8).
  An explicit priority overrides the stream priority in Kernel11. Kernel9
  and Kernel10 lack that field. The fixed layouts also lack fields for
  memory synchronization domains and programmatic dependent launch.
* `cuptiSetThreadIdType(0)` selects the low 32 bits of `pthread_self()`
  by default. Mode 1 selects the Linux TID. An API frame captures its ID
  at entry. Private dispatch stores four nested frames. NVTX also uses the
  selected mode. Join kernel and API records by correlation ID.
* With synchronization activity enabled, successful explicit sync calls
  and successful event and stream queries emit records.
  By default both profiles also report queries returning
  `CUDA_ERROR_NOT_READY`, successful intercepted blocking memory operations
  and successful context transitions such as set and pop.
  `cuptiActivityEnableAllSyncRecords(0)` suppresses those extra records.
  Passing 1 or successfully finalizing restores the default. Other failed
  calls, including failed allocations, emit no synchronization record.

### Attribute contract

`cuptiActivitySetAttribute` takes an exact width. A short set or get
returns 10. A short get reports the required width without modifying the
value. Unknown IDs, unsupported IDs, invalid values and oversized sets
return 1. The supported IDs are listed below.

| ID | Width | Effect |
| --- | --- | --- |
| 0 | `size_t` | Caps record writes in new buffers at 8 through `isize::MAX` bytes |
| 2 | `size_t` | Selects 1 through 64 staging slots, default 64 |
| 5 | `uint8_t` | 0 (default) clears the full allocation before first use. 1 trusts the client to have cleared it |
| 9 | `uint8_t` | Separates producing threads, off by default on CUDA 12 and on for CUDA 13 |
| 15 | `uint8_t` | Records direct kernel latency timestamps |
| 16 | `uint8_t` | Includes additional synchronization records by default |
| 17 | `uint8_t` | Enables CUDA event device timestamps on both dispatch paths |
| 18 | `uint8_t` | Enables launch attributes |
| 21 | 32-bit enum | Chooses the thread ID representation |

Flags and the thread enum accept 0 or 1. CUDA 12.6 and 13.0 headers
define the four shared buffer IDs. IDs 15–18 and 21 are compatibility
extensions from the CUDA 13.5 subscriber attribute interface. The shim
accepts them through the unversioned attribute APIs on both profiles.
Size and pool settings apply to client buffers. There is no separate
vendor device allocator. IDs 1, 3, 4, 6, 7, 8 and 10 are unsupported.

## Run a profiler

Build both profiles from the repository root with `cupti/build.sh`. The
`rupti_cupti` build target and the normal install target also package both.
Use the major version imported by the application.

| Profile | Preload file in target/release | SONAME and CUPTI symbol version | API | Records |
| --- | --- | --- | --- | --- |
| CUDA 13.0 | libcupti.so.13 | libcupti.so.13 | 130001 | Kernel11, Memcpy6, Memset4, Synchronization2, CudaEvent2 |
| CUDA 12.6 | libcupti.so.12 | libcupti.so.12 | 24 | Kernel9, Memcpy5, Memset4, Synchronization, CudaEvent2 |

CUDA 13 defaults to 224-byte `CUpti_ActivityKernel11` records (with optional `kernel10` for legacy 216-byte records) carrying the priority
field for newer readers. Both profiles include API and external correlation
records. Runtime imports use the matching `libcudart.so` major version.

```sh
cupti/build.sh
LD_PRELOAD="$PWD/target/release/libcupti.so.13" python3 train.py
```

For an application that searches for CUPTI through `LD_LIBRARY_PATH`, put
the installation's library directory first. Use a dedicated install prefix.
The test build directory can contain a simulated driver. An embedded RPATH
can take precedence over the search path, and an earlier runtime dependency
can win symbol resolution. Preloading places the wrappers first even in
those cases. Some wheels explicitly load a second CUPTI file by absolute
path. Check the symbol bindings when diagnosing a deployment.

The intercepted entry points and callback numbers are listed in
[c/apis](c/apis). A second number selects a per-thread stream variant.
The wrappers for `cuGetProcAddress` and `cudaGetDriverEntryPoint` and their
versioned forms match returned addresses against driver exports. Launches
can also use a private dispatch address per stream variant. Ambiguous
signatures pass through unchanged. Lookups and capture transitions remain
active before profiling starts. Static calls, direct calls inside a DSO and
`dlsym` on a driver handle can bypass interposition. Route capture begin and
end through the wrappers so the profiler can avoid inserting timing events
during capture.

## Attach a GOT import

[The executable example](../tests/cupti/cupti_got.c) loads the shim after the driver.
Its local `ih_got_attach_symbol` adapter combines `ih_got_find` and
`ih_got_attach` from bpftime-inline-hook. It attaches to the main executable's
eagerly bound `cuCtxSynchronize` slot, calls the shim through its own handle,
and checks both callback sites. It then detaches and reclaims the site with
callers stopped. Keep the application, shim, and original library loaded for
the entire attachment. The test uses a zero-argument import. Other functions
need their own calling convention and argument forwarding.

## Timing, storage and scope

* The idle wrapper loads a cached forwarding pointer. Enabling collection
  invalidates that pointer. First resolution and first use of an event pair
  incur loader and driver setup costs.
* One subscriber receives runtime and driver entry and exit callbacks,
  graph and stream resource notifications, synchronization and NVTX callbacks.
  Correlation data belongs to the subscriber. External IDs travel in separate
  activity records. The per-thread stack has 64 entries shared among kinds.
* The host callback supplies API timestamps directly. At registration, the
  library measures its tick rate against a monotonic clock. Each device
  timeline anchors a CUDA event to a host midpoint and converts elapsed
  intervals into callback ticks. Queueing at the anchor can shift absolute
  times. Kernel resource and occupancy attributes (`registersPerThread`,
  `sharedMemoryConfig`, `cacheConfig`, `staticSharedMemory`,
  `sharedMemoryExecuted`, `shmemLimitConfig`, `localMemoryPerThread`,
  `localMemoryTotal`, `maxPotentialClusterSize`,
  `maxActiveClusters`) are queried and populated automatically.
* Each of up to 64 timelines (`RUPTI_TIMELINES`) has a 16,384-slot FIFO. One slot protects the oldest
  shared boundary. Consecutive kernels on the same context and stream share
  an end/start event. Their durations can include idle time or unobserved
  work between submissions. Stream changes, observed gaps and flushes start
  a fresh interval. Each chained end needs one elapsed-time query. The
  cached offset is discarded across holes and failures. Single-precision
  elapsed times lose resolution far from the anchor. With 16,380 or more
  pending slots, a submission polls up to 64 and stops at the first busy head.
  Ordinary event polling leaves incomplete work queued. Forced delivery
  can consume a record before its timing data is available. Synchronize the
  workload before the final flush for complete timings. Finalization releases
  pool events and discards unfinished samples. Buffer callbacks run on the
  producing or flushing thread, including the periodic worker when enabled.
* Per-node QMD hardware timestamping is the default for CUDA Graphs on
  Volta through Blackwell (`sm_70`–`sm_121`, up to 16,384 nodes, including
  pre-captured, multi-stream, and in-place-updated graphs). On `sm_61` and
  future architectures (or when `RUPTI_FORCE_PTX_GRAPH=1` is set with
  `RUPTI_GRAPH_NODE_BUDGET=N`, clamped to `0..=16384`), the shim falls back
  to device-memory PTX `%globaltimer` shadow stamps. Set
  `RUPTI_GRAPH_TIMING=whole` to emit a single correlated interval per graph
  replay. The registry tracks up to 4,096 live graph executables by default
  (`RUPTI_GRAPH_CAPACITY`), allocated lazily in 64-entry chunks. In-place
  updates (`cuGraphExecUpdate`, `cuGraphExecUpdate_v2`,
  `cuGraphExec*NodeSetParams`, and their CUDA Runtime equivalents) update
  tracked metadata and parameters across export-table and `LD_PRELOAD`
  dispatch; cached PTX modules preserve per-node timing even when another
  stream is concurrently capturing. The C API retains its explicit node
  budget. For the PTX shadow-stamp backend, the shim instruments a private
  clone with single-thread PTX `%globaltimer` kernels. Eight kernels in a
  chain use nine stamps. Original edges remain intact. Only roots and
  fresh starts at branches gate kernels. A shadow boundary can run after
  the next kernel starts, so durations estimate intervals between ordered
  observations. A final system fence publishes the replay sequence.
  Each executable buffers 256 replays. The dynamic PTX backend reserves
  host space for 256 timestamp rows and their delivery bitmaps, up to
  67,635,200 bytes per executable at 32,769 timestamps and 16,384 nodes.
  A scoped flush can retire a later row before an earlier one. The ring
  head advances past consecutive retired rows modulo 256. An unfinished
  row overwritten on wrap counts as a drop. Stream and context synchronization leave the rows buffered.
  Calibration uses one probe per context (up to 128 active contexts). Destroy
  live executables through the intercepted API even after finalization, since
  they still reference their mapped memory.
* `RUPTI_GRAPH_TIMING=events` selects the shared-event backend. This also
  handles unavailable PTX or mapped memory, mixed graphs and partial budgets.
  Register custom clocks before instantiation. The eight-kernel
  chain uses nine event nodes and nine elapsed-time queries. The timeline
  supplies the anchor. A unique instrumented sink supplies completion.
  Collection runs on bank reuse, flush or destruction.
  `RUPTI_GRAPH_BANKS` selects one (default) to eight pending event replays.
  Additional banks use a private clone and `cuGraphExecEventRecordNodeSetEvent`.
  Missing driver support falls back to one bank. Allow replays to complete
  before bank reuse. A busy bank can lose the older sample. Avoid executable
  updates using original nodes with banking enabled. Serialize graph operations
  and destroy executables through the intercepted API to release their events.
* Whole replays and graphs that decline instrumentation get one timed kernel
  record per replay. The label includes source and kernel counts when available.
  Executables created before collection can use the launch API name. These
  records have a graph ID, node ID zero and placeholder 1×1×1 grid and block
  dimensions. Ignore derived occupancy for whole replays. Enumeration happens
  at instantiation, so replay timing costs two event records at any graph size.
* The thread caches its current non-null context and device until an
  intercepted context switch, device selection, reset or finalization.
  Route context changes through intercepted APIs. Private dispatch paths
  that bypass the shim can leave the cache stale.
* With per-thread buffers enabled, a change of slot owner returns the
  previous allocation before a new thread can write. Ordered markers
  serialize on slot zero. The drop count is process-wide and clears on read.
  It reports `SIZE_MAX` on overflow or after 256 conflicting updates.
* Context overrides use a 256-entry table whose slots are reclaimed on context destruction. The device query
  resolves the current context. `cuptiDeviceGetChipName` returns official
  chip names via OpenRM lookup (e.g. `GB202`), falling back to compute
  capability (`sm_XY`) when unavailable. Resource and NVTX notifications require intercepted calls.
  The memory lifetime record is emitted on free. MEMORY2 reports individual
  operations. Peer copies, streams, markers and flush overhead have separate
  activity kinds. Numeric IDs follow the installed profile headers.

## PM sampling

Host discovery lists ten chip names and 46 base metrics across 31 counters,
six ratios and nine throughput metrics. Combining the returned bases and
suffixes yields 83 accepted spellings. The longest is 72 bytes. The metric
properties query reports `sector` for `lts__t_sectors.sum` and `percent` for
`lts__t_sectors.avg.pct_of_peak_sustained_elapsed` and the throughput
percentages. Strings and tables belong to the library. `cuptiProfilerHostGetMetricProperties` accepts the
CUDA 12.9 `CUpti_Profiler_Host_GetMetricProperties_Params_STRUCT_SIZE` (60 bytes)
and the full 64-byte struct. It writes through `metricType` and leaves the
CUDA 13.5 collection scope field untouched. PM sampling images contain no named ranges,
so `cuptiProfilerHostGetRangeName` clears the output and returns
`CUPTI_ERROR_NOT_SUPPORTED`.

The host API tracks canonical formulas in a 64-bit set. Each descriptor
projects to a subset of the 20 physical snapshot words. The eight-byte
ConfigImage retains the v1 signature and a 32-bit physical slot mask.
Host initialization requires a nonempty chip name. A missing or empty name
returns 1 and an unknown name returns 46. The maximum metric count query
allows a null name.

The host planner uses the chip's periodic mask. When given an eight-byte
availability image, it validates the signature and 20-bit mask and stores
`image.mask & chip_mask`. A supplied image can only narrow the chip limit.
GA100 has mask zero. AD102, AD103, GH100, GB100, GB110, GB203 and GB202
use `0x66ff`. GB20B and GB10 use `0xf7`.
Both GB20B and GB10 reject DRAM even with a `0x66ff` image.

Discovery index 6 uses the `GB203` spelling from the device metadata table.
Commit `28a636f` listed `GB103` and tested that spelling. Host queries still
accept it as an alias for `GB203`. The GB202 mask applies to GB203 for
host planning only. The backend table below lists the separately tested
periodic profiles.

AddMetrics and GetConfigImage require a single periodic pass within the
stored mask. GetNumOfPasses checks whether the plan fits one periodic
pass without a chip argument. Owned SetConfig and GetCounterDataSize check
the reader's availability and require one pass for nonzero counter
dependencies. SM0 with L1 and NVLink with LTS return
`CUPTI_ERROR_NOT_SUPPORTED` (27). Borrowed readers can configure and
size snapshot-only words within their availability mask. Sizing errors
leave the output unchanged.

A standalone duration plan selects elapsed slot 4 to start sampling.
Sizing and evaluating `gpu__time_duration.sum` use timestamps alone,
including on Tensor-only and L1-only streams.
Evaluation checks that all requested inputs exist before copying any
results. Aliases share a formula. The library supports 256 simultaneous
host objects independently of its 16 device slots. When no external collector is
attached via `rupti_pm_attach`, `cuptiPmSamplingEnable` opens `librupti.so`
and programs hardware counters automatically via `rupti_pm_auto_open` (falling
back to the 5-word basic snapshot interface when only `rupti_pm_snapshot` is
present).

Both trigger modes sample periodically. Mode 0 takes an interval in SYSCLK
cycles and mode 1 takes nanoseconds. The converted interval must be between
50 µs and 100 ms inclusive. `cuptiPmSamplingStart` requires PMA DMA streaming
for an automatically opened collector. A borrowed collector uses a periodic
snapshot worker. The caller chooses the image capacity. The size query
checks the header and sample arithmetic and accepts 1 through
4,294,967,294 intervals on 64-bit systems. One count is reserved for
the priming snapshot. A zero request or `UINT32_MAX` returns status 1.
Recalculate the buffer size before initializing or decoding a new image.
Start sizes its internal ring from the hardware buffer request and caps it
at 65,536 cells. A larger caller-owned image can still receive samples
across multiple drains.

New counter images use a 32-byte v2 header with `IMAGE_SIGNATURE_V2`
(`0x52555033`) followed by 104-byte samples. Configuration plans and
16-byte v1 headers retain `PLAN_SIGNATURE` (`0x52555032`). Readers check
both header size and signature. Passing the first 120 bytes of a 136-byte
v2 image to evaluation or counter data info returns `CUPTI_ERROR_INVALID_PARAMETER`
(1). A genuine 120-byte v1 image remains readable. Raw counters and SM
metrics retain their values. Legacy headers lack peak rates, so DRAM and
LTS throughput percentages evaluate to 0% and the LTS sector rate returns
27. Vendor images remain incompatible.

Supported metric groups (83 spellings across 57
formulas, up to 72-byte names):

* SM cycles and issue: `sm__cycles_active{.sum,.sum.per_second,.avg.pct_of_peak_sustained_elapsed}`,
  `sm__cycles_elapsed{.sum,.avg.per_second,.sum.per_second}`,
  `gpc__cycles_elapsed.avg.per_second` (normalized by the number of `SM0`
  partitions aggregated in each sample), `sm__inst_issued{.sum,.sum.per_second}`,
  `sm__issue_active.avg.pct_of_peak_sustained_elapsed` and
  `sm__warps_active{.avg.pct_of_peak_sustained_active,.sum,.avg.pct_of_peak_sustained_elapsed,.sum.per_second}`.
* Tensor and SM timing: `sm__pipe_tensor_cycles_active{.sum,.sum.per_second,.avg.pct_of_peak_sustained_elapsed}`
  and its `sm__pipe_tensor_cycles_active_realtime` alias with the same
  three suffixes, plus `gpu__time_duration{.sum,.avg}`.
* Cache: `l1tex__t_sectors{.sum,.sum.per_second}`, `l1tex__t_bytes{.sum,.sum.per_second}`,
  `lts__t_sectors{.sum,.avg.pct_of_peak_sustained_elapsed,.sum.per_second}`,
  `lts__t_bytes{.sum,.sum.per_second}` and `lts__t_sector_hit_rate.pct`.
* DRAM: `dram__sectors{.sum,.sum.per_second}`,
  `dram__sectors_read{.sum,.sum.per_second}`,
  `dram__sectors_write{.sum,.sum.per_second}` and
  `dram__bytes{.sum,.sum.per_second}`, `dram__bytes_read{.sum,.sum.per_second}`,
  `dram__bytes_write{.sum,.sum.per_second}`, each also spelled with the
  `dramc__` prefix.
* Interconnect: `pcie__bytes{.sum,.sum.per_second}`,
  `pcie__read_bytes{.sum,.sum.per_second}`,
  `pcie__write_bytes{.sum,.sum.per_second}` (also spelled
  `[PCI.TriageCompute.]pcie__{read,write}_bytes`), and
  `{nvlrx,nvltx}__bytes{.sum,.sum.per_second}`.
* Peak percentages: `lts__throughput.avg.pct_of_peak_sustained_elapsed`,
  `lts__t_sector_throughput.avg.pct_of_peak_sustained_elapsed` and
  `{dram,dramc}__{throughput,read_throughput,write_throughput}.avg.pct_of_peak_sustained_elapsed`.
* Warp stalls: the five `smsp__warp_issue_stalled_*_per_warp_active.pct`
  reasons (`long_scoreboard`, `wait`, `barrier`, `short_scoreboard`,
  `math_pipe_throttle`).

This list describes formula discovery. The periodic backend excludes
NVLink, stall percentages and L2 hit rate even when a formula resolves.
Tensor utilization (metric 5) is in discovery and both Tensor aliases
configure: the periodic image programs the slot 0 + slot 3 combination in
a single pass, so metric 5 needs no second elapsed word. The 96-byte
snapshot holds elapsed cycles for TPC group 0, while the Tensor
numerator comes from group 1. Snapshot bit 5 still selects issued
instructions.

ConfigAddMetrics and EvaluateToGpuValues return
`CUPTI_ERROR_NOT_SUPPORTED` (27) for
`sm__throughput.avg.pct_of_peak_sustained_elapsed`,
`lts__t_sectors_op_read.sum`, `lts__t_sectors_op_write.sum` and the NVLink
RX and TX throughput percentages. A failed evaluation leaves the
output array untouched. The [configuration comparisons](../docs/results.md#periodic-counter-configuration)
explain which counter inputs and unit conversions remain unresolved.

### Interpreting memory throughput

`int rupti_pm_peaks(uint32_t ordinal, uint64_t out[3]);` returns DRAM
bytes/s in `out[0]`, LTS sectors/s in `out[1]` and a nonzero collector
generation in `out[2]`. A new attachment or automatic open gets a fresh
generation. Its high word mixes the loader count and instance address
to distinguish reloads at the same address and simultaneous mappings.
The bounded seqlock returns `-EBUSY` after four unsuccessful attempts.
For CUPTI 12 and 13, backend `-EBUSY` and `-EAGAIN` map to
`CUPTI_ERROR_NOT_READY` (13). Contention for the CUPTI slot itself
or an exhausted handle table returns `CUPTI_ERROR_MAX_LIMIT_REACHED` (12).
`cuptiGetResultString` distinguishes both codes.

**Owned DMA streams** carry a hardware PTIMER timestamp in each trigger
packet. When `rupti_pm_peaks` is available, Enable can use
`rupti_pm_auto_open_peaks` to capture the generation and DRAM rate under
one lock. A successful atomic open with generation zero returns 27
and invokes `rupti_pm_auto_close` if available. A generation-only
provider must return a nonzero identity. Without the query symbol,
Enable uses `rupti_pm_auto_open` or returns 27 if that is missing too.
For an occupied live slot, `rupti_pm_auto_open` returns 0 and
`rupti_pm_auto_open_peaks` returns `-EEXIST` without writing output.
During teardown both return `-EBUSY`. With no published handle, Enable and
GetCounterAvailability return 13 on a competing atomic open or a closing
collector. A retry can borrow a live collector without taking responsibility
for closing it. If the device already has a published handle, Enable returns
12 (`CUPTI_ERROR_MAX_LIMIT_REACHED`), including during pending teardown.
Each available `_gen` callback checks the saved generation under
the collector lock before start, stop, drain or close. This includes
SM-only reads and every round of a multi-batch drain. A mismatch leaves
the replacement and the caller's drain outputs untouched.

Older providers use `rupti_pm_auto_open` followed by `rupti_pm_peaks`.
If the query fails, Enable publishes no handle and GetCounterAvailability
leaves the mask untouched. Absence or generation zero returns 27 without
a close. Other failures trigger one immediate rollback close. Even if
close is busy, the profiler discards the reader and returns the query
error (13 for busy). Without an identity, retrying could close a
replacement. Only a missing query symbol permits legacy operation.

GetCounterAvailability saves any known identity before writing the
mask. If the subsequent close fails, the slot keeps the reader and
device for retry, including on legacy providers with no query symbol.
GetCounterAvailability and Enable retry before opening. Deinitialize and
Finalize also retry. Before each unchecked close the profiler rechecks any
saved identity. Confirmed loss clears the pending close without touching
the replacement. A busy identity check returns 13 and keeps the close
pending, even when the close itself reported `-ENODEV`.

Both auto-close exports stop an owned DMA stream before teardown. A stop
failure preserves the DMA mapping and generation for another close attempt.
Once close begins, Stop and close can retry cleanup. Start, drain and
`rupti_pm_peaks` return `-EBUSY`. Capabilities return `-ENODEV`.
GetCounterAvailability checks the saved identity before returning the
cached mask. If an external close leaves peaks busy, the call returns 13
without writing the mask.
While a failed Disable leaves a close pending, GetCounterAvailability,
Start and SetConfig return 13. Disable and Finalize can retry cleanup
using the saved generation, even while peaks remain busy. Each completed
RM release advances a cursor so a retry starts at the failed command.
If a later release step fails, close retains the descriptors and generation
and retries from the first unfinished step.

Start rechecks identity before allocating the ring, including after the
final Decode. Only a missing query symbol permits an unidentified legacy
stream with zero rates. Once the symbol appears, Start requires a valid
generation. A busy query or stream start returns 13. An I/O error,
generation zero or an identity mismatch returns 27.

Start allocates the ring and drain batch before arming DMA. If either
mapping fails, Start returns `CUPTI_ERROR_OUT_OF_MEMORY` (8) without
calling start or stop. A failed backend start releases both mappings and
retains the identity for retry on the same object. Each Start resets LTS
to zero.

For an identified session, CUPTI prefers `rupti_pm_stream_drain_status_gen`
and falls back to `rupti_pm_stream_drain_gen`. Each checks the generation
and writes the stream’s LTS rate through its optional seventh argument,
`uint64_t *lts_peak_out`, under the same slot lock. A successful read
reports zero if the clock is unavailable. CUPTI keeps the maximum rate
across successful rounds without a separate peak query. This includes
deferred tails and empty final reads. Restarting DMA on that collector
cannot change the peak already captured for the stopped session.

Without either callback, CUPTI checks a saved identity before every read,
up to 16 times per pull. A nonempty batch, overflow or empty stopped read
requires another check of the generation and DRAM rate before Decode
copies samples or reports completion. A failed check preserves the image,
cursor, stop reason and overflow flag. A pending peak is retried before
another pull. Once confirmed, the tail can be decoded even if the
provider disappears.

A pre-drain ownership check that returns `-EACCES` makes Decode return
`CUPTI_ERROR_INSUFFICIENT_PRIVILEGES` (35) without reading that batch.
Stop and the post-drain peak check use the same status. Contention
(`-EBUSY` or `-EAGAIN`) returns 13. Loss or I/O failure returns 27.

Before a terminal gap, Stop checks ownership on each attempt unless
`rupti_pm_stream_stop_gen` validates an SM-only stop. A busy hardware
stop returns 13 and leaves the session running. Retry Stop. Once the
hardware stops, Stop returns `CUPTI_SUCCESS` (0) even if its first
drain fails. Stop defers the drain while a peak check is pending or the
ring holds confirmed intervals or overflow.

Decode reports confirmed intervals and overflow before reading hardware
again. With space left, it reports `OTHER` (0) when it skips a live DMA
read before a terminal gap or still needs to read the stopped tail.
If a generation-bound read succeeds and a later read fails, Decode still
delivers the confirmed results. Once those results are consumed, the next
Decode retries the read. It returns 13 if still busy or 27 on replacement.
A fallback batch, including an overflow with no samples, stays unavailable
until the peak check succeeds.

Stop and Decode limit each DMA read to 256 snapshots and the available
space in the software ring. The first snapshot sets the baseline without
using a sample cell. When the ring is full, the next read waits until
Decode has copied samples out. A failed DMA acknowledgement leaves
the cursor, counters and LTS clock unchanged for retry. If the failure
occurred while discarding an overflow, the collector remembers the gap.
The next successful drain discards all complete packets through the
current cursor, reports overflow with zero samples and clears the partial
interval even if the driver has already cleared its overflow flag.

OpenRM issues a separate strict all-or-none batch for each signal mux
and each PMM unit. A successful ioctl must return exactly the submitted
operation count. A failed mux excludes all dependent units. A complete
reply with a register error confirms rejection of the batch. An ioctl
error or a count mismatch leaves the unit unavailable for the plan, but
the collector retains its base for rollback and shutdown. Start passes
the plan mask as the fourth argument to `rupti_pm_stream_start_gen`.
LTS sectors require unit 10. Single-pass sampling excludes bit 8
(`lts__t_sector_hit_rate.pct`) because total sectors and hits require
different selectors. Unit 12 supplies PCIe. Slot 11 is unused.
Each first mux write requires a successful read. Rollback, Stop and close
restore the original masked bits in reverse order. Late release failures
retain ownership for retry. A failed capability query also schedules
cleanup for providers exporting only generation-checked close.
DRAM slots 3, 9 and 10 all require unit 9. Unknown bits return
`-EOPNOTSUPP` before programming. When a required counter is missing,
the backend attempts to disarm all recorded bases and skips activation.
The first relevant `-EBUSY` or `-EAGAIN` takes priority. Either makes
Start return `CUPTI_ERROR_NOT_READY` (13) and release the ring and DMA
batch for immediate retry. Otherwise the first relevant ioctl error in batch order
across muxes and units survives rollback. An ioctl returning
`-EOPNOTSUPP` retains that error even if no units arm.
Register rejection or absent TPCs alone yield `-EIO` if no unit armed and `-EOPNOTSUPP` otherwise. Both map to 27.
Even with a zero mask or the legacy two-argument start, activation
requires at least one confirmed unit.
Both low-level start calls return `-EBUSY` on a running collector or
one with a deferred tail, preserving the buffer, LTS peak and hardware.
A separate all-or-none batch enables periodic triggering. On Blackwell
both enable writes share that batch. An error or a malformed reply can
leave activation uncertain. The first shutdown batch disables both
trigger registers and up to 61 units. Additional batches cover the
remaining units, working backwards through the journal. If rollback
fails, the collector retains the armed bases and records whether activation was attempted. Stop, close
and the next start retry the corresponding shutdown before proceeding.
Every confirmed or uncertain unit stays in the journal until all batches succeed.
A count mismatch here returns `-EIO` (CUPTI status 27) and preserves streaming and the armed bases for retry.

Start finishes any pending shutdown, then discards late DMA before setup
and again after unit programming. Each discard acknowledges whole 32-byte
packets and reads the cursor again. The second read must report zero bytes,
no overflow and the same aligned write position. Otherwise Start returns
`-EAGAIN` or the driver error. Either failed query, either overflow or an
attempt to consume packets sets `backlog_dirty`. A clean check reconciles
`get = put % buf_size`. A change to `get` or a failed trigger submission
also sets the flag. Drain returns `-EBUSY` until a successful Start clears
the flag and resets the session counters.

With triggers still off, Start samples GPU PTIMER. Failure of the second
discard or the sample rolls back the armed units. A failed restart preserves
the previous LTS peak and timestamp floor. Successful activation clears the
peak and installs the sample as the new floor. Drain skips older triggers
and ignores counters until the first accepted trigger. This relies on a
monotonic device clock in the same units for both timestamps. In-flight
old triggers must predate the sample and their counters must precede the
first new trigger in DMA order.

Stop checks ownership before stopping a throughput plan. During Disable
and Finalize, `rupti_pm_stream_stop_gen` checks ownership under the slot
lock for every plan. After a successful stop, `rupti_pm_auto_close_gen`
checks ownership under lock as well. Neither step needs a separate peak
query. An unchecked callback still requires a check of any saved identity.
On older providers the collector can change between a check and the call.
A missing collector, generation zero, or a change in generation or DRAM
rate confirms loss. Loss detected before hardware stop returns 27.
After confirmed loss, Disable and Finalize release local state without
closing a replacement collector.

If a provider exports `rupti_pm_auto_close_gen` but lacks
`rupti_pm_stream_stop_gen`, an external close can leave peaks busy
during DMA. Disable and Finalize skip the unchecked stop and pass the
saved generation to auto-close. It checks ownership and stops DMA under
the slot lock. If it returns `-ENODEV` and peaks remain busy, cleanup
returns 13 with the session still running and close pending. Retry
Disable or Finalize on the same session.

Other busy ownership checks return 13 and I/O errors return 27.
Both preserve the handle and buffers. A failed stop, including an ioctl returning
`-ENODEV`, keeps the session and buffers live unless a separate ownership
check confirms loss. If close fails, the handle and identity survive for
another Disable or Finalize. A busy close returns 13. A close returning
`-ENODEV` requires a fresh query to confirm loss. For a legacy collector, a
stop or close returning `-ENODEV` triggers a snapshot probe. Only a
snapshot result of `-ENODEV` confirms loss. Other results keep the
handle available for retry. Finalize and library unload claim each
profiler and host slot before cleanup, including unpublished readers.
They skip busy slots and continue. Finalize reports the first error
(12 for a busy slot) and keeps the profiler initialized on failure.
On a cleanup error, `cuptiFinalize` reopens the gate, clears the entry
flag and publishes the status. After a busy close, it returns 13 and two
successive `cuptiGetLastError` calls return 13 and 0.

Finalize and Deinitialize make one cleanup pass per call. On unload
or process exit, the destructor skips profiler cleanup in a fork child.
For each claimed PM slot it makes at most eight attempts to disable an
active collector or finish an unpublished close. Only status 13 schedules
another attempt, with a 1 ms monotonic delay. Once stop succeeds, a busy
close retries without repeating stop. A permanent error ends retries
immediately. On terminal failure the destructor clears the control state
and handle. It frees the buffers and resets the reader only for DMA or
a stopped worker. An unjoined worker keeps its configuration, ring and
code mapping. The provider may retain the collector.
The destructor releases each slot it claimed and clears initialization.

After a successful Stop, use the stop reason from each successful Decode
to decide what to do next.

* `OTHER` (0) means the image has space and a hardware drain is still
  pending. Call Decode again. Stop can skip a drain to retry a peak.
  The first retryable empty overflow after Stop keeps the tail open for one more
  drain. A full ring or 16 rounds also defer completion.
* `COUNTER_DATA_FULL` (1) takes precedence when the image is full.
  Continue with a fresh image.
* `END_OF_RECORDS` (2) means decoding is complete.

With no current or preceding overflow, a stopped tail of 33 bytes holds
back the entire read, including the complete 32-byte packet. The drain returns `-EAGAIN` without
acknowledging bytes and sets `tail_pending`. Decode delivers any confirmed
intervals first with `OTHER` if there is space. A retry while the packet
is incomplete returns `CUPTI_ERROR_NOT_READY` (13) and retains the ring.
Start returns 1 until Decode finishes. A stopped drain with output space
queries hardware again after acknowledging the entire batch. Late counters
join the pending snapshot before it is flushed. Both the initial read and
confirmation must satisfy `(get + available) % buf_size == put % buf_size`
outside overflow recovery. A mismatch leaves the tail pending and returns
`-EAGAIN` if no snapshots were committed. Only a consistent, empty,
overflow-free cursor allows the flush. A query error, overflow, partial packet or more
data after 16 passes leaves the tail pending. The drain returns committed
snapshots first and remembers overflow for recovery. Live drains use one pass.

A final trigger missing a required packet at confirmed exhaustion produces
an overflow on that same drain when it has output space and no committed
prefix. The collector clears the incomplete tick and permits restart.
A committed prefix is delivered first. A zero-capacity probe preserves
the restart guard. During accumulation, only requested words must fit
in 32 bits. Read and write directions can fit even if their sum overflows.

A counter that arrives after its trigger was flushed cannot update the
published snapshot. The collector acknowledges the packet, latches overflow
and skips any wrapped span. It returns the committed snapshots or
`-EAGAIN` if there are none. The next successful recovery reports
`overflow = 1`. CUPTI clears `dma_primed` so the next snapshot starts a
fresh pair. Counters before the first valid trigger or immediately after
a gap are ignored.

If another trigger arrives after the flush, it starts a new window with
the same cumulative counters and the last trigger time. The elapsed
word stays cumulative. The per-trigger SM0 record count restarts at zero. Overflow recovery clears
both trigger timestamps so the LTS clock never spans a gap.

The collector remembers an overflow bit even if a cursor query or consume
fails. When a successful consume reports loss, Drain skips confirmation
and the stopped flush. It returns the committed prefix or `-EAGAIN` for
an empty prefix. The next successful recovery reports overflow even if
the driver has cleared the bit.

If Stop receives a retryable generation-bound overflow with no packets and the ring
is empty, the first Decode on an empty image returns `overflow = 1`, zero samples and `OTHER`
without another read. The second Decode retries the tail. A replacement
returns 27 with the image, overflow and stop reason unchanged. A second
empty overflow reports loss again and ends the tail with `END_OF_RECORDS`.
Each overflow discard advances by whole packets. The collector subtracts
`available & 31` from `put` with wrapping arithmetic. A result off the
32-byte boundary returns `-EPROTO` before acknowledgement. On skew, a
hardware overflow sets `overflow_pending`. A cleared flag leaves the latch
unchanged, so a remnant alone cannot cause the next complete packets to
be discarded. On alignment the read cursor becomes that result modulo
`buf_size`. A partial suffix left by live or stopped overflow survives Stop
even if the hardware flag clears. If a complete packet arrives, Decode
processes it. If only the suffix remains, it counts as an empty overflow.
Two such stopped reads with output capacity leave the backlog dirty until Start confirms cleanup.

After `rupti_pm_stream_start_gen` succeeds, only matching `_gen` calls can
start, stop or drain that collector. Unchecked calls return `-EBUSY`
before hardware access, even for a zero-capacity drain. The claim survives
empty confirmation, terminal overflow and late packets. It ends when
`rupti_pm_auto_close` or `rupti_pm_auto_close_gen` destroys the collector.
A stale generation then returns `-ENODEV`. A failed Start leaves ownership
unchanged.

A clean empty read, a second consecutive empty overflow or an explicit
terminal gap confirms stopped exhaustion. The status-aware drain reports
2 when the collector releases the restart guard on a gap, including the
first read of a confirmed incomplete final trigger. For any provider,
CUPTI processes committed snapshots first. Status 2 sets `dma_terminal`,
clears `dma_ov_empty` and `dma_more`, and ends the pull for an empty,
short or full batch. Decode delivers buffered intervals and reports
overflow once. Even if the collector stopped externally or a Stop failed
after disarming the trigger, later Decode and Stop calls neither drain
nor stop a replacement stream on that generation. Stop completes locally.
Disable and Finalize still close the owned collector, which can stop any
stream using it. A successful Start begins a fresh session.
Older Boolean drains cannot signal early termination.
The confirming call must have output capacity. A zero-capacity probe
preserves a pending tail and leaves a clean, idle stream available.
Late packets, a partial read, failed confirmation or first hardware overflow
re-arm the restart guard after a previous empty read. A
clean nonempty short read keeps `tail_pending` set even if it flushes the last
snapshot. A matching collector Start returns `-EBUSY` until the confirming
`(0, 0, false)` read or terminal overflow. CUPTI clears `dma_more` at that
point. Until then it reads again in the same pull if ring space and the
16-round budget permit. A read error preserves the overflow retry count. A successful
non-overflow read resets it. Live streams still end the pull on a short read.

Decode releases the stopped ring once it has
copied all buffered samples and confirmed the tail. A successful final
peak retry can release it on that same call, even if the image fills exactly.

**Borrowed collectors** read the counters and then PTIMER in separate
calls. A delay before the first timestamp can understate the interval
between counter reads. CUPTI skips peak queries and marks the interval
as unbounded. All nine DRAM and LTS throughput percentage names and
`lts__t_sectors.sum.per_second` return
`CUPTI_ERROR_NOT_SUPPORTED` (27) without writing any results, even for a
short interval. Raw counts, SM metrics, occupancy and stalls remain usable.

Before creating a polling worker, Start takes a loader reference to the
already mapped CUPTI library with `RTLD_NOW | RTLD_NOLOAD`. If that fails,
Start returns 2. Thread creation failure releases the reference and also
returns 2. A successful join during normal cleanup drops the reference,
so the last `dlclose` can unload the library. Closing the application’s
handle during polling leaves the library mapped. Process finalization
skips recursive `dlclose`. DMA takes no worker reference.

During polling, a busy snapshot (`CUPTI_ERROR_NOT_READY`, 13) invalidates
the baseline. The next valid snapshot replaces it without emitting an
interval. This prevents a counter reset during the gap from looking like
a wrap. The worker keeps the sampling deadline and limits each sleep to
2 ms between shutdown checks. Live Decode reports `END_OF_RECORDS` (2)
when it copies all published intervals with space left. Later ticks can
still publish more intervals.

Stop joins the worker. If no interval was published, it attempts one
final snapshot only when the baseline remains valid. A busy final read
or an unresolved polling gap leaves zero samples and Stop succeeds.
A permanent read error still propagates. Decode never samples the
collector. It drains the empty stopped ring, reports `END_OF_RECORDS`
and releases the ring for immediate restart.

The v2 header holds a 32-bit count and a 32-bit session tag. Bit 31 marks
unbounded timing. The nonzero low 31 bits come from FNV-1a over the library's
profiler table address, a local serial number and a monotonic timestamp.
The timestamp distinguishes reloads that reuse the same address and serial.
Tags can collide, so Decode also checks the saved DRAM rate. A mismatch
in either field on a nonempty image returns `CUPTI_ERROR_INVALID_PARAMETER`
(1) before draining samples. Decode into a fresh image to recover the
pending samples.
The first append sets the tag and both rates. Only an append can raise
the image's LTS peak. A full image stays unchanged, and decode after ring
release succeeds as a no-op.

* `dram__throughput` and `dramc__throughput` measure `dram__bytes` against
  active DRAM peak bandwidth, matching the single `dram__cycles_active`
  constituent. Read and write percentages use the same denominator.
  Peak bandwidth is the active OpenRM bus width in bytes times twice the
  memory clock in Hz. Discrete devices can fall back to the CUDA bus width.
  On GA10B, GB20B and integrated GPUs the DRAM peak stays unavailable
  even when OpenRM reports a bus width. Unified LPDDR reports an effective
  data rate and lacks a discrete `dram__bytes` metric. For direct C queries on
  attached collectors, CUDA must identify the device as discrete.
* `lts__t_sector_throughput` and `lts__throughput` both measure
  `lts__t_sectors` against chip-wide LTS tag-stage peak. Nsight Compute
  takes the maximum across several constituents for `lts__throughput`,
  including additional internal LTS stages. The denominator here uses
  the active slice count and the highest clock observed from LTS packet
  cycles between GPU timestamps. Rounding up to the next whole kHz keeps
  the wrap check conservative. An overflow breaks the timestamp pair and
  preserves the peak until the next stream starts.
* Per-slice `lts__t_sectors.avg.peak_sustained` is 1 sector per cycle on
  Volta, Turing and discrete GA10x, 2 on GA10B, Ada, GB202 and GB20B,
  and 3 on GA100, Hopper, GB100 and GB110. The measured GB300 (GB110)
  configuration has 188 slices and 564 sectors per cycle. GB10 (GB20B)
  has 16 slices and 32 sectors per cycle.

**Choose a window that fits the 32-bit counters.** DRAM uses the physical
DDR wire rate. LTS reserves 4× sustained throughput for mixed-port bursts.
For each requested percentage and the LTS sector rate, the bound times the actual
duration in nanoseconds must fit within `(2³² − 1) × 10⁹`. A failed check
returns `CUPTI_ERROR_NOT_SUPPORTED` (27) with the entire output unchanged.
Shorten the interval and collect again.

On GB110, 500 µs fits DRAM at 7,928,064,000,000 bytes/s. At 1,081,188,000,000
LTS sectors/s, 100 µs and 900 µs pass. At 3.9 ms a 102% burst would wrap
to 5,998,568 sectors, so evaluation rejects that window. The LTS denominator
remains the sustained rate.

For DMA percentage metrics, missing peaks or zero elapsed time give 0%.
The LTS sector rate (ID 41) requires a nonzero peak to bound wrap.
Both v1 images and v2 images with a zero LTS peak return 27 for that rate
and leave the entire output array unchanged.
Percentages are clamped to [0, 100] and rounded down to eight decimal
places. Nsight Compute can exceed 100% on mixed-port L2 microbenchmarks.

Unsupported sources and denied access return errors. FECS collection remains a
separate collector operation.

When the backend exports `rupti_pm_supported_counters`, availability
intersects the provider mask with the capabilities of the open topology.
Legacy providers retain their snapshot capabilities. Start also checks
the mask against the units that armed successfully.

| Periodic backend | Mask | SYS events | Discrete DRAM |
| --- | --- | --- | --- |
| AD102, AD103 | `0x66ff` | PCIe read/write | Yes |
| GH100 | `0x66ff` | PCIe read/write | Yes |
| GB100, GB110 | `0x66ff` | PCIe read/write | Yes |
| GB202 | `0x66ff` | PCIe read/write | Yes |
| GB20B | `0xf7` | None | No |

The masks describe individual capabilities. A nonzero request programs
one profile across all active TPCs. The SM slots share two PMM banks:
combo code 6 pairs slot 0 with slot 3 and combo code 7 pairs slot 2
with slot 1, so those cross-bank pairs program in one pass. Only
same-bank pairs conflict: slot 0 with slot 2 and slot 1 with slot 3.
The active/elapsed/warps and issued banks conflict with the L1/Tensor
profile. Mixing those profiles returns status 27. The legacy zero-mask start retains diagnostic routing.
Tags may interleave within a trigger. The collector checks the sequence,
per-tag packet counts and 32-bit interval totals before publication.
The packet format cannot identify two same-tag packets from the same
partition if one replaces a missing packet from a different partition.

These maximum masks assume at least two active TPCs and all listed peripherals.
For DRAM and LTS the owned backend requires FBP count 1 and mask 1.
Other FBP layouts lack verified unicast offsets.
Zero FBP or LTC count disables LTS. DRAM needs a discrete device with
active FBP and FBPA units. Integrated devices omit PCIe.
With only one active TPC, the second group is absent and bits 1 and 7
disappear (`0x667d` or `0x75`).
The PMM banks follow physical selectors on sparse Hopper and Blackwell
devices. GB100/GB110 uses PCIe signal `0x1617` alone at `0x24c000`.
NVLink RX and TX require separate units `0x59` and `0x58`. Stall
percentages need every signal group and an active-warps denominator
from the same TPC population. Periodic Start rejects bits 8, 11–12
and 15–19 before writing registers.

Refs [#86](https://github.com/eunomia-bpf/rupti/issues/86). The issue remains
open for multi-pass L2 hit rate and stalls, live-GPU SM-per-TPC roll-up
calibration, multi-FBP unicast addresses, and NVLink routing. The
periodic backend scales the 32-byte DRAM sector counters by 32
(`sector_rate`), so byte versus sector scaling is settled in code; the
remaining open items are the multi-FBP unicast stride and the NVLink
PMM hardware calibration. The inherited snapshot worker uses
`pthread_join` without a timeout. Bounding that shutdown wait is a
separate follow-up.

The [verification results](../docs/verification.md) cover 679/679 core
functions (949/949 including 270 loop definitions and bodies), with
3,327 theorems across 32,207 audited declarations.
Control-flow checks span 2,975 MIR bodies and 39,735 blocks in 48/48
Rust files, with 1,304 `Requires` claims in 1,302 theorems.
The [source budget](../tests/budget.sh) counts 38,457 production
SLOC. The verified core accounts for 11,812 (30.71%) and the native
TCB for 26,645 (69.29%). The latter includes 113 atomic adapter SLOC
and 26,532 FFI/C SLOC (2,840 FFI, 23,475 CUPTI and 217 headers).
The C ABI exports 62 functions, including all 48 baseline symbols.
Each CUPTI profile exports 87. Both x86-64 profiles use 66 bytes of
`PT_TLS` and 26,624 bytes of `.data`.
Rust FFI and CUPTI contain 2,134 `unsafe` blocks and zero `transmute` uses.
Maximum cyclomatic complexity across production Rust is 20. In the core, `stream_start_slot_ops`
scores 14, `start_attempt_ops` scores 18 and `discard_stream_backlog_ops` scores 12.

## Checks

All 57 `cargo test --workspace` test results pass (53 rupti + 4 rupti-cupti, one filtered subprocess run).
The native suites pass 391/391 C ABI and DMA negative cases and 246/246
cases for each of CUPTI 12 and 13. Each profile also passes six
partial-provider teardown cases with zero unchecked stops.
`tests/cupti.sh` runs the two profiles with a simulated driver, exercises
late loading and preload with both graph modes, checks symbol versions, and measures a pinned
million-call loop. `tests/cupti.sh aarch64` runs the cross-build checks.
`tests/examples.sh` includes the GOT test after the existing examples are built.

With CUDA 13.0 headers installed, compare the layouts independently. A
PyTorch 2.13 CUDA 13.0 installation also supports an optional simulation that
uses the real profiler to export a trace. It checks launch correlation,
dimensions, external annotations, kernel, copy and fill durations, and a
150-node replay linked to its CPU operation by external ID. It checks
a one-node graph with the default and with `RUPTI_GRAPH_NODE_BUDGET=32`.
The
simulated device supplies fixed event intervals. This test measures host
integration only.

```sh
export CUDA_INCLUDE_DIR=/usr/local/cuda/include
cc -I"$CUDA_INCLUDE_DIR" -fsyntax-only tests/abi/cupti_layout.c
TRACE_OUTPUT=/tmp/kineto-trace.json tests/cupti/torch_kineto.sh
```
