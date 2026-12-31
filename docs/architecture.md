# Architecture

## Activity collection

The versioned libraries share one [API list](../cupti/c/apis). The `no_std`
Rust runtime (`cupti/src/runtime/`) resolves and pins driver and runtime
symbols, manages thread-local storage, and invokes subscribers behind a
215-line C11 ABI/TLS/wrapper shim (`cupti/c/shim.c`). A warmed idle call
loads a cached function pointer and tail-calls it. Collection invalidates
that pointer. Capture and driver-entry lookups also run outside collection.

The safe Rust core selects activity kinds, tracks capture depth and five
external correlation domains, encodes aligned records and checks buffer and
cursor transitions. The consumer reads at most two kind words per call.
The subscriber owns the backing allocation and supplies its actual length.
Record sizes in bytes follow the target reader.

| Kind | CUDA 12 | CUDA 13.0 |
| --- | ---: | ---: |
| Kernel or concurrent kernel | 208 | 224 (216 with `kernel10`) |
| Copy | 88 | 96 |
| Fill | 88 | 88 |
| API | 40 | 40 |
| Event | 56 | 56 |
| Synchronization | 40 | 56 |
| External ID | 24 | 24 |

Each of up to 64 lanes (`RUPTI_TIMELINES`, `MAX_LANES = 64`) owns a context,
an anchor event and a 16,384-slot FIFO. Adjacent
same-stream kernels can borrow the previous end event as their start.
The spare slot behind the head protects that handle across wraparound.
A flush, disabled range or stream change breaks the chain. Normal submission
issues no queries until capacity pressure. Each pressure poll step takes
constant time and stops at the first busy head. An explicit flush visits
other streams too. See [timing semantics](../cupti/README.md#timing-storage-and-scope).

## Collector records

The C ring carries eight 64-bit words per record. Graph kernels use kind 9,
node handle in object, elapsed nanoseconds in a, correlation ID in b,
function in c and epoch event in d. Four-word reports use kind 11 and
the joined ID in b. Collectors can publish FECS timestamps as kind 12
with the tag in a. Keep each stream in its documented clock domain.

## Clock correlation

Two increasing pairs of GPU and CPU nanosecond samples define an affine
mapping. The product plus the CPU anchor fits in 128 bits even at maximum
inputs. Conversion rejects uncalibrated clocks, samples before the GPU anchor
and outputs above 64 bits. A clamp preserves the last successful value across
recalibration. Drift and reset detection belong to the calibration caller.

Cold RM reads use raw Linux syscalls on x86-64 and AArch64. The fixed
[RM definitions](../src/core/rm_proto.rs) cover TIMER_GET_TIME and correlation using a 32-byte NVOS54 control frame. The 264-byte
correlation response contains two byte fields, six padding bytes and 16
samples. Verify the platform clock domain before using its timestamps.
`rupti_rm_sample` brackets a timer read with a caller clock and returns the
midpoint and bracket width. Check the width before calibration. RM descriptors
and object handles belong to the caller.

## Queue and linkage

A producer or consumer reserves a position with one compare-and-exchange.
Release publication pairs with acquire consumption. Release recycling pairs
with acquire reuse. Sequence tags distinguish laps and payload words are
atomic. A stalled publisher can stop FIFO progress. Contention and capacity
failures return immediately. Position counters fail closed before overflow.
Indices use a mask for power-of-two capacities and remainder otherwise.
Capacities below two reject operations. Drop telemetry saturates at `u64::MAX` (`checked_add(1)`).

The default queue is process-local. A shared queue contains no pointers.
Its 73,752-byte layout requires identical builds at each end. Initialize once
under exclusive access and keep the mapping live. Process death during a
reservation can leave a shared queue stalled. Recovery requires exclusive
replacement.

The safe core enforces `no_std` and `forbid(unsafe_code)`. Pointer access,
syscalls and callback dispatch live in the FFI layer. A reachable panic
references an undefined sentinel. The shared library links with `-z defs`
and tests link the entire archive into a C executable. The export test compares every dynamic entry with the public C header.

## Graph node timing

Initialize one zeroed `rupti_graph` per executable. Fill every API callback
with an ABI-compatible wrapper. Use timing-enabled CU_EVENT_DEFAULT events,
cuGraphGetNodes, cuGraphNodeGetType, cuGraphKernelNodeGetParams (extract
the function), cuGraphGetEdges, cuGraphAddEventRecordNode,
cuGraphAddDependencies and cuGraphDestroyNode. Use the ordinary dependency
semantics. Skip graphs using special edge data or incompatible update APIs.
Serialize access to each graph and its state in the owning process and
context. Allocate the state off the hook stack.

Call `rupti_graph_instantiate` with a node budget and the original
five-argument instantiate function after capture ends. The drop-in uses
the same graph implementation. It also handles flag and parameter variants
and brackets the entire replay for oversize or uninstrumented executables.

The planner scans at most 32 nodes and 128 edges in topological order.
It keeps original edges. Adjacent instrumented kernels share one event
when the first has one successor and the second has one predecessor.
The first kernel owns that event. The second borrows it as a start
and reuses the computed timestamp. Other edges connect the end of the
predecessor to the start of the successor, using the original node for
an unsampled endpoint. No dependency connects an event to itself.
Destroying temporary nodes removes the added dependencies. Oversize graphs
pass through. Setup failures trigger cleanup before forwarding. Instantiate
failure also drains the pairs. Monitor cleanup errors through retained
ownership and retry `rupti_graph_release` before discarding state.

Use `rupti_graph_launch` with a unique correlation ID. Poll with
`rupti_graph_poll` after submission. A unique instrumented sink guards
the elapsed-time queries. Other graphs use a separate stream event. A new launch supersedes any unread sample and
increments `lost`. The executable reuses its event pairs. Provide a completed
timing event in `epoch` and its measured PTIMER value in `ptimer` for
GPU-domain starts. Otherwise the adapter records a stream reference and
adds GPU offsets to the CPU submission time. That estimate includes
uncertainty from the stream backlog. Durations always use the GPU pair.
The source graph can be destroyed independently once restored. Release
the executable via `rupti_graph_destroy` after quiescence. Failed
event destruction preserves the handles for retry. A child must initialize
new state and a new context.

## RM setup and FECS

The wire layouts follow [NVIDIA OpenRM](https://github.com/NVIDIA/open-gpu-kernel-modules/tree/f6913565e860631c94879f463d0f3e0a7e7da9e2/src/common/sdk/nvidia/inc).
Use zero-initialized structs, valid aligned non-overlapping buffers and a
live control fd. Supply client, parent and fresh nonzero object handles.
Control calls return zero, negative host errors or RM status. Treat failure
as an unavailable sample. The caller owns device setup and memory lifetime.

For 0x90CD supply a client parent, subdevice and RM deviceless memory
handles for a 32-byte header and count × 32 record bytes. Map each object
read-only via `rupti_rm_map` with its device and a fresh mapping fd.
`rupti_fecs_open` allocates the buffer, binds V2 for the current UID and
enables keep-oldest. A single reader calls `rupti_fecs_pop` with the
allocation count. Check both status and ready. UPDATE_GET clears drop
counters. Account for the returned snapshot on successful advancement.
A concurrent drop between snapshot and acknowledgement can escape counting.
Check sequence gaps too. Count can be stale. Equal cursors mean empty
and one slot stays unused.

Use `rupti_fecs_step` with one state per engine and context. Outputs are
active and phase durations in ns. ACK measures request latency, SAVE_END
measures save time and CONTEXT_START measures restore time. Clear all
affected states on gaps or reset. Rust `fecs::track` does this for a
caller-sized table per engine. Hash collisions discard prior state.
V1 type 134 uses a 64-bit PID. V2 type 2 packs PID and MIG identities.
Hidden identities and timestamp noise can limit attribution. Emit kind 12
for each event to include it in the exported trace. Disable events, free
the object and unmap both regions before releasing memory.

## Reports and PMA

Only consume complete DMA records after producer publication. A four-word
report contains low payload, reserved/high payload and a 64-bit timestamp.
`rupti_report_pop` matches the expected low word and joins a caller correlation
ID. Mismatches leave GET unchanged. Avoid reusing payloads while outstanding.
The parser reads C56F incrementing semaphore packets and the first two
four-word release slots from [NVIDIA QMD V03 and V05](https://github.com/NVIDIA/open-gpu-doc/tree/9fdf5c4062007929d9f4e6cbad9c9771fe61b880/classes/compute).
The producer supplies the ring and PUT, including when using a globaltimer
hook. The library does not modify GPU command buffers.

1. Call `rupti_pm_open` with a subdevice parent and zero context_subdevice
   for 0xB2CC. For 0xB1CC use a channel/group parent and its subdevice
   argument. Set ctxsw appropriately. Supply a writable PMA memory handle
   and a separate bytes-available allocation of at least 4096 bytes.
2. `rupti_pm_start` checks permission, requests power features, allocates
   the stream, reserves legacy HWPM and either SMPC (0) or the PC sampler
   (1), then binds. If the permission query returns NV_ERR_NOT_SUPPORTED
   (0x56), RM checks access at reservation. Explicit denial and all other
   query errors stop setup. Start unwinds completed stages on failure. Always free
   the profiler after a failed session. PC sampling is opt-in per window.
3. Use a trusted profile with aligned 32-bit operations, exclusive read/write
   ends and nonempty masks. `rupti_pm_exec` accepts up to 124 global or GR
   context operations per batch. Counter selection and image offsets depend
   on the chip. `rupti_counter_deltas` computes modulo-32-bit differences
   at four supplied byte offsets. Capture a baseline first. Automatic
   +0x78 offsets measure domain clocks. The GB20B probe reads only its
   two SM domains. Explicit stream offsets always select four registers.
4. In a reserved profiling window, `rupti_pc_program` implements the
   [tinygrad sequence](https://github.com/tinygrad/tinygrad/blob/22a9e7928542a7ce44d88c99a234c3930c297224/tinygrad/runtime/ops_nv.py#L738-L829).
   Supply the returned channel, a scratch batch, verified architecture flag,
   logical GPC order, maximum TPCs and active TPC counts. This sequence
   assumes two SMs per TPC. Never infer hardware compatibility from the
   validator. Stop the window on any error. The optional
   [Blackwell probe](results.md#blackwell-streaming-probe) attempts this
   program under an SMPC reservation. Driver acceptance is required.
5. On a reader thread set channel, update and wait in a fresh cursor to
   retrieve available bytes. Optionally request PUT. Check overflow before
   decoding. `rupti_pm_span` returns tail length, wrapped length and next GET.
   Copy the two ranges before acknowledging consumed bytes via a fresh cursor.
   Advance local GET only after success. Retain incomplete packets. Restart
   after overflow. Waiting for available bytes belongs off launch paths.
6. Call `rupti_pm_stop` with the same window selector and returned channel,
   then `rupti_rm_free`. Stop attempts every cleanup stage in reverse order.

The [PC packet layout](https://github.com/tinygrad/tinygrad/blob/22a9e7928542a7ce44d88c99a234c3930c297224/extra/nv_pma/decode.py)
uses 32 bytes, a header at bytes 4–7 and up to 28 payload bytes. Zero
2048 partial states per stream. A drop discards only that TPC's fragment.
Each call emits up to four samples. Use eight-byte mode for Ampere through
Hopper and nine-byte mode for the supported Blackwell format. Raw stall keys
remain available alongside grouped reason codes. The activity bit gives
warp activity. Neither format supplies lane counts or distinguishes every
named stall category. For externally classified counts pass a rupti_stall
key to `rupti_pc_add` and supply measured lane totals. Space-Saving replaces
the smallest count on a miss in a full table. The error field records the
inherited count. Totals saturate. Sort the table off the collection path.
