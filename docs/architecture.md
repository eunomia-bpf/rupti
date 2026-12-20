# Architecture and contracts

## Hook path

Each adapter guards reentry with initial-exec thread-local storage. A nested
call goes directly to the original function. The outer adapter forwards once
and returns the original status. Timestamp and bookkeeping callbacks run with
errno saved and restored. A single compare-and-exchange guards mutable
statistics and event ownership. Failure increments `lost` and returns
immediately. The original operation runs outside this guard. A bookkeeping
callback that reenters the guard loses that update.

The library starts no threads, installs no signal handlers, changes no code
pages and registers no exit handlers. Hot tracing uses fixed storage and no
disk or console I/O. Callbacks and original CUDA operations are host code and
can have their own side effects. Use the [integration contract](bpftime-integration.md)
for signals, eager binding and process setup.

## Record layout

Each 64-byte record contains eight unsigned 64-bit words. The first four hold
kind, caller-clock time, object and stream. The remaining words are payload.

| Kind | Meaning | Payload |
| --- | --- | --- |
| 1 | Kernel launch | Grid xyz and block xyz packed as three high/low 32-bit pairs, then shared bytes |
| 2 | Copy | Bytes, source, direction and descriptor dimension where applicable |
| 3 | Allocation | Requested or pitched bytes in a |
| 4 | Free | Allocation address in object |
| 5 | Host duration | Nanoseconds in a, synchronization marker in b and synchronization status in c |
| 6 | Function name | FNV-1a hash of at most 128 bytes in a |
| 7 | Graph submission | Graph executable in object |
| 8 | GPU duration | Elapsed nanoseconds in a, CPU submission anchor in time |
| 9 | Graph kernel | Node in object, elapsed ns in a, correlation ID in b, function in c, GPU epoch event in d |
| 10 | Explicit kernel node creation | Node in object, graph in stream and dependency count in a |
| 11 | Semaphore report | PTIMER in time and correlation ID in b |
| 12 | FECS export convention | PTIMER in time, context in object, engine in stream and tag in a |

A failed submission skips the success record. Synchronization records carry
the return code. GPU duration comes from elapsed event time. It does not give
an absolute GPU start time or establish ordering across streams.

## Aggregation

The name and allocation registries each hold 256 entries. Allocation totals
count accepted API requests. Async frees debit the table at submission.
Duplicate allocations and unknown frees fail without debiting live bytes.
Overflow or table exhaustion increments the loss count. The histogram maps
zero to bin zero and positive nanoseconds to one plus floor(log2(ns)). Its
65 saturating counters give power-of-two resolution. The top eight table
ranks individual host durations. Snapshot fields may reflect different
instants because ring counters update independently.

## Event ownership

Cold setup creates 16 pairs in one current CUDA context. The create callback
must enable timing and leave its output zero on failure. Each eligible
reservation takes a free pair, advances its 56-bit generation and records the
stream. Sampling interval zero disables timing. Closing the window prevents
new reservations while existing events can still be harvested.

A successful end moves a recording to pending. Later launches and duration
observations poll each pending end once. Status 600 keeps the slot pending.
Completion allows elapsed-time reading and recycling. Recording or query
errors retire the pair. A contended end leaves an atomic abandonment token
for the next harvest. A missing end can retain the slot. No GPU wait is
issued by the recorder. Cold teardown owns retired and active handles until
destruction succeeds. Failed destruction is retryable.

A ticket packs the generation and a one-based slot number. Slots retire before
generation rollover. Fork handlers quiesce the child and clear the timestamp
callback. Child initialization reads the last issued generations from atomics,
discards inherited context state and selects a fresh local ring. Inherited
handles are never destroyed in the child. Do not fork inside callbacks or
reinitialize while inherited callbacks are executing.

## Clock and RM

Two increasing pairs of GPU and CPU nanosecond samples define an affine
mapping. The product plus the CPU anchor fits in 128 bits even at maximum
inputs. Conversion rejects uncalibrated clocks, samples before the GPU anchor
and outputs above 64 bits. A clamp preserves the last successful value across
recalibration. Drift and reset detection belong to the calibration caller.

Cold RM reads use raw Linux syscalls on x86-64 and AArch64. The fixed
[RM definitions](../core/src/rm_proto.rs) cover TIMER_GET_TIME and correlation using a 32-byte NVOS54 control frame. The 264-byte
correlation response contains two byte fields, six padding bytes and 16
samples. Verify the platform clock domain before using its timestamps.
`rupti_rm_sample` brackets a timer read with a caller clock and returns the
midpoint and bracket width. Check the width before calibration. RM descriptors
and object handles belong to the caller. The optional device probe opens
with close-on-exec and closes its descriptors immediately.

## Queue and linkage

A producer or consumer reserves a position with one compare-and-exchange.
Release publication pairs with acquire consumption. Release recycling pairs
with acquire reuse. Sequence tags distinguish laps and payload words are
atomic. A stalled publisher can stop FIFO progress. Contention and capacity
failures return immediately. Position counters fail closed before overflow.
Indices use a mask for power-of-two capacities and remainder otherwise.
Capacities below two reject operations. Drop telemetry wraps modulo 2^64.

The default queue is process-local. A shared queue contains no pointers.
Its 73,752-byte layout requires identical builds at each end. Initialize once
under exclusive access and keep the mapping live. Process death during a
reservation can leave a shared queue stalled. Recovery requires exclusive
replacement.

The safe core enforces `no_std` and `forbid(unsafe_code)`. Pointer access,
syscalls and callback dispatch live in the FFI layer. A reachable panic
references an undefined sentinel. The shared library links with `-z defs`
and tests link the entire archive into a C executable. Hidden C visibility
and the export map restrict the dynamic API to the public header.

## Graph node timing

Initialize one zeroed `rupti_graph` per executable. Fill every API callback
with an ABI-compatible wrapper. Use timing-enabled CU_EVENT_DEFAULT events,
cuGraphGetNodes, cuGraphNodeGetType, cuGraphKernelNodeGetParams (extract
the function), cuGraphGetEdges, cuGraphAddEventRecordNode,
cuGraphAddDependencies and cuGraphDestroyNode. Use the ordinary dependency
semantics. Skip graphs using special edge data or incompatible update APIs.
Serialize access to each graph and its state in the owning process and
context. Allocate the state off the hook stack.

Call `rupti_cuGraphInstantiate` with a node budget and the original
five-argument instantiate entry point. Explicit node creation can also be
observed with `rupti_cuGraphAddKernelNode`. After stream capture, the same
instantiate adapter sees the completed DAG. No private driver offsets or
capture-time event insertion are needed. The caller must route the actual
entry points used by the application, including any version adapters.

The planner scans at most 32 nodes and 128 edges. Kahn ordering assigns
rank i three positions 3i, 3i+1, 3i+2. A sampled kernel occupies the middle
position between its two event nodes. Every original edge remains. For
each affected edge, an additional edge runs from the predecessor's end
(or unsampled predecessor) to the successor's start (or unsampled
successor). All edges strictly increase rank or position within a bracket.
Destroying temporary nodes removes the added dependencies. Oversize graphs
pass through. Setup failures trigger cleanup before forwarding. Instantiate
failure also drains the pairs. Monitor cleanup errors through retained
ownership and retry `rupti_graph_release` before discarding state.

Use `rupti_graph_launch` with a unique correlation ID. Poll with
`rupti_graph_poll` after submission. A stream event after the launch guards
the elapsed-time queries. A new launch supersedes any unread sample and
increments `lost`. The executable reuses its event pairs. Provide a completed
timing event in `epoch` and its measured PTIMER value in `ptimer` for
GPU-domain starts. Otherwise the adapter records a stream reference and
adds GPU offsets to the CPU submission time. That estimate includes
uncertainty from the stream backlog. Durations always use the GPU pair.
The source graph can be destroyed independently once restored. Release
the executable via `rupti_cuGraphExecDestroy` after quiescence. Failed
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
   on the chip. `rupti_counter_deltas` reads four supplied byte offsets
   for SM, tensor, L2 and HBM, with modulo-32-bit differences. Capture
   a baseline before interpreting deltas.
4. Only in a reserved PC window, `rupti_pc_program` implements the
   [tinygrad sequence](https://github.com/tinygrad/tinygrad/blob/22a9e7928542a7ce44d88c99a234c3930c297224/tinygrad/runtime/ops_nv.py#L738-L829).
   Supply the returned channel, a scratch batch, verified architecture flag,
   logical GPC order, maximum TPCs and active TPC counts. This sequence
   assumes two SMs per TPC. Never infer hardware compatibility from the
   validator. Stop the window on any error.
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
