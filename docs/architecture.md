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
[RM definitions](../core/src/rm_proto.rs) cover TIMER_GET_TIME, correlation
and power source using a 32-byte NVOS54 control frame. The 264-byte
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
