# Architecture and contracts

## Lifecycle layer

C adapters use initial-exec thread-local recursion suppression. Reentry forwards
the original operation and skips tracing. A process-local, single-attempt atomic
acquisition protects mutable aggregation and event bookkeeping. Failure increments
`lost` and returns immediately; no acquisition retries or user mutexes exist.
The original CUDA function is never invoked while this acquisition is held.
Event callbacks are invoked under it; reentry into bookkeeping therefore drops.
There are no allocation, I/O, signal, wait, exception or termination entry points.
A provided userspace timestamp function avoids clock syscalls. No code page is
modified. Setup uses pthread_atfork; the child callback only updates PID,
quiesces atomically and resets the C recursion depth. Raw fork/clone bypassing
pthread handlers requires an explicit `rupti_after_fork` before further tracing.
Fork inside a tracing callback and cold reinitialization inside an inherited
callback are outside the caller contract.

Records have eight u64 fields. Kind 1 packs grid and block dimensions as three
pairs of u32 values in a/b/c, with shared memory bytes in d. Kind 2 contains copy
bytes, source and direction in a/b/c. Kinds 3/4 are successful allocation/free;
kind 5 is host duration (b=1 for synchronization); kind 6 maps function to bounded
128-byte FNV-1a name hash. Kind 7 is graph submission. Kind 8 is completed GPU
event duration in a, in nanoseconds, associated object and CPU submission anchor
in object/time. The anchor precedes GPU execution and is not an absolute GPU start. Times for emitted lifecycle records come
from the caller clock; GPU durations are not absolute GPU timestamps. Cross-stream absolute GPU
ordering is not established by CUDA events; the separate PTIMER mapping API
converts actual GPU timestamps supplied by a caller. Generic
records have caller-defined timestamps. Launch errors are forwarded without
successful-operation records; synchronization records also preserve status.

The fixed 256-entry function and allocation registries use bounded linear scans.
Allocation live/high totals count successfully tracked API allocations; freeAsync
is accounted when accepted, rather than when the GPU physically frees memory.
Registry exhaustion/overflow is lossy and exposed through `lost`. Unknown or
duplicate addresses do not underflow totals. The 65-bin logarithmic histogram
uses floor(log2(ns))+1, with a dedicated zero bucket and saturating counts.
Resolution is coarse (powers of two), not full HDR significant-digit precision.
Eight slowest individual host operations retain hash and duration; they are not
a ranking by cumulative kernel time. GPU duration records are available to
readers; host statistics and GPU event durations remain distinct.

## Timing layer

Sixteen pairs of events form a shared bounded pool with stream ownership per
reservation. This is a global quota across streams, rather than 16 pairs per
stream. Cold preparation creates every handle. The caller's CUDA create adapter
must enable timing and leave its output zero on failure. Both handles remain
owned until successful explicit destruction. Failed recording/query retires a
pair. Failed destruction retains ownership for retry. No event synchronization
is called. Recording a start precedes the original launch; recording an end
follows it. Subsequent launches and synchronization observations query pending
ends once per visit. Not-ready (600) keeps the pair pending. Successful query
allows elapsed-time reading and recycling. Slots awaiting a missing completion
remain owned. Generation-bearing tickets reject old completions; atomic
abandonment tokens retire reservations whose completion cannot acquire access.
Sampling is every Nth attempted reservation; N=0 disables sampling, and window
gating prevents new reservations while still allowing harvest. Full pools
increment atomic `dropped_events`. All loops are bounded by fixed capacities.
Actual CUDA implementations can take internal locks: the default must remain
sampling-disabled unless supplied callbacks satisfy the host safety contract.

The affine correlator accepts two increasing GPU/CPU nanosecond sample pairs.
Checked u128 multiply/add and checked narrowing reject unrepresentable mappings.
It rejects samples preceding the GPU anchor and clamps successful conversions
to the last returned CPU value, including across recalibration. Clamping guarantees
nondecreasing values, not calibration accuracy. Drift, reset and uncertainty
remain the calibration caller's responsibility.

Cold RM operations use raw Linux x86-64 syscalls, preserve libc errno, and permit
only TIMER_GET_TIME (0x20800403), correlation (0x20800406), and power-source read
(0x2080205a). NV_ESC_RM_CONTROL=0x2a, ioctl encoding=0xc020462a; NVOS54 is 32
bytes. Correlation has two u8 fields, six padding bytes and 16 aligned 16-byte
samples, for 264 bytes. PLATFORM_API is clock source 3; it is not automatically
CLOCK_MONOTONIC_RAW. `rupti_rm_sample` instead brackets TIMER_GET_TIME with the
caller's raw monotonic clock, returns the CPU midpoint and full bracket width.
Feed two such samples into the correlator, after checking acceptable uncertainty.
The caller supplies an existing compatible RM fd/client/subdevice. No RM objects
or HWPM/PC sampler reservations are created. The optional device probe opens
with O_CLOEXEC, duplicates low descriptors to >=3, and immediately closes every
owned descriptor. Borrowed RM descriptors remain owned by their caller.

## Ring and process lifetime

The safe ring uses atomic sequence numbers and atomic record words. One CAS
reserves a producer/consumer position; an unsuccessful reservation returns
immediately. Release publication and acquire consumption order payload access;
release recycle and acquire reuse prevent overwrite while a consumer copies.
Initial sequence sentinels cannot collide with accepted positions. Capacities
below two reject operations. Position counters stop accepting before overflow.
Dropped counters wrap modulo 2^64. There is no heap or unsafe code in this queue.
A preempted reservation can delay FIFO visibility; later operations still return
without waiting. This is a bounded try-queue with lock-free atomic primitives,
not a proof of a strictly lock-free linearizable queue under stalled publishers.
It drops new entries rather than overwriting unread entries.

The default ring is process-local. The optional shared view occupies 73,752
bytes; the caller creates/maps the memory outside hooks, initializes it once
before publishing, and keeps it mapped for all users. It contains no pointers.
There is no stable serialized ABI across library builds, automatic orphan
cleanup, mapping growth or FD retention. Fork quiescence avoids inherited
incomplete reservations. Cold child initialization selects a fresh local ring,
clears process bookkeeping and never destroys inherited CUDA handles. A reader
can subsequently attach an existing mapping explicitly. Ordinary exit only
quiesces. No heap destructor or active unmapping is registered.

Core safety is compiler-enforced with no_std and forbid(unsafe_code). The FFI
shell contains raw pointer, syscall, callback, and exclusive-state access.
All pointer APIs require valid aligned live storage and exclusive cold setup.
System libc supplies memcpy/memset and pthread_atfork; Cargo has no external
runtime dependency. The panic handler references an undefined sentinel and the
shared library links with -z defs: reachable panic paths fail the release link.
Hidden C visibility and a linker version script expose only rupti_* symbols.
