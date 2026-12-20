# rupti

A bounded CUDA lifecycle recorder with an opt-in asynchronous timing layer.
No CUPTI initialization, code-page writes, heap allocation or background threads.
The safe Rust core has no runtime dependencies. Linux x86-64 is currently the
supported FFI target.

```sh
cargo test -p rupti-core
cargo build --release -p rupti-ffi
./tests/run.sh
```

The build produces `target/release/librupti_ffi.so` and a static archive from the
same compilation. Link C code against `include/rupti.h` and `-lrupti_ffi`.
Call `rupti_init` once during exclusive setup. Provide adapters for CUDA event
functions and a userspace `CLOCK_MONOTONIC_RAW` nanosecond clock, or a null callback
table for lifecycle recording without event timing. Callback pointers in a
non-null table must all be valid. Event creation is explicit and cold:
`rupti_prepare_events`. Timing is disabled with a sampling interval of zero.

GOT hooks keep their original CUDA ABI and call the corresponding
`rupti_cu*` adapter with the original function pointer as its first argument.
The original CUDA call executes exactly once and its result is returned unchanged.
The generic `rupti_observe`, `rupti_begin` and `rupti_end` interface also works
with CUDA Runtime callbacks. No symbol resolver or preload interposer is included.
Adapters cover launch, extended launch, graph launch, generic/HtoD/DtoH async
copy, synchronous/asynchronous allocation/free, stream/context synchronization,
and function-name registration. Versioned Driver symbols can use the same
adapter when their ABI matches; pitched/pool-specific allocation and multidimensional
copies need metadata through the generic interface.

Drain `rupti_ring_pop` and read `rupti_snapshot_stats` outside hooks. A reader
can attach a caller-owned, aligned, preallocated shared mapping using
`rupti_ring_attach`; `rupti_ring_bytes` gives the required size. No mapping or file
is opened by tracing. Readers must use the same build. This is a lossy recorder:
contention, bounded capacity and driver errors cause drops rather than waiting.
Do not infer complete leak detection from sampled or contended accounting.

Children quiesce inherited tracing at `fork`. After inherited callbacks return,
explicit cold `rupti_child_init` starts a fresh process generation. Event handles
are context-owned; prepare them with the desired CUDA context current and use
that context for sampled streams. Stop hooks before cold event release. Quiesce
at exit; no teardown callback is registered. Callback implementations determine
whether CUDA itself allocates, blocks or changes errno; enable GPU sampling only
with callbacks satisfying the documented contract.

See [architecture](docs/architecture.md), [verification](docs/verification.md)
and [measured results](docs/results.md) for guarantees and limits.
