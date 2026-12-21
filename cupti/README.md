# CUDA activity compatibility

Each Linux profile exports the 21 versioned CUPTI entry points imported by
PyTorch 2.13 Kineto. It forwards CUDA calls to the installed runtime and driver. The library
itself has no CUDA or CUPTI dependency.

## Run a profiler

Build both profiles from the repository root with `cupti/build.sh`. The
`rupti_cupti` build target and the normal install target also package both.
Use the major version imported by the application.

| Profile | Preload file in target/release | SONAME and CUPTI symbol version | API | Records |
| --- | --- | --- | --- | --- |
| CUDA 13.0 | libcupti.so.13 | libcupti.so.13 | 130001 | Kernel10, Memcpy6, Memset4, Synchronization2, CudaEvent2 |
| CUDA 12.6 | libcupti.so.12 | libcupti.so.12 | 24 | Kernel9, Memcpy5, Memset4, Synchronization, CudaEvent2 |

The optional `kernel11` feature extends the kernel record with the priority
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
[src/apis](src/apis). A second number selects a per-thread stream variant.
The wrappers for `cuGetProcAddress` and `cudaGetDriverEntryPoint` and their
versioned forms match returned addresses against driver exports. Launches
can also use a private dispatch address per stream variant. Ambiguous
signatures pass through unchanged. Lookups and capture transitions remain
active before profiling starts. Static calls, direct calls inside a DSO and
`dlsym` on a driver handle can bypass interposition. Route capture begin and
end through the wrappers so the profiler can avoid inserting timing events
during capture.

## Attach a GOT import

[The executable example](../tests/cupti_got.c) loads the shim after the driver.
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
* One subscriber receives runtime and driver entry and exit callbacks.
  Correlation data belongs to the subscriber. External IDs travel in separate
  activity records. The per-thread stack has 64 entries shared among kinds.
* The host callback supplies API timestamps directly. At registration, the
  library measures its tick rate against a monotonic clock. Each device
  timeline anchors a CUDA event to a host midpoint and converts elapsed
  intervals into callback ticks. Queueing at the anchor can shift absolute
  times. Kernel resource attributes that require hardware queries remain zero.
* Each of eight timelines has a 16,384-slot FIFO. One slot protects the oldest
  shared boundary. Consecutive kernels on the same context and stream share
  an end/start event. Their durations can include idle time or unobserved
  work between submissions. Stream changes, observed gaps and flushes start
  a fresh interval. Each chained end needs one elapsed-time query. The
  cached offset is discarded across holes and failures. Single-precision
  elapsed times lose resolution far from the anchor. With 16,380 or more
  pending slots, a submission polls up to 64 and stops at the first busy head.
  Collection uses queries and never requests device synchronization. Flush
  returns completed records. Pending work can appear on a later flush, even
  after a forced flush. Synchronize the workload before the final flush for
  a complete trace. Finalization releases pool events and discards unfinished
  samples. Buffer allocation and completion execute on the calling thread.
* Whole-replay timing is the default for every graph. Set
  `RUPTI_GRAPH_NODE_BUDGET=32` before loading the library to request per-node
  timing. A decimal value caps the number of instrumented kernels at 32.
  Missing, invalid or zero values select whole replays. The registry tracks
  32 graph executables. Per-node timing supports up to 32 nodes and 128 edges
  with one pending replay. The C API keeps its explicit budget argument.
  Instantiation restores the source graph. Serialize graph operations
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
* The per-thread buffer attribute selects the initial buffer by thread.
  Eight shared buffers are available. Device buffer sizing hints have no
  effect. The drop count is process-wide and clears on read. Configuration
  changes and finalization should run with producers quiescent. Keep all
  callbacks valid until outstanding calls return.
* The scope is Kineto activity collection. There is no hardware counter
  session, resource callback stream or synthesized overhead activity. The
  [core proofs](../docs/verification.md) cover stack, FIFO, record bounds and
  graph dispatch. The C calling convention and GPU execution need separate checks.

## Checks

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
cc -I"$CUDA_INCLUDE_DIR" -fsyntax-only tests/cupti_layout.c
TRACE_OUTPUT=/tmp/kineto-trace.json tests/torch_kineto.sh
```
