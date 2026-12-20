# rupti

Collect CUDA activity, hardware counters and warp PC samples on Linux.
The in-process adapters time streams and selected nodes in explicit or captured
graphs. An external reader can drain shared records, consume RM FECS events
and use a device profiler. Context profiling uses a channel or channel group.

| Input | Output |
| --- | --- |
| CUDA events | Nonblocking kernel, copy and graph-node durations |
| FECS and four-word reports | Context intervals, preemption phases and PTIMER correlations |
| PMA stream | Circular reads, overflow reporting and profile-selected counter deltas |
| PC sampling window | Per-TPC reassembly, 8/9-byte sample decoding and bounded hot PCs |

The safe core and Linux library use fixed storage and zero runtime Cargo
dependencies. The caller supplies Driver API bindings, RM handles, mapped
memory and chip configuration. No CUPTI session is required. The hardware
paths have packet and mock coverage. Live GPU operation remains unverified.

For PyTorch profiling, see the [CUDA 12 and 13 activity libraries](cupti/README.md)
for loading, graph timing, callback coverage and tests.

## Build and run

Use Linux x86-64 or AArch64, glibc, Rust 1.98.1 and a C compiler. No CUDA SDK
is needed for the mock driver tests.

```sh
cargo build --release -p rupti-ffi
cargo test --release -p rupti-core
tests/run.sh
```

Include [rupti.h](include/rupti.h). Link with `-Ltarget/release -lrupti` or
`target/release/librupti.a -pthread`. CMake consumers can use
`add_subdirectory(rupti)` and link `rupti::static` or `rupti::shared`.

```sh
cmake -S . -B target/cmake -DRUPTI_EXAMPLES=ON \
  -DCMAKE_INSTALL_PREFIX="$HOME/.local" -DCMAKE_INSTALL_LIBDIR=lib
cmake --build target/cmake
cmake --install target/cmake
PKG_CONFIG_PATH="$HOME/.local/lib/pkgconfig" pkg-config --libs --cflags rupti
```

## First record

```c
#include <rupti.h>
#include <unistd.h>

int main(void) {
    if (rupti_init(getpid(), NULL, 0)) return 1;
    rupti_record record = {.kind = 3, .object = 42, .a = 4096};
    if (!rupti_observe(record)) return 2;
    if (rupti_ring_pop(&record) != 1) return 3;
    rupti_quiesce();
    return record.a != 4096;
}
```

1. Initialize once with exclusive access. Null callbacks disable timing. A
   non-null table needs six valid functions. Keep callbacks and their code live.
2. Forward each hooked call through its `rupti_cu*` or `rupti_cuda*` adapter.
   Ordinary hooks take the original function first. Graph instrumentation
   also takes caller state. The adapter calls it once and
   preserves its status and errno. The library never installs hooks by itself.
3. Drain `rupti_ring_pop` and read `rupti_snapshot_stats` off the hook path.
   Contention and full queues cause drops. Check the counters before interpreting
   totals. A shared reader consumes entries from the same queue.
4. For GPU timing, supply a positive sampling interval, a monotonic nanosecond
   clock and nonblocking event callbacks. Call `rupti_prepare_events` with the
   target CUDA context current. Stop hooks, release events in that context and
   then quiesce. Retry failed releases before quiescence.

## Trace export

Build with `RUPTI_EXAMPLES=ON`. Feed [trace_export](examples/trace_export.c)
a binary stream of 64-byte records ordered by timestamp within each clock
domain. Supply two measured GPU and CPU calibration pairs in nanoseconds.

```sh
target/cmake/trace_export "$gpu0" "$cpu0" "$gpu1" "$cpu1" < records.bin > trace.json
```

Open the JSON in Perfetto. See [graph and RM setup](docs/architecture.md#graph-node-timing)
for event lifetimes, clock anchors, counter profiles and device permissions.

The [integration guide](docs/bpftime-integration.md) covers GOT hooks, fork,
the [external reader](examples/reader.c) and supported ABI families. See the
[record layout and ownership rules](docs/architecture.md),
[extracted Rust proofs](docs/verification.md) and [measurements](docs/results.md).
Licensed under [MIT](LICENSE).
