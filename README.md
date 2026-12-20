# rupti

Linux GPU profiling for x86-64 and AArch64. The CUDA 12 and 13 drop-ins
implement the 21 CUPTI imports used by PyTorch 2.13 Kineto. The C11 API in
[rupti.h](include/rupti.h) exposes the record ring, graph timing, clock
correlation and OpenRM interfaces for collectors.

| Mode | Inputs and results |
| --- | --- |
| Activity timeline | Kernel, copy, fill, synchronization and graph records, external IDs, FECS context switches, PTIMER and four-word reports |
| PM sampling | Device or context profiler, PMA stream spans, overflow indication and counter deltas |
| PC sampling | Per-TPC packet reassembly, 8-byte and 9-byte samples, bounded hot PC and stall aggregation |

## Profile a PyTorch application

Build with Rust 1.98.1, glibc and a GNU C compiler. Choose the SONAME
imported by the CUDA build of the application. Existing profiler calls
control collection.

```sh
cupti/build.sh
LD_PRELOAD="$PWD/target/release/libcupti.so.13" python3 train.py
```

Use `libcupti.so.12` for CUDA 12. The [compatibility guide](cupti/README.md)
describes intercepted APIs, loader limitations and how to interpret shared
event boundaries and whole-graph timings. The Kineto test uses real PyTorch
with a simulated device. See [measurements](docs/results.md) for the limits
of host timing results.

## Build a collector

```sh
cmake -S . -B target/cmake -DRUPTI_EXAMPLES=ON \
  -DCMAKE_INSTALL_PREFIX="$HOME/.local" -DCMAKE_INSTALL_LIBDIR=lib
cmake --build target/cmake
cmake --install target/cmake
PKG_CONFIG_PATH="$HOME/.local/lib/pkgconfig" pkg-config --libs --cflags rupti
```

Link `rupti::shared` or `rupti::static` with CMake, or link directly with
`-Ltarget/release -lrupti`. The process-local ring is ready at startup.

```c
#include <rupti.h>
int main(void) {
    rupti_record r = {.kind = 11, .time = 123, .b = 42};
    return !rupti_observe(r) || rupti_ring_pop(&r) != 1 || r.b != 42;
}
```

Collectors supply live RM handles, mapped memory, chip profiles and graph
callbacks. See [architecture and ownership](docs/architecture.md),
[shared memory and GOT integration](docs/bpftime-integration.md) and
[verification](docs/verification.md). Licensed under [MIT](LICENSE).
