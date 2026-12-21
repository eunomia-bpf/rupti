# rupti

Linux GPU profiling for x86-64 and AArch64 in pure Rust and C11 (zero C++
dependencies). The CUDA 12 and 13 drop-ins implement
the 21 CUPTI imports used by PyTorch 2.13 Kineto. The C11 API in
[rupti.h](include/rupti.h) exposes the record ring, graph timing, clock
correlation and OpenRM interfaces for collectors.

| Mode | Inputs and results |
| --- | --- |
| Activity timeline | Kernel, copy, fill, synchronization and graph records, external IDs, FECS context switches, PTIMER and four-word reports |
| PM sampling | Device or context profiler, PMA stream spans, overflow indication and counter deltas |
| PC sampling | Per-TPC packet reassembly, 8-byte and 9-byte samples, bounded hot PC and stall aggregation |

## Verification

All formal proofs use Lean 4. The [verification suite](docs/verification.md)
contains 300 theorems. It checks arbitrary finite traces, concurrent queue
tickets and publication, memory regions, loader recursion and the seven
preload safety contracts. The root audits 5,093 declarations and reaches
123/123 extracted production functions, or 143/143 including generated loops.

The 2,999 production lines comprise 1,669 lines of `no_std` Rust with
`#![forbid(unsafe_code)]` (55.65%), 442 in the C ABI layer, 807 in the
CUPTI layer and 81 in the public header. The atomic adapter, pointer and
callback operations and loader are specified separately in Lean. Their
correspondence to native code, mapping validity, external call behavior
and hardware ordering remain trusted. See the
[assumptions and native checks](docs/verification.md#preload-safety).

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
event boundaries and whole-graph timings. Graphs default to one correlated
interval per replay. Set `RUPTI_GRAPH_NODE_BUDGET=32` before launch for
per-node timing on small graphs. The table retains the original measurements.

## Real-GPU highlights

Tested on **RTX 5090** (`x86_64`, OpenRM `610.57.04`, PyTorch `2.13.0+cu130`)
and **DGX Spark GB10** (`aarch64`, OpenRM `580.173.02`) using
[benchmarks/run_gpu.sh](benchmarks/run_gpu.sh):

| Scenario | Official NVIDIA `libcupti.so.13` | `rupti` (`LD_PRELOAD` / OpenRM OOP) |
| --- | --- | --- |
| `Qwen2.5-0.5B` BF16 CUDA Graph decode (`torch.profiler`) | `-6.90%` tok/s, `+2.46 GiB` RSS | **`-0.56%` tok/s (12.3x less overhead)**, **`+0.35 GiB` RSS (7.0x less)**; `-0.07%` idle |
| Large PyTorch CUDA Graph (`143` nodes, `torch.profiler`) | `+2.73%` latency, `+60.3 MiB` RSS | **`+0.24%` latency (11.4x less)**, **`+9.4 MiB` RSS (6.4x less)** |
| Small PyTorch CUDA Graph (`8` kernels, per-node splicing) | `+22.5%` latency, `+20.9 MiB` RSS, `400` kernels | `+89.4%` latency, **`+4.7 MiB` RSS**, exact `400/400` per-node kernels |
| BF16 Transformer training (`d=768, 6L`, `torch.profiler`) | `14.76 ms` mean, p95 `18.22 ms`, `+814 MiB` RSS | `14.54 ms` mean, **p95 `16.01 ms`**, `+788 MiB` RSS; zero idle overhead |
| OpenRM OOP (`PTIMER`, `0x90CD` FECS, `0xB2CC` PMA `SMPC`) | N/A | Verified on RTX 5090 (`11` GPCs) & DGX Spark GB10 (`4` GPCs, `7.17 s` live FECS, `-0.12%` serving overhead) |

See [validation and hardware benchmarks](docs/results.md) for full tables,
timing tradeoffs and driver boundaries.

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
