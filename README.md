# rupti

Linux GPU profiling for x86-64 and AArch64 in pure Rust and C11 (zero C++
dependencies). The CUDA 12 and 13 drop-ins export
51 versioned CUPTI entry points per profile, covering PyTorch 2.13 Kineto
as well as ID/chip queries, memory/stream/marker/overhead activities,
resource/synchronization/NVTX callbacks and OpenRM PM sampling. The C11 API in
[rupti.h](include/rupti.h) exposes the record ring, graph timing, clock
correlation and OpenRM interfaces for collectors.

| Mode | Inputs and results |
| --- | --- |
| Activity timeline | Kernel, copy, fill, synchronization and graph records, external IDs, FECS context switches, PTIMER and four-word reports |
| PM sampling | Device or context profiler, PMA stream spans, overflow indication and counter deltas |
| PC sampling | Per-TPC packet reassembly, 8-byte and 9-byte samples, bounded hot PC and stall aggregation |

## Verification

All formal proofs use Lean 4. The [verification suite](docs/verification.md)
contains 395 theorems. It checks arbitrary finite traces, concurrent queue
tickets and publication, memory regions, loader recursion and the seven
preload safety contracts. The root audits 6,400 declarations and reaches
154/154 extracted production functions, or 174/174 including generated loops.

The [source breakdown](docs/verification.md#production-source) counts
1,973 non-blank, non-comment lines in the verified core modules and 5,152
in the native trusted computing base. The entire `no_std` core forbids
unsafe code. The atomic adapter, pointer and callback operations and loader
are specified separately in Lean. Their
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
describes intercepted APIs, loader limitations and how to interpret ordered
PTX stamps, shared events and whole-graph timings. Graphs default to one correlated
interval per replay. Set `RUPTI_GRAPH_NODE_BUDGET=32` before launch for
per-node timing on small graphs.

## Real-GPU highlights

Round 12 at `6603f84` used an NVIDIA GeForce RTX 5090 (GB202, 32 GiB,
OpenRM `610.57.04`), PyTorch `2.13.0+cu130` and CUDA `13.0`. Times are
medians. RSS deltas are increases in peak host memory over baseline.

| Workload | NVIDIA CUPTI | `rupti` |
| --- | --- | --- |
| BF16 Transformer + AdamW, CPU and CUDA | 17.65 ms/step, +833 MiB | **12.38 ms/step**, +808 MiB (2.28× lower timing overhead) |
| Same training, CUDA only | 11.37 ms, p95 12.15 ms, +156 MiB | **11.16 ms**, p95 11.34 ms, +116 MiB |
| Small CUDA Graph, 8 kernels (whole replay) | 0.0463 ms (+22.2%), +20.6 MiB | **0.0410 ms (+8.2%)**, +2.4 MiB (`1ada63c`) |
| Small CUDA Graph, 8 kernels (per-node PTX) | 0.0463 ms (+22.2%), 400 kernels | **0.0409 ms (+7.9%)**, 400/400 kernels (**2.80× lower overhead**, `1ada63c`) |
| Large CUDA Graph, 143 nodes | 1.7980 ms (+2.43%), +62.3 MiB | **1.7571 ms (+0.10%)**, +10.0 MiB (25× lower timing overhead) |
| Qwen2.5-0.5B BF16 graph decode | 406.43 tok/s (−6.75%), +2.58 GiB | **434.78 tok/s (−0.24%)**, +0.39 GiB (28× lower throughput loss) |
| Three streams, 60 profiler cycles | 2.8660 ms, +26.7 MiB RSS drift, +5 FDs | **1.5298 ms**, +0.88 MiB drift, zero net FD growth |

With `RUPTI_GRAPH_NODE_BUDGET=32`, ordered single-thread PTX `%globaltimer`
shadow stamps recover all 400 named kernels on the RTX 5090 at **0.0409 ms**
(**+7.9%** vs **+22.2%** for NVIDIA CUPTI, cutting per-node overhead 11.2×
from the earlier 0.0715 ms event backend). With profiling off, preloaded
Qwen decode reached 435.97 tok/s (+0.03%).

At `1ada63c`, the standalone pure-C OpenRM collector (`benchmarks/openrm_probe.c`)
verified **1,880/1,880** Blackwell register writes on the RTX 5090 (including
`GR_CTX 0x4243dc = 1`), submitted 1,238 native `NVC6C0_PM_TRIGGER` pulses over
OpenRM GPFIFO, streamed **394.9 MB (12,339,631 PMA packets)** and decoded
**38,121,402 live warp PC samples** (`rc = 0`). Both CUDA 12 and CUDA 13
`libcupti` profiles and multi-architecture graph checks were also validated
across x86-64 RTX 5090 (`sm_120`), AArch64 64 KiB-page GB300 (`sm_103`),
x86-64 Tesla P40 (`sm_61`) and AArch64 GB10 (`sm_121`).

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
