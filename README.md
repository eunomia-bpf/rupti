# rupti

**Formally verified, ultra-low-overhead Linux GPU profiler and drop-in CUPTI replacement — pure Rust + C11, zero C++ dependencies.**

`rupti` replaces `libcupti.so.12` / `libcupti.so.13` via `LD_PRELOAD` for PyTorch (`torch.profiler` / Kineto) and native CUDA workloads, and provides a standalone OpenRM collector (`librupti.so`) for out-of-process clock calibration, context-switch tracing, live Blackwell warp PC sampling, and hardware PMM counters.

- **2.2×–23.7× lower profiling overhead than NVIDIA CUPTI (zero env vars)**: hardware export-table pushbuffer timestamp rings and a clean-room multi-architecture QMD graph trampoline cut overhead **2.23×** on dense eager launches (**+18.9%** vs **+42.2%**, **0.0%** post-stop vs **+32.4%**), **2.3×–2.5×** on CUDA-only eager training (**+10.4%** vs **+26.4%**), and **2.3×** on 8-node CUDA Graphs (**+9.8%** vs **+22.7%** default per-node QMD; **+4.2%** with PTX HBM stamps) with exact kernel, memcpy, memset, runtime, and synchronization parity; whole-replay timing on a 143-node Transformer graph adds **+0.10%** vs **+2.43%**, and Qwen2.5-0.5B BF16 graph decode cuts throughput loss **28×** (**−0.24%** vs **−6.75%**).
- **All-architecture GPU & OpenRM hardware telemetry (`sm_70`–`sm_121`)**: clean-room QMD graph timing across Volta through Blackwell (`sm_70`–`sm_121`, up to 4,096 nodes, including pre-captured and multi-stream training graphs) plus automatic OpenRM PMM/PC sampling across Volta–Blackwell (`sm`, `tensor`, `l2`, `dram`, `elapsed`), verified live on **RTX 5090 (`sm_120`)**, **GB300 (`sm_103`, AArch64 64 KiB pages, 44.96 MiB DMA / 4.04M PC samples + 2-GPU concurrent 1 kHz PM streaming)**, and **GB10 (`sm_121`)**.
- **Formally verified in Lean 4**: **1,710 theorems** across **21,384 audited declarations** covering **495/495** extracted `no_std` safe-Rust production functions (**693/693** including generated loops), plus **2,286** Charon MIR CFG bodies across all **43/43** Rust files (`src/` + `cupti/src/`) and **944** kernel-checked `Requires` dominance theorems, **0** proof holes, and only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
- **Minimal native footprint**: `librupti.so`, `librupti_cupti.so`, and `librupti_cupti.so.12` link only against `libc.so.6` and the platform ELF loader (`<= GLIBC_2.34`) on Linux `x86_64` and `aarch64`, with zero C++ runtime dependencies.

---

## Quickstart

### 1. Drop-in PyTorch / CUDA Profiler (`LD_PRELOAD`)

Build the CUDA 12 & 13 drop-in shims (Rust 1.98.1 + GNU C compiler) or unpack a prebuilt `rupti-*-unknown-linux-gnu.tar.gz` release archive:

```sh
./cupti/build.sh

# CUDA 13 (e.g. PyTorch 2.13+cu130) — zero code changes
LD_PRELOAD="$PWD/target/release/libcupti.so.13" python3 train.py

# CUDA 12
LD_PRELOAD="$PWD/target/release/libcupti.so.12" python3 train.py

# Enable per-node device-memory PTX %globaltimer stamps on small CUDA Graphs (<= 32 nodes)
RUPTI_GRAPH_NODE_BUDGET=32 LD_PRELOAD="$PWD/target/release/libcupti.so.13" python3 train.py
```

Existing `torch.profiler.profile(...)` or CUPTI client calls control collection automatically. By default, graphs emit one correlated whole-replay interval per launch; setting `RUPTI_GRAPH_NODE_BUDGET=N` switches graphs with up to `N` kernel nodes to ordered device-memory PTX `%globaltimer` shadow stamps. See the [CUPTI compatibility guide](cupti/README.md) for all 51 exported entry points and tuning options.

### 2. Rust crate (`rupti`)

```sh
cargo add rupti
```

- `rupti`: `#![no_std]` by default; the `std` feature enables hosted builds (tests), and `c-abi` builds the C11 ABI (`include/rupti.h`, 48 exports) plus OpenRM ioctl / PMA / topology / PMM hardware collector as `librupti.so` / `librupti.a` via `cargo rustc --no-default-features --features c-abi --crate-type staticlib,cdylib`.
- Modules under `src/` hold the formally verified state machines (MPMC record ring, 128-bit affine PTIMER clock calibration, OpenRM register/batch validator, PMA ring span & Blackwell PC packet decoder, Space-Saving hot-PC table, FECS context-switch tracker, timeline & graph stamp planners, ring/clock/graph/profiler/counter FFI orchestration) behind safe traits, with the thin OS boundary in `src/common.rs`, `src/counters.rs`, `src/graph_ffi.rs`, `src/profiler.rs`, `src/rm.rs`, `src/atomic.rs` and `src/lib.rs`.

### 3. Direct OpenRM hardware sampling (`openrm_probe`)

```sh
./benchmarks/build_probe.sh target/release/openrm_probe

# Live Blackwell warp PC sampling (binds active CUDA compute TSG, streams PMA DMA, decodes warp PCs & stalls)
LD_LIBRARY_PATH="$PWD/target/release" ./target/release/openrm_probe 2 --cuda-pc-stream

# Zero-argument live 5-metric PMM hardware counters (SM active, Tensor active, L2 sectors, DRAM bytes, SM elapsed)
LD_LIBRARY_PATH="$PWD/target/release" ./target/release/openrm_probe --pm-counters
```

---

## Real-GPU Benchmarks vs NVIDIA CUPTI

### PyTorch 2.13 + CUDA 13.0 on NVIDIA GeForce RTX 5090 (`sm_120`, OpenRM `610.57.04`, default zero-env-var mode)

| Workload | Baseline | NVIDIA CUPTI (`libcupti.so.13`) | `rupti` Drop-in / `LD_PRELOAD` | Overhead & Parity |
| --- | ---: | ---: | ---: | --- |
| **Dense Eager (25,800 kernels + 400 memcpy)** | 3.983 ms | 5.664 ms (+42.2%; post-stop 5.272 ms, +32.4%) | **4.755 ms / 4.736 ms** (+18.9%–+19.4%; post-stop **3.960 ms**, 0%) | **2.23× lower overhead**, 0% post-stop; exact 25,800 k / 400 mc / 26,626 rt |
| **Eager Training 1A (CPU+CUDA, 4L, 30 steps)** | 9.368 ms | 17.798 ms (+90.0%) | **15.330 ms / 12.378 ms** (+32.1%–+63.6%) | **1.41×–2.80× lower overhead**; exact 11,850 k / 540 mc / 930 ms / 13,921 rt |
| **Eager Training 1B (CUDA-only, 4L, 30 steps)** | 4.720 ms | 5.967 ms (+26.4%) | **5.265 ms / 5.209 ms** (+10.4%–+11.5%) | **2.29×–2.55× lower overhead**; exact 8,310 k / 360 mc / 360 ms / 9,451 rt |
| **8-Node Small CUDA Graph (per-node QMD, default)** | 37.9 µs | 46.5 µs (+22.7%), 400 kernels | **41.6 µs / 41.7 µs** (+9.8%–+10.0%), 400/400 kernels | **2.26×–2.32× lower overhead**; exact 400 k / 151 rt (0.14% GPU sum match) |
| **143-Node Large CUDA Graph (per-node QMD, default)** | 1.7383 ms | 1.7924 ms (+3.11%), 5,240 kernels, 480 memsets | **1.7764 ms** (+2.19%), 5,240/5,240 kernels, 480/480 memsets | **1.42× lower overhead** (`16.0 µs` faster than CUPTI); exact 5,240 k / 480 ms / 664 rt + full kernel resource attributes |
| **395-Node Multi-Stream Training Graph (inside / pre-captured)** | 3.1250 ms | 3.2583 ms / 3.2546 ms (+4.27% / +4.15%) | **3.2193 ms / 3.2191 ms** (+3.02% / +3.01%) | **1.38×–1.41× lower overhead** (`35.5–39.0 µs` faster than CUPTI), exact kernel + memset parity on both in-profile and pre-captured graphs |

#### Optional PTX HBM & Whole-Replay Graph Modes (RTX 5090, `sm_120`)

| Workload | Baseline | NVIDIA CUPTI (`libcupti.so.13`) | `rupti` (`LD_PRELOAD`) | Overhead comparison |
| --- | ---: | ---: | ---: | --- |
| **8-Node Small CUDA Graph (per-node PTX HBM)** | 38.0 µs | 46.2 µs (+21.6%), 400 kernels, 1,606 µs GPU | **39.6 µs (+4.2%)**, 400/400 kernels, 1,624 µs GPU | **5.1× lower latency overhead**, identical per-node granularity (1.1% GPU time match) |
| **8-Node Small CUDA Graph (whole-replay)** | 38.0 µs | 46.2 µs (+21.6%), +20.6 MiB RSS | **41.0 µs (+7.9%)**, +2.6 MiB RSS | **2.7× lower latency overhead**, 8× less added RSS |
| **Large CUDA Graph (4L Transformer, 143 nodes / 131 kernels)** | 1.7548 ms | 1.7975 ms (+2.43%), +60.0 MiB RSS | **1.7566 ms (+0.10%)**, +9.0 MiB RSS | **23.7× lower latency overhead**, 6.7× less added RSS |
| **Qwen2.5-0.5B BF16 CUDA Graph Decode** (64 tok × 5) | 435.84 tok/s | 406.43 tok/s (−6.75%), +2.58 GiB RSS | **434.78 tok/s (−0.24%)**, +0.39 GiB RSS | **28× lower throughput loss**, 6.6× less added RSS |
| **3-Stream Compute + 60 Start/Stop Cycles** | 1.0388 ms | 2.8660 ms (+175.9%), +26.7 MiB drift, +5 FDs | **1.5298 ms (+47.3%)**, +0.88 MiB drift, **0 FDs** | **3.7× lower latency overhead**, **30× less RSS drift**, zero FD leak |
| **Eager BF16 Transformer Training (CUDA-only)** | 4.565 ms (mean 4.537) | 5.729 ms (mean 6.152 ms) | 5.736 ms (**mean 5.968 ms**) | Lower mean step latency with readiness-gated chaining |
| **Eager BF16 Transformer Training (CPU + CUDA)** | 8.287 ms | 13.805 ms (mean 14.037 ms), 232.6 ms GPU | 13.905 ms, **181.0 ms GPU** (18.9 µs/kernel vs 19.6 µs/kernel) | Parity wall time with zero idle-gap kernel inflation |

> **Export-table parity note**: With `cuGetExportTable` callback hooks active (both drop-in late `dlopen` attach and `LD_PRELOAD`), `rupti` observes 100% of private-table launches including `libcublasLt.so` GEMMs (`11,850/11,850` on 1A, `8,310/8,310` on 1B, `25,800/25,800` on Dense) and populates kernel resource/occupancy attributes (`registersPerThread`, `sharedMemoryConfig`, `cacheConfig`, `staticSharedMemory`, `sharedMemoryExecuted`, `localMemoryPerThread`, `clusterX/Y/Z`) and official chip names (`cuptiDeviceGetChipName`, e.g. `GB202`).

### Four-GPU Multi-Architecture Hardware Matrix (`x86_64` & `aarch64`, 4 KiB & 64 KiB pages)

| GPU & Architecture | Driver / CUDA | CUPTI 12 & 13 APIs | 8-Kernel Native CUDA Graph (600 replays) | Live OpenRM Warp PC Sampling (`--cuda-pc-stream`) | Zero-Arg OpenRM PMM Counters (`--pm-counters`) |
| --- | --- | --- | --- | --- | --- |
| **NVIDIA GeForce RTX 5090** (`sm_120`, GB202, `x86_64`, 4 KiB) | `610.57.04` / CUDA `13.0` | Pass (`cu12` & `cu13`, 40/40 graphs) | PyTorch table above: **39.6 µs (+4.2%) PTX** vs CUPTI 46.2 µs (+21.6%) | **Pass (`rc=0`)**: **392.5 MB** DMA, 12.27M packets, **37,900,540 decoded warp PC samples** | **Pass (`rc=0`)**: all 5 live counters non-zero (`sm`, `tensor`, `l2`, `dram`, `elapsed`) |
| **NVIDIA GB300** (`sm_103`, GB100/110, `aarch64`, **64 KiB**, unprivileged) | `610.57.04` / CUDA `12.9` & `13.4` | Pass (`cu12` & `cu13`, 40/40 graphs) | Base 17.31 µs; CUPTI 26.59 µs (+9.28 µs); **`rupti` PTX 21.82 µs (+4.51 µs — 2.06× lower overhead!)**, `rupti` whole 25.41 µs (13.43 µs pipelined vs CUPTI 14.36 µs) | **Pass (`rc=0`)**: **244.0 MB** DMA, 7.62M packets, **23,383,861 decoded warp PC samples** | **Pass (`rc=0`)**: all 5 live counters non-zero (`sm`, `tensor`, `l2`, `dram`, `elapsed`) |
| **NVIDIA GB10** (`sm_121`, GB20B, `aarch64`, 4 KiB) | `580.173.02` / CUDA `13.0` | Pass (`cu12` & `cu13`, 40/40 graphs) | Verified (`cu12` & `cu13`) | 48/48 SMs + GPC routers programmed (`rc=0`), 1.17 MB PMA DMA active (standalone `PM_TRIGGER` channel unsupported on unified-memory SoC FIFO) | **Pass (`rc=0`)**: all 5 live counters non-zero (`sm`, `tensor`, `l2`, `dram`, `elapsed`) |
| **NVIDIA Tesla P40** (`sm_61`, GP102, `x86_64`, 4 KiB) | `580.178.04` / CUDA `12.6` & `13.3` | Pass (`cu12` & `cu13`, 40/40 graphs) | Base 16.89 µs; `rupti` whole **21.14 µs** (12.90 µs pipelined); `rupti` PTX 42.16 µs (3,200/3,200 records on `.target sm_60`) | Clean `-ENOTSUP` (`-95`) on pre-Ampere topology | Clean `-ENOTSUP` (`-95`) on pre-Ampere topology |

See [docs/results.md](docs/results.md) for full methodology, per-round numbers, microbenchmarks, and driver boundary notes.

---

## Formal Verification & Trusted Computing Base

All verified modules in `src/*.rs` (`#![no_std]`, `#![forbid(unsafe_code)]` on each verified module) are extracted to Lean 4 via Charon/Aeneas and verified by `verification/check.sh` on every CI run:

- **Proof coverage**: **1,710 theorems** across **21,384 audited declarations**, directly covering **495/495** extracted production functions (**693/693** including generated loops) in Layer 1 (Aeneas/Hax), plus **2,286** Charon ULLBC MIR CFG bodies across all **43/43** Rust files (`src/*.rs` and `cupti/src/*.rs`, 0 unmodeled Rust files) with **944** kernel-checked `Requires` call-ordering theorems across all 26 OS/FFI/ioctl/DMA/CUPTI boundary files (`src/{common,rm,lib,graph_ffi,profiler,counters}.rs`, `cupti/src/{lib,timing,cbid_names,scopes,metadata,activities,nvtx,profiler,qmd,dyn_graph,ptx_graph,graphs,etbl,state,buffers,registries,symbols,loader,dispatch,api}.rs`) and `src/atomic.rs` in Layer 2 (`cupti/src/shim.c` holds only 215 lines of ABI layout assertions, 66-byte `initial-exec` TLS, generated wrapper includes, `.symver dlsym`, and `syscall(SYS_write)`).
- **Zero proof holes**: CI rejects `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, and `bv_decide`, and verifies that every top-level theorem depends solely on `[propext, Classical.choice, Quot.sound]`.
- **Properties proved**: universal non-destruction across arbitrary finite traces (`NonDestruction.universal_non_destruction`), concurrent MPMC ring ticket/slot disjointness & wait-free publication, 128-bit affine PTIMER calibration bounds, OpenRM register/batch & Blackwell SKU address-range soundness (`Gb202`, `Gb100`, `Gb20b`), PMA ring wrap/overflow spans, Blackwell 8/9-byte PC packet reassembly & Space-Saving error bounds, graph stamp slot/generation bounds, fork/signal reentry safety, and loader recursion safety.
- **Source budget (`tests/budget.sh`)**: **29,683** production SLOC total — **8,446** verified core SLOC (28.45%) and **21,237** native TCB SLOC (FFI/C-ABI boundary 1,612, CUPTI layer 19,319, headers 199, atomic adapter 107; 1,744 Rust FFI/CUPTI `unsafe` blocks, 0 `transmute`, max CC=20, `PT_TLS`=66 bytes, `.data`=22,528 bytes).
- **Negative & ABI hardening**: **371/371** C ABI & DMA negative cases + **133/133** CUPTI 12/13 negative cases (including 128-signal reentry storms and `fork()` safety), 48 pinned `librupti.so` C exports, and 51 pinned versioned `libcupti.so.{12,13}` exports validated on native `x86_64` and QEMU `aarch64`.

See [docs/verification.md](docs/verification.md) for the exact theorem index and trust boundaries.

---

## Architecture & Build

| Component | Path | Purpose |
| --- | --- | --- |
| Verified modules + C11 ABI (`rupti`) | `src/`, `include/rupti.h` | `#![no_std]` verified state machines and FFI orchestration extracted to Lean 4; thin C ABI/OpenRM boundary builds `librupti.so` / `librupti.a` (48 C exports) |
| CUPTI 12 & 13 drop-in shims | `cupti/` | `libcupti.so.12` / `libcupti.so.13` (51 versioned exports) + HBM PTX `%globaltimer` graph stamps |
| Formal proofs | `verification/` | Lean 4.36 + dual-layer Aeneas + Charon CFG & 1,710 theorems (`./verification/check.sh`) |
| Standalone probes & benchmarks | `benchmarks/` | `openrm_probe.c`, `pytorch_profiler.py`, `qwen_decode.py`, `soak_multistream.py` |

### Building & testing from source

```sh
# Full native test suite (format, ABI provenance, 371/371 negative tests, openrm_probe)
./tests/run.sh native

# Full CUPTI 12 & 13 shim suite (symbol versions, Kineto mock, PTX stamps, 133/133 negative tests)
./tests/cupti.sh native

# Cross-architecture AArch64 build & QEMU verification
./tests/run.sh aarch64 && ./tests/cupti.sh aarch64

# CMake collector install & examples
cmake -S . -B target/cmake -DRUPTI_EXAMPLES=ON \
  -DCMAKE_INSTALL_PREFIX="$HOME/.local" -DCMAKE_INSTALL_LIBDIR=lib
cmake --build target/cmake && ctest --test-dir target/cmake --output-on-failure

# Offline crate & Linux SDK tarball packaging check
./tests/package.sh
```

### Documentation

- [CUPTI drop-in compatibility & graph timing guide](cupti/README.md)
- [Hardware benchmarks & 4-GPU validation](docs/results.md)
- [Formal verification scope & trust boundaries](docs/verification.md)
- [Architecture & ownership](docs/architecture.md)
- [Shared memory & GOT integration](docs/bpftime-integration.md)

Licensed under [MIT](LICENSE).
