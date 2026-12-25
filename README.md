# rupti

[![CI](https://github.com/eunomia-bpf/rupti/actions/workflows/ci.yml/badge.svg)](https://github.com/eunomia-bpf/rupti/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Rust: no_std](https://img.shields.io/badge/rust-no__std-orange.svg)](src/core)
[![Lean 4: 1,710 theorems](https://img.shields.io/badge/Lean%204-1%2C710%20theorems%20%7C%200%20sorry-brightgreen.svg)](docs/verification.md)

**Formally verified, ultra-low-overhead Linux GPU profiler and drop-in CUPTI replacement â€” `no_std` Rust with a 215-line C11 ABI shim and zero C++ runtime dependencies.**

`rupti` replaces `libcupti.so.12` / `libcupti.so.13` via `LD_PRELOAD` (or late `dlopen`) for PyTorch (`torch.profiler` / Kineto) and native CUDA applications, and ships a standalone OpenRM collector (`librupti.so` / `rupti` crate) for out-of-process clock calibration, FECS context-switch tracing, live Blackwell warp PC sampling, and hardware PMM counters.

- **2.2Ã—â€“28Ã— lower profiling overhead than NVIDIA CUPTI (zero env vars)**: hardware export-table pushbuffer timestamp rings and a clean-room multi-architecture QMD graph trampoline cut overhead **2.23Ã—** on dense eager launches (**+18.9%** vs **+42.2%**, **0.0%** post-stop vs **+32.4%**), **2.3Ã—â€“2.5Ã—** on CUDA-only eager training (**+10.4%** vs **+26.4%**), and **2.3Ã—** on 8-node CUDA Graphs (**+9.8%** vs **+22.7%** default per-node QMD; **+4.2%** with PTX HBM stamps) with exact kernel, memcpy, memset, runtime, and synchronization parity; whole-replay timing on a 143-node Transformer graph adds **+0.10%** vs **+2.43%**, and Qwen2.5-0.5B BF16 graph decode cuts throughput loss **28Ã—** (**âˆ’0.24%** vs **âˆ’6.75%**).
- **All-architecture GPU & OpenRM hardware telemetry (`sm_61`â€“`sm_121`)**: per-node QMD graph timing across Volta through Blackwell (`sm_70`â€“`sm_121`, up to 4,096 nodes, including pre-captured and multi-stream graphs), dynamic PTX `%globaltimer` shadow stamps back to Pascal (`sm_61`), and OpenRM PMM/PC sampling verified live on **RTX 5090 (`sm_120`)**, **GB300 (`sm_103`, AArch64 64 KiB pages)**, **GB10 (`sm_121`)**, and **Tesla P40 (`sm_61`)**.
- **Dual-layer Lean 4 formal verification**: **1,710 theorems** across **21,384 audited declarations** covering **495/495** extracted safe-Rust functions (**693/693** with loops) in Layer 1, plus **2,286** Charon MIR CFG bodies across all **43/43** Rust source files and **944** kernel-checked `Requires` call-ordering theorems in Layer 2 â€” **0** proof holes and only `[propext, Classical.choice, Quot.sound]`.
- **Minimal native footprint**: `librupti.so`, `librupti_cupti.so`, and `librupti_cupti.so.12` link only against `libc.so.6` and the ELF loader (`<= GLIBC_2.34`) on Linux `x86_64` and `aarch64`, with `PT_TLS = 66 B`, `.data = 22,528 B`, `0` `transmute`, and `0` reachable panics.

---

## Quickstart

### 1. Drop-in PyTorch / CUDA Profiler (`LD_PRELOAD`)

Build the CUDA 12 & 13 drop-in libraries (Rust 1.98.1 + GNU C compiler) or unpack a prebuilt `rupti-*-unknown-linux-gnu.tar.gz` release archive:

```sh
./cupti/build.sh

# CUDA 13 (e.g. PyTorch 2.13+cu130) â€” zero code changes, per-node QMD graph timing by default
LD_PRELOAD="$PWD/target/release/libcupti.so.13" python3 train.py

# CUDA 12
LD_PRELOAD="$PWD/target/release/libcupti.so.12" python3 train.py

# Optional: per-node PTX %globaltimer HBM shadow stamps for small graphs (<= 32 nodes)
RUPTI_GRAPH_NODE_BUDGET=32 LD_PRELOAD="$PWD/target/release/libcupti.so.13" python3 train.py

# Optional: single whole-replay interval per CUDA Graph launch
RUPTI_GRAPH_TIMING=whole LD_PRELOAD="$PWD/target/release/libcupti.so.13" python3 train.py
```

Existing `torch.profiler.profile(...)` and CUPTI clients work unmodified. By default, CUDA Graphs use per-node QMD hardware timestamping on `sm_70`â€“`sm_121` (falling back cleanly to PTX shadow stamps on `sm_61` / future architectures); `RUPTI_GRAPH_NODE_BUDGET=N` selects PTX HBM shadow stamps for graphs up to `N` kernel nodes, and `RUPTI_GRAPH_TIMING=whole` emits a single correlated interval per replay. See [cupti/README.md](cupti/README.md) for all 51 exported symbols and tuning controls.

### 2. Rust Crate & C11 Collector (`rupti`)

```sh
cargo add rupti
```

- **Default (`#![no_std]`)**: pure `#![forbid(unsafe_code)]` verified modules under `src/core/` (MPMC record ring, 128-bit affine PTIMER calibration, OpenRM register/batch validator, PMA ring & Blackwell PC packet decoder, Space-Saving hot-PC tracker, FECS context-switch tracker, timeline & graph planners, and CUPTI helpers).
- **C11 ABI (`--no-default-features --features c-abi`)**: builds `librupti.so` / `librupti.a` exporting all 48 functions declared in [include/rupti.h](include/rupti.h) via `cargo rustc --release --no-default-features --features c-abi --crate-type staticlib,cdylib`.

### 3. Direct OpenRM Hardware Sampling (`openrm_probe`)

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
| **Dense Eager (25,800 kernels + 400 memcpy)** | 3.983 ms | 5.664 ms (+42.2%; post-stop 5.272 ms, +32.4%) | **4.755 ms / 4.736 ms** (+18.9%â€“+19.4%; post-stop **3.960 ms**, 0%) | **2.23Ã— lower overhead**, 0% post-stop; exact 25,800 k / 400 mc / 26,626 rt |
| **Eager Training 1A (CPU+CUDA, 4L, 30 steps)** | 9.368 ms | 17.798 ms (+90.0%) | **15.330 ms / 12.378 ms** (+32.1%â€“+63.6%) | **1.41Ã—â€“2.80Ã— lower overhead**; exact 11,850 k / 540 mc / 930 ms / 13,921 rt |
| **Eager Training 1B (CUDA-only, 4L, 30 steps)** | 4.720 ms | 5.967 ms (+26.4%) | **5.265 ms / 5.209 ms** (+10.4%â€“+11.5%) | **2.29Ã—â€“2.55Ã— lower overhead**; exact 8,310 k / 360 mc / 360 ms / 9,451 rt |
| **8-Node Small CUDA Graph (per-node QMD)** | 37.9 Âµs | 46.5 Âµs (+22.7%), 400 kernels | **41.6 Âµs / 41.7 Âµs** (+9.8%â€“+10.0%), 400/400 kernels | **2.26Ã—â€“2.32Ã— lower overhead**; exact 400 k / 151 rt (0.14% GPU sum match) |
| **143-Node Large CUDA Graph (per-node QMD)** | 1.7383 ms | 1.7924 ms (+3.11%), 5,240 kernels, 480 memsets | **1.7764 ms** (+2.19%), 5,240/5,240 kernels, 480/480 memsets | **1.42Ã— lower overhead** (`16.0 Âµs` faster); exact 5,240 k / 480 ms / 664 rt + resource attrs |
| **395-Node Multi-Stream Training Graph (in-profile / pre-captured)** | 3.1250 ms | 3.2583 ms / 3.2546 ms (+4.27% / +4.15%) | **3.2193 ms / 3.2191 ms** (+3.02% / +3.01%) | **1.38Ã—â€“1.41Ã— lower overhead** (`35.5â€“39.0 Âµs` faster); exact parity on both modes |

#### Optional PTX HBM, Whole-Replay & Multi-Stream Soak Modes (RTX 5090, `sm_120`)

| Workload | Baseline | NVIDIA CUPTI (`libcupti.so.13`) | `rupti` (`LD_PRELOAD`) | Comparison |
| --- | ---: | ---: | ---: | --- |
| **8-Node Small CUDA Graph (per-node PTX HBM)** | 38.0 Âµs | 46.2 Âµs (+21.6%), 400 kernels, 1,606 Âµs GPU | **39.6 Âµs (+4.2%)**, 400/400 kernels, 1,624 Âµs GPU | **5.1Ã— lower latency overhead**, identical per-node granularity (1.1% GPU time match) |
| **8-Node Small CUDA Graph (whole-replay)** | 38.0 Âµs | 46.2 Âµs (+21.6%), +20.6 MiB RSS | **41.0 Âµs (+7.9%)**, +2.6 MiB RSS | **2.7Ã— lower latency overhead**, 8Ã— less added RSS |
| **143-Node Transformer Graph (whole-replay)** | 1.7548 ms | 1.7975 ms (+2.43%), +60.0 MiB RSS | **1.7566 ms (+0.10%)**, +9.0 MiB RSS | **23.7Ã— lower latency overhead**, 6.7Ã— less added RSS |
| **Qwen2.5-0.5B BF16 CUDA Graph Decode** (64 tok Ã— 5) | 435.84 tok/s | 406.43 tok/s (âˆ’6.75%), +2.58 GiB RSS | **434.78 tok/s (âˆ’0.24%)**, +0.39 GiB RSS | **28Ã— lower throughput loss**, 6.6Ã— less added RSS |
| **3-Stream Compute + 60 Start/Stop Cycles** | 1.0388 ms | 2.8660 ms (+175.9%), +26.7 MiB drift, +5 FDs | **1.5298 ms (+47.3%)**, +0.88 MiB drift, **0 FDs** | **3.7Ã— lower latency overhead**, **30Ã— less RSS drift**, zero FD leak |

> **Export-table parity**: With `cuGetExportTable` hooks active (both late `dlopen` drop-in and `LD_PRELOAD`), `rupti` captures 100% of private-table launches including `libcublasLt.so` GEMMs and populates full kernel resource/occupancy attributes (`registersPerThread`, `sharedMemoryConfig`, `cacheConfig`, `staticSharedMemory`, `sharedMemoryExecuted`, `shmemLimitConfig`, `localMemoryPerThread`, `localMemoryTotal`, `clusterX/Y/Z`, `maxPotentialClusterSize`, `maxActiveClusters`) and official chip names (`cuptiDeviceGetChipName`, e.g. `GB202`).

### Four-GPU Multi-Architecture Hardware Matrix (`x86_64` & `aarch64`, 4 KiB & 64 KiB pages)

| GPU & Architecture | Driver / CUDA | CUPTI 12 & 13 | 8-Kernel Native CUDA Graph (600 replays) | Live OpenRM Warp PC Sampling (`--cuda-pc-stream`) | Zero-Arg OpenRM PMM Counters (`--pm-counters`) |
| --- | --- | --- | --- | --- | --- |
| **NVIDIA GeForce RTX 5090** (`sm_120`, GB202, `x86_64`, 4 KiB) | `610.57.04` / CUDA `13.0` | Pass (`cu12` & `cu13`, 40/40 graphs) | **39.6 Âµs (+4.2%) PTX** vs CUPTI 46.2 Âµs (+21.6%) | **Pass (`rc=0`)**: **392.5 MB** DMA, 12.27M pkts, **37.9M decoded warp PCs** | **Pass (`rc=0`)**: all 5 live counters non-zero (`sm`, `tensor`, `l2`, `dram`, `elapsed`) |
| **NVIDIA GB300** (`sm_103`, GB100/110, `aarch64`, **64 KiB**, unprivileged) | `610.57.04` / CUDA `12.9` & `13.4` | Pass (`cu12` & `cu13`, 40/40 graphs) | Base 17.31 Âµs; CUPTI 26.59 Âµs; **`rupti` PTX 21.82 Âµs (2.06Ã— lower overhead)**, whole 25.41 Âµs (13.43 Âµs pipelined) | **Pass (`rc=0`)**: **244.0 MB** DMA, 7.62M pkts, **23.4M decoded warp PCs** | **Pass (`rc=0`)**: all 5 live counters non-zero (`sm`, `tensor`, `l2`, `dram`, `elapsed`) |
| **NVIDIA GB10** (`sm_121`, GB20B, `aarch64`, 4 KiB) | `580.173.02` / CUDA `13.0` | Pass (`cu12` & `cu13`, 40/40 graphs) | Verified (`cu12` & `cu13`) | 48/48 SMs + GPC routers programmed (`rc=0`), 1.17 MB PMA DMA active (standalone `PM_TRIGGER` channel unsupported on SoC FIFO) | **Pass (`rc=0`)**: all 5 live counters non-zero (`sm`, `tensor`, `l2`, `dram`, `elapsed`) |
| **NVIDIA Tesla P40** (`sm_61`, GP102, `x86_64`, 4 KiB) | `580.178.04` / CUDA `12.6` & `13.3` | Pass (`cu12` & `cu13`, 40/40 graphs) | Base 16.89 Âµs; `rupti` whole **21.14 Âµs** (12.90 Âµs pipelined); `rupti` PTX 42.16 Âµs (3,200/3,200 records on `.target sm_60`) | Clean `-ENOTSUP` (`-95`) on pre-Ampere | Clean `-ENOTSUP` (`-95`) on pre-Ampere |

See [docs/results.md](docs/results.md) for methodology, per-round distributions, microbenchmarks, and driver boundary notes.

---

## Formal Verification & Trusted Computing Base

Every production Rust source file in the workspace is modeled and verified in Lean 4 on every CI run (`./verification/check.sh`):

| Layer | Scope | Coverage & Method |
| --- | --- | --- |
| **Layer 1: Executable Value Semantics** | `src/core/` (16 `#![forbid(unsafe_code)]` modules) | Charon + Hax/Aeneas extraction into Lean 4: **495/495** production functions (**693/693** with generated loops), **1,710 theorems** across **21,384 audited declarations** |
| **Layer 2: Full-Crate MIR CFG Dominance** | All **43/43** `.rs` files (`src/` + `cupti/src/`, 0 unmodeled) | `verification/flow.py` extracts **2,286** Charon ULLBC MIR bodies; [RuntimeOrder.lean](verification/Rupti/RuntimeOrder.lean) proves **944** kernel-checked `Requires` call-ordering theorems across all OS/FFI/ioctl/DMA/CUPTI boundaries |
| **Native C / ABI Glue** | `cupti/c/shim.c` (215 lines) + `src/ffi/atomic.rs` (107 SLOC) | `_Static_assert` ABI checks, 66 B `initial-exec` TLS, generated wrapper includes, `.symver dlsym`, `syscall(SYS_write)`; audited via `tests/abi/check_abi_provenance.py` & `tests/abi/check_cupti_layout.py` |

- **Zero proof holes**: CI rejects `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, and `bv_decide`, and checks that every top-level theorem depends solely on `[propext, Classical.choice, Quot.sound]`.
- **Properties proved**: universal non-destruction across arbitrary finite traces (`NonDestruction.universal_non_destruction`), concurrent MPMC ring ticket/slot disjointness & wait-free publication, 128-bit affine PTIMER calibration bounds, OpenRM register/batch & Blackwell SKU address-range soundness (`Gb202`, `Gb100`, `Gb20b`), PMA ring wrap/overflow spans, Blackwell 8/9-byte PC packet reassembly & Space-Saving error bounds, graph stamp slot/generation bounds, fork/signal reentry safety, and loader recursion safety.
- **Source budget (`tests/budget.sh`)**: **29,726** production SLOC total â€” **8,446** verified core SLOC (`28.41%`) and **21,280** native TCB SLOC (FFI 1,634, CUPTI 19,340, headers 199, atomic adapter 107; `1,744` Rust FFI/CUPTI `unsafe` blocks, `0` `transmute`, `max CC = 20`, `PT_TLS = 66 B`, `.data = 22,528 B`).
- **Negative & ABI hardening**: **371/371** C ABI & DMA negative cases + **133/133** CUPTI 12 & 13 negative cases (including 128-signal reentry storms and `fork()` safety), 48 pinned `librupti.so` exports, and 51 pinned versioned `libcupti.so.{12,13}` exports validated on native `x86_64` and QEMU `aarch64`.

See [docs/verification.md](docs/verification.md) for the theorem index and trust boundaries.

---

## Repository Layout & Build

```text
rupti/
â”œâ”€â”€ src/
â”‚   â”œâ”€â”€ lib.rs                 # Crate root & C11 ABI exports (48 symbols)
â”‚   â”œâ”€â”€ core/                  # 16 #![forbid(unsafe_code)] Lean-extracted state machines
â”‚   â””â”€â”€ ffi/                   # Thin OS/ioctl/DMA/atomic boundary (6 files)
â”œâ”€â”€ cupti/
â”‚   â”œâ”€â”€ c/                     # 215-line C11 ABI/TLS shim (shim.c) & API table (apis)
â”‚   â””â”€â”€ src/
â”‚       â”œâ”€â”€ lib.rs             # CUPTI crate root & record encoders
â”‚       â”œâ”€â”€ runtime/           # Export-table, TLS, buffers, dispatch, loader, symbols, timing
â”‚       â”œâ”€â”€ graph/             # QMD, dynamic PTX shadow-marker, PTX bank & graph lifecycle
â”‚       â””â”€â”€ domains/           # Activities, CBIDs, metadata, NVTX, profiler, scopes
â”œâ”€â”€ include/rupti.h            # Public C11 collector header
â”œâ”€â”€ verification/              # Lean 4.36 dual-layer proofs (./verification/check.sh)
â”œâ”€â”€ tests/
â”‚   â”œâ”€â”€ run.sh, cupti.sh, budget.sh, package.sh, examples.sh
â”‚   â”œâ”€â”€ abi/                   # Pinned OpenRM/CUDA header & ELF provenance checks
â”‚   â”œâ”€â”€ c/                     # C ABI, OpenRM, DMA, SHM & negative security suites
â”‚   â”œâ”€â”€ cupti/                 # CUPTI 12/13 mock, QMD, PTX & Kineto integration suites
â”‚   â””â”€â”€ rust/                  # Property, concurrency, hardware & PM unit tests
â”œâ”€â”€ benchmarks/
â”‚   â”œâ”€â”€ build_probe.sh, run_gpu.sh
â”‚   â”œâ”€â”€ probe/                 # Standalone OpenRM PC & PMM hardware probe (C11)
â”‚   â””â”€â”€ pytorch/               # PyTorch profiler, Qwen decode & multistream soak suites
â”œâ”€â”€ examples/                  # Shared-memory reader & Chrome trace exporter (C11)
â”œâ”€â”€ fuzz/                      # Activity & DMA fuzz targets + CI smoke runner
â”œâ”€â”€ packaging/                 # Linux x86_64 / aarch64 SDK tarball packager
â””â”€â”€ docs/                      # Architecture, verification, benchmarks & integration guides
```

### Building & testing from source

```sh
# Core native suite (formatting, ABI provenance, 371/371 negative tests, openrm_probe)
./tests/run.sh native

# CUPTI 12 & 13 shim suite (symbol versions, Kineto mock, QMD/PTX stamps, 133/133 negative tests)
./tests/cupti.sh native

# Cross-architecture AArch64 build & QEMU verification
./tests/run.sh aarch64 && ./tests/cupti.sh aarch64

# Full dual-layer Lean 4 extraction & proof check (0 sorry, 43/43 Rust files)
./verification/check.sh

# Source SLOC, unsafe & cyclomatic complexity budget gate
./tests/budget.sh

# CMake collector install & examples
cmake -S . -B target/cmake -DRUPTI_EXAMPLES=ON   -DCMAKE_INSTALL_PREFIX="$HOME/.local" -DCMAKE_INSTALL_LIBDIR=lib
cmake --build target/cmake && ctest --test-dir target/cmake --output-on-failure

# Offline crate & Linux SDK tarball packaging check
./tests/package.sh
```

---

## Documentation

- [CUPTI drop-in compatibility & graph timing guide](cupti/README.md)
- [Hardware benchmarks & 4-GPU validation](docs/results.md)
- [Formal verification scope & trust boundaries](docs/verification.md)
- [Architecture & ownership](docs/architecture.md)
- [Shared memory & GOT integration](docs/bpftime-integration.md)
- [Reproducibility guide](docs/reproducibility.md) & [Releasing](docs/releasing.md)

Licensed under [MIT](LICENSE).
