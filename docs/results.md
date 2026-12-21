# Validation and hardware benchmarks

Hardware measurements below were collected on commit `669cb74` using
[benchmarks/run_gpu.sh](../benchmarks/run_gpu.sh),
[benchmarks/openrm_probe.c](../benchmarks/openrm_probe.c),
[benchmarks/pytorch_profiler.py](../benchmarks/pytorch_profiler.py) and
[benchmarks/qwen_decode.py](../benchmarks/qwen_decode.py). All shared
objects (`librupti.so`, `librupti_cupti.so`, `librupti_cupti.so.12`)
depend only on `libc.so.6` and the platform ELF loader (`<= GLIBC_2.34`)
with zero C++ runtime dependencies.

## Real-GPU OpenRM hardware validation

Out-of-process collector probes (`librupti.so`) were run directly against
`/dev/nvidiactl` and `/dev/nvidia0` on two Blackwell platforms while live
LLM inference services ran on the same GPUs (zero target restart or
injection):

| Hardware & arch | OpenRM driver | Live workload | Verified OpenRM calls (`librupti.so`) | Live throughput (baseline -> rupti OOP) |
| --- | --- | --- | --- | --- |
| **NVIDIA GeForce RTX 5090** (GB202 `0x1b0/0x2`, `x86_64`) | `610.57.04` | Live NVFP4 LLM serving | `PTIMER` 10-sample calibration (`width 10.1/14.4/20.4 us`, `err = 0 ns`), `rupti_rm_correlation = 0`, `rupti_fecs_open = 0` (`0x90CD` over `0x90ce`), GR topology `11` GPCs (`max_tpc = 8`), `rupti_pm_open(0xB2CC) = 0`, `rupti_pm_start(pc=0, SMPC) = 0` (`va = 0x100000000`), `rupti_pm_credits = 0`, `rupti_pm_update = 0`, `rupti_pm_stop = 0` | `158.71 -> 174.50 tok/s` (no slowdown; within serving variance) |
| **NVIDIA DGX Spark GB10** (`0x1b0/0xb`, `aarch64`) | `580.173.02` | Live 4-way TP SGLang LLM serving | `PTIMER` 10-sample calibration (`width 11.3/12.6/17.7 us`, `err = 0 ns`), `rupti_rm_correlation = 0`, `rupti_fecs_open = 0` (captured **7.17 s** of live active GPU context intervals in 12 s, `0` drops, `0` resets), GR topology `4` GPCs (`max_tpc = 6`), `rupti_pm_open(0xB2CC) = 0`, `rupti_pm_start(pc=0, SMPC) = 0` (`va = 0x100000000`), `rupti_pm_credits = 0`, `rupti_pm_update = 0`, `rupti_pm_stop = 0` | `56.47 -> 56.54 tok/s` (`-0.12%`, zero slowdown) |

Observed driver boundaries on both tested Blackwell OpenRM releases
(`580.173.02` and `610.57.04`, running with `RmProfilingAdminOnly=1` from
a privileged collector): `NVB0CC_CTRL_CMD_PERMISSION_QUERY` (`0xb0cc011d`)
and device-wide `NVB0CC_CTRL_CMD_RESERVE_PM_AREA_PC_SAMPLER` (`0xb0cc010b`)
returned `NV_ERR_NOT_SUPPORTED` (`0x56`). `rupti_pm_start` falls through
cleanly on `0x56` for `SMPC` (`0xb0cc0103`), while live hardware
PC-sampler DMA capture was not exercisable on these drivers; PC-sampler
packet reassembly, 8-byte/9-byte decoding and hot-table aggregation remain
validated via host/QEMU unit tests, Kani and Lean 4 proofs.

## Real-GPU PyTorch Profiler comparison vs NVIDIA CUPTI

Measured on **NVIDIA GeForce RTX 5090** (32 GiB VRAM, OpenRM `610.57.04`,
PyTorch `2.13.0+cu130`, CUDA `13.0`). `rupti` was loaded via
`LD_PRELOAD=libcupti.so.13` (`192 KiB`) with zero PyTorch modifications,
exporting Chrome traces through unmodified `torch.profiler.profile`:

| Workload (RTX 5090, PyTorch `2.13.0+cu130`) | Baseline | `rupti` preloaded idle | Official NVIDIA `libcupti.so.13` (`torch.profiler`) | Drop-in `rupti` `libcupti.so.13` (`torch.profiler`) |
| --- | --- | --- | --- | --- |
| **BF16 Transformer Training + AdamW** (`d=768, 6L, B=8, S=256`, 30 steps) | `10.28 ms` med (`10.14 ms` mean, p95 `10.61 ms`, RSS `1,305 MiB`) | `9.49 ms` med (`+128 KiB` RSS) | `14.04 ms` med (`14.76 ms` mean, p95 `18.22 ms`, RSS `2,118 MiB` / `+814 MiB`, `11,850` kernels) | `14.31 ms` med (`14.54 ms` mean, **p95 `16.01 ms`**, RSS `2,093 MiB` / `+788 MiB`, `9,600/9,600` correlated kernels, `8,850` ext IDs) |
| **Small CUDA Graph Forward** (4-layer BF16 MLP, 8 kernels, 50 replays; per-node event splicing) | `0.0378 ms` med (RSS `981 MiB`) | — | `0.0463 ms` med (`+22.5%`, RSS `1,002 MiB` / `+20.9 MiB`, `400` kernels, `1.60 ms` GPU) | `0.0716 ms` med (`+89.4%`, RSS `986 MiB` / **`+4.7 MiB` = 4.5x less RSS**, `400/400` per-node kernels with exact CUTLASS/ATen names, `50/50` correlated, `2.86 ms` GPU) |
| **Large CUDA Graph Forward** (`143` nodes / `131` kernels, 40 replays; whole-replay bracketing) | `1.7478 ms` med (RSS `1,308 MiB`) | — | `1.7955 ms` med (`+2.73%`, RSS `1,369 MiB` / `+60.3 MiB`, `5,240` events, `68.70 ms` GPU) | **`1.7520 ms` med (`+0.24%` — 11.4x lower overhead)**, RSS `1,318 MiB` / **`+9.4 MiB` (6.4x less RSS)**, `40/40` `<graph:143_nodes,131_kernels>`, `69.81 ms` GPU |
| **`Qwen/Qwen2.5-0.5B-Instruct` BF16 `StaticCache` + CUDA Graph Decode** (64 tok x 5 iters) | `436.79 tok/s` (`146.52 ms`, RSS `1.77 GiB`) | **`436.49 tok/s` (`-0.07%`**, `-628 KiB` RSS) | `406.65 tok/s` (`-6.90%`, `157.38 ms`, RSS **`4.23 GiB` / `+2.46 GiB`**) | **`434.35 tok/s` (`-0.56%` — 12.3x lower overhead)**, `147.35 ms`, RSS **`2.12 GiB` / `+0.35 GiB` (7.0x less RSS)**, `15,420/15,420` correlated GPU kernels |

Measurement notes:

* In eager BF16 training, `rupti` reported `397.2 ms` total GPU kernel time
  versus `232.3 ms` from NVIDIA CUPTI because consecutive kernels on the
  same stream share an end/start CUDA event boundary; the interval therefore
  includes host launch gaps between consecutive submissions
  ([compatibility guide](../cupti/README.md#timing-storage-and-scope)).
* For tiny graphs (`<= 32` nodes, 38 us total), per-node CUDA event splicing
  recovers every individual kernel's name and duration (`400/400`) but pays
  an event-record boundary per kernel (~1.5 us/kernel on RTX 5090), raising
  per-replay latency relative to NVIDIA's pushbuffer timestamping. For
  production-sized graphs (`> 32` nodes, e.g. Transformer/LLM decode),
  whole-replay bracketing costs two events per replay (`+0.24%` on the
  143-node forward graph, `-0.56%` on Qwen2.5-0.5B decode, and `7.0x` lower
  peak profiling RSS delta) while remaining within `1.6%` of NVIDIA's summed
  GPU replay duration (`69.81 ms` vs `68.70 ms`).

## Host and QEMU validation

The CI test suites run without GPU hardware using a simulated CUDA driver.
Native x86-64 and QEMU AArch64 runs cover the shared and static C libraries,
the diamond graph, OpenRM permission and reservation failures, DMA decoding,
both CUDA 12 and CUDA 13 profiles and both late loading and preloading. Each
profile supplies 21 versioned CUPTI functions. A separate test links the
full static archive.

### Microbenchmark timing

`tests/cupti.sh` builds the libraries and runs a pinned million-call loop
against a no-op runtime. One x86-64 run measured 2.20 ns for a direct call,
2.48 ns with collection disabled and 169.09 ns with API and kernel
activities enabled. External push plus pop took 5.91 ns. Scheduling,
frequency and processor selection affect these means.

### Simulated Kineto CI check

`tests/torch_kineto.sh` uses the installed PyTorch profiler and simulated
driver intervals. PyTorch 2.13.0 with CUDA 13.0 exported correlated kernel,
host-to-device copy, fill and 150-node replay records. The simulated
125 microsecond intervals appeared as 125.002 microseconds in one run.

See the [verification scope](verification.md) for formal proof boundaries.
