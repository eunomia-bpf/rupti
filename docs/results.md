# Host validation

The Linux test suites use a simulated CUDA driver. Native x86-64 and
QEMU AArch64 runs cover the shared and static C libraries, the diamond
graph, OpenRM permission and reservation failures, DMA decoding, both
CUDA profiles and both late loading and preloading. Each profile supplies
21 versioned CUPTI functions. A separate test links the full static archive.

## Timing

`tests/cupti.sh` builds the libraries and runs a pinned million-call loop
against a no-op runtime. One x86-64 run measured 2.20 ns for a direct call,
2.48 ns with collection disabled and 169.09 ns with API and kernel
activities enabled. External push plus pop took 5.91 ns. The benchmark
reports the idle delta before rounding. Scheduling, frequency and processor
selection affect these means.

## Kineto

`tests/torch_kineto.sh` uses the installed PyTorch profiler and simulated
driver intervals. PyTorch 2.13.0 with CUDA 13.0 exported correlated kernel,
host-to-device copy, fill and 150-node replay records. The simulated
125 microsecond intervals appeared as 125.002 microseconds in one run.

These tests do not establish device timing accuracy, real OpenRM access,
or latency and memory usage relative to NVIDIA CUPTI. See the
[verification scope](verification.md) for the proof boundaries.
