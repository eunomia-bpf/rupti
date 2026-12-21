#!/usr/bin/env python3
"""Time complete CUDA work cycles, including profiler startup and shutdown."""
import argparse
from contextlib import nullcontext
import json
import os
import statistics
import time

import torch


CYCLES = 60
ITERS = 12
STREAMS = 3
SIZE = 1024


def memory_kib(field):
    with open("/proc/self/status", encoding="ascii") as status:
        return next(int(line.split()[1]) for line in status if line.startswith(field + ":"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("baseline", "profiler"), required=True)
    args = parser.parse_args()
    if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
        parser.error("a CUDA device with BF16 support is required")

    a, b = torch.randn(2, SIZE, SIZE, device="cuda", dtype=torch.bfloat16)
    workers = []
    for _ in range(STREAMS):
        host = torch.empty_like(a, device="cpu", pin_memory=True)
        workers.append((torch.cuda.Stream(), torch.empty_like(a), host))
    torch.cuda.synchronize()

    def run_cycle():
        for _ in range(ITERS):
            for stream, out, host in workers:
                with torch.cuda.stream(stream):
                    torch.mm(a, b, out=out)
                    host.copy_(out, non_blocking=True)
        torch.cuda.synchronize()

    run_cycle()  # Initialize stream handles and warm up the GPU before sampling.
    activities = [torch.profiler.ProfilerActivity.CPU, torch.profiler.ProfilerActivity.CUDA]
    times = []
    fd_start = len(os.listdir("/proc/self/fd"))
    for cycle in range(1, CYCLES + 1):
        start = time.perf_counter()
        session = torch.profiler.profile(activities=activities) if args.mode == "profiler" else nullcontext()
        with session:
            run_cycle()
        times.append((time.perf_counter() - start) * 1000)
        if cycle == CYCLES // 2:
            midpoint = memory_kib("VmRSS")

    drift = memory_kib("VmRSS") - midpoint
    peak = memory_kib("VmHWM")
    fd_delta = len(os.listdir("/proc/self/fd")) - fd_start
    print(json.dumps({
        "mode": args.mode, "gpu": torch.cuda.get_device_name(), "torch": torch.__version__,
        "cuda": torch.version.cuda, "streams": STREAMS, "size": SIZE,
        "cycles": CYCLES, "iters": ITERS,
        "median_ms": round(statistics.median(times), 4),
        "mean_ms": round(statistics.mean(times), 4),
        "p95_ms": round(sorted(times)[int(0.95 * CYCLES) - 1], 4),
        "rss_drift_kib": drift, "peak_rss_kib": peak, "fd_delta": fd_delta,
    }, indent=2))


if __name__ == "__main__":
    main()
