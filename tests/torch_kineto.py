"""Pass simulated CUDA work through the installed PyTorch profiler."""
import ctypes as c
import json
import sys
import time

import torch
from torch.profiler import ProfilerActivity, profile, record_function


class Dim(c.Structure):
    _fields_ = [(axis, c.c_uint) for axis in "xyz"]


cuda = c.CDLL(None)
cuda.cudaLaunchKernel.argtypes = [
    c.c_void_p, Dim, Dim, c.c_void_p, c.c_size_t, c.c_void_p,
]
src = c.create_string_buffer(32)
dst = c.create_string_buffer(32)
with profile(activities=[ProfilerActivity.CPU, ProfilerActivity.CUDA]) as p:
    with record_function("simulation"):
        assert cuda.cudaLaunchKernel(43, Dim(7, 2, 3), Dim(32, 4, 1), None, 16, 9) == 0
        assert cuda.cudaMemcpyAsync(dst, src, c.c_size_t(32), 1, 9) == 0
        assert cuda.cudaMemsetAsync(dst, 42, c.c_size_t(32), 9) == 0
        time.sleep(0.002)  # Keep the simulated device intervals in the trace.

p.export_chrome_trace(sys.argv[1])
with open(sys.argv[1], encoding="utf-8") as trace:
    rows = json.load(trace)["traceEvents"]
runtime = {r["name"]: r["args"]["correlation"]
           for r in rows if r.get("cat") == "cuda_runtime"}
for kind, api in [("kernel", "cudaLaunchKernel"), ("gpu_memcpy", "cudaMemcpyAsync"),
                  ("gpu_memset", "cudaMemsetAsync")]:
    row, = [r for r in rows if r.get("cat") == kind]
    assert row["args"]["correlation"] == runtime[api]
    assert 120 < row["dur"] < 130
    print(torch.__version__, kind, row["name"], row["dur"])
    if kind == "kernel":
        assert row["name"] == "runtime_kernel"
        assert row["args"]["grid"] == [7, 2, 3]
        assert row["args"]["block"] == [32, 4, 1]
assert any(r.get("cat") == "gpu_user_annotation" and r["name"] == "simulation" for r in rows)
