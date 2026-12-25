#!/usr/bin/env python3
"""Real-GPU PyTorch torch.profiler benchmark comparing baseline, NVIDIA CUPTI, and rupti."""
import argparse
import json
import os
import tempfile
import resource
import statistics
import time
import torch
import torch.nn as nn
import torch.nn.functional as F


class TinyTransformerBlock(nn.Module):
    def __init__(self, d_model: int, n_heads: int):
        super().__init__()
        self.ln1 = nn.LayerNorm(d_model)
        self.attn = nn.MultiheadAttention(d_model, n_heads, batch_first=True)
        self.ln2 = nn.LayerNorm(d_model)
        self.w1 = nn.Linear(d_model, d_model * 4, bias=False)
        self.w2 = nn.Linear(d_model * 4, d_model, bias=False)

    def forward(self, x):
        h = self.ln1(x)
        a, _ = self.attn(h, h, h, need_weights=False)
        x = x + a
        h = self.ln2(x)
        return x + self.w2(F.silu(self.w1(h)))


class TinyLM(nn.Module):
    def __init__(self, vocab: int, d_model: int, n_layers: int, n_heads: int):
        super().__init__()
        self.emb = nn.Embedding(vocab, d_model)
        self.blocks = nn.ModuleList([TinyTransformerBlock(d_model, n_heads) for _ in range(n_layers)])
        self.ln_f = nn.LayerNorm(d_model)
        self.head = nn.Linear(d_model, vocab, bias=False)

    def forward(self, idx):
        x = self.emb(idx)
        for blk in self.blocks:
            x = blk(x)
        return self.head(self.ln_f(x))


def peak_rss_kib() -> int:
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as f:
            for line in f:
                if line.startswith("VmHWM:"):
                    return int(line.split()[1])
    except OSError:
        pass
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss


def inspect_trace(path: str) -> dict:
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(f)
    events = data.get("traceEvents", [])
    gpu_events = [e for e in events if e.get("cat") in ("kernel", "gpu_memcpy", "gpu_memset")]
    kernels = [e for e in events if e.get("cat") == "kernel"]
    runtime_api = [e for e in events if e.get("cat") in ("cuda_runtime", "cuda_driver")]
    cpu_ops = [e for e in events if e.get("cat") == "cpu_op"]
    pos_dur = [e for e in kernels if (e.get("dur") or 0) > 0]
    corr_k = {e.get("args", {}).get("correlation") for e in kernels if e.get("args", {}).get("correlation") is not None}
    corr_r = {e.get("args", {}).get("correlation") for e in runtime_api if e.get("args", {}).get("correlation") is not None}
    ext_k = {e.get("args", {}).get("External id") for e in kernels if e.get("args", {}).get("External id") is not None}
    graphs = [e for e in kernels if e.get("args", {}).get("graph id")]
    nodes = sum(bool(e["args"].get("graph node id")) for e in graphs)
    replay = sum(e["name"].startswith("<graph:") and not e["args"].get("graph node id") for e in graphs)
    ids = {e["args"].get("correlation") for e in graphs}
    sample_names = []
    for e in kernels:
        n = e.get("name", "")
        if n and n not in sample_names:
            sample_names.append(n)
        if len(sample_names) >= 5:
            break
    return {
        "graph_nodes": nodes,
        "whole_replays": replay,
        "graph_records": len(graphs),
        "graph_launches": len(ids & corr_r),
        "graph_timed": sum(float(e.get("dur") or 0) > 0 for e in graphs),
        "total_events": len(events),
        "gpu_events": len(gpu_events),
        "kernel_events": len(kernels),
        "kernel_pos_dur": len(pos_dur),
        "total_gpu_kernel_us": round(sum(float(e.get("dur") or 0) for e in kernels), 1),
        "runtime_api_events": len(runtime_api),
        "cpu_op_events": len(cpu_ops),
        "correlated_kernels": len(corr_k & corr_r),
        "external_id_kernels": len(ext_k),
        "sample_kernel_names": sample_names,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("--mode", choices=["baseline", "profiler"], required=True)
    ap.add_argument("--d-model", type=int, default=768)
    ap.add_argument("--layers", type=int, default=6)
    ap.add_argument("--batch", type=int, default=8)
    ap.add_argument("--seq", type=int, default=256)
    ap.add_argument("--warmup", type=int, default=8)
    ap.add_argument("--steps", type=int, default=30)
    ap.add_argument("--cuda-only", action="store_true", help="Collect CUDA activity without CPU operators")
    ap.add_argument("--cudagraph", action="store_true")
    ap.add_argument("--small-graph", action="store_true")
    ap.add_argument("--trace-out", default="")
    args = ap.parse_args()

    assert torch.cuda.is_available(), "CUDA unavailable"
    device = torch.device("cuda:0")
    torch.manual_seed(42)

    vocab = 4096
    model = TinyLM(vocab, args.d_model, args.layers, max(4, args.d_model // 64)).to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=1e-3)
    x = torch.randint(0, vocab, (args.batch, args.seq), device=device)
    y = torch.randint(0, vocab, (args.batch, args.seq), device=device)
    small_w = [torch.randn(1024, 1024, device=device, dtype=torch.bfloat16) for _ in range(4)]
    small_x = torch.randn(64, 1024, device=device, dtype=torch.bfloat16)

    def small_step(inp):
        h = inp
        for w in small_w:
            h = F.silu(h @ w)
        return h

    def train_step():
        opt.zero_grad(set_to_none=True)
        with torch.amp.autocast("cuda", dtype=torch.bfloat16):
            logits = model(x)
            loss = F.cross_entropy(logits.view(-1, vocab), y.view(-1))
        loss.backward()
        opt.step()
        return loss

    if args.small_graph:
        for _ in range(args.warmup):
            _ = small_step(small_x)
    else:
        for _ in range(args.warmup):
            train_step()
    torch.cuda.synchronize()

    static_x = None
    if args.cudagraph or args.small_graph:
        s = torch.cuda.Stream()
        s.wait_stream(torch.cuda.current_stream())
        with torch.cuda.stream(s):
            for _ in range(3):
                if args.small_graph:
                    _ = small_step(small_x)
                else:
                    with torch.no_grad(), torch.amp.autocast("cuda", dtype=torch.bfloat16):
                        _ = model(x)
        torch.cuda.current_stream().wait_stream(s)
        torch.cuda.synchronize()
        static_x = small_x.clone() if args.small_graph else x.clone()

    times_ms = []
    trace_info = None

    def run_body():
        if args.cudagraph or args.small_graph:
            g = torch.cuda.CUDAGraph()
            with torch.cuda.graph(g):
                if args.small_graph:
                    _ = small_step(static_x)
                else:
                    with torch.no_grad(), torch.amp.autocast("cuda", dtype=torch.bfloat16):
                        _ = model(static_x)
            torch.cuda.synchronize()
            for _ in range(args.steps):
                t0 = time.perf_counter()
                g.replay()
                torch.cuda.synchronize()
                times_ms.append((time.perf_counter() - t0) * 1000.0)
        else:
            for _ in range(args.steps):
                t0 = time.perf_counter()
                train_step()
                torch.cuda.synchronize()
                times_ms.append((time.perf_counter() - t0) * 1000.0)

    if args.mode == "baseline":
        run_body()
    else:
        acts = [torch.profiler.ProfilerActivity.CUDA]
        if not args.cuda_only:
            acts.insert(0, torch.profiler.ProfilerActivity.CPU)
        with torch.profiler.profile(activities=acts, record_shapes=True) as prof:
            run_body()
        if args.trace_out:
            prof.export_chrome_trace(args.trace_out)
            trace_info = inspect_trace(args.trace_out)

        elif args.small_graph or args.cudagraph:
            with tempfile.TemporaryDirectory() as tmp:
                path = os.path.join(tmp, "trace.json")
                prof.export_chrome_trace(path)
                trace_info = inspect_trace(path)

    mapped = []
    with open("/proc/self/maps", "r", encoding="utf-8") as f:
        for line in f:
            if "cupti" in line or "rupti" in line:
                p = line.strip().split()[-1]
                if p not in mapped:
                    mapped.append(p)

    budget = os.getenv("RUPTI_GRAPH_NODE_BUDGET", "0")
    budget = min(int(budget.lstrip("0")[:3] or 0), 32) if budget.isascii() and budget.isdecimal() else 0
    mode = None
    if trace_info and (args.small_graph or args.cudagraph):
        mode = "per-node" if trace_info["graph_nodes"] else "whole-replay" if trace_info["whole_replays"] else "unknown"
        if "rupti" in args.tag or any("librupti_cupti" in p for p in mapped) or trace_info["whole_replays"]:
            assert trace_info["graph_launches"] == args.steps, trace_info
            if mode == "per-node":
                assert trace_info["graph_records"] == trace_info["graph_timed"] == trace_info["graph_nodes"], trace_info
                if args.small_graph:
                    assert trace_info["graph_nodes"] == args.steps * 8, trace_info
            else:
                count = args.steps
                assert trace_info["graph_records"] == trace_info["graph_timed"] == count, trace_info
                assert trace_info["whole_replays"] == count, trace_info

    print(json.dumps({
        "graph_mode": mode,
        "rupti_graph_node_budget": budget,
        "rupti_graph_banks": os.getenv("RUPTI_GRAPH_BANKS", "1"),
        "tag": args.tag,
        "mode": args.mode,
        "cuda_only": args.cuda_only,
        "cudagraph": args.cudagraph,
        "small_graph": args.small_graph,
        "gpu": torch.cuda.get_device_name(0),
        "torch": torch.__version__,
        "cuda": torch.version.cuda,
        "steps": args.steps,
        "median_ms": round(statistics.median(times_ms), 4),
        "mean_ms": round(statistics.mean(times_ms), 4),
        "p95_ms": round(sorted(times_ms)[int(0.95 * len(times_ms)) - 1], 4),
        "peak_rss_kib": peak_rss_kib(),
        "mapped_libs": mapped,
        "trace": trace_info,
    }, indent=2))


if __name__ == "__main__":
    main()
