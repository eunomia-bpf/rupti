#!/usr/bin/env python3
"""Real-GPU LLM decode benchmark (StaticCache + CUDA Graph) for torch.profiler vs rupti."""
import argparse
import json
import resource
import statistics
import time
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer, StaticCache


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
    kernels = [e for e in events if e.get("cat") == "kernel"]
    runtime_api = [e for e in events if e.get("cat") in ("cuda_runtime", "cuda_driver")]
    pos_dur = [e for e in kernels if (e.get("dur") or 0) > 0]
    corr_k = {e.get("args", {}).get("correlation") for e in kernels if e.get("args", {}).get("correlation") is not None}
    corr_r = {e.get("args", {}).get("correlation") for e in runtime_api if e.get("args", {}).get("correlation") is not None}
    ext_k = {e.get("args", {}).get("External id") for e in kernels if e.get("args", {}).get("External id") is not None}
    return {
        "total_events": len(events),
        "kernel_events": len(kernels),
        "kernel_pos_dur": len(pos_dur),
        "total_gpu_kernel_us": round(sum(float(e.get("dur") or 0) for e in kernels), 1),
        "runtime_api_events": len(runtime_api),
        "correlated_kernels": len(corr_k & corr_r),
        "external_id_kernels": len(ext_k),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("--mode", choices=["baseline", "profiler"], required=True)
    ap.add_argument("--model", default="Qwen/Qwen2.5-0.5B-Instruct")
    ap.add_argument("--gen-tokens", type=int, default=64)
    ap.add_argument("--iters", type=int, default=5)
    ap.add_argument("--cudagraph", action="store_true")
    ap.add_argument("--trace-out", default="")
    args = ap.parse_args()

    device = torch.device("cuda:0")
    tok = AutoTokenizer.from_pretrained(args.model)
    model = AutoModelForCausalLM.from_pretrained(args.model, dtype=torch.bfloat16).to(device).eval()

    prompt = "Explain how NVIDIA GPU warp schedulers hide global memory latency in modern transformer inference."
    inputs = tok(prompt, return_tensors="pt").to(device)
    prompt_len = inputs["input_ids"].shape[1]
    max_cache = prompt_len + args.gen_tokens + 8

    with torch.no_grad():
        _ = model.generate(**inputs, max_new_tokens=16, do_sample=False)
    torch.cuda.synchronize()

    def run_decode_once():
        with torch.no_grad():
            cache = StaticCache(config=model.config, max_batch_size=1, max_cache_len=max_cache, device=device, dtype=torch.bfloat16)
            cache_pos = torch.arange(prompt_len, device=device)
            out = model(input_ids=inputs["input_ids"], past_key_values=cache, cache_position=cache_pos, use_cache=True)
            next_tok = out.logits[:, -1:, :].argmax(dim=-1)
            pos = torch.tensor([prompt_len], device=device, dtype=torch.long)

            if args.cudagraph:
                static_tok = next_tok.clone()
                static_pos = pos.clone()
                s = torch.cuda.Stream()
                s.wait_stream(torch.cuda.current_stream())
                with torch.cuda.stream(s):
                    for _ in range(2):
                        _ = model(input_ids=static_tok, past_key_values=cache, cache_position=static_pos, use_cache=True)
                torch.cuda.current_stream().wait_stream(s)
                g = torch.cuda.CUDAGraph()
                with torch.cuda.graph(g):
                    static_out = model(input_ids=static_tok, past_key_values=cache, cache_position=static_pos, use_cache=True)
                    static_next = static_out.logits[:, -1:, :].argmax(dim=-1)
                torch.cuda.synchronize()
                t0 = time.perf_counter()
                for step in range(args.gen_tokens):
                    static_pos.fill_(prompt_len + step)
                    g.replay()
                    static_tok.copy_(static_next)
                torch.cuda.synchronize()
                return time.perf_counter() - t0

            torch.cuda.synchronize()
            t0 = time.perf_counter()
            for step in range(args.gen_tokens):
                pos.fill_(prompt_len + step)
                out = model(input_ids=next_tok, past_key_values=cache, cache_position=pos, use_cache=True)
                next_tok = out.logits[:, -1:, :].argmax(dim=-1)
            torch.cuda.synchronize()
            return time.perf_counter() - t0

    dts = []
    trace_info = None
    if args.mode == "baseline":
        for _ in range(args.iters):
            dts.append(run_decode_once())
    else:
        acts = [torch.profiler.ProfilerActivity.CPU, torch.profiler.ProfilerActivity.CUDA]
        with torch.profiler.profile(activities=acts) as prof:
            for _ in range(args.iters):
                dts.append(run_decode_once())
        if args.trace_out:
            prof.export_chrome_trace(args.trace_out)
            trace_info = inspect_trace(args.trace_out)

    tps = [args.gen_tokens / d for d in dts]
    mapped = []
    with open("/proc/self/maps", "r", encoding="utf-8") as f:
        for line in f:
            if "cupti" in line or "rupti" in line:
                p = line.strip().split()[-1]
                if p not in mapped:
                    mapped.append(p)

    print(json.dumps({
        "tag": args.tag,
        "mode": args.mode,
        "cudagraph": args.cudagraph,
        "model": args.model,
        "gen_tokens": args.gen_tokens,
        "median_ms": round(statistics.median(dts) * 1000.0, 3),
        "median_tok_s": round(statistics.median(tps), 2),
        "peak_rss_kib": peak_rss_kib(),
        "mapped_libs": mapped,
        "trace": trace_info,
    }, indent=2))


if __name__ == "__main__":
    main()
