#!/bin/sh
set -eu
cd "$(dirname "$0")/.."

CUPTI_LIB="${CUPTI_LIB:-$PWD/target/release/libcupti.so.13}"
TRACE_DIR="${TRACE_DIR:-/tmp/rupti-gpu-bench}"
OPENRM_SECS="${OPENRM_SECS:-4}"
MODEL="${MODEL:-Qwen/Qwen2.5-0.5B-Instruct}"

mkdir -p "$TRACE_DIR"
cargo rustc --locked --release -p rupti --no-default-features --features c-abi --crate-type staticlib,cdylib
./cupti/build.sh

benchmarks/build_probe.sh "$TRACE_DIR/openrm_probe"

echo "=== [1] OpenRM hardware probe ==="
"$TRACE_DIR/openrm_probe" "$OPENRM_SECS"

echo "=== [2] PyTorch BF16 Transformer training ==="
python3 benchmarks/pytorch/pytorch_profiler.py --tag train_baseline --mode baseline
LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/pytorch/pytorch_profiler.py --tag train_rupti_idle --mode baseline
python3 benchmarks/pytorch/pytorch_profiler.py --tag train_nvidia_cupti --mode profiler --trace-out "$TRACE_DIR/train_nv.json"
LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/pytorch/pytorch_profiler.py --tag train_rupti_cupti --mode profiler --trace-out "$TRACE_DIR/train_rupti.json"

echo "=== [3] PyTorch small CUDA Graph (default per-node QMD, PTX HBM, and whole-replay) ==="
python3 benchmarks/pytorch/pytorch_profiler.py --tag smallcg_baseline --mode baseline --small-graph --steps 50
python3 benchmarks/pytorch/pytorch_profiler.py --tag smallcg_nvidia_cupti --mode profiler --small-graph --steps 50 --trace-out "$TRACE_DIR/smallcg_nv.json"
LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/pytorch/pytorch_profiler.py --tag smallcg_rupti_qmd --mode profiler --small-graph --steps 50 --trace-out "$TRACE_DIR/smallcg_rupti_qmd.json"
RUPTI_FORCE_PTX_GRAPH=1 RUPTI_GRAPH_NODE_BUDGET=32 LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/pytorch/pytorch_profiler.py --tag smallcg_rupti_ptx --mode profiler --small-graph --steps 50 --trace-out "$TRACE_DIR/smallcg_rupti_ptx.json"
RUPTI_GRAPH_TIMING=whole LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/pytorch/pytorch_profiler.py --tag smallcg_rupti_whole --mode profiler --small-graph --steps 50 --trace-out "$TRACE_DIR/smallcg_rupti_whole.json"

echo "=== [4] PyTorch large CUDA Graph (default per-node QMD and whole-replay) ==="
python3 benchmarks/pytorch/pytorch_profiler.py --tag cg_baseline --mode baseline --cudagraph --warmup 6 --steps 40
python3 benchmarks/pytorch/pytorch_profiler.py --tag cg_nvidia_cupti --mode profiler --cudagraph --warmup 6 --steps 40 --trace-out "$TRACE_DIR/cg_nv.json"
LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/pytorch/pytorch_profiler.py --tag cg_rupti_qmd --mode profiler --cudagraph --warmup 6 --steps 40 --trace-out "$TRACE_DIR/cg_rupti_qmd.json"
RUPTI_GRAPH_TIMING=whole LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/pytorch/pytorch_profiler.py --tag cg_rupti_whole --mode profiler --cudagraph --warmup 6 --steps 40 --trace-out "$TRACE_DIR/cg_rupti_whole.json"

if python3 -c "import transformers" 2>/dev/null; then
  echo "=== [5] LLM StaticCache + CUDA Graph decode ($MODEL) ==="
  python3 benchmarks/pytorch/qwen_decode.py --tag llm_baseline --mode baseline --cudagraph --model "$MODEL"
  LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/pytorch/qwen_decode.py --tag llm_rupti_idle --mode baseline --cudagraph --model "$MODEL"
  python3 benchmarks/pytorch/qwen_decode.py --tag llm_nvidia_cupti --mode profiler --cudagraph --model "$MODEL" --trace-out "$TRACE_DIR/llm_nv.json"
  LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/pytorch/qwen_decode.py --tag llm_rupti_cupti --mode profiler --cudagraph --model "$MODEL" --trace-out "$TRACE_DIR/llm_rupti.json"
fi
