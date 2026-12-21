#!/bin/sh
set -eu
cd "$(dirname "$0")/.."

CUPTI_LIB="${CUPTI_LIB:-$PWD/target/release/libcupti.so.13}"
TRACE_DIR="${TRACE_DIR:-/tmp/rupti-gpu-bench}"
OPENRM_SECS="${OPENRM_SECS:-4}"
MODEL="${MODEL:-Qwen/Qwen2.5-0.5B-Instruct}"

mkdir -p "$TRACE_DIR"
cargo build --locked --release -p rupti-ffi
./cupti/build.sh

cc -std=gnu11 -O2 -Wall -Wextra -Werror -Iinclude benchmarks/openrm_probe.c \
  -Ltarget/release -lrupti -o "$TRACE_DIR/openrm_probe"

echo "=== [1] OpenRM hardware probe ==="
LD_LIBRARY_PATH="$PWD/target/release" "$TRACE_DIR/openrm_probe" "$OPENRM_SECS"

echo "=== [2] PyTorch BF16 Transformer training ==="
python3 benchmarks/pytorch_profiler.py --tag train_baseline --mode baseline
LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/pytorch_profiler.py --tag train_rupti_idle --mode baseline
python3 benchmarks/pytorch_profiler.py --tag train_nvidia_cupti --mode profiler --trace-out "$TRACE_DIR/train_nv.json"
LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/pytorch_profiler.py --tag train_rupti_cupti --mode profiler --trace-out "$TRACE_DIR/train_rupti.json"

echo "=== [3] PyTorch small CUDA Graph (per-node event splicing) ==="
python3 benchmarks/pytorch_profiler.py --tag smallcg_baseline --mode baseline --small-graph --steps 50
python3 benchmarks/pytorch_profiler.py --tag smallcg_nvidia_cupti --mode profiler --small-graph --steps 50 --trace-out "$TRACE_DIR/smallcg_nv.json"
LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/pytorch_profiler.py --tag smallcg_rupti_cupti --mode profiler --small-graph --steps 50 --trace-out "$TRACE_DIR/smallcg_rupti.json"

echo "=== [4] PyTorch large CUDA Graph (whole-replay bracketing) ==="
python3 benchmarks/pytorch_profiler.py --tag cg_baseline --mode baseline --cudagraph --warmup 6 --steps 40
python3 benchmarks/pytorch_profiler.py --tag cg_nvidia_cupti --mode profiler --cudagraph --warmup 6 --steps 40 --trace-out "$TRACE_DIR/cg_nv.json"
LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/pytorch_profiler.py --tag cg_rupti_cupti --mode profiler --cudagraph --warmup 6 --steps 40 --trace-out "$TRACE_DIR/cg_rupti.json"

if python3 -c "import transformers" 2>/dev/null; then
  echo "=== [5] LLM StaticCache + CUDA Graph decode ($MODEL) ==="
  python3 benchmarks/qwen_decode.py --tag llm_baseline --mode baseline --cudagraph --model "$MODEL"
  LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/qwen_decode.py --tag llm_rupti_idle --mode baseline --cudagraph --model "$MODEL"
  python3 benchmarks/qwen_decode.py --tag llm_nvidia_cupti --mode profiler --cudagraph --model "$MODEL" --trace-out "$TRACE_DIR/llm_nv.json"
  LD_PRELOAD="$CUPTI_LIB" python3 benchmarks/qwen_decode.py --tag llm_rupti_cupti --mode profiler --cudagraph --model "$MODEL" --trace-out "$TRACE_DIR/llm_rupti.json"
fi
