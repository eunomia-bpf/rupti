#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
: "${CUDA_INCLUDE_DIR:?Set CUDA_INCLUDE_DIR to the CUDA 13.0 include directory}"
: "${TRACE_OUTPUT:?Set TRACE_OUTPUT to the output trace path}"
out=$PWD/target/release
dir=$out/cupti-tests
mkdir -p "$dir"
cc -O2 -Iinclude -I"$CUDA_INCLUDE_DIR" -DMOCK_DEVICE=0 -shared -fPIC tests/cupti/cupti_mock.c tests/cupti/cupti_device.c \
  -Wl,-soname,libcuda.so.1 -o "$dir/device.so"
cc -O2 -Iinclude -DRUNTIME -shared -fPIC tests/cupti/cupti_mock.c -o "$dir/launch.so"
unset RUPTI_GRAPH_NODE_BUDGET
export LD_PRELOAD="$out/libcupti.so.13:$dir/device.so:$dir/launch.so"
python3 tests/cupti/torch_kineto.py "$TRACE_OUTPUT" 18
python3 tests/cupti/torch_kineto.py "$TRACE_OUTPUT.large.json" 150
RUPTI_GRAPH_NODE_BUDGET=32 python3 tests/cupti/torch_kineto.py "$TRACE_OUTPUT.nodes.json" 18
