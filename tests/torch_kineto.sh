#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
: "${CUDA_INCLUDE_DIR:?Set CUDA_INCLUDE_DIR to the CUDA 13.0 include directory}"
: "${TRACE_OUTPUT:?Set TRACE_OUTPUT to the output trace path}"
out=$PWD/target/release
dir=$out/cupti-tests
mkdir -p "$dir"
cc -O2 -Iinclude -I"$CUDA_INCLUDE_DIR" -DMOCK_DEVICE=0 -shared -fPIC tests/cupti_mock.c tests/cupti_device.c \
  -Wl,-soname,libcuda.so.1 -o "$dir/device.so"
cc -O2 -Iinclude -DRUNTIME -shared -fPIC tests/cupti_mock.c -o "$dir/launch.so"
LD_PRELOAD="$out/librupti_cupti.so:$dir/device.so:$dir/launch.so" python3 tests/torch_kineto.py "$TRACE_OUTPUT"
