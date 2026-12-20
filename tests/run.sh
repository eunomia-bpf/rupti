#!/bin/sh
set -eu
cargo build --release -p rupti-ffi
cc -O2 -fPIC -shared -Iinclude tests/mock_cuda.c -Wl,-soname,libcuda.so.1 -o target/libcuda.so.1
cc -O2 -Wall -Wextra -Iinclude tests/integration.c -Ltarget/release -Ltarget -lrupti_ffi -l:libcuda.so.1 -pthread -Wl,-rpath,"$PWD/target/release:$PWD/target" -o target/integration
target/integration
nm -D --defined-only target/release/librupti_ffi.so
readelf -d target/release/librupti_ffi.so
