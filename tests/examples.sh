#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
: "${INLINE_HOOK:?Set INLINE_HOOK to the bpftime-inline-hook installation prefix}"
out=target/release
cc -std=c11 -Wall -Wextra -Werror -O2 -fPIE -pie -Iinclude -I"$INLINE_HOOK/include" examples/got.c \
  -L"$INLINE_HOOK/lib" -L"$out" -lrupti -linline_hook -l:libcuda.so.1 \
  -Wl,-z,now,-z,relro,-rpath,'$ORIGIN' -o "$out/got"
LD_LIBRARY_PATH="$INLINE_HOOK/lib" "$out/got"
cc -std=c11 -Wall -Wextra -Werror -O2 -Iinclude tests/shm.c -L"$out" -lrupti -lrt \
  -Wl,-rpath,'$ORIGIN' -o "$out/shm"
"$out/shm" target/cmake/rupti_reader
