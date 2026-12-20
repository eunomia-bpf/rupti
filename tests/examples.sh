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
python3 - <<'PY'
import json, struct, subprocess
events = [(1, 1000), (9, 110), (11, 120), (12, 130)]
payload = b''.join(struct.pack('<8Q', kind, t, 1, 3, 100, 42, 0, 1) for kind,t in events)
trace = subprocess.check_output(['target/cmake/trace_export','100','1000','200','1200'], input=payload)
rows = json.loads(trace)['traceEvents']
assert [r['ts'] for r in rows] == [1, 1.02, 1.04, 1.06]
assert rows[1]['args']['correlationId'] == '42' and rows[1]['dur'] == 0.1
PY
cc -std=c11 -Wall -Wextra -Werror -O2 -fPIE -pie -Iinclude -I"$INLINE_HOOK/include" tests/cupti_got.c \
  -L"$INLINE_HOOK/lib" -L"$out/cupti-tests" -L"$out" -linline_hook -l:libcuda.so.1 -l:libcupti.so.13 -ldl \
  -Wl,-z,now,-z,relro,-rpath,'$ORIGIN/cupti-tests:$ORIGIN' -o "$out/cupti-got"
LD_LIBRARY_PATH="$INLINE_HOOK/lib" "$out/cupti-got"
