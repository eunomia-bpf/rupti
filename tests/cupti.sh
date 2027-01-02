#!/bin/sh
set -eu
export LC_ALL=C
cd "$(dirname "$0")/.."
out=$PWD/target/release
cc=gcc
run() { env "$@"; }
case ${1:-native} in
native)
  cargo test -p rupti-cupti --lib
  cupti/build.sh
  ;;
aarch64)
  triple=aarch64-unknown-linux-gnu
  cc=aarch64-linux-gnu-gcc
  export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=$cc
  out=$PWD/target/$triple/release
  cupti/build.sh "$triple"
  run() { setting=$1; shift; qemu-aarch64 -L /usr/aarch64-linux-gnu -E "$setting" "$@"; }
  ;;
*) exit 2 ;;
esac
CC="$cc" python3 tests/abi/check_cupti_layout.py
python3 tests/abi/check_abi_provenance.py "$out/librupti_cupti.so" "$out/librupti_cupti.so.12"
# Verify static PT_TLS stays <= 256 bytes so late dlopen("libcupti.so.13") never exhausts glibc static TLS surplus.
python3 - "$out/librupti_cupti.so" "$out/librupti_cupti.so.12" <<'PY'
import re, subprocess, sys
for p in sys.argv[1:]:
    txt = subprocess.check_output(["readelf", "-lW", p], text=True)
    m = re.search(r"^\s*TLS\s+\S+\s+\S+\s+\S+\s+\S+\s+(0x[0-9a-fA-F]+)", txt, re.M)
    assert m, f"missing PT_TLS in {p}"
    sz = int(m.group(1), 16)
    assert sz <= 256, f"{p}: PT_TLS p_memsz {sz} > 256 (breaks late dlopen)"
    print(f"PT_TLS {p}: {sz} bytes (<= 256)")
    sec = subprocess.check_output(["readelf", "-SW", p], text=True)
    dm = re.search(r"\s\.data\s+PROGBITS\s+[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+([0-9a-fA-F]+)", sec)
    assert dm, f"missing .data in {p}"
    dsz = int(dm.group(1), 16)
    assert dsz <= 65536, f"{p}: .data {dsz} > 65536 (large static table moved out of .bss)"
    print(f".data {p}: {dsz} bytes (<= 65536)")
PY
unset NVTX_INJECTION64_PATH RUPTI_GRAPH_TIMING RUPTI_TEST_SM RUPTI_TEST_HIGH_VA RUPTI_FORCE_PTX_GRAPH RUPTI_GRAPH_NODE_BUDGET RUPTI_GRAPH_BANKS EXPECT_NODES EXPECT_BANKS
dir=$out/cupti-tests
mkdir -p "$dir"
compile() { "$cc" -std=gnu11 -O2 -Wall -Werror -Wextra -Iinclude -Itests/cupti -Itests/abi "$@"; }
mkdir -p "$dir/gen-only" "$dir/pm" "$dir/legacy" "$dir/generation" "$dir/partial" "$dir/missing-peaks"
compile -DPM_PROVIDER -DPM_GENERATION -Drupti_pm_peaks=unused_peaks -shared -fPIC tests/cupti/profiler_stream.c \
  -Wl,-soname,librupti.so -o "$dir/missing-peaks/librupti.so"
compile -DPM_PROVIDER -DPM_GENERATION -DPM_STATUS -Drupti_pm_auto_close=provider_close -shared -fPIC tests/cupti/profiler_stream.c \
  -Wl,-soname,librupti.so -o "$dir/gen-only/librupti.so"
compile -DPM_PROVIDER -DPM_GENERATION -DPM_NO_STOP_GEN -shared -fPIC tests/cupti/profiler_stream.c \
  -Wl,-soname,librupti.so -o "$dir/partial/librupti.so"
compile -DPM_PROVIDER -DPM_GENERATION -shared -fPIC tests/cupti/profiler_stream.c \
  -Wl,-soname,librupti.so -o "$dir/generation/librupti.so"
compile -DPM_PROVIDER -Drupti_pm_peaks=legacy_unused -shared -fPIC tests/cupti/profiler_stream.c \
  -Wl,-soname,librupti.so -o "$dir/legacy/librupti.so"
compile -DPM_LATE_PEAKS -shared -fPIC tests/cupti/profiler_stream.c -o "$dir/late_peaks.so"
compile -shared -fPIC -x c - -Wl,-soname,libcuda.so.1 -o "$dir/pm/libcuda.so.1" <<'EOF'
int cuDeviceGetCount(int *count) {
    *count = 2;
    return 0;
}
EOF
compile -DPM_PROVIDER -shared -fPIC tests/cupti/profiler_stream.c -Wl,-soname,librupti.so -o "$dir/pm/librupti.so"
mkdir -p "$dir/pc"
compile -DPC_PROVIDER -shared -fPIC tests/cupti/cupti_pc_sampling_test.c -Wl,-soname,librupti.so -o "$dir/pc/librupti.so"
compile -DPM_CROSS_PROFILE tests/cupti/profiler_stream.c -ldl -o "$dir/cross_profile"
run LD_LIBRARY_PATH="$dir/pm" "$dir/cross_profile" "$out/libcupti.so.12" "$out/libcupti.so.13"
run LD_LIBRARY_PATH="$dir/pm" "$dir/cross_profile" "$out/libcupti.so.13"
cat > "$dir/sibling_origin.c" <<'EOF'
#include "profiler_params.h"
#include <assert.h>
#include <dlfcn.h>
#include <stddef.h>
int main(int argc, char **argv) {
    assert(argc == 2);
    void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    assert(h != NULL);
    int (*init_fn)(void *) = dlsym(h, "cuptiProfilerInitialize");
    int (*en_fn)(void *) = dlsym(h, "cuptiPmSamplingEnable");
    int (*dis_fn)(void *) = dlsym(h, "cuptiPmSamplingDisable");
    int (*deinit_fn)(void *) = dlsym(h, "cuptiProfilerDeInitialize");
    assert(init_fn && en_fn && dis_fn && deinit_fn);
    ProfilerInitialize init = {sizeof init, NULL};
    assert(init_fn(&init) == 0);
    PmSamplingEnable en = {sizeof en, NULL, 0, NULL};
    assert(en_fn(&en) == 0 && en.pPmSamplingObject != NULL);
    PmSamplingDisable dis = {sizeof dis, NULL, en.pPmSamplingObject};
    assert(dis_fn(&dis) == 0);
    ProfilerDeInitialize end = {sizeof end, NULL};
    assert(deinit_fn(&end) == 0);
    assert(dlclose(h) == 0);
    return 0;
}
EOF
compile "$dir/sibling_origin.c" -ldl -o "$dir/sibling_origin"
if [ "${1:-native}" = native ]; then
  mkdir -p "$dir/rm"
  cargo build --lib -p rupti
  rustc --edition=2021 --crate-type=cdylib --cfg cupti_fixture -C panic=abort \
    -A unused_imports -A unused_macros --extern rupti=target/debug/librupti.rlib \
    tests/rust/profiler_rm.rs -o "$dir/rm/librupti.so"
fi
for major in 12 13; do
  if [ "${1:-native}" = native ]; then
    compile tests/cupti/stopped_tail.c -L"$dir/rm" -lrupti -L"$out" -l:libcupti.so.$major \
      -Wl,-rpath,'$ORIGIN/..' -o "$dir/stopped_tail"
    run LD_LIBRARY_PATH="$dir/rm" "$dir/stopped_tail"
  fi
  compile -DPM_STATUS tests/cupti/stopped_tail.c -L"$dir/gen-only" -lrupti -L"$out" -l:libcupti.so.$major \
    -Wl,-rpath,'$ORIGIN/..' -o "$dir/stopped_tail"
  run LD_LIBRARY_PATH="$dir/gen-only" "$dir/stopped_tail"
  compile tests/cupti/profiler_stream.c -L"$out" -l:libcupti.so.$major -pthread \
    -Wl,-rpath,'$ORIGIN/..' -o "$dir/profiler"
  run LD_LIBRARY_PATH="$dir/pm" "$dir/profiler"
  run LD_LIBRARY_PATH="$dir/pm" "$dir/profiler" fork-poll
  run LD_LIBRARY_PATH="$dir/missing-peaks" "$dir/profiler" missing-peaks
  run LD_LIBRARY_PATH="$dir/gen-only" "$dir/profiler" gen-only
  run LD_LIBRARY_PATH="$dir/generation" "$dir/profiler" generation
  run LD_LIBRARY_PATH="$dir/partial" "$dir/profiler" partial
  run LD_LIBRARY_PATH="$dir/legacy" "$dir/profiler" "$dir/late_peaks.so"
  compile -DPROFILE=$major tests/cupti/cupti_pc_sampling_test.c -L"$out" -l:libcupti.so.$major -ldl -Wl,-rpath,'$ORIGIN/..' -o "$dir/pc_sampling-$major"
  run LD_LIBRARY_PATH="$dir/pc" "$dir/pc_sampling-$major"
  readelf -d "$out/libcupti.so.$major" | grep -F 'Library runpath: [$ORIGIN]'
  rm -rf "$dir/sib-$major" "$dir/sym-$major" "$dir/sym-target-$major"
  mkdir -p "$dir/sib-$major" "$dir/sym-$major" "$dir/sym-target-$major"
  cp "$out/libcupti.so.$major" "$dir/sib-$major/libcupti.so.$major"
  cp "$dir/pm/librupti.so" "$dir/sib-$major/librupti.so"
  (unset LD_LIBRARY_PATH; run RUPTI_SIBLING_TEST=1 "$dir/sibling_origin" "$dir/sib-$major/libcupti.so.$major")
  cp "$out/libcupti.so.$major" "$dir/sym-target-$major/libcupti.so.$major"
  ln -s "$dir/sym-target-$major/libcupti.so.$major" "$dir/sym-$major/libcupti.so.$major"
  cp "$dir/pm/librupti.so" "$dir/sym-$major/librupti.so"
  (unset LD_LIBRARY_PATH; run RUPTI_SIBLING_TEST=1 "$dir/sibling_origin" "$dir/sym-$major/libcupti.so.$major")
done
compile -DPARITY_DRIVER -fPIC -shared tests/cupti/cupti_parity_test.c -Wl,-soname,libcuda.so.1 -o "$dir/libcuda.so.1"
compile tests/cupti/cupti_parity_test.c -ldl -pthread -o "$dir/parity"
for major in 12 13; do
  runtime=libcudart.so.$major
  compile -DPARITY_RUNTIME -fPIC -shared tests/cupti/cupti_parity_test.c -Wl,-soname,"$runtime" -o "$dir/$runtime"
  (unset LD_PRELOAD
   run RUPTI_FORCE_EVENTS=0 "$dir/parity" "$dir/libcuda.so.1" "$dir/$runtime" "$out/libcupti.so.$major" private
   (export RUPTI_DEBUG=1; run RUPTI_FORCE_EVENTS=1 "$dir/parity" "$dir/libcuda.so.1" "$dir/$runtime" "$out/libcupti.so.$major" public) 2>"$dir/debug_events.err" ||
     { cat "$dir/debug_events.err" >&2; exit 1; }
   test ! -s "$dir/debug_events.err")
done
compile -DETBL_DRIVER -fPIC -shared tests/cupti/cupti_etbl_test.c tests/cupti/cupti_graph_scale_test.c -Wl,-soname,libcuda.so.1 -o "$dir/libcuda.so.1"
for major in 12 13; do
  compile tests/cupti/cupti_etbl_test.c -L"$dir" -L"$out" -l:libcupti.so.$major -l:libcuda.so.1 \
    -Wl,-rpath,'$ORIGIN:$ORIGIN/..' -o "$dir/etbl"
  (export RUPTI_DEBUG=1; run RUPTI_FORCE_EVENTS=0 "$dir/etbl") 2>"$dir/debug_etbl.err" ||
    { cat "$dir/debug_etbl.err" >&2; exit 1; }
  test ! -s "$dir/debug_etbl.err"
  (export RUPTI_DEBUG=1 RUPTI_FORCE_EVENTS=0; run LD_PRELOAD="$out/libcupti.so.$major" "$dir/etbl") 2>"$dir/debug_etbl_preload.err" ||
    { cat "$dir/debug_etbl_preload.err" >&2; exit 1; }
  test ! -s "$dir/debug_etbl_preload.err"
  compile tests/cupti/cupti_graph_scale_test.c -L"$dir" -L"$out" -l:libcupti.so.$major -l:libcuda.so.1 \
    -Wl,-rpath,'$ORIGIN:$ORIGIN/..' -pthread -o "$dir/scale"
  run RUPTI_GRAPH_TIMING=whole "$dir/scale" 120
  run RUPTI_TEST_SM=75 "$dir/scale" 75 high
  for sm in 61 70 72 75 80 86 87 89 90 100 103 120 121 130; do
    run RUPTI_TEST_SM=$sm "$dir/scale" "$sm"
  done
done
compile -fPIC -shared tests/cupti/cupti_mock.c -Wl,-soname,libcuda.so.1 -o "$dir/libcuda.so.1"
for major in 12 13; do
  lib=libcupti.so.$major
  compile tests/cupti/activity_concurrency.c -L"$out" -l:"$lib" -Wl,-rpath,'$ORIGIN/..' -ldl -pthread -o "$dir/activity_concurrency"
  run RUPTI_FORCE_EVENTS=1 "$dir/activity_concurrency"
  runtime=libcudart.so.$major
  readelf -d "$out/$lib" | grep -F "Library soname: [$lib]"
  nm -D --defined-only "$out/$lib" | awk '/ cupti/ {print $3}' | sort > "$dir/symbols"
  sed -n "s/^int \(cupti[[:alnum:]_]*\)(.*/\1@@$lib/p" tests/cupti/cupti_test.h | sort > "$dir/expected"
  diff -u "$dir/expected" "$dir/symbols"
  sed "s/MAJOR/$major/" tests/abi/cupti.abi | diff -u - "$dir/symbols"
  test "$(wc -l < "$dir/symbols")" -eq 87
  nm -D --defined-only "$out/$lib" | awk '$2 == "T" && $3 !~ /^((cu|__cuda|nvtx).*|InitializeInjection(Nvtx2)?)@@libcu(pti|dart)\.so\.|^dlsym@@?GLIBC_(2\.2\.5|2\.17|2\.34)$/ {exit 1}'
  echo "$runtime { global: cuda*; __cuda*; local: *; };" > "$dir/runtime.map"
  compile -DRUNTIME -fPIC -shared tests/cupti/cupti_mock.c -Wl,-soname,"$runtime",--version-script="$dir/runtime.map" -o "$dir/$runtime"
  caller() {
    compile -DPROFILE=$major tests/cupti/cupti_kineto_test.c -L"$dir" -L"$out" -Wl,-z,now,--no-as-needed "$@" -l:"$lib" -Wl,-rpath,'$ORIGIN:$ORIGIN/..' -ldl -pthread -o "$dir/kineto"
  }
  caller
  run LAZY_TEST=1 "$dir/kineto" "$dir/$runtime" "$dir/libcuda.so.1"
  (export RUPTI_GRAPH_NODE_BUDGET=32 EXPECT_NODES=1; run LAZY_TEST=1 "$dir/kineto" "$dir/$runtime" "$dir/libcuda.so.1")
  (export RUPTI_GRAPH_NODE_BUDGET=32x; run LAZY_TEST=1 "$dir/kineto" "$dir/$runtime" "$dir/libcuda.so.1")
  (export RUPTI_GRAPH_NODE_BUDGET=999999999999999999999 EXPECT_NODES=1; run LAZY_TEST=1 "$dir/kineto" "$dir/$runtime" "$dir/libcuda.so.1")
  caller -l:"$runtime" -l:libcuda.so.1
  run LD_PRELOAD="$out/$lib" "$dir/kineto" "$dir/$runtime" "$dir/libcuda.so.1"
  (export RUPTI_GRAPH_NODE_BUDGET=32 EXPECT_NODES=1; run LD_PRELOAD="$out/$lib" "$dir/kineto" "$dir/$runtime" "$dir/libcuda.so.1")
  (export RUPTI_GRAPH_NODE_BUDGET=32 EXPECT_NODES=1 RUPTI_GRAPH_BANKS=8 EXPECT_BANKS=1
   run LD_PRELOAD="$out/$lib" "$dir/kineto" "$dir/$runtime" "$dir/libcuda.so.1")
  compile -DPROFILE=$major tests/c/negative_security.c -L"$dir" -L"$out" -Wl,-z,now,--no-as-needed \
    -l:"$lib" -l:"$runtime" -l:libcuda.so.1 -Wl,-rpath,'$ORIGIN:$ORIGIN/..' -pthread -o "$dir/negative-$major"
  (export RUPTI_GRAPH_NODE_BUDGET=32; run LD_PRELOAD="$out/$lib" "$dir/negative-$major")
  # Verify late dlopen after consuming 1,000 B of initial-exec TLS (PyTorch/libgomp drop-in scenario).
  cat > "$dir/late_dlopen.c" <<'EOF'
#include <dlfcn.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
static _Thread_local __attribute__((tls_model("initial-exec"))) char hog[1000];
static int count_32m_anon(void) {
    FILE *f = fopen("/proc/self/maps", "r");
    if (!f) return -1;
    char line[512];
    int n = 0;
    while (fgets(line, sizeof line, f)) {
        unsigned long long lo = 0, hi = 0;
        if (sscanf(line, "%llx-%llx", &lo, &hi) == 2 && (hi - lo) == (32ULL << 20) &&
            !strchr(line, '/')) {
            ++n;
        }
    }
    fclose(f);
    return n;
}
int main(int argc, char **argv) {
    hog[0] = (char)argc;
    int before = count_32m_anon();
    void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!h) { fprintf(stderr, "late dlopen failed: %s\n", dlerror()); return 1; }
    int (*ver)(uint32_t *) = dlsym(h, "cuptiGetVersion");
    uint32_t v = 0;
    if (!ver || ver(&v) != 0 || v == 0) { fprintf(stderr, "cuptiGetVersion failed\n"); return 2; }
    const char *path = getenv("NVTX_INJECTION64_PATH");
    void *inj = path ? dlopen(path, RTLD_NOW | RTLD_LOCAL) : NULL;
    if (!inj || dlsym(inj, "InitializeInjectionNvtx2") != dlsym(h, "InitializeInjectionNvtx2"))
        return 4;
    dlclose(inj);
    int (*en)(uint32_t) = dlsym(h, "cuptiActivityEnable");
    int (*fin)(void) = dlsym(h, "cuptiFinalize");
    int (*push)(const char *) = dlsym(h, "nvtxRangePushA");
    int (*pop)(void) = dlsym(h, "nvtxRangePop");
    if (!en || !fin || !push || !pop || en(12) != 0) return 5;
    push("unload_check");
    pop();
    int mid = count_32m_anon();
    if (fin() != 0 || dlclose(h) != 0) return 6;
    int after = count_32m_anon();
#ifdef CHECK_NVTX_UNMAP
    if (before >= 0 && (mid < before + 1 || after != before)) {
        fprintf(stderr, "NVTX mmap leak: before=%d mid=%d after=%d\n", before, mid, after);
        return 7;
    }
#else
    (void)before; (void)mid; (void)after;
#endif
    return (hog[0] == 2) ? 0 : 3;
}
EOF
  unmap_flag=$([ "${1:-native}" = native ] && echo -DCHECK_NVTX_UNMAP || echo -UNO_CHECK)
  compile "$unmap_flag" "$dir/late_dlopen.c" -ldl -o "$dir/late_dlopen-$major"
  run LATE_DLOPEN=1 "$dir/late_dlopen-$major" "$(readlink -f "$out/$lib")"
done
if [ "${1:-native}" = native ]; then
  compile tests/cupti/cupti_bench.c -L"$out" -L"$dir" -Wl,-z,now,--no-as-needed -l:libcupti.so.13 \
    -l:libcudart.so.13 -l:libcuda.so.1 -ldl -Wl,-rpath,'$ORIGIN:$ORIGIN/..' -o "$dir/bench"
  "$dir/bench"
  (export MOCK_STAMPS=1 RUPTI_GRAPH_NODE_BUDGET=32 RUPTI_GRAPH_BANKS=1
   "$dir/bench"
   MOCK_STAMP_FAILURE=1 "$dir/bench"
   RUPTI_GRAPH_TIMING=events "$dir/bench")
  # Exercise device rows and the mapped fallback with the same wrap/loss oracle.
  compile -DDEVICE_STAMPS -fPIC -shared tests/cupti/cupti_mock.c -Wl,-soname,libcuda.so.1 -o "$dir/libcuda.so.1"
  for major in 12 13; do
    compile tests/cupti/ptx_scope.c -L"$dir" -L"$out" -Wl,-z,now,--no-as-needed -l:libcupti.so.$major \
      -l:libcudart.so.$major -l:libcuda.so.1 -ldl -Wl,-rpath,'$ORIGIN:$ORIGIN/..' -o "$dir/ptx_scope"
    MOCK_STAMPS=1 RUPTI_GRAPH_NODE_BUDGET=32 RUPTI_GRAPH_BANKS=1 "$dir/ptx_scope"
  done
  (export MOCK_STAMPS=1 RUPTI_GRAPH_NODE_BUDGET=32 RUPTI_GRAPH_BANKS=1
   "$dir/bench"
   MOCK_STAMP_FAILURE=1 "$dir/bench")
  compile -fPIC -shared tests/cupti/cupti_mock.c -Wl,-soname,libcuda.so.1 -o "$dir/libcuda.so.1"
  for banks in 1 8; do
    RUPTI_GRAPH_NODE_BUDGET=32 RUPTI_GRAPH_BANKS=$banks "$dir/bench"
  done
fi
