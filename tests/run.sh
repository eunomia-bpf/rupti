#!/bin/sh
set -eu
export LC_ALL=C
cd "$(dirname "$0")/.."
# Check the whole tree, including untracked files and the separate fuzz workspace.
python3 - <<'CHECK'
import os
import re
from pathlib import Path

skip = re.compile(rb"rustfmt\s*::\s*skip")
for root, dirs, files in os.walk("."):
    if root == "." and ".git" in dirs:
        dirs.remove(".git")
    for name in files:
        path = Path(root, name)
        if name in ("rustfmt.toml", ".rustfmt.toml"):
            raise SystemExit(f"{path}: use the default Rust formatter configuration")
        if name.endswith(".rs") and skip.search(path.read_bytes()):
            raise SystemExit(f"{path}: Rust formatting cannot be skipped")
CHECK
cargo fmt --all -- --check
cargo fmt --manifest-path fuzz/Cargo.toml -- --check
if [ "${1:-}" = fmt ]; then
  exit 0
fi

prefix=
python3 tests/abi/check_abi_provenance.py
out=target/release
run() { "$@"; }
case ${1:-native} in
native)
  cc -std=c11 -Wall -Wextra -Werror -pedantic -x c -fsyntax-only include/rupti.h
  if [ -n "${NVPERF_INCLUDE:-}" ] && [ -n "${NVPERF_LIB:-}" ]; then
    export RUPTI_CPOL_DIR="${RUPTI_CPOL_DIR:-$PWD/target/cpol}"
    mkdir -p "$RUPTI_CPOL_DIR"
    cc -std=c11 -Wall -Wextra -Werror -I"$NVPERF_INCLUDE" tests/abi/cpol_sm0.c \
      -L"$NVPERF_LIB" -Wl,-rpath,"$NVPERF_LIB" -lnvperf_host -l:libcupti.so.13 -o target/cpol_sm0
    for chip in gh100 gb100 gb110 gb202 gb20b ad102 ad103; do
      groups="cpol inst l1tex tensor lts split"
      case "$chip" in gb202|gb20b) ;; *) groups="$groups sectors" ;; esac
      # GB20B has no periodic DRAM or PCIe unit.
      if [ "$chip" != gb20b ]; then groups="$groups dram pcie"; fi
      for group in $groups; do
        target/cpol_sm0 "$chip" "$group" > "$RUPTI_CPOL_DIR/$chip.$group"
      done
    done
  fi
  cargo test --test properties cpol_watchbus_and_mux_fields -- --nocapture
  cargo test --release -p rupti --test pm
  cargo rustc --release -p rupti --no-default-features --features c-abi --crate-type staticlib,cdylib
  ;;
aarch64)
  prefix=aarch64-linux-gnu-
  triple=aarch64-unknown-linux-gnu
  export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=${prefix}gcc
  out=target/$triple/release
  CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUNNER="qemu-aarch64 -L /usr/aarch64-linux-gnu" \
    cargo test --release -p rupti --test pm --target "$triple"
  cargo rustc --release -p rupti --no-default-features --features c-abi --crate-type staticlib,cdylib --target "$triple"
  run() { qemu-aarch64 -L /usr/aarch64-linux-gnu "$@"; }
  ;;
*) exit 2 ;;
esac
cc=${prefix}gcc
so=$out/librupti.so
python3 tests/abi/check_abi_provenance.py "$so"
archive=$out/librupti.a
${prefix}nm -D --defined-only "$so" | awk '{print $3}' | sort > "$out/exports"
grep -Eo '^(void|size_t|int|uint64_t) rupti_[[:alnum:]_]+\(' include/rupti.h |
  cut -d' ' -f2 | tr -d '(' | sort > "$out/header"
diff -u "$out/header" "$out/exports"
test "$(wc -l < "$out/exports")" -eq 57
diff -u tests/abi/rupti.abi "$out/exports"
python3 tests/abi/abi.py > "$out/layout.c"
"$cc" -std=gnu11 -O2 -Wall -Wextra -Werror -Iinclude "$out/layout.c" -o "$out/layout"
run "$out/layout" > "$out/layout.abi"
diff -u tests/abi/layout.abi "$out/layout.abi"
CC="$cc" benchmarks/build_probe.sh "$out/openrm_probe" "${triple:-}"
"$cc" -std=gnu11 -O2 -Wall -Wextra -Werror -ffunction-sections -Iinclude tests/c/probe_domains.c \
    -Wl,--gc-sections "$archive" -ldl -o "$out/probe_domains"
run "$out/probe_domains" > "$out/probe_domains.log"
grep -Fx '[stream] clock_delta sm0_clk=1 sm1_clk=2 fbp_clk=3 sys_clk=4' "$out/probe_domains.log"
grep -Fx '[stream] clock_delta sm0_clk=1 sm1_clk=2' "$out/probe_domains.log"
grep -Fx '[stream] register_delta reg0=1 reg1=2 reg2=3 reg3=4' "$out/probe_domains.log"
# Force every archive member into the link.
echo 'int main(void){return 0;}' | "$cc" -x c - -x none -Wl,--whole-archive "$archive" -Wl,--no-whole-archive,-z,defs -pthread -o "$out/link"
run "$out/link"
"$cc" -O2 -fPIC -shared -Iinclude tests/c/mock_cuda.c -Wl,-soname,libcuda.so.1 -o "$out/libcuda.so.1"
"$cc" -std=c11 -O2 -Wall -Wextra -Werror -Iinclude tests/c/integration.c -L"$out" -lrupti -l:libcuda.so.1 -pthread -Wl,-z,now,-rpath,'$ORIGIN' -o "$out/integration"
run "$out/integration"
"$cc" -std=c11 -O2 -Wall -Wextra -Werror -Iinclude tests/c/hardware.c -L"$out" -lrupti -l:libcuda.so.1 -Wl,-z,now,-rpath,'$ORIGIN' -o "$out/hardware"
run "$out/hardware"
"$cc" -std=c11 -O2 -Wall -Wextra -Werror -Iinclude tests/abi/pm_generation.c -L"$out" -lrupti -Wl,-z,now,-rpath,'$ORIGIN' -o "$out/pm_generation"
run "$out/pm_generation"
# Keep the reload probe free of a permanent dependency on librupti.
"$cc" -std=c11 -O2 -Wall -Wextra -Werror -Iinclude -DPM_RELOAD tests/abi/pm_generation.c -ldl -Wl,-rpath,'$ORIGIN' -o "$out/pm_reload"
run "$out/pm_reload"
"$cc" -std=gnu11 -O2 -Wall -Wextra -Werror -Iinclude -Itests/cupti tests/c/negative_security.c -L"$out" -lrupti -l:libcuda.so.1 -Wl,-z,now,-rpath,'$ORIGIN' -o "$out/negative"
run "$out/negative"
