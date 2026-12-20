#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
prefix=
out=target/release
run() { "$@"; }
case ${1:-native} in
native)
  cc -std=c11 -Wall -Wextra -Werror -pedantic -x c -fsyntax-only include/rupti.h
  c++ -std=c++17 -Wall -Wextra -Werror -pedantic -x c++ -fsyntax-only include/rupti.h
  cargo build --release -p rupti-ffi
  cargo test --release -p rupti-ffi --test pm
  ;;
aarch64)
  prefix=aarch64-linux-gnu-
  triple=aarch64-unknown-linux-gnu
  export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=${prefix}gcc
  out=target/$triple/release
  cargo build --release -p rupti-ffi --target "$triple"
  CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUNNER="qemu-aarch64 -L /usr/aarch64-linux-gnu" \
    cargo test --release -p rupti-ffi --test pm --target "$triple"
  run() { qemu-aarch64 -L /usr/aarch64-linux-gnu "$@"; }
  ;;
*) exit 2 ;;
esac
cc=${prefix}gcc
so=$out/librupti.so
archive=$out/librupti.a
${prefix}nm -D --defined-only "$so" | awk '{print $3}' | sort > "$out/exports"
grep -Eo '^(void|size_t|int|uint64_t) rupti_[[:alnum:]_]+\(' include/rupti.h |
  cut -d' ' -f2 | tr -d '(' | sort > "$out/header"
diff -u "$out/header" "$out/exports"
# Force every archive member into the link.
echo 'int main(void){return 0;}' | "$cc" -x c - -x none -Wl,--whole-archive "$archive" -Wl,--no-whole-archive,-z,defs -pthread -o "$out/link"
run "$out/link"
"$cc" -O2 -fPIC -shared -Iinclude tests/mock_cuda.c -Wl,-soname,libcuda.so.1 -o "$out/libcuda.so.1"
"$cc" -std=c11 -O2 -Wall -Wextra -Werror -Iinclude tests/integration.c -L"$out" -lrupti -l:libcuda.so.1 -pthread -Wl,-z,now,-rpath,'$ORIGIN' -o "$out/integration"
run "$out/integration"
"$cc" -std=c11 -O2 -Wall -Wextra -Werror -Iinclude tests/runtime.c "$archive" -pthread -o "$out/runtime"
run "$out/runtime"
"$cc" -std=c11 -O2 -Wall -Wextra -Werror -Iinclude tests/hardware.c -L"$out" -lrupti -l:libcuda.so.1 -Wl,-z,now,-rpath,'$ORIGIN' -o "$out/hardware"
run "$out/hardware"
