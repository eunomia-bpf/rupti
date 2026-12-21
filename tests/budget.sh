#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
count() { cat "$@" | wc -l; }
core=$(count core/src/*.rs)
ffi=$(count ffi/src/* ffi/build.rs)
cupti=$(count cupti/src/* cupti/build.rs)
header=$(count include/rupti.h)
total=$((core + ffi + cupti + header))
echo "core $core, ffi $ffi, cupti $cupti, header $header, total $total"
test "$total" -le 3000 && test "$((core * 100))" -ge "$((total * 55))"
