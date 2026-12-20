#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
out=${CARGO_TARGET_DIR:-target}
if [ -n "${1:-}" ]; then
  out=$out/$1
  set -- --target "$1"
else
  set --
fi
out=$out/release
cargo build --locked --release -p rupti-cupti --features cuda12 "$@"
if ! [ "$out/librupti_cupti.so" -ef "$out/librupti_cupti.so.12" ]; then
  ln -f "$out/librupti_cupti.so" "$out/librupti_cupti.so.12"
fi
ln -sfn librupti_cupti.so.12 "$out/libcupti.so.12"
cargo build --locked --release -p rupti-cupti "$@"
ln -sfn librupti_cupti.so "$out/libcupti.so.13"
