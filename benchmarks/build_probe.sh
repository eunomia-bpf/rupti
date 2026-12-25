#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
# Keep the trace callback out of the public libraries and their symbol tables.
dest=$1
target=${2:-}
dir=target/probe
cargo rustc --locked --release -p rupti --no-default-features --features c-abi --crate-type staticlib --target-dir "$dir" \
    ${target:+--target "$target"} -- --cfg rupti_probe
"${CC:-cc}" -std=gnu11 -O2 -Wall -Wextra -Werror -Iinclude benchmarks/probe/openrm_probe.c \
    "$dir${target:+/$target}/release/librupti.a" -Wl,--export-dynamic-symbol=ioctl -Wl,-rpath,'$ORIGIN' -ldl -o "$dest"
