#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lines=$( { find core/src -maxdepth 1 -name '*.rs' ! -name proofs.rs -exec cat {} +; cat ffi/src/* include/*; } | wc -l)
echo "Production lines $lines / 3000"
test "$lines" -le 3000
