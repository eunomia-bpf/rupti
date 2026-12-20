#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lines=$(find core/src ffi/src include -maxdepth 1 -type f ! -path core/src/proofs.rs -exec cat {} + | wc -l)
echo "Production lines $lines / 3000"
test "$lines" -le 3000
