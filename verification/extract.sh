#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "$#" = 0 ]; then
  out=$(mktemp -d)
  trap 'rm -rf "$out"' EXIT
else
  out=$1
fi
(cd ../core && cargo hax into --output-dir "$out" lean --charon-args='--rustc-arg=--cfg=charon')
if [ "$#" = 0 ]; then
  cp -R "$out"/RuptiCore/Extraction* RuptiCore/
fi
