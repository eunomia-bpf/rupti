#!/bin/sh
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd ../core && cargo hax into --output-dir "$out" lean --charon-args='--rustc-arg=--cfg=charon')
for path in RuptiCore/Extraction RuptiCore/Extraction.lean RuptiCore/Assumptions lean-toolchain lakefile.toml; do
  diff -ru "$path" "$out/$path"
done
if grep -Enw 'sorry|admit|axiom' RuptiCore.lean $(find RuptiCore -name '*.lean'); then
  exit 1
fi
lake build
