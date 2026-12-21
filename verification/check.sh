#!/bin/sh
set -eu
export LC_ALL=C
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd ../core && cargo hax into --output-dir "$out" lean --charon-args='--rustc-arg=--cfg=charon')
for path in RuptiCore/Extraction RuptiCore/Extraction.lean RuptiCore/Assumptions lean-toolchain lakefile.toml; do
  diff -ru "$path" "$out/$path"
done
if grep -rEnw --include='*.lean' 'sorry|admit|axiom' RuptiCore.lean RuptiCore; then
  exit 1
else
  test "$?" -eq 1
fi
lake build
