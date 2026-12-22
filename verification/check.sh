#!/bin/sh
set -eu
export LC_ALL=C
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
./extract.sh "$out"
for path in RuptiCore/Extraction RuptiCore/Extraction.lean RuptiCore/Assumptions lean-toolchain lakefile.toml; do
  diff -ru "$path" "$out/$path"
done
if grep -rEnw --include='*.lean' 'sorry|admit|axiom|opaque|native_decide|bv_decide' --exclude-dir=.lake .; then
  exit 1
else
  test "$?" -eq 1
fi
lake build
