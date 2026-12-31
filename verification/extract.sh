#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "$#" = 0 ]; then
  out=$(mktemp -d)
  trap 'rm -rf "$out"' EXIT
else
  out=$1
fi
(cd .. && cargo hax -C -p rupti --no-default-features \; into --output-dir "$out" lean --charon-args='--rustc-arg=--cfg=charon')
# Normalize whitespace emitted on wrapped lines before storing or comparing.
sed -i 's/[[:blank:]]*$//' "$out"/Rupti/Extraction/Funs.lean
if [ "$#" = 0 ]; then
  cp -R "$out"/Rupti/Extraction* Rupti/
fi
