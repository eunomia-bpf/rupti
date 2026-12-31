#!/bin/sh
set -eu
export LC_ALL=C
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
./extract.sh "$out"
for path in Rupti/Extraction Rupti/Extraction.lean Rupti/Assumptions lean-toolchain lakefile.toml; do
  diff -ru "$path" "$out/$path"
done
(cd .. && python3 verification/flow.py --output "$out/Runtime.lean")
diff -u Rupti/Runtime.lean "$out/Runtime.lean"
if grep -rEnw --include='*.lean' 'sorry|admit|axiom|opaque|native_decide|bv_decide' --exclude-dir=.lake .; then
  exit 1
else
  test "$?" -eq 1
fi
lake build
lake env python3 activity_mutations.py
