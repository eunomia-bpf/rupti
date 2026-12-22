#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# Cargo stages the unpublished dependency in its temporary registry for the pair.
export CARGO_TARGET_DIR="$tmp/target"
(cd "$tmp" && cargo package --locked -p rupti-core -p rupti --manifest-path "$root/Cargo.toml")
for archive in "$CARGO_TARGET_DIR"/package/*.crate; do
    if tar -tzf "$archive" | grep -E '(^/|(^|/)\.\.(/|$))'; then exit 1; fi
    tar -xzf "$archive" -C "$tmp"
done
for manifest in "$tmp"/rupti-*/Cargo.toml; do
    if grep -F '../' "$manifest"; then exit 1; fi
done
core=$(cd "$tmp"/rupti-core-* && pwd)
(cd "$core" && cargo test --offline)
cd "$tmp"/rupti-[0-9]*
# Resolve to the unpacked dependency, never the checkout or an installed crate.
printf '\n[patch.crates-io]\nrupti-core = { path = "%s" }\n' "$core" >> Cargo.toml
cargo test --offline
# Also verify the self-contained minimal C library has no panic references.
CARGO_PROFILE_RELEASE_PANIC=abort cargo rustc --offline --release --no-default-features --crate-type staticlib,cdylib
