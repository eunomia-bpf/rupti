#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export CARGO_TARGET_DIR="$tmp/target"
(cd "$tmp" && cargo package --locked -p rupti --manifest-path "$root/Cargo.toml")
for archive in "$CARGO_TARGET_DIR"/package/*.crate; do
    if tar -tzf "$archive" | grep -E '(^/|(^|/)\.\.(/|$))'; then exit 1; fi
    tar -xzf "$archive" -C "$tmp"
done
for manifest in "$tmp"/rupti-*/Cargo.toml; do
    if grep -F '../' "$manifest"; then exit 1; fi
done
cd "$tmp"/rupti-[0-9]*
cargo test --offline
# Also verify the self-contained minimal C library has no panic references.
CARGO_PROFILE_RELEASE_PANIC=abort cargo rustc --offline --release --no-default-features --features c-abi --crate-type staticlib,cdylib
