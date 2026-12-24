#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
version=$1
target=$2
case "$target" in
  x86_64-unknown-linux-gnu|aarch64-unknown-linux-gnu) ;;
  *) echo "Unsupported Linux target: $target" >&2; exit 1 ;;
esac
actual=$(cargo metadata --locked --no-deps --format-version 1 | python3 -c '
import json,sys
versions={p["version"] for p in json.load(sys.stdin)["packages"] if p["name"] == "rupti"}
assert len(versions)==1
print(versions.pop())')
test "$version" = "$actual"
cargo rustc --locked --release -p rupti --no-default-features --features c-abi --crate-type staticlib,cdylib --target "$target"
cupti/build.sh "$target"
sdk="dist/rupti-$version-$target"
mkdir -p "$sdk/lib/pkgconfig" "$sdk/include"
cp README.md LICENSE "$sdk/"
cp include/rupti.h "$sdk/include/"
lib="${CARGO_TARGET_DIR:-target}/$target/release"
cp "$lib/librupti.so" "$lib/librupti.a" "$sdk/lib/"
# Dereference the build aliases: the SDK contains two standalone SONAME libraries.
cp -L "$lib/libcupti.so.12" "$lib/libcupti.so.13" "$sdk/lib/"
sed -e 's|@CMAKE_INSTALL_PREFIX@|${pcfiledir}/../..|g' \
    -e 's|@CMAKE_INSTALL_LIBDIR@|lib|g' -e 's|@CMAKE_INSTALL_INCLUDEDIR@|include|g' \
    -e "s|@PROJECT_VERSION@|$version|g" rupti.pc.in > "$sdk/lib/pkgconfig/rupti.pc"
tar -czf "$sdk.tar.gz" -C dist "$(basename "$sdk")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
tar -xzf "$sdk.tar.gz" -C "$tmp"
cat > "$tmp/smoke.c" <<'C'
#include <rupti.h>
int main(void) {
    rupti_record sent = {.kind = 3, .time = 17}, received = {0};
    if (!rupti_ring_bytes() || !rupti_observe(sent)) return 1;
    return rupti_ring_pop(&received) != 1 || received.time != sent.time || received.kind != 3;
}
C
pkg="$tmp/$(basename "$sdk")"
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror "$tmp/smoke.c" -I"$pkg/include" \
    -L"$pkg/lib" -lrupti -Wl,-rpath,"$pkg/lib" -o "$tmp/smoke"
if [ -n "${SDK_RUNNER:-}" ]; then
    $SDK_RUNNER "$tmp/smoke"
else
    "$tmp/smoke"
fi
(cd dist && sha256sum "$(basename "$sdk").tar.gz" > "$(basename "$sdk").sha256")
