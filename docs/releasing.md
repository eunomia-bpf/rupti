# Releasing rupti

Keep `Cargo.toml` and `CMakeLists.txt` at the same version. Commit the updated `Cargo.lock`.
Run the complete CI gates, including `tests/package.sh` and `verification/check.sh`.
The package check stages the unified `rupti` crate before publication, then tests its unpacked
sources offline without using the checkout.

Configure crates.io Trusted Publishing for `rupti`,
using repository `eunomia-bpf/rupti` and workflow `release.yml`.
A repository secret `CARGO_REGISTRY_TOKEN` can supply a scoped publishing token
instead. Initial crate registration may require a token before a trusted
publisher can be configured. Never commit a registry token.

Dispatch the Release workflow on the intended commit with `version=vX.Y.Z` and
`dry_run=true` to validate packages and build both Linux SDKs without publication.
After reviewing the artifacts, push tag `vX.Y.Z` on that commit, or dispatch the
workflow with `dry_run=false`. If the tag exists, it must point to the workflow
commit. The workflow publishes `rupti`. Existing published versions are skipped on
retry. GitHub Release creation waits for both SDKs and crate publication.

Each `rupti-X.Y.Z-<target>.tar.gz` contains `lib/librupti.so`, `lib/librupti.a`,
standalone `lib/libcupti.so.12` and `.13`, `include/rupti.h`, a relocatable
`lib/pkgconfig/rupti.pc`, the license and README. The native x86_64 and aarch64
runners compile and run a C11 ring round trip against the **unpacked archive**.
Release assets include `SHA256SUMS`; SDK archives receive GitHub build provenance
attestations. Verify downloads with `sha256sum -c SHA256SUMS` and
`gh attestation verify <archive> --repo eunomia-bpf/rupti`.

For local SDK builds use `packaging/sdk.sh X.Y.Z <target>`. Cross builds require
the matching Cargo linker, `CC`, and `SDK_RUNNER` (for example
`qemu-aarch64 -L /usr/aarch64-linux-gnu`). The SDK's C libraries use
`--no-default-features --features c-abi`; the published Rust crate has empty
default features (`no_std`), with `std` enabling hosted builds.
