# Security

Report a suspected vulnerability privately through the
[repository security page](https://github.com/eunomia-bpf/rupti/security).
If private reporting is unavailable, contact the maintainers privately before
publishing details. Include the revision, platform, minimal reproducer,
expected behavior and observed impact. Remove credentials and trace contents.

Tracing exposes addresses, identifiers and timing. Limit shared memory access
to trusted processes. A reader can modify queue state. The C interface assumes
valid pointers, stable mappings, valid callback signatures and exclusive cold
setup. Do not load untrusted callbacks into a traced process.

The RM interface accepts caller-owned descriptors and a fixed set of reads.
Use it only during authorized cold setup. Treat device responses as untrusted.
The [verification notes](docs/verification.md) describe which properties
are checked and which rely on callers or the operating system.
