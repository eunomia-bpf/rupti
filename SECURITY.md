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

The profiler can change clock gating, reserve hardware and write registers.
Use trusted chip profiles and topology, keep the RM client private and release
resources at the end of each authorized session. A register range check alone
cannot establish that a write is appropriate for a particular chip. Treat device responses as untrusted.
The [verification notes](docs/verification.md) describe which properties
are checked and which rely on callers or the operating system.
