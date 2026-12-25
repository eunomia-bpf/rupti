# GOT and shared memory integration

[The GOT example](../tests/cupti/cupti_got.c) loads the versioned activity library
and replaces the main executable's bound `cuCtxSynchronize` import using
bpftime-inline-hook. It checks callback entry and exit, detaches and reclaims
the site after callers stop. The replacement invokes the shim through its own
library handle to avoid reentering the import. Keep both libraries loaded.
See the [activity guide](../cupti/README.md#attach-a-got-import).

For external collection, create and map a shared object of at least
`rupti_ring_bytes()` bytes. Call `rupti_ring_attach(ptr, bytes, 1)` once before
publishing its name. Producers call `rupti_observe` and check the return value.
Run `target/cmake/rupti_reader /name` with the same build. Readers attach
with the initialization flag cleared and consume records. Keep the mapping
live for the process lifetime. [The shared memory test](../tests/c/shm.c)
demonstrates transfer through a separate executable.

[trace_export](../examples/trace_export.c) accepts two GPU and CPU calibration
pairs in nanoseconds and consumes ordered binary records on standard input.

```sh
target/cmake/trace_export 100 1000 200 1200 < records.bin > trace.json
```
