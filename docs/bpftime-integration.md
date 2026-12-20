# Using rupti with bpftime-inline-hook

[examples/got.c](../examples/got.c) targets the main executable's
`cuCtxSynchronize` import. It resolves a single eagerly bound GOT slot, saves
the target, replaces it with a typed wrapper and restores it after one call.
The wrapper passes the saved address to `rupti_cuCtxSynchronize`. Calling the
import again from the wrapper would reenter the replacement.

Build against an installed [bpftime-inline-hook](https://github.com/eunomia-bpf/bpftime-inline-hook)
with its headers in `include` and libraries in `lib`. The following exercises
the GOT path against the mock driver and runs the separate reader test.

```sh
tests/run.sh
cmake -S . -B target/cmake -DRUPTI_EXAMPLES=ON
cmake --build target/cmake
INLINE_HOOK="$HOME/.local" tests/examples.sh
```

Use eager binding and serialize installation and restoration with a stable
loader list. Keep both modules loaded until every caller has returned. For
a failed permission restoration, inspect the slot before proceeding. The
[slot API](https://github.com/eunomia-bpf/bpftime-inline-hook/blob/b5b73449b9910376fcd01682bf641afd436c08b9/include/inline_hook.h)
describes recovery and page permissions. Attach and release are cold operations.

## Adapter selection

The [header](../include/rupti.h) declares 28 Driver and 21 Runtime adapters.
Choose by the actual imported prototype, including the CUDA symbol version.
Use a typed bridge for SDK-specific types. Passing an incompatible function
pointer through a cast has undefined behavior.

| Operation | Driver | Runtime |
| --- | --- | --- |
| Launch | Kernel, Ex, cooperative, graph | Kernel, ExC, cooperative, graph |
| Copy | Generic, HtoD, DtoH, DtoD, 2D and 3D, sync and async | Generic, 2D and 3D, sync and async |
| Allocation | Ordinary, async, managed, pitched, from pool | Ordinary, async, managed, pitched, from pool |
| Free | Ordinary and async | Ordinary and async |
| Synchronization | Context, stream, event, stream wait | Device, stream, event, stream wait |
| Name | ModuleGetFunction | Supply kind 6 via observe |

Driver device addresses are 64-bit. Runtime dimensions pass by value, and
Runtime shared memory uses `size_t`. The C entry point for extended Runtime
launches is [cudaLaunchKernelExC](https://docs.nvidia.com/cuda/cuda-runtime-api/cuda_runtime_api/group__CUDART__HIGHLEVEL.html).
Descriptor-only copies retain the descriptor address and dimensionality in
`d`, with zero bytes reported. Treat all recorded pointers as opaque values.
For other APIs supply metadata through `rupti_observe` and pair
`rupti_begin_launch` with exactly one `rupti_end` for each nonzero ticket.
Avoid instrumenting the same operation at both layers if that would double count.

## Reader and process lifetime

For a POSIX shared queue, create an exclusive object with mode 0600 and
close-on-exec, size it to `rupti_ring_bytes()`, and map it shared and writable.
Before enabling hooks call `rupti_ring_attach(base, bytes, 1)` once. Publish the
name only after initialization. Run `target/cmake/rupti_reader /name` to
drain currently visible records. Readers use the same build and pass zero for
initialization. They update the consumer position. Keep the mapping live and
its size fixed. The producer owns unlinking. [tests/shm.c](../tests/shm.c)
shows the entire handshake.

A fork child starts quiet. Prefer exec after multithreaded fork. If the host
can safely resume tracing, reinitialize with `rupti_child_init` under exclusive
access, fresh callbacks and a valid context. Inherited tickets and event
handles cannot be reused. For raw fork paths call `rupti_after_fork` yourself.

Keep callbacks nonblocking and allocation-free. Avoid CUDA calls in signal
handlers. Reentry suppression can bypass tracing, but it cannot make an
arbitrary original function or callback async-signal-safe. A signal handler
can submit a caller-stamped, ring-only record such as kind 99 after setup.
Use eager binding and keep mappings and callback tables stable.
