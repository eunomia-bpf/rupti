#include "rupti.h"
#include <assert.h>
#include <errno.h>
#include <unistd.h>
_Static_assert(sizeof(rupti_runtime_config) == 56, "runtime config");
_Static_assert(offsetof(rupti_runtime_config, stream) == 32, "stream");
static int calls;
static int launch(const void *fn, rupti_dim3 grid, rupti_dim3 block,
                  void **args, size_t shared, void *stream) {
  assert(fn == (void *)1 && grid.z == 3 && block.y == 5 && !args &&
         shared == 7 && stream == (void *)8);
  assert(errno == 87);
  errno = 88;
  calls++;
  return 0;
}
static int launch_ex(const rupti_runtime_config *c, const void *fn,
                     void **args) {
  return launch(fn, c->grid, c->block, args, c->smem, c->stream);
}
static int alloc(void **p, size_t n) {
  assert(n == 456);
  *p = (void *)42;
  return 0;
}
static int release(void *p, void *s) {
  assert(p == (void *)42 && s == (void *)9);
  return 0;
}
static int copy(void *d, const void *s, size_t n, int k, void *stream) {
  assert(d == (void *)4 && s == (void *)5 && n == 6 && k == 3 && !stream);
  return 702;
}
static int sync_device(void) { return 73; }
int main(void) {
  assert(!rupti_init(getpid(), 0, 0));
  rupti_runtime_config cfg = {{1, 2, 3}, {4, 5, 6}, 7, (void *)8, 0, 0};
  errno = 87;
  assert(!rupti_cudaLaunchKernel(launch, (void *)1, cfg.grid, cfg.block, 0, 7,
                                 cfg.stream));
  assert(errno == 88 && calls == 1);
  errno = 87;
  assert(!rupti_cudaLaunchKernelExC(launch_ex, &cfg, (void *)1, 0));
  assert(errno == 88 && calls == 2);
  rupti_record r;
  for (int i = 0; i < 2; i++) {
    assert(rupti_ring_pop(&r) == 1 && r.kind == 1 && r.object == 1 &&
           r.stream == 8 && r.a == ((1ull << 32) | 2) && r.d == 7);
    assert(rupti_ring_pop(&r) == 1 && r.kind == 5);
  }
  assert(rupti_cudaMemcpyAsync(copy, (void *)4, (void *)5, 6, 3, 0) == 702);
  assert(!rupti_ring_pop(&r));
  void *p = 0;
  rupti_stats stats;
  assert(!rupti_cudaMalloc(alloc, &p, 456));
  assert(!rupti_snapshot_stats(&stats) && stats.live == 456);
  assert(!rupti_cudaFreeAsync(release, p, (void *)9));
  assert(!rupti_snapshot_stats(&stats) && !stats.live && stats.high == 456);
  assert(rupti_cudaDeviceSynchronize(sync_device) == 73);
  assert(rupti_rm_correlation(-1, 0, 0, 0) == -22);
  rupti_correlation c;
  int rc = rupti_rm_correlation(-1, 0, 0, &c);
  /* QEMU rejects an unknown ioctl before checking the descriptor. */
  assert(rc == -EBADF || rc == -ENOTTY);
  assert(errno == 88);
}
