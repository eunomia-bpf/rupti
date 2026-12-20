#include "rupti.h"
#include <errno.h>
#include <stdatomic.h>
static _Atomic unsigned creates, destroys, queries, records;
static _Atomic int ready, fail_destroy;
void mock_fail_destroy(void) { fail_destroy = 1; }
uint64_t mock_now(void) {
  errno = 19;
  static _Atomic uint64_t t;
  return atomic_fetch_add(&t, 10);
}
int mock_create(uint64_t *p) {
  *p = atomic_fetch_add(&creates, 1) + 1;
  return 0;
}
int mock_destroy(uint64_t p) {
  if (atomic_exchange(&fail_destroy, 0))
    return 1;
  (void)p;
  atomic_fetch_add(&destroys, 1);
  return 0;
}
int mock_record(uint64_t p, uint64_t s) {
  errno = 21;
  (void)p;
  (void)s;
  atomic_fetch_add(&records, 1);
  return 0;
}
int mock_query(uint64_t p) {
  (void)p;
  atomic_fetch_add(&queries, 1);
  return ready ? 0 : 600;
}
int mock_elapsed(float *p, uint64_t a, uint64_t b) {
  (void)a;
  (void)b;
  *p = 0.1f;
  return 0;
}
void mock_ready(int r) { ready = r; }
unsigned mock_count(unsigned n) {
  return n == 0 ? creates : n == 1 ? destroys : n == 2 ? queries : records;
}
int cuLaunchKernel(void *f, unsigned a, unsigned b, unsigned c, unsigned d,
                   unsigned e, unsigned g, unsigned m, void *s, void **p,
                   void **x) {
  (void)f;
  (void)a;
  (void)b;
  (void)c;
  (void)d;
  (void)e;
  (void)g;
  (void)m;
  (void)s;
  (void)p;
  (void)x;
  return 0;
}
int cuLaunchKernelEx(const rupti_launch_config *c, void *f, void **p,
                     void **e) {
  (void)c;
  (void)f;
  (void)p;
  (void)e;
  return 0;
}
int cuGraphLaunch(void *g, void *s) {
  (void)g;
  (void)s;
  return 0;
}
int cuMemcpyAsync(uint64_t d, uint64_t s, size_t n, void *t) {
  (void)d;
  (void)s;
  (void)n;
  (void)t;
  return 0;
}
int cuMemAlloc(uint64_t *p, size_t n) {
  (void)n;
  *p = 123;
  return 0;
}
int cuMemFree(uint64_t p) {
  (void)p;
  return 0;
}
int cuStreamSynchronize(void *s) {
  (void)s;
  return 0;
}
int cuCtxSynchronize(void) { return 0; }
int cuModuleGetFunction(void **f, void *m, const char *n) {
  (void)m;
  (void)n;
  *f = (void *)42;
  return 0;
}
int cuMemcpyHtoDAsync(uint64_t d, const void *s, size_t n, void *t) {
  return cuMemcpyAsync(d, (uintptr_t)s, n, t);
}
int cuMemcpyDtoHAsync(void *d, uint64_t s, size_t n, void *t) {
  return cuMemcpyAsync((uintptr_t)d, s, n, t);
}
int cuMemAllocAsync(uint64_t *p, size_t n, void *s) {
  (void)s;
  return cuMemAlloc(p, n);
}
int cuMemFreeAsync(uint64_t p, void *s) {
  (void)s;
  return cuMemFree(p);
}
