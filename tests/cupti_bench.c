#define _GNU_SOURCE
#include "cupti_test.h"
#include <sched.h>
#include <stdio.h>
#include <time.h>
static Q ns(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (Q)t.tv_sec * 1000000000 + t.tv_nsec;
}
static _Alignas(8) uint8_t buffer[1 << 20];
static size_t bytes;
static void request(uint8_t **p, size_t *cap, size_t *max) {
  *p = buffer;
  *cap = sizeof buffer;
  *max = 0;
}
static void done(Handle ctx, U stream, uint8_t *p, size_t cap, size_t n) {
  (void)ctx;
  (void)stream;
  (void)p;
  (void)cap;
  bytes += n;
}
typedef int (*Launch)(Handle, Dim, Dim, Handle *, size_t, Handle);
static double measure(Launch f, U n) {
  Q begin = ns();
  int rc = 0;
  for (U i = 0; i < n; i++)
    rc |= f(FUNC, GRID, BLOCK, NULL, 16, STREAM);
  Q elapsed = ns() - begin;
  assert(!rc);
  return (double)elapsed / n;
}
int main(void) {
  cpu_set_t cpu;
  CPU_ZERO(&cpu);
  int core = sched_getcpu();
  assert(core >= 0 && core < CPU_SETSIZE);
  CPU_SET(core, &cpu);
  assert(!sched_setaffinity(0, sizeof cpu, &cpu));
  const char *banks = getenv("RUPTI_GRAPH_BANKS");
  if (banks) {
    Handle exec;
    assert(!cuptiActivityRegisterCallbacks(request, done));
    assert(!cuptiActivityEnable(10));
    assert(!cuGraphInstantiate(&exec, (Handle)8, NULL, NULL, 0));
    const unsigned steps = 50000;
    if (getenv("MOCK_STAMPS") && !getenv("MOCK_STAMP_FAILURE") &&
        !getenv("RUPTI_GRAPH_TIMING")) {
      assert(!cuGraphLaunch(exec, STREAM));
      assert(!cuptiActivityFlushAll(0) && !bytes);
      void (*publish)(void) = dlsym(RTLD_DEFAULT, "publish_stamp");
      assert(publish);
      publish();
      int (*set_context)(Handle) = dlsym(RTLD_DEFAULT, "cuCtxSetCurrent");
      int (*get_context)(Handle *) = dlsym(RTLD_DEFAULT, "cuCtxGetCurrent");
      Handle current;
      assert(set_context && get_context && !set_context((Handle)12));
      assert(!cuptiActivityFlushAll(0) && bytes == 8 * 216);
      assert(!get_context(&current) && current == (Handle)12);
      assert(!set_context((Handle)8));
      bytes = 0;
    }
    Q start = ns();
    for (unsigned i = 0; i < steps; ++i) {
      assert(!cuGraphLaunch(exec, STREAM));
      assert(!cuCtxSynchronize());
    }
    assert(!cuptiActivityFlushAll(1));
    double average = (double)(ns() - start) / steps;
    assert(bytes == (size_t)steps * 8 * 216);
    assert(!cuGraphExecDestroy(exec) && !cuptiFinalize());
    printf("Mock 8-node chain, %s banks, %u records, %.2f ns/replay\n",
           banks, steps * 8, average);
    return 0;
  }
  Handle runtime = dlopen("libcudart.so.13", RTLD_NOW);
  assert(runtime);
  Launch direct = dlsym(runtime, "cudaLaunchKernel");
  assert(direct && direct != cudaLaunchKernel);
  U n = 1000000;
  measure(cudaLaunchKernel, 1000);
  double raw = measure(direct, n);
  double idle = measure(cudaLaunchKernel, n);
  Q t = ns();
  int rc = 0;
  for (U i = 0; i < n; i++) {
    rc |= cuptiActivityPushExternalCorrelationId(3, i);
    rc |= cuptiActivityPopExternalCorrelationId(3, NULL);
  }
  double pair = (double)(ns() - t) / n;
  assert(!rc);
  assert(!cuptiActivityRegisterCallbacks(request, done));
  assert(!cuptiActivityEnable(5) && !cuptiActivityEnable(10));
  double active = measure(cudaLaunchKernel, n);
  assert(!cuptiActivityFlushAll(1));
  assert(bytes == (size_t)n * (40 + 216));
  assert(!cuptiFinalize());
  printf("CPU %d, ns per call: direct %.2f, idle %.2f (delta %.2f), active "
         "%.2f, push + pop %.2f\n",
         core, raw, idle, idle - raw, active, pair);
  dlclose(runtime);
}
