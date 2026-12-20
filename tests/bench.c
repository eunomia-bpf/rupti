#define _GNU_SOURCE
#include "rupti.h"
#include <stdint.h>
#include <stdio.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>
static uint64_t now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC_RAW, &t);
  return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}
static int create(uint64_t *p) {
  (void)p;
  return 1;
}
static int event(uint64_t p) {
  (void)p;
  return 1;
}
static int record(uint64_t a, uint64_t b) {
  (void)a;
  (void)b;
  return 1;
}
static int elapsed(float *p, uint64_t a, uint64_t b) {
  (void)p;
  (void)a;
  (void)b;
  return 1;
}
static int launch(void *f, unsigned a, unsigned b, unsigned c, unsigned d,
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
int main(void) {
  rupti_callbacks cb = {now, create, event, record, event, elapsed};
  rupti_init(getpid(), &cb, 0);
  const unsigned n = 1000000;
  rupti_record r = {1, 0, 0, 0, 0, 0, 0, 0}, out;
  uint64_t t = now();
  for (unsigned i = 0; i < n; i++) {
    rupti_observe(r);
    rupti_ring_pop(&out);
  }
  uint64_t ring = now() - t;
  t = now();
  for (unsigned i = 0; i < n; i++) {
    rupti_cuLaunchKernel(launch, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0);
    while (rupti_ring_pop(&out) == 1) {
    }
  }
  uint64_t hooks = now() - t;
  uint64_t only = 0;
  for (unsigned batch = 0; batch < 10000; batch++) {
    t = now();
    for (unsigned j = 0; j < 128; j++)
      rupti_cuLaunchKernel(launch, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0);
    only += now() - t;
    while (rupti_ring_pop(&out) == 1) {
    }
  }
  static rupti_partial partial[2048];
  rupti_pc pc[4] = {0};
  uint8_t packet[32] = {[4] = 28};
  uint32_t tpc, drop;
  t = now();
  for (unsigned i = 0; i < n; i++)
    rupti_pc_packet(packet, partial, 0, pc, &tpc, &drop);
  printf("pc_packet_ns=%.2f ", (double)(now() - t) / n);
  struct rusage u;
  getrusage(RUSAGE_SELF, &u);
  printf("iterations=%u observe_plus_pop_ns=%.2f "
         "launch_hook_plus_drain_ns=%.2f host_hook_ns=%.2f maxrss_kib=%ld\n",
         n, (double)ring / n, (double)hooks / n, (double)only / 1280000,
         u.ru_maxrss);
}
