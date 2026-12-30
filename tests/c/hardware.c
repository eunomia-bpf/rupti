#include "rupti.h"
#include "../../benchmarks/probe/cuda_context.h"
#include <assert.h>
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
extern void mock_graph(rupti_graph *, int);
extern int cuGraphInstantiate(void **, void *, void **, char *, size_t);
extern int cuGraphLaunch(void *, void *), cuGraphExecDestroy(void *);
extern void mock_ready(int), mock_fail_destroy(void);
extern unsigned mock_count(unsigned);
static rupti_graph graph;
static rupti_partial partial[2048];
static void capture_binding(size_t size) {
  uint32_t request[12] = {11, 11, 12, 0x80};
  size_t length = size == 32 ? 6 : 8;
  size_t status = size == 32 ? 7 : 10;
  uint32_t instance = 3;
  uintptr_t params = (uintptr_t)&instance;
  memcpy(&request[4], &params, sizeof params);
  request[length] = sizeof instance;
  request[11] = UINT32_MAX;
  CudaBinding ctx = {0};
  request[status] = 1;
  allocation(&ctx, 5, request, size);
  assert(!ctx.device);
  request[status] = 0;
  if (size == 48) {
    request[9] = 1;
    allocation(&ctx, 5, request, size);
    assert(!ctx.device);
    request[9] = 0;
  }
  allocation(&ctx, 5, request, size);
  assert(ctx.fd == 5 && ctx.client == 11 && ctx.device == 12 && ctx.instance == 3);
  request[1] = 12;
  request[2] = 13;
  request[3] = 0x2080;
  allocation(&ctx, 5, request, size);
  assert(ctx.subdevice == 13);
  nv_channel_group_t group = {.engineType = 2};
  params = (uintptr_t)&group;
  memcpy(&request[4], &params, sizeof params);
  request[length] = sizeof group;
  request[2] = 14;
  request[3] = 0xa06c;
  allocation(&ctx, 5, request, size);
  assert(!ctx.tsg);
  group.engineType = 1;
  allocation(&ctx, 6, request, size);
  assert(!ctx.tsg);
  allocation(&ctx, 5, request, size);
  assert(ctx.tsg == 14);
}
static void four_devices(void) {
  CudaBinding ctx = {0};
  uint32_t request[12] = {11, 11};
  for (uint32_t instance = 0; instance < 4; ++instance) {
    uintptr_t params = (uintptr_t)&instance;
    memcpy(&request[4], &params, sizeof params);
    request[1] = 11;
    request[2] = 12 + instance;
    request[3] = 0x80;
    allocation(&ctx, 5, request, sizeof request);
    request[1] = request[2];
    request[2] = 20 + instance;
    request[3] = 0x2080;
    allocation(&ctx, 5, request, sizeof request);
  }
  nv_channel_group_t group = {.engineType = 1};
  uintptr_t params = (uintptr_t)&group;
  memcpy(&request[4], &params, sizeof params);
  request[1] = 12;
  request[2] = 30;
  request[3] = 0xa06c;
  allocation(&ctx, 5, request, sizeof request);
  assert(ctx.device == 12 && !ctx.instance && ctx.subdevice == 20 && ctx.tsg == 30);
}
static void graphs(void) {
  void *exec = 0;
  assert(rupti_graph_poll(&graph) == -1);
  mock_graph(&graph, 1);
  assert(rupti_graph_instantiate(&graph, 4, NULL, &exec, (void *)71, 0, 0, 0) == -1);
  assert(rupti_graph_instantiate(&graph, 4, cuGraphInstantiate, &exec,
                                  (void *)71, 0, 0, 0) == 42);
  assert(!graph.owner && mock_count(0) == 8 && mock_count(1) == 8);
  mock_graph(&graph, 0);
  graph.epoch = 501;
  graph.ptimer = 1000000;
  assert(!rupti_graph_instantiate(&graph, 4, cuGraphInstantiate, &exec,
                                   (void *)71, 0, 0, 0));
  errno = 123;
  assert(!rupti_graph_launch(&graph, 123, cuGraphLaunch, exec, (void *)45));
  assert(errno == 123);
  assert(!rupti_graph_poll(&graph));
  assert(graph.pending == 1);
  assert(!rupti_graph_launch(&graph, 124, cuGraphLaunch, exec, (void *)45));
  assert(graph.lost == 1);
  mock_ready(1);
  assert(rupti_graph_poll(&graph) == 1);
  assert(!rupti_graph_poll(&graph));
  rupti_record r;
  unsigned seen = 0;
  while (rupti_ring_pop(&r) == 1)
    if (r.kind == 9) {
      assert(r.object <= 4 && r.c == 1000 + r.object && r.b == 124 &&
             r.d == 501);
      assert(r.a == 100000 && r.time == 1100000 && r.stream == 45);
      seen |= 1u << r.object;
    }
  assert(seen == 30);
  mock_fail_destroy();
  assert(!rupti_graph_destroy(&graph, cuGraphExecDestroy, exec));
  assert(graph.owner && !rupti_graph_release(&graph));
  assert(mock_count(0) == 16 && mock_count(0) == mock_count(1));
  mock_graph(&graph, 0);
  graph.epoch = 0;
  assert(!rupti_graph_instantiate(&graph, 1, cuGraphInstantiate, &exec,
                                   (void *)71, 0, 0, 0));
  assert(!rupti_graph_launch(&graph, 125, cuGraphLaunch, exec, 0));
  assert(!rupti_graph_destroy(&graph, cuGraphExecDestroy, exec));
  assert(mock_count(0) == 20 && mock_count(0) == mock_count(1));
}
static void borrowed_memory_clocks(void) {
  // An invalid RM descriptor forces the CUDA attribute fallback.
  rupti_counter_source src = {.profiler.fd = INT32_MAX, .subdevice = 1, .read_end = 4};
  for (src.ordinal = 0; src.ordinal < 3; ++src.ordinal) {
    uint64_t peaks[3] = {1, 1, 0};
    assert(!rupti_pm_attach(&src));
    assert(!rupti_pm_peaks(src.ordinal, peaks));
    assert(peaks[0] == (src.ordinal == 0 ? 546112000000ULL : 0));
    assert(peaks[1] == 0 && peaks[2] != 0);
    assert(!rupti_pm_detach(src.ordinal));
    assert(rupti_pm_peaks(src.ordinal, peaks) == -ENODEV);
  }
}

int main(void) {
  borrowed_memory_clocks();
  _Static_assert(sizeof(rupti_batch) == 3980 &&
                     offsetof(rupti_batch, ops) == 12,
                 "regops");
  _Static_assert(sizeof(rupti_pma) == 56 && sizeof(rupti_cursor) == 48,
                 "stream");
  _Static_assert(sizeof(rupti_fecs_record) == 32 &&
                     sizeof(rupti_fecs_header) == 32,
                 "FECS");
  rupti_rm rm = {-1, 1, 2, 3};
  rupti_correlation correlation = {.count = 17};
  for (int fd = 0; fd <= 2; ++fd)
    assert(rupti_rm_correlation(fd, 1, 2, &correlation) == -EBADF);
  assert(correlation.count == 17);
  assert(rupti_pm_open(NULL, 0, 0, 0) == -EINVAL);
  rupti_pma stream = {.size = 4096};
  errno = 77;
  assert(rupti_pm_open(&rm, 0, 0, 0) == -EBADF &&
         rupti_pm_open(&rm, 2, 0, 0) == -EBADF);
  assert(rupti_pm_start(&rm, &stream, 1) == -EBADF);
  assert(rupti_pm_start(&rm, &stream, 2) == -EINVAL);
  assert(rupti_fecs_open(&rm, 2, 3, 4, 1024) == -EBADF);
  assert(errno == 77);
  rupti_fecs_header h = {.get = 0, .put = 0}, snapshot = {0};
  rupti_fecs_record rec = {0}, out = {0};
  int ready = 42;
  assert(rupti_fecs_pop(&rm, &h, &rec, 0, &out, &ready, &snapshot) == -EINVAL);
  assert(ready == 42 && snapshot.get == 0);
  assert(rupti_fecs_pop(&rm, &h, (void *)((char *)&rec+1), 1, &out, &ready, &snapshot) == -EINVAL);
  assert(ready == 42);
  rupti_rm empty_rm = {.fd = 3};
  assert(!rupti_fecs_pop(&empty_rm, &h, &rec, 2, &out, &ready, &snapshot) && !ready);
  h.put = 1;
  h.dropped = 4;
  assert(rupti_fecs_pop(&rm, &h, &rec, 2, &out, &ready, &snapshot) == -EBADF &&
         !ready && snapshot.dropped == 4);
  rupti_cursor c = {.available = 48};
  uint64_t result[3];
  assert(!rupti_pm_span(&c, 48, 64, result) && result[0] == 16 &&
         result[1] == 32 && result[2] == 32);
  c.overflow = 1;
  assert(rupti_pm_span(&c, 48, 64, result) == -EOVERFLOW);
  uint8_t d[32] = {0};
  uint64_t bits = 7ULL | (9ULL << 45) | (1ULL << 62);
  memcpy(d, &bits, 4);
  memcpy(d + 8, ((uint8_t *)&bits) + 4, 4);
  d[4] = 8;
  d[5] = 1;
  d[7] = 2;
  uint32_t tpc, drop;
  rupti_pc pc[4] = {{0}};
  assert(rupti_pc_packet(d, partial, 0, pc, &tpc, &drop) == 1 && !drop &&
         tpc == 257);
  assert(pc[0].pc == 112 && pc[0].reason == 4 && pc[0].active);
  rupti_hot top[2] = {{0}};
  assert(!rupti_pc_add(top, 2, 112, 9, UINT64_MAX, 0, 0));
  assert(!rupti_pc_add(top, 2, 112, 9, 1, 0, 0) &&
         top[0].samples == UINT64_MAX);
  const uint64_t words[2][2] = {{1, 2}, {7, 88}};
  rupti_record r;
  uint32_t g = 1;
  assert(rupti_report_pop(words, 2, &g, 0, 7, 42, &r) == 1 && !g &&
         r.time == 88 && r.b == 42);
  capture_binding(32);
  capture_binding(48);
  four_devices();
  graphs();
  puts("graph, DMA and RM checks passed");
}
