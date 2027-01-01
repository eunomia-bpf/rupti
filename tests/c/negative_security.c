#include "cupti_test.h"
#include <signal.h>
#include <stdbool.h>
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>

static unsigned cases, rejected;
#define REJECT(test)                                                           \
  do {                                                                         \
    ++cases;                                                                   \
    if (test)                                                                  \
      ++rejected;                                                              \
    else                                                                       \
      fprintf(stderr, "line %d: %s\n", __LINE__, #test);                       \
  } while (0)

/* Null, misaligned and wrapping ranges. Adapt the last address for
 * objects smaller than eight bytes. */
static void *bad[] = {NULL, (void *)1, (void *)(UINTPTR_MAX - 7)};
#define EACH_BAD for (size_t i = 0; i < sizeof bad / sizeof *bad; ++i)
#ifndef PROFILE
#include "../../benchmarks/probe/pma_packet.h"
extern void mock_graph(rupti_graph *, int);
static rupti_partial states[2048];
static rupti_graph graph;
static Q now(void) {
  errno = ERANGE;
  return 1;
}

static void basic(void) {
  size_t n = rupti_ring_bytes();
  void *mem = calloc(1, n);
  assert(n && mem);
  REJECT(rupti_ring_attach(mem, 0, 1) == -1);
  REJECT(rupti_ring_attach(mem, n - 1, 1) == -1);
  REJECT(rupti_ring_attach(mem, SIZE_MAX, 1) == -1);
  assert(!rupti_ring_attach(mem, n, 1));
  rupti_record rec = {.a = 19};
  for (unsigned j = 0; j < 1024; ++j)
    assert(rupti_observe(rec) == 1);
  REJECT(rupti_observe((rupti_record){0}) == 0);
  Q t = 7;
  REJECT(!rupti_gpu_to_cpu(1, &t) && t == 7);
  REJECT(!rupti_calibrate(1, 1, 1, 2));
  REJECT(!rupti_calibrate(UINT64_MAX, 1, 0, 2));
  REJECT(!rupti_calibrate(0, UINT64_MAX, 1, 0));
  assert(rupti_calibrate(1, 1, 2, UINT64_MAX));
  REJECT(!rupti_gpu_to_cpu(0, &t) && t == 7);
  REJECT(!rupti_gpu_to_cpu(3, &t) && t == 7);
  Handle exec = NULL;
  mock_graph(&graph, 0);
  EACH_BAD {
    void *p = bad[i];
    REJECT(rupti_ring_attach(p, n, 1) == -1);
    REJECT(rupti_ring_pop(p) == -1);
    REJECT(!rupti_gpu_to_cpu(1, p));
    REJECT(rupti_graph_instantiate(p, 1, cuGraphInstantiate, &exec, FUNC, NULL,
                                   NULL, 0) == -1);
    REJECT(rupti_graph_instantiate(&graph, 1, cuGraphInstantiate, p, FUNC, NULL,
                                   NULL, 0) == -1);
    if (i)
      REJECT(rupti_graph_instantiate(&graph, 1, cuGraphInstantiate, &exec, FUNC,
                                     p, NULL, 0) == -1);
    REJECT(rupti_graph_launch(p, 1, cuGraphLaunch, FUNC, STREAM) == -1);
    REJECT(rupti_graph_poll(p) == -1);
    REJECT(rupti_graph_destroy(p, cuGraphExecDestroy, FUNC) == -1);
    REJECT(rupti_graph_release(p) == -1);
  }
  for (unsigned j = 0; j < 1024; ++j)
    assert(rupti_ring_pop(&rec) == 1 && rec.a == 19);
  assert(!rupti_ring_pop(&rec));
  REJECT(rupti_graph_launch(&graph, 1, NULL, FUNC, STREAM) == -1);
  REJECT(rupti_graph_destroy(&graph, NULL, FUNC) == -1);
  REJECT(rupti_graph_instantiate(&graph, SIZE_MAX, NULL, &exec, FUNC, NULL,
                                 NULL, 0) == -1);
  char log[8];
  REJECT(rupti_graph_instantiate(&graph, 1, cuGraphInstantiate, &exec, FUNC,
                                 NULL, log, SIZE_MAX) == -1);
  REJECT(rupti_graph_instantiate(&graph, 1, cuGraphInstantiate, &exec, FUNC,
                                 NULL, NULL, 8) == -1);
  graph.api.destroy_node = NULL;
  REJECT(rupti_graph_poll(&graph) == -1);
  REJECT(rupti_graph_release(&graph) == -1);
}

static void rm_checks(void) {
  rupti_rm r = {3, 1, 2, 3};
  rupti_counter_snapshot reading = {0};
  rupti_counter_source source = {0};
  REJECT(rupti_pm_attach(&source) == -EINVAL);
  REJECT(rupti_pm_snapshot(0, NULL, &reading) == -EINVAL);
  REJECT(rupti_pm_snapshot(0, now, &reading) == -ENODEV);
  rupti_sample sample = {0};
  rupti_correlation corr = {0};
  rupti_mapping map = {.size = 4096};
  rupti_pma stream = {.size = 4096};
  rupti_cursor cursor = {0};
  rupti_profile profile = {4, 16, 12};
  rupti_batch batch = {.count = 1, .ops = {{.offset = 4, .mask = 1}}};
  rupti_fecs_header h = {.put = 1}, snap = {0};
  rupti_fecs_record data[2] = {{0}}, out = {0};
  int ready = 0;
  uint16_t count = 1;
  uint8_t permit[3] = {0};
  Q width = 0, span[3] = {0};
  REJECT(rupti_rm_sample(3, 1, 2, NULL, &sample, &width) == -EINVAL);
  EACH_BAD {
    void *p = bad[i];
    REJECT(rupti_rm_sample(3, 1, 2, now, p, &width) == -EINVAL);
    REJECT(rupti_rm_sample(3, 1, 2, now, &sample, p) == -EINVAL);
    REJECT(rupti_rm_correlation(3, 1, 2, p) == -EINVAL);
    REJECT(rupti_rm_free(p) == -EINVAL);
    REJECT(rupti_rm_map(p, 4, &map) == -EINVAL);
    REJECT(rupti_rm_map(&r, 4, p) == -EINVAL);
    REJECT(rupti_rm_unmap(p, &map) == -EINVAL);
    REJECT(rupti_rm_unmap(&r, p) == -EINVAL);
    REJECT(rupti_pm_open(p, 0, 0, 0) == -EINVAL);
    REJECT(rupti_pm_permission(p, permit) == -EINVAL);
    rupti_topology topology = {0};
    if (p) REJECT(rupti_pm_attach(p) == -EINVAL);
    REJECT(rupti_pm_snapshot(0, now, p) == -EINVAL);
    REJECT(rupti_rm_topology(p, &topology) == -EINVAL);
    REJECT(rupti_rm_topology(&r, p) == -EINVAL);
    REJECT(rupti_pm_start(p, &stream, 0) == -EINVAL);
    REJECT(rupti_pm_start(&r, p, 0) == -EINVAL);
    REJECT(rupti_pm_stop(p, 0, 0) == -EINVAL);
    REJECT(rupti_pm_update(p, &cursor) == -EINVAL);
    REJECT(rupti_pm_update(&r, p) == -EINVAL);
    REJECT(rupti_pm_credits(p, 0, &count, 1) == -EINVAL);
    REJECT(rupti_pm_credits(&r, 0, p, 4) == -EINVAL);
    REJECT(rupti_pm_exec(p, &profile, &batch) == -EINVAL);
    REJECT(rupti_pm_exec(&r, p, &batch) == -EINVAL);
    REJECT(rupti_pm_exec(&r, &profile, p) == -EINVAL);
    REJECT(rupti_pm_span(p, 0, 32, span) == -EINVAL);
    REJECT(rupti_pm_span(&cursor, 0, 32, p) == -EINVAL);
    REJECT(rupti_pc_program(p, &profile, &batch, 0, 1, 1, &count, 1) ==
           -EINVAL);
    REJECT(rupti_pc_program(&r, p, &batch, 0, 1, 1, &count, 1) == -EINVAL);
    REJECT(rupti_pc_program(&r, &profile, p, 0, 1, 1, &count, 1) == -EINVAL);
    REJECT(rupti_pc_program(&r, &profile, &batch, 0, 1, 1, p, 4) == -EINVAL);
    REJECT(rupti_fecs_open(p, 2, 3, 4, 2) == -EINVAL);
    REJECT(rupti_fecs_enable(p, 1) == -EINVAL);
    REJECT(rupti_fecs_pop(p, &h, data, 2, &out, &ready, &snap) == -EINVAL);
    REJECT(rupti_fecs_pop(&r, p, data, 2, &out, &ready, &snap) == -EINVAL);
    REJECT(rupti_fecs_pop(&r, &h, p, 2, &out, &ready, &snap) == -EINVAL);
    REJECT(rupti_fecs_pop(&r, &h, data, 2, p, &ready, &snap) == -EINVAL);
    REJECT(rupti_fecs_pop(&r, &h, data, 2, &out,
                          i == 2 ? (void *)(UINTPTR_MAX - 3) : p,
                          &snap) == -EINVAL);
    REJECT(rupti_fecs_pop(&r, &h, data, 2, &out, &ready, p) == -EINVAL);
    rupti_fecs_state st = {.flags = 1};
    Q durations[2] = {9, 9};
    out.tag = 254;
    rupti_fecs_step(p, &out, durations);
    REJECT(durations[0] == 9 && durations[1] == 9);
    rupti_fecs_step(&st, p, durations);
    REJECT(st.flags == 1 && durations[0] == 9);
    rupti_fecs_step(&st, &out, p);
    REJECT(st.flags == 1 && !st.resets);
  }
  REJECT(rupti_pm_permission(&r, NULL) == -EINVAL);
  void *volatile end = (void *)UINTPTR_MAX;
  REJECT(rupti_pm_permission(&r, end) == -EINVAL);
#define EBAD(call)                                                             \
  do {                                                                         \
    errno = EDOM;                                                              \
    REJECT((call) == -EBADF && errno == EDOM);                                 \
  } while (0)
  for (int fd = -1; fd <= 2; ++fd) {
    EBAD(rupti_rm_map(&r, fd, &map));
    r.fd = fd;
    EBAD(rupti_rm_sample(fd, 1, 2, now, &sample, &width));
    EBAD(rupti_rm_correlation(fd, 1, 2, &corr));
    EBAD(rupti_rm_map(&r, 4, &map));
    map.address = &map;
    EBAD(rupti_rm_unmap(&r, &map));
    assert(map.address == &map);
    map.address = NULL;
    EBAD(rupti_rm_free(&r));
    EBAD(rupti_pm_open(&r, 0, 0, 0));
    EBAD(rupti_pm_permission(&r, permit));
    EBAD(rupti_pm_start(&r, &stream, 0));
    EBAD(rupti_pm_stop(&r, 0, 0));
    EBAD(rupti_pm_update(&r, &cursor));
    EBAD(rupti_pm_credits(&r, 0, &count, 1));
    batch.count = 1;
    EBAD(rupti_pm_exec(&r, &profile, &batch));
    EBAD(rupti_pc_program(&r, &profile, &batch, 0, 1, 1, &count, 1));
    EBAD(rupti_fecs_open(&r, 2, 3, 4, 2));
    EBAD(rupti_fecs_enable(&r, 1));
    EBAD(rupti_fecs_pop(&r, &h, data, 2, &out, &ready, &snap));
    h.put = 0;
    EBAD(rupti_fecs_pop(&r, &h, data, 2, &out, &ready, &snap));
    h.put = 1;
    r.fd = 3;
  }
  for (int i = 0; i < 2; ++i) {
    size_t n = i ? SIZE_MAX : 0;
    map.size = stream.size = n;
    REJECT(rupti_rm_map(&r, 4, &map) == -EINVAL);
    REJECT(rupti_rm_unmap(&r, &map) == -EINVAL);
    REJECT(rupti_pm_start(&r, &stream, 0) == -EINVAL);
    REJECT(rupti_pm_span(&cursor, 0, n, span) == -EOVERFLOW);
    REJECT(rupti_pm_credits(&r, 0, &count, n) == -EINVAL);
    REJECT(rupti_pc_program(&r, &profile, &batch, 0, 1, 1, &count, n) ==
           -EINVAL);
    batch.count = (U)n;
    REJECT(rupti_pm_exec(&r, &profile, &batch) == -EINVAL);
    REJECT(rupti_fecs_open(&r, 2, 3, 4, (U)n) == -EINVAL);
    REJECT(rupti_fecs_pop(&r, &h, data, (U)n, &out, &ready, &snap) == -EINVAL);
  }
  for (U i = 0; i < 2; ++i) {
    U invalid = i ? UINT32_MAX : 2;
    h.get = invalid;
    h.put = 0;
    REJECT(rupti_fecs_pop(&r, &h, data, 2, &out, &ready, &snap) == -EPROTO);
    h.get = 0;
    h.put = invalid;
    REJECT(rupti_fecs_pop(&r, &h, data, 2, &out, &ready, &snap) == -EPROTO);
  }
  REJECT(rupti_pm_stop(&r, 0, 2) == -EINVAL);
  REJECT(rupti_pc_stream_open(16, 0) == -EINVAL);
  REJECT(rupti_pc_stream_start(16) == -EINVAL);
  REJECT(rupti_pc_stream_start(0) == -ENODEV);
  REJECT(rupti_pc_stream_stop(16) == -EINVAL);
  REJECT(rupti_pc_stream_stop(0) == -ENODEV);
  REJECT(rupti_pc_stream_close(16) == -EINVAL);
  REJECT(rupti_pc_stream_close(0) == -ENODEV);
  {
    rupti_pc pc_out[4] = {{0}};
    size_t pc_cnt = 0;
    uint64_t pc_drop = 0;
    int pc_ov = 0;
    REJECT(rupti_pc_stream_drain(0, pc_out, 4, &pc_cnt, &pc_drop, &pc_ov) == -ENODEV);
    EACH_BAD {
      void *p = bad[i];
      REJECT(rupti_pc_stream_drain(0, p, 4, &pc_cnt, &pc_drop, &pc_ov) == -EINVAL);
      REJECT(rupti_pc_stream_drain(0, pc_out, 4, p, &pc_drop, &pc_ov) == -EINVAL);
      REJECT(rupti_pc_stream_drain(0, pc_out, 4, &pc_cnt, p, &pc_ov) == -EINVAL);
      REJECT(rupti_pc_stream_drain(0, pc_out, 4, &pc_cnt, &pc_drop, i == 2 ? (void *)(UINTPTR_MAX - 3) : p) == -EINVAL);
    }
  }
  map.size = 4096;
  map.address = (void *)(UINTPTR_MAX - 7);
  REJECT(rupti_rm_unmap(&r, &map) == -EINVAL);
  cursor.overflow = 1;
  REJECT(rupti_pm_span(&cursor, 0, 32, span) == -EOVERFLOW);
  cursor.overflow = 0;
  cursor.available = 33;
  REJECT(rupti_pm_span(&cursor, 0, 32, span) == -EOVERFLOW);
  cursor.available = 1;
  REJECT(rupti_pm_span(&cursor, 32, 32, span) == -EOVERFLOW);
  REJECT(rupti_pm_span(&cursor, UINT64_MAX, 32, span) == -EOVERFLOW);
  assert(!span[0] && !span[1] && !span[2]);
  /* A valid batch would reach the descriptor check and return -EBADF. */
  r.fd = -1;
  batch.count = 2;
  for (U op = 0; op <= 1; ++op) {
    U offsets[] = {0, 5, op ? profile.write_end : profile.read_end,
                   UINT32_MAX - 3};
    for (U j = 0; j < 4; ++j) {
      batch.ops[1] = (rupti_reg){.op = op, .offset = offsets[j], .mask = 1};
      REJECT(rupti_pm_exec(&r, &profile, &batch) == -EINVAL);
    }
  }
  batch.ops[1] = (rupti_reg){.op = 1, .offset = 4, .mask = 1, .value = 2};
  REJECT(rupti_pm_exec(&r, &profile, &batch) == -EINVAL);
  count = 2;
  REJECT(rupti_pc_program(&r, &profile, &batch, 0, 1, 1, &count, 1) == -EINVAL);
}
static void packets(void) {
  uint8_t wire[32] = {0};
  U id = 0, drop = 0, get = 0;
  rupti_pc pc[4] = {{0}};
  rupti_hot table[2] = {{0}};
  Q reports[2][2] = {{7, 11}};
  rupti_record rec = {.kind = 9};
  U image[4] = {0}, prev[4] = {5}, offsets[4] = {0, 4, 8, 12}, delta[4] = {8};
  EACH_BAD {
    void *p = bad[i], *u = i == 2 ? (void *)(UINTPTR_MAX - 3) : p;
    if (i != 1)
      REJECT(rupti_pc_packet(p, states, 1, pc, &id, &drop) == -EINVAL);
    REJECT(rupti_pc_packet(wire, p, 1, pc, &id, &drop) == -EINVAL);
    REJECT(rupti_pc_packet(wire, states, 1, p, &id, &drop) == -EINVAL);
    REJECT(rupti_pc_packet(wire, states, 1, pc, u, &drop) == -EINVAL);
    REJECT(rupti_pc_packet(wire, states, 1, pc, &id, u) == -EINVAL);
    REJECT(rupti_pc_add(p, 2, 1, 1, 1, 0, 0) == -EINVAL);
    REJECT(rupti_report_pop(p, 2, &get, 1, 7, 1, &rec) == -EINVAL);
    REJECT(rupti_report_pop(reports, 2, u, 1, 7, 1, &rec) == -EINVAL);
    REJECT(rupti_report_pop(reports, 2, &get, 1, 7, 1, p) == -EINVAL);
    REJECT(rupti_counter_deltas(p, 4, prev, offsets, delta) == -EINVAL);
    REJECT(rupti_counter_deltas(image, 4, p, offsets, delta) == -EINVAL);
    REJECT(rupti_counter_deltas(image, 4, prev, p, delta) == -EINVAL);
    REJECT(rupti_counter_deltas(image, 4, prev, offsets, p) == -EINVAL);
  }
  for (int i = 0; i < 2; ++i) {
    size_t n = i ? SIZE_MAX : 0;
    REJECT(rupti_pc_add(table, n, 1, 1, 1, 0, 0) == -EINVAL);
    REJECT(rupti_report_pop(reports, (U)n, &get, 1, 7, 1, &rec) == -EINVAL);
    REJECT(rupti_counter_deltas(image, n, prev, offsets, delta) == -EINVAL);
  }
  REJECT(rupti_report_pop(reports, 2, &get, 1, 8, 1, &rec) == -EPROTO && !get &&
         rec.kind == 9);
  REJECT(rupti_report_pop(reports, 2, &get, 2, 7, 1, &rec) == -EINVAL);
  REJECT(rupti_counter_deltas(image, 3, prev, offsets, delta) == -EINVAL);
  offsets[3] = 3;
  REJECT(rupti_counter_deltas(image, 4, prev, offsets, delta) == -EINVAL);
  assert(prev[0] == 5 && delta[0] == 8);
  REJECT(rupti_pc_packet(wire, states, 2, pc, &id, &drop) == -EINVAL);
  for (U i = 29; i <= 31; ++i) {
    wire[4] = i;
    REJECT(rupti_pc_packet(wire, states, 1, pc, &id, &drop) == -EINVAL);
  }
  uint16_t counts[] = {1};
  wire[4] = 8;
  for (size_t n = 0; n < 32; ++n)
    REJECT(sample_packet(1, wire, n, counts, 1, states, pc, &drop) ==
           -EMSGSIZE);
  wire[5] = 2;
  REJECT(sample_packet(1, wire, 32, counts, 1, states, pc, &drop) == -ERANGE);
  wire[5] = 32;
  REJECT(sample_packet(1, wire, 32, counts, 1, states, pc, &drop) == -ERANGE);
  wire[5] = 0;
  assert(!rupti_pc_packet(wire, states, 1, pc, &id, &drop) &&
         states[0].used == 8);
  wire[7] = 16;
  wire[4] = 1;
  REJECT(!rupti_pc_packet(wire, states, 1, pc, &id, &drop) && drop &&
         states[0].used == 1);
}
static void suite(void) {
  basic();
  rm_checks();
  packets();
}
#define LABEL "C ABI and DMA"
#else
static volatile sig_atomic_t signals;
#include <pthread.h>
#include <stdatomic.h>

enum { WORKERS = 8, EVENTS = 2048 };
static atomic_uint allocated, delivered, released, attempts, callbacks;
static pthread_barrier_t start;
static Handle listener;

static void provide(uint8_t **p, size_t *size, size_t *limit) {
  *size = 160;
  *limit = 3;
  *p = NULL;
  if (atomic_fetch_add(&attempts, 1) % 7) {
    *p = malloc(*size);
    assert(*p);
    ++allocated;
  }
}

static void collect(Handle ctx, U stream, uint8_t *p, size_t size, size_t used) {
  assert(!ctx && !stream && p && size == 160 && used <= 120 && !(used % 40));
  for (size_t off = 0; off < used; off += 40) {
    U kind;
    memcpy(&kind, p + off, sizeof kind);
    assert(kind == 5);
    ++delivered;
  }
  free(p);
  ++released;
}

static void count_call(Handle user, U domain, U id, const Info *info) {
  assert(!user && domain == 2 && id == 211 && info);
  ++callbacks;
}

static void *producer(void *unused) {
  pthread_barrier_wait(&start);
  for (int i = 0; i < EVENTS; ++i) {
    assert(!LAUNCH());
    if (!(i % 97))
      assert(!cuptiActivityFlushAll(0));
  }
  return unused;
}

static void *graphs(void *arg) {
  pthread_barrier_wait(&start);
  for (int i = 0; i < 128; ++i) {
    Handle exec = NULL;
    assert(!cudaGraphInstantiate(&exec, arg, 0));
    assert(exec == (Handle)((uintptr_t)arg + 1000));
    assert(!cudaGraphLaunch(exec, STREAM));
    assert(!cudaGraphExecDestroy(exec));
  }
  return NULL;
}

extern U mock_live(void);
extern void mock_ready(U);
extern void mock_destroy_hook(void (*)(void));

static void pause_destroy(void) {
  pthread_barrier_wait(&start);
  pthread_barrier_wait(&start);
}

static void *destroy_pending(void *exec) {
  assert(!cuGraphExecDestroy(exec));
  return NULL;
}

// Hold the driver in destruction with the completion event still pending.
// An overlapping flush and another graph must leave its two graph events intact.
static void pending_graph(void) {
  Handle exec, other;
  pthread_t worker;
  assert(!cuGraphInstantiate(&exec, (Handle)18, NULL, NULL, 0));
  assert(exec == (Handle)88 && mock_live() == 2);
  mock_ready(0);
  assert(!cuGraphLaunch(exec, STREAM));
  assert(!cuptiActivityFlushAll(0));
  assert(!pthread_barrier_init(&start, NULL, 2));
  mock_destroy_hook(pause_destroy);
  assert(!pthread_create(&worker, NULL, destroy_pending, exec));
  pthread_barrier_wait(&start);
  assert(!cuptiActivityFlushAll(0) && mock_live() == 3);
  assert(!cudaGraphInstantiate(&other, (Handle)150, 0));
  assert(!cudaGraphLaunch(other, STREAM));
  assert(!cudaGraphExecDestroy(other));
  U held = mock_live();
  assert(held >= 3);
  pthread_barrier_wait(&start);
  assert(!pthread_join(worker, NULL));
  assert(mock_live() == held - 2);
  mock_destroy_hook(NULL);
  assert(!pthread_barrier_destroy(&start));
  mock_ready(1);
}

static void graph_buffer(uint8_t **p, size_t *size, size_t *limit) {
  *size = 4096;
  *limit = 0;
  *p = malloc(*size);
  assert(*p);
}
static void graph_done(Handle ctx, U stream, uint8_t *p, size_t size, size_t used) {
  assert(!ctx && !stream && p && used <= size);
  free(p);
}
static void teardown(void) {
  pthread_t left, right;
  assert(!cuptiActivityRegisterCallbacks(graph_buffer, graph_done));
  assert(!cuptiActivityEnable(10));
  if (getenv("RUPTI_GRAPH_NODE_BUDGET"))
    pending_graph();
  assert(!pthread_barrier_init(&start, NULL, 3));
  assert(!pthread_create(&left, NULL, graphs, (Handle)150));
  assert(!pthread_create(&right, NULL, graphs, (Handle)1201));
  pthread_barrier_wait(&start);
  for (int i = 0; i < 512; ++i)
    assert(!cuptiActivityFlushAll(0));
  assert(!pthread_join(left, NULL));
  assert(!pthread_join(right, NULL));
  assert(!pthread_barrier_destroy(&start));
  assert(!cuptiActivityFlushAll(1));
  assert(!cuptiFinalize());
  assert(!mock_live());
}

static void stress(void) {
  pthread_t writers[WORKERS];
  assert(!cuptiSubscribe(&listener, count_call, NULL));
  assert(!cuptiActivityRegisterCallbacks(provide, collect));
  assert(!cuptiActivityEnable(5));
  assert(!cuptiEnableCallback(1, listener, 2, 211));
  assert(!LAUNCH());
  assert(!pthread_barrier_init(&start, NULL, WORKERS + 1));
  for (int i = 0; i < WORKERS; ++i)
    assert(!pthread_create(&writers[i], NULL, producer, NULL));
  pthread_barrier_wait(&start);
  pid_t child = fork();
  assert(child >= 0);
  if (!child) {
    alarm(10);
    unsigned before = callbacks;
    _exit(LAUNCH() || before != callbacks || cuptiActivityFlushAll(1) != 12 ||
          cuptiActivityPushExternalCorrelationId(1, 1) != 12 || cuptiFinalize() != 12);
  }
  int status;
  assert(waitpid(child, &status, 0) == child && WIFEXITED(status) && !WEXITSTATUS(status));
  for (int i = 0; i < 256; ++i) {
    if (i % 16 == 0) {
      assert(!cuptiUnsubscribe(listener));
      assert(!cuptiSubscribe(&listener, count_call, NULL));
    }
    assert(!cuptiEnableCallback(i & 1, listener, 2, 211));
    assert(!cuptiActivityFlushAll(0));
  }
  for (int i = 0; i < WORKERS; ++i)
    assert(!pthread_join(writers[i], NULL));
  assert(!pthread_barrier_destroy(&start));
  assert(!cuptiActivityFlushAll(1));
  size_t lost;
  assert(!cuptiActivityGetNumDroppedRecords(NULL, 0, &lost));
  assert(callbacks && delivered && lost && allocated == released);
  assert(delivered + lost == WORKERS * EVENTS + 1);
  assert(!cuptiActivityGetNumDroppedRecords(NULL, 0, &lost) && !lost);
  assert(!cuptiUnsubscribe(listener) && !cuptiFinalize());
}

static _Alignas(8) uint8_t storage[256];
static int mode, returns, calls;
static void interrupt(int sig) {
  int saved = errno;
  if (sig == SIGUSR1 && cuptiActivityPushExternalCorrelationId(1, 1) == 12 &&
      cuptiActivityFlushAll(0) == 12 && cuptiFinalize() == 12)
    ++signals;
  errno = saved;
}
static void callback(Handle user, U domain, U id, const Info *info) {
  (void)user;
  assert(domain == 2 && id == 211);
  if (info->site || ++calls != 1)
    return;
  for (int i = 0; i < 128; ++i)
    assert(!raise(SIGUSR1));
}
static void request(uint8_t **p, size_t *size, size_t *limit) {
  *limit = 0;
  *p = mode == 3 ? NULL : storage + (mode == 1);
  *size = mode == 0 ? SIZE_MAX : mode == 2 ? 39 : 128;
}
static void done(Handle ctx, U stream, uint8_t *p, size_t size, size_t used) {
  (void)ctx;
  (void)stream;
  (void)size;
  assert(p == storage + (mode == 1));
  assert(used == (mode == 4 ? 40 : 0));
  ++returns;
}
static int (*const controls[])(void *) = {
    cuptiDeviceGetChipName,
    cuptiPmSamplingCounterDataGetSampleInfo,
    cuptiPmSamplingCounterDataImageInitialize,
    cuptiPmSamplingDecodeData,
    cuptiPmSamplingDisable,
    cuptiPmSamplingEnable,
    cuptiPmSamplingGetCounterAvailability,
    cuptiPmSamplingGetCounterDataInfo,
    cuptiPmSamplingGetCounterDataSize,
    cuptiPmSamplingSetConfig,
    cuptiPmSamplingStart,
    cuptiPmSamplingStop,
    cuptiProfilerDeInitialize,
    cuptiProfilerHostConfigAddMetrics,
    cuptiProfilerHostDeinitialize,
    cuptiProfilerHostEvaluateToGpuValues,
    cuptiProfilerHostGetSupportedChips,
    cuptiProfilerHostGetBaseMetrics,
    cuptiProfilerHostGetSubMetrics,
    cuptiProfilerHostGetMetricProperties,
    cuptiProfilerHostGetMaxNumHardwareMetricsPerPass,
    cuptiProfilerHostGetRangeName,
    cuptiProfilerHostGetConfigImage,
    cuptiProfilerHostGetConfigImageSize,
    cuptiProfilerHostGetNumOfPasses,
    cuptiProfilerHostInitialize,
    cuptiProfilerInitialize
};

static bool child_isolated(void) {
    Q stamp;
    U id;
    Q params[10] = {sizeof params};
    for (size_t i = 0; i < sizeof controls / sizeof *controls; ++i)
        if (!controls[i](params)) return false;
    int support;
    size_t n = sizeof id;
    return cuptiActivityFlush(NULL, 0, 0) == 12 && cuptiActivityFlushPeriod(10) == 12 &&
        cuptiActivityGetAttribute(9, &n, &id) == 12 && cuptiSetThreadIdType(1) == 12 &&
        cuptiGetContextId(FUNC, &id) == 12 && cuptiDeviceSupported(0, &support) == 12 &&
        cuptiDeviceVirtualizationMode(0, &id) == 12 && cuptiActivityEnableLatencyTimestamps(1) == 12 &&
        cuptiActivityEnableLaunchAttributes(1) == 12 && cuptiActivityEnableAllSyncRecords(1) == 12 &&
        cuptiGetLastError() == 0 && cuptiGetLastError() == 0 &&
        cuptiGetStreamId(NULL, STREAM, &id) && cuptiGetStreamIdEx(NULL, NULL, 1, &id) &&
        cuptiGetGraphId(FUNC, &id) && cuptiGetGraphExecId(FUNC, &id) &&
        cuptiGetGraphNodeId(FUNC, &stamp) && cuptiGetDeviceId(NULL, &id) &&
        cuptiGetTimestamp(&stamp) && cuptiActivityEnableContext(FUNC, 10) &&
        cuptiActivityDisableContext(FUNC, 10);
}

static void suite(void) {
  Handle sub = NULL, cursor = NULL;
  U id;
  int support;
  size_t size = 8;
  const U *table;
  SubscriberParams params = {.structSize = sizeof params - 1};
  REJECT(cuptiSubscribe_v2(&sub, callback, NULL, &params) == 1);
  REJECT(cuptiSubscribe_v2(&sub, NULL, NULL, NULL) == 1);
  REJECT(cuptiSupportedDomains(NULL, &table) == 1);
  REJECT(cuptiSupportedDomains(&size, NULL) == 1);
  REJECT(cuptiEnableAllDomains(1, NULL) == 19);
  REJECT(cuptiGetCallbackState(&id, NULL, 1, 1) == 19);
  REJECT(cuptiSetThreadIdType(2) == 1);
  REJECT(cuptiActivityEnableLatencyTimestamps(2) == 1);
  REJECT(cuptiActivityEnableLaunchAttributes(2) == 1);
  REJECT(cuptiActivityEnableAllSyncRecords(255) == 1);
  REJECT(cuptiActivityGetAttribute(UINT32_MAX, &size, &id) == 1);
  REJECT(cuptiActivitySetAttribute(1, &size, storage + 1) == 1);
  REJECT(cuptiActivitySetAttribute(9, &size, &id) == 1);
  REJECT(cuptiActivityFlush(NULL, 0, 2) == 1);
  REJECT(cuptiActivityGetAttribute(0, &size, storage + 1) == 1);
  REJECT(cuptiActivityGetAttribute(0, &size, NULL) == 1);
  REJECT(cuptiComputeCapabilitySupported(-1, 0, &support) == 1);
  REJECT(cuptiComputeCapabilitySupported(8, -1, &support) == 1);
  REJECT(cuptiDeviceSupported(-1, &support) == 2);
  REJECT(cuptiDeviceVirtualizationMode(-1, &id) == 2);
  REJECT(cuptiGetLastError() == 2 && !cuptiGetLastError());
  const struct {
    int (*call)(void *);
    size_t min_size;
  } discovery[] = {
    {cuptiProfilerHostGetSupportedChips, 32},
    {cuptiProfilerHostGetBaseMetrics, 48},
    {cuptiProfilerHostGetSubMetrics, 56},
    {cuptiProfilerHostGetMetricProperties, 60},
    {cuptiProfilerHostGetMaxNumHardwareMetricsPerPass, 48},
    {cuptiProfilerHostGetRangeName, 56},
  };
  for (size_t j = 0; j < sizeof discovery / sizeof *discovery; ++j) {
    Q header[8] = {discovery[j].min_size - 1};
    REJECT(discovery[j].call(header) == 1);
    header[0]++;
    header[1] = 1;
    REJECT(discovery[j].call(header) == 1);
  }
  REJECT(cuptiSubscribe(&sub, NULL, NULL) == 1);
  REJECT(cuptiActivityRegisterTimestampCallback(NULL) == 1);
  REJECT(cuptiActivityRegisterCallbacks(NULL, done) == 1);
  REJECT(cuptiActivityRegisterCallbacks(request, NULL) == 1);
  EACH_BAD {
    void *p = bad[i];
    for (size_t j = 0; j < sizeof controls / sizeof *controls; ++j)
        REJECT(controls[j](p) == 1);
    void *u = i == 2 ? (void *)(UINTPTR_MAX - 3) : p;
    REJECT(cuptiGetErrorMessage(1, p) == 1);
    REJECT(cuptiGetContextId(FUNC, u) == 1);
    REJECT(cuptiGetCallbackState(u, sub, 1, 1) == 1);
    REJECT(cuptiGetThreadIdType(u) == 1);
    REJECT(cuptiComputeCapabilitySupported(8, 0, u) == 1);
    REJECT(cuptiDeviceSupported(0, u) == 1);
    REJECT(cuptiDeviceVirtualizationMode(0, u) == 1);
    REJECT(cuptiActivityGetAttribute(9, p, &id) == 1);
    REJECT(cuptiGetTimestamp(p) == 1);
    REJECT(cuptiGetGraphNodeId(FUNC, p) == 1);
    REJECT(cuptiSubscribe(p, callback, NULL) == 1);
    REJECT(cuptiActivityGetNumDroppedRecords(NULL, 0, p) == 1);
    REJECT(cuptiActivityGetNextRecord(p, 40, &cursor) == 1);
    REJECT(cuptiActivityGetNextRecord(storage, 40, p) == 1);
    REJECT(cuptiPCSamplingEnable(p) == 1);
    REJECT(cuptiPCSamplingDisable(p) == 1);
    REJECT(cuptiPCSamplingGetConfigurationAttribute(p) == 1);
    REJECT(cuptiPCSamplingSetConfigurationAttribute(p) == 1);
    REJECT(cuptiPCSamplingStart(p) == 1);
    REJECT(cuptiPCSamplingStop(p) == 1);
    REJECT(cuptiPCSamplingGetData(p) == 1);
    REJECT(cuptiPCSamplingGetNumStallReasons(p) == 1);
    REJECT(cuptiPCSamplingGetStallReasons(p) == 1);
    REJECT(cuptiGetCubinCrc(p) == 1);
    REJECT(cuptiActivityConfigurePCSampling(NULL, p) == 1);
  }
  REJECT(cuptiActivityGetNextRecord(storage, SIZE_MAX, &cursor) == 1);
  REJECT(cuptiRegisterComputeCrcCallback(NULL) == 1);
  REJECT(cuptiActivityGetNextRecord(storage, 0, &cursor) == 12);
  REJECT(cuptiActivityGetNextRecord(storage, 3, &cursor) == 1);
  storage[0] = 5;
  REJECT(cuptiActivityGetNextRecord(storage, 39, &cursor) == 21 && !cursor);
  storage[0] = 255;
  REJECT(cuptiActivityGetNextRecord(storage, 40, &cursor) == 21 && !cursor);
  assert(!cuptiSubscribe(&sub, callback, NULL));
  REJECT(cuptiEnableAllDomains(2, sub) == 1);
  REJECT(cuptiGetCallbackState(&id, sub, 0, 1) == 1);
  REJECT(cuptiGetCallbackState(&id, sub, 6, 1) == 1);
  REJECT(cuptiGetCallbackState(&id, sub, 1, 0) == 1);
  U invalid[] = {0, 7, UINT32_MAX};
  for (U i = 0; i < 3; ++i) {
    U k = invalid[i];
    REJECT(cuptiEnableDomain(1, sub, k) == 1);
    REJECT(cuptiEnableCallback(1, sub, k, 211) == 1);
    REJECT(cuptiActivityEnable(k) == 21);
    REJECT(cuptiActivityDisable(k) == 21);
    REJECT(cuptiActivityPushExternalCorrelationId(k, 1) == 1);
    REJECT(cuptiActivityPopExternalCorrelationId(k, NULL) == 1);
  }
  for (U i = 1; i <= 64; ++i)
    assert(!cuptiActivityPushExternalCorrelationId(1, i));
  for (U i = 65; i <= 80; ++i)
    REJECT(cuptiActivityPushExternalCorrelationId(1, i) == 12);
  Q value = 0;
  for (U i = 64; i; --i)
    assert(!cuptiActivityPopExternalCorrelationId(1, &value) && value == i);
  REJECT(cuptiActivityPopExternalCorrelationId(1, &value) == 18);
  assert(signal(SIGUSR1, interrupt) != SIG_ERR);
  assert(!cuptiEnableCallback(1, sub, 2, 211));
  assert(!cuptiActivityRegisterCallbacks(request, done));
  assert(!cuptiActivityEnable(5));
  memset(storage, 0, sizeof storage);
  for (mode = 0; mode < 4; ++mode) {
    size_t drops = 0;
    assert(!LAUNCH() && !cuptiActivityFlushAll(0));
    assert(!cuptiActivityGetNumDroppedRecords(NULL, 0, &drops));
    REJECT(drops == 1 && !memcmp(storage, (uint8_t[256]){0}, 256));
  }
  REJECT(signals == 128 && calls == 4);
  assert(returns == 3 && !LAUNCH());
  pid_t pid = fork();
  assert(pid >= 0);
  if (!pid)
    _exit(!child_isolated() || LAUNCH() || calls != 5 || cuptiActivityFlushAll(1) != 12 ||
          cuptiActivityPushExternalCorrelationId(1, 1) != 12 ||
          cuptiFinalize() != 12);
  int status;
  REJECT(waitpid(pid, &status, 0) == pid && WIFEXITED(status) &&
         !WEXITSTATUS(status));
  assert(!cuptiActivityFlushAll(1) && returns == 4 && storage[0] == 5);
  assert(!cuptiUnsubscribe(sub) && !cuptiFinalize());
  for (uintptr_t i = 1; i <= 256; ++i)
    assert(!cuptiActivityEnableContext((Handle)i, 49));
  REJECT(cuptiActivityEnableContext((Handle)257, 49) == 12);
  REJECT(cuptiActivityEnableContext(NULL, 49) == 1);
  assert(!cuptiFinalize());
  stress();
  teardown();
}
#define LABEL "CUPTI"
#endif
int main(void) {
  suite();
  printf("%s negative cases: %u/%u = %.0f%%\n", LABEL, rejected, cases,
         100.0 * rejected / cases);
  return cases == 0 || cases != rejected;
}
