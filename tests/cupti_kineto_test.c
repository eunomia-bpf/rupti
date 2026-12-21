#include "cupti_test.h"
#include <pthread.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>
#include <stdio.h>

#define OK(expr) assert((expr) == 0)
#define BASE UINT64_C(1700000000000000000)
static Q tick = BASE;
static Q now(void) {
  errno = EDOM;
  return ++tick;
}
static U calls, exits, api[128], external[128], tags[128], expected[128],
    records[40];
static U region = 41, kernels, graph_nodes, replays, requests, returns,
         limit = 3;
static Q sequence;
static Handle sub;
static volatile sig_atomic_t reentered;
static void interrupt(int signo) {
  int saved = errno;
  if (signo == SIGUSR1 && !LAUNCH() &&
      cuptiActivityPushExternalCorrelationId(3, 123) == 12 &&
      cuptiFinalize() == 12)
    reentered = 1;
  errno = saved;
}
static void callback(Handle data, U domain, U id, const Info *info) {
  assert(data == &sub && (domain == 1 || domain == 2));
  const char *name;
  OK(cuptiGetCallbackName(domain, id, &name));
  assert(!strcmp(name, info->name) && info->context == (Handle)8 &&
         info->uid == 8);
  if (!info->site) {
    assert(info->id == ++calls && !info->result && calls < 128);
    expected[calls] = region;
    *info->data = 1234 + calls;
    if (domain == 2 && id == 211) {
      if (!reentered) assert(raise(SIGUSR1) == 0 && reentered);
      assert(!strcmp(info->symbol, "runtime_kernel"));
      assert(*(Handle const *)info->params == FUNC);
    }
  } else {
    assert(info->site == 1 && *info->result == 0 &&
           *info->data == 1234 + calls && info->id == calls);
    exits++;
  }
  errno = ERANGE;
}
static U word(const uint8_t *p, size_t i) {
  U u;
  memcpy(&u, p + i, 4);
  return u;
}
static Q wide(const uint8_t *p, size_t i) {
  Q q;
  memcpy(&q, p + i, 8);
  return q;
}
static void check(uint8_t *p) {
  U k = word(p, 0), id;
  assert(k < 40);
  records[k]++;
  switch (k) {
  case 39:
    id = word(p, 16);
    assert(id && id <= calls);
    if (word(p, 4) == 3)
      external[id] = wide(p, 8);
    else {
      assert(word(p, 4) == 4 && wide(p, 8) == 987);
      tags[id]++;
    }
    break;
  case 4:
  case 5:
    id = word(p, 32);
    assert(id && id <= calls && !api[id]);
    assert(wide(p, 8) > BASE && wide(p, 8) <= wide(p, 16));
    assert(word(p, 24) && word(p, 28) && !word(p, 36));
    assert(external[id] == expected[id] && tags[id] == 1);
    api[id] = word(p, 4);
    break;
  case 10: {
    id = word(p, 92);
    assert(id && id <= calls && api[id]);
    assert(wide(p, 16) > BASE && wide(p, 24) - wide(p, 16) == 125000);
    assert(word(p, 40) == 2 && word(p, 44) == 8 && word(p, 48) == 9);
    const char *name = (const char *)wide(p, 104);
    U graph = word(p, 156);
    if (graph && !wide(p, 144)) {
      assert((api[id] == 311 || api[id] == 514) && external[id] == 41);
      assert(wide(p, 24) > wide(p, 16));
      if (graph == 88)
        assert(!strcmp(name, "<graph:1_nodes,1_kernels>"));
      else if (graph == 1150)
        assert(!strcmp(name, "<graph:150_nodes,150_kernels>"));
      else if (graph == 2201)
        assert(!strcmp(name, "<graph:1201_nodes,1200_kernels>"));
      else
        assert(graph == 1032 && !strcmp(name, "<graph:32_nodes,32_kernels>"));
      replays++;
      break;
    }
    assert(!memcmp(p + 52, &GRID, sizeof(Dim)) &&
           !memcmp(p + 64, &BLOCK, sizeof(Dim)) && word(p, 80) == 16);
    if (word(p, 156)) {
      assert(word(p, 156) == 88 && wide(p, 144) == 55 && api[id] == 514);
      graph_nodes++;
    } else
      kernels++;
    assert(!strcmp(name, api[id] == 307 || api[id] == 442 || api[id] == 652 ||
                                 api[id] == 514
                             ? "driver_kernel"
                             : "runtime_kernel"));
    break;
  }
  case 1:
  case 2:
    id = word(p, 44);
    assert(id <= calls && api[id] == (k == 1 ? 41 : 51));
    assert(wide(p, 8) == 32 && wide(p, 16) > BASE &&
           wide(p, 24) - wide(p, 16) == 125000);
    assert(word(p, 32) == 2 && word(p, 36) == 8 && word(p, 40) == 9);
    if (k == 1)
      assert(p[4] == 1 && p[6] == 3 && p[7] == 1 && word(p, 48) == id &&
             (PROFILE == 12 || wide(p, 88) == 1));
    else
      assert(word(p, 4) == 42 && word(p, 48) == 0x30001);
    break;
  case 36:
    assert(word(p, 16) == 77 && wide(p, 40) > BASE && wide(p, 48) == sequence);
    break;
  case 38:
    id = word(p, 24);
    assert(id && id <= calls && api[id] && wide(p, 8) > BASE &&
           wide(p, 16) >= wide(p, 8));
    if (word(p, 4) == 2)
      assert(word(p, 36) == 77 && (PROFILE == 12 || wide(p, 40) == sequence));
    break;
  default:
    assert(0);
  }
}
static void reject(uint8_t **p, size_t *cap, size_t *max) {
  *p = NULL;
  *cap = *max = 0;
}
static void request(uint8_t **p, size_t *cap, size_t *max) {
  requests++;
  *p = malloc(512);
  assert(*p);
  *cap = 512;
  *max = limit;
}
static void done(Handle ctx, U stream, uint8_t *p, size_t capacity, size_t n) {
  assert(!ctx && !stream && capacity == 512 && n <= capacity);
  void *cursor = NULL;
  int rc;
  U count = 0;
  while (!(rc = cuptiActivityGetNextRecord(p, n, &cursor))) {
    check(cursor);
    count++;
  }
  assert(rc == 12 && count && (!limit || count <= limit));
  free(p);
  returns++;
}
static void *other(void *arg) {
  (void)arg;
  Q value;
  assert(cuptiActivityPopExternalCorrelationId(3, &value) == 18);
  for (U i = 0; i < 64; i++)
    OK(cuptiActivityPushExternalCorrelationId(3, i));
  assert(cuptiActivityPushExternalCorrelationId(3, 99) == 12);
  for (U i = 64; i; i--) {
    OK(cuptiActivityPopExternalCorrelationId(3, &value));
    assert(value == i - 1);
  }
  return NULL;
}
static U samples;
static void timed(Handle ctx, U stream, uint8_t *p, size_t capacity, size_t n) {
  assert(!ctx && !stream && capacity == 512);
  void *cursor = NULL;
  int rc;
  while (!(rc = cuptiActivityGetNextRecord(p, n, &cursor))) {
    assert(word(cursor, 0) == 10);
    assert(wide(cursor, 24) - wide(cursor, 16) == 125000);
    samples++;
  }
  assert(rc == 12);
  free(p);
}
static void timeline(Handle driver) {
  enum { capacity = 16384, pressure = capacity - 4, batch = 50 * 320 };
  void (*stats)(U *) = dlsym(driver, "mock_stats");
  void (*ready)(U) = dlsym(driver, "mock_ready");
  void (*complete)(U) = dlsym(driver, "mock_complete");
  int (*context)(Handle) = dlsym(RTLD_DEFAULT, "cuCtxSetCurrent");
  U base[6], now[6];
  stats(base);
  ready(0);
  // A capture can begin before collection is enabled.
  OK(cuStreamBeginCapture_v2(STREAM, 0));
  OK(cuptiActivityRegisterCallbacks(request, timed));
  OK(cuptiActivityEnable(10));
  OK(LAUNCH());
  Handle g;
  OK(cuStreamEndCapture(STREAM, &g));
  stats(now);
  assert(now[3] == base[3] + 1 && now[1] == base[1]);
  OK(context((Handle)12));
  stats(base);
  for (U i = 0; i < 395; i++)
    OK(LAUNCH());
  stats(now);
  // Anchor, first start and one end per kernel.
  assert(now[0] == base[0] && now[1] == base[1] + 397);
  assert(now[2] == base[2] + 1 && now[3] == base[3]);
  assert(now[4] == base[4] + 1);
  for (U i = 395; i < capacity - 1; i++)
    OK(LAUNCH());
  stats(now);
  assert(now[0] == base[0] + 3);
  OK(LAUNCH()); // Full and still busy.
  size_t drops;
  OK(cuptiActivityGetNumDroppedRecords(NULL, 0, &drops));
  assert(drops == 1);
  // Reclaim just two slots. The next head still borrows its predecessor.
  complete(base[1] + 4);
  OK(LAUNCH());
  OK(LAUNCH());
  ready(1);
  OK(cuptiActivityFlushAll(0));
  assert(samples == capacity + 1);
  stats(now);
  assert(now[5] - base[5] == capacity + 4); // First start, busy boundary and failed reservation.

  stats(base);
  OK(LAUNCH());
  OK(cudaLaunchKernel(FUNC, GRID, BLOCK, NULL, 16, (Handle)10));
  OK(LAUNCH());
  OK(cuCtxSynchronize()); // Filtered synchronization breaks the chain.
  OK(LAUNCH());
  stats(now);
  assert(now[1] == base[1] + 8 && now[4] == base[4]);
  OK(cuptiActivityDisable(10));
  OK(LAUNCH());
  OK(cuptiActivityEnable(10));
  OK(LAUNCH());
  stats(now);
  assert(now[1] == base[1] + 10);
  OK(cuptiActivityFlushAll(1));
  assert(samples == capacity + 6);
  stats(base);
  for (U i = 0; i < batch; i++)
    OK(LAUNCH());
  stats(now);
  assert(now[0] == base[0] && now[5] == base[5]);
  OK(cuptiActivityFlushAll(1));
  stats(now);
  assert(samples == capacity + 6 + batch && now[4] == base[4]);
  assert(now[0] - base[0] == batch && now[5] - base[5] == batch + 1);

  stats(base);
  for (U i = 0; i < pressure; i++)
    OK(LAUNCH());
  stats(now);
  assert(now[0] == base[0] && now[5] == base[5]);
  OK(LAUNCH());
  stats(now);
  assert(now[0] - base[0] == 64 && now[5] - base[5] == 65);
  OK(cuptiActivityFlushAll(1));
  assert(samples == capacity + 6 + batch + pressure + 1);
  OK(context((Handle)8));
  OK(LAUNCH());
  stats(now);
  assert(now[4] == base[4]+1);
  OK(cuptiActivityGetNumDroppedRecords(NULL, 0, &drops));
  assert(!drops);
  OK(cuptiFinalize());
}
int main(int argc, char **argv) {
  assert(argc == 3);
  assert(signal(SIGUSR1, interrupt) != SIG_ERR);
  if (getenv("LAZY_TEST"))
    assert(LAUNCH() == 3);
  Handle runtime = dlopen(argv[1], RTLD_LOCAL | RTLD_NOW);
  Handle driver = dlopen(argv[2], RTLD_LOCAL | RTLD_NOW);
  assert(runtime && driver);
  U (*live)(void) = dlsym(driver, "mock_live");
  void (*ready)(U) = dlsym(driver, "mock_ready");
  assert(live && ready && !live());
  // Libraries cache these addresses before the first profiling range.
  Handle launch, ptsz, start, extended, address;
  int status = -1;
  OK(cuGetProcAddress_v2("cuLaunchKernel", &launch, 12000, 0, &status));
  assert(!status && launch && launch != dlsym(driver, "cuLaunchKernel"));
  OK(cuGetProcAddress("cuLaunchKernel", &ptsz, 12000, 2));
  assert(ptsz && ptsz != launch);
  OK(cudaGetDriverEntryPointByVersion("cuStreamBeginCapture", &start, 12000, 0,
                                      &status));
  assert(!status && start == (Handle)cuStreamBeginCapture_v2);
  OK(cudaGetDriverEntryPoint("cuLaunchKernelEx", &extended, 0, NULL));
  assert(extended && extended != dlsym(driver, "mock_launch_ex"));
  OK(cuGetProcAddress_v2("mock_live", &address, 12000, 0, &status));
  assert(!status && address == (Handle)live);
  assert(cuGetProcAddress_v2("cuLaunchKernel", &address, -1, 0, &status) == 1);
  assert(address == (Handle)live);
  OK(cuGetProcAddress_v2("cuMissing", &address, 12000, 0, &status));
  assert(!address && status == 1);
  U version;
  OK(cuptiGetVersion(&version));
  assert(version == (PROFILE == 12 ? 24 : 130001));
  const char *str;
  OK(cuptiGetResultString(12, &str));
  assert(!strcmp(str, "CUPTI_ERROR_MAX_LIMIT_REACHED"));
  OK(cuptiSubscribe(&sub, callback, &sub));
  assert(cuptiSubscribe(&sub, callback, NULL) == 39);
  OK(cuptiEnableDomain(1, sub, 1));
  OK(cuptiEnableDomain(1, sub, 2));
  OK(cuptiEnableCallback(1, sub, 2, 211));
  OK(cuptiActivityRegisterTimestampCallback(now));
  Q value;
  size_t size = 1;
  uint8_t enabled = 1;
  OK(cuptiActivitySetAttribute(9, &size, &enabled));
  OK(cuptiActivityRegisterCallbacks(request, done));
  U kinds[] = {1, 2, 4, 5, 10, 36, 38, 39};
  for (U i = 0; i < 8; i++)
    OK(cuptiActivityEnable(kinds[i]));
  OK(cuptiActivityEnableRuntimeApi(211, 1));
  OK(cuptiActivityEnableDriverApi(307, 1));
  OK(cuptiActivityEnableCudaEventDeviceTimestamps(1));
  OK(cuptiActivityPushExternalCorrelationId(3, 41));
  OK(cuptiActivityPushExternalCorrelationId(4, 987));
  pthread_t thread;
  OK(pthread_create(&thread, NULL, other, NULL));
  OK(pthread_join(thread, NULL));
  ready(0);
  errno = EIO;
  OK(LAUNCH());
  assert(errno == EIO && reentered);
  pid_t child = fork();
  assert(child >= 0);
  if (!child) _exit(LAUNCH() || calls != 1 || cuptiActivityFlushAll(0) != 12);
  int ws;
  assert(waitpid(child, &ws, 0) == child && WIFEXITED(ws) && !WEXITSTATUS(ws));
  OK(cuptiActivityFlushAll(0));
  assert(!kernels && api[1] == 211);
  ready(1);
  OK(cuptiActivityFlushAll(1));
  assert(kernels == 1);
  limit = 0;
  OK(cuptiActivityPushExternalCorrelationId(3, region = 42));
  rupti_runtime_config cfg = {GRID, BLOCK, 16, STREAM, NULL, 0};
  OK(cudaLaunchKernelExC(&cfg, FUNC, NULL));
  char src[32] = {1}, dst[32] = {0};
  OK(cudaMemcpyAsync(dst, src, sizeof src, 1, STREAM));
  assert(dst[0] == 1);
  OK(cudaMemsetAsync(dst, 42, sizeof dst, STREAM));
  assert(dst[31] == 42);
  OK(cuptiActivityPopExternalCorrelationId(3, &value));
  assert(value == 42);
  region = 41;
  Handle f, g, exec;
  OK(cuModuleGetFunction(&f, NULL, "driver_kernel"));
  OK(cuLaunchKernel(f, 7, 2, 3, 32, 4, 1, 16, STREAM, NULL, NULL));
  OK(((__typeof__(&cuLaunchKernel))launch)(f, 7, 2, 3, 32, 4, 1, 16, STREAM,
                                           NULL, NULL));
  OK(((__typeof__(&cuLaunchKernel))ptsz)(f, 7, 2, 3, 32, 4, 1, 16, STREAM, NULL,
                                         NULL));
  rupti_launch_config lc = {{7, 2, 3}, {32, 4, 1}, 16, STREAM, NULL, 0};
  OK(((rupti_launch_ex_fn)extended)(&lc, f, NULL, NULL));
  OK(((__typeof__(&cuStreamBeginCapture_v2))start)(STREAM, 0));
  OK(cuLaunchKernel(f, 7, 2, 3, 32, 4, 1, 16, STREAM, NULL, NULL));
  OK(cuStreamEndCapture(STREAM, &g));
  OK(cuGraphInstantiate(&exec, g, NULL, NULL, 0));
  OK(cuGraphLaunch(exec, STREAM));
  // Whole replays keep their metadata even after destruction and slot reuse.
  Handle large;
  OK(cudaGraphInstantiate(&large, (Handle)150, 0));
  OK(cudaGraphLaunch(large, STREAM));
  OK(cudaGraphLaunch(large, STREAM));
  OK(cudaGraphExecDestroy(large));
  OK(cudaGraphInstantiateWithFlags(&large, (Handle)1201, 1));
  OK(cuGraphLaunch(large, STREAM));
  OK(cuGraphExecDestroy(large));
  OK(cudaGraphInstantiateWithParams(&large, (Handle)32, (Handle)71));
  OK(cudaGraphLaunch(large, STREAM));
  OK(cudaGraphExecDestroy(large));
  OK(cuGraphInstantiateWithFlags(&large, (Handle)150, 1));
  OK(cuGraphLaunch(large, STREAM));
  OK(cuGraphExecDestroy(large));
  OK(cuGraphInstantiateWithParams(&large, (Handle)1201, (Handle)71));
  OK(cudaGraphLaunch(large, STREAM));
  OK(cudaGraphExecDestroy(large));
  OK(cudaEventRecord((Handle)77, STREAM));
  sequence = calls;
  OK(cudaStreamWaitEvent(STREAM, (Handle)77, 0));
  OK(cudaStreamSynchronize(STREAM));
  assert(errno == EAGAIN);
  U (*arm)(int (*)(void)) = dlsym(driver, "mock_arm");
  assert(arm && !arm(cuCtxSynchronize));
  OK(cuCtxSynchronize());
  assert(arm(cuCtxSynchronize) == 1);
  OK(cuptiActivityPopExternalCorrelationId(4, NULL));
  OK(cuptiActivityPopExternalCorrelationId(3, &value));
  assert(value == 41);
  for (U i = 0; i < 8; i++)
    OK(cuptiActivityDisable(kinds[i]));
  OK(cuptiActivityFlushAll(1));
  assert(calls == exits && records[4] + records[5] == calls);
  U splice = !!getenv("EXPECT_NODES");
  assert(records[39] == 2 * calls && kernels == 6 && graph_nodes == splice);
  assert(replays == 7 - splice);
  assert(records[1] == 1 && records[2] == 1 && records[36] == 1 &&
         records[38] == 3);
  assert(returns == requests && requests > 3);
  size_t drops;
  OK(cuptiActivityGetNumDroppedRecords(NULL, 0, &drops));
  assert(!drops);
  OK(cuptiUnsubscribe(sub));
  OK(cuCtxSynchronize());
  assert(arm(NULL) == 1);
  OK(cuGraphExecDestroy(exec));
  OK(LAUNCH());
  OK(cuptiFinalize());
  assert(!live() && requests == returns);
  OK(cuptiActivityRegisterCallbacks(reject, done));
  OK(cuptiActivityEnable(5));
  OK(cuptiActivityEnableRuntimeApi(211, 0));
  OK(LAUNCH());
  OK(cuptiActivityGetNumDroppedRecords(NULL, 0, &drops));
  assert(!drops);
  OK(cuptiActivityEnableRuntimeApi(211, 1));
  OK(LAUNCH());
  OK(cuptiActivityGetNumDroppedRecords(NULL, 0, &drops));
  assert(drops == 1);
  OK(cuptiActivityGetNumDroppedRecords(NULL, 0, &drops));
  assert(!drops);
  OK(cuptiFinalize());
  assert(cuptiActivityPopExternalCorrelationId(3, NULL) == 18);
  _Alignas(8) uint8_t malformed[48] = {39};
  void *invalid = malformed + 1;
  assert(cuptiActivityGetNextRecord(malformed, sizeof malformed, &invalid) == 1);
  assert(invalid == malformed + 1);
  invalid = NULL;
  assert(cuptiActivityGetNextRecord(malformed + 1, 8, &invalid) == 1);
  assert(cuptiActivityGetNextRecord(malformed, 3, &invalid) == 1);
  assert(!cuptiActivityGetNextRecord(malformed, 24, &invalid));
  assert(cuptiActivityGetNextRecord(malformed, 24, &invalid) == 12);
  Q short_record = 10;
  void *cursor = NULL;
  assert(cuptiActivityGetNextRecord((uint8_t *)&short_record, 8, &cursor) ==
         21);
  assert(!cursor);
  timeline(driver);
  assert(!live());
  dlclose(driver);
  dlclose(runtime);
  printf("CUDA %u: %u APIs, %u buffers, %u kernels, %u graph nodes\n", PROFILE,
         calls, returns, kernels, graph_nodes);
}
