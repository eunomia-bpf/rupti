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
  // Anchor, first start and one end per kernel; 394 readiness checks gate chaining.
  assert(now[0] == base[0] + 394 && now[1] == base[1] + 397);
  assert(now[2] == base[2] + 1 && now[3] == base[3]);
  assert(now[4] == base[4] + 1);
  for (U i = 395; i < capacity - 1; i++)
    OK(LAUNCH());
  stats(now);
  assert(now[0] == base[0] + (capacity - 2) + 3);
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
  // When the predecessor has already completed (ready(1)), chaining must break so idle gaps
  // are never attributed to the next kernel.
  OK(cuptiActivityDisable(10));
  OK(LAUNCH());
  OK(cuptiActivityEnable(10));
  OK(LAUNCH());
  stats(now);
  assert(now[1] == base[1] + 10);
  OK(cuptiActivityFlushAll(1));
  assert(samples == capacity + 6);
  // Busy back-to-back stream chains across the entire batch.
  ready(0);
  stats(base);
  for (U i = 0; i < batch; i++)
    OK(LAUNCH());
  stats(now);
  assert(now[0] == base[0] + batch - 1 && now[5] == base[5]);
  ready(1);
  OK(cuptiActivityFlushAll(1));
  stats(now);
  assert(samples == capacity + 6 + batch && now[4] == base[4]);
  assert(now[0] - base[0] == 2 * batch - 1 && now[5] - base[5] == batch + 1);

  ready(0);
  stats(base);
  for (U i = 0; i < pressure; i++)
    OK(LAUNCH());
  stats(now);
  assert(now[0] == base[0] + pressure - 1 && now[5] == base[5]);
  ready(1);
  OK(LAUNCH());
  stats(now);
  assert(now[0] - base[0] == pressure + 64 && now[5] - base[5] == 65);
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
#include "../cupti/src/profiler_params.h"

static void sampling(void) {
    ProfilerInitialize init = {sizeof init, NULL};
    OK(cuptiProfilerInitialize(&init));
    ProfilerHostInitialize host = {sizeof host, NULL, 1, "sm_90", NULL, NULL};
    OK(cuptiProfilerHostInitialize(&host));
    const char *names[] = {"sm__cycles_active.sum", "sm__pipe_tensor_cycles_active.sum",
                           "lts__t_sectors.sum", "dram__bytes.sum", "sm__cycles_elapsed.sum"};
    ProfilerHostConfigAddMetrics metrics = {sizeof metrics, NULL, host.pHostObject, names, 5};
    OK(cuptiProfilerHostConfigAddMetrics(&metrics));
    ProfilerHostGetConfigImageSize size = {sizeof size, NULL, host.pHostObject, 0};
    OK(cuptiProfilerHostGetConfigImageSize(&size));
    uint8_t config[32];
    assert(size.configImageSize <= sizeof config);
    ProfilerHostGetConfigImage image = {
        sizeof image, NULL, host.pHostObject, size.configImageSize, config};
    OK(cuptiProfilerHostGetConfigImage(&image));
    ProfilerHostGetNumOfPasses passes = {sizeof passes, NULL, size.configImageSize, config, 0};
    OK(cuptiProfilerHostGetNumOfPasses(&passes));
    assert(passes.numOfPasses == 1);
    PmSamplingEnable enable = {sizeof enable, NULL, 0, NULL};
    int status = cuptiPmSamplingEnable(&enable);
    if (getenv("LAZY_TEST")) {
        assert(status == 27 || status == 35);
    } else {
        assert(status == 0);
        Handle object = enable.pPmSamplingObject;
        PmSamplingGetCounterAvailability available = {sizeof available, NULL, 0, 0, NULL};
        OK(cuptiPmSamplingGetCounterAvailability(&available));
        assert(available.counterAvailabilityImageSize != 0);
        PmSamplingSetConfig setup = {
            sizeof setup, NULL, object, image.configImageSize, config, 4096, 100, 1, 0};
        OK(cuptiPmSamplingSetConfig(&setup));
        PmSamplingGetCounterDataSize required = {sizeof required, NULL, object, names, 5, 2, 0};
        OK(cuptiPmSamplingGetCounterDataSize(&required));
        uint8_t data[512];
        size_t n = required.counterDataSize;
        assert(n <= sizeof data);
        PmSamplingCounterDataImageInitialize buffer = {sizeof buffer, NULL, object, n, data};
        OK(cuptiPmSamplingCounterDataImageInitialize(&buffer));
        PmSamplingStart start = {sizeof start, NULL, object};
        PmSamplingStop stop = {sizeof stop, NULL, object};
        PmSamplingDecodeData decode = {sizeof decode, NULL, object, data, n, 0, 0};
        OK(cuptiPmSamplingStart(&start));
        OK(cuptiPmSamplingDecodeData(&decode));
        OK(cuptiPmSamplingStop(&stop));
        OK(cuptiPmSamplingDecodeData(&decode));
        PmSamplingGetCounterDataInfo info = {sizeof info, NULL, data, n, 0, 0, 0};
        OK(cuptiPmSamplingGetCounterDataInfo(&info));
        assert(info.numTotalSamples == 2 && info.numCompletedSamples == 2);
        PmSamplingCounterDataGetSampleInfo sample = {sizeof sample, NULL, object, data, n, 0, 0, 0};
        OK(cuptiPmSamplingCounterDataGetSampleInfo(&sample));
        assert(sample.endTimestamp - sample.startTimestamp == 500);
        double values[5] = {0};
        ProfilerHostEvaluateToGpuValues evaluate = {
            sizeof evaluate, NULL, host.pHostObject, data, n, 0, names, 5, values};
        OK(cuptiProfilerHostEvaluateToGpuValues(&evaluate));
        for (U i = 0; i < 5; ++i) assert(values[i] == i + 1);
        evaluate.rangeIndex = SIZE_MAX;
        assert(cuptiProfilerHostEvaluateToGpuValues(&evaluate) == 1);
        PmSamplingDisable disable = {sizeof disable, NULL, object};
        OK(cuptiPmSamplingDisable(&disable));
        assert(cuptiPmSamplingStart(&start) == 19);
    }
    ProfilerHostDeinitialize release = {sizeof release, NULL, host.pHostObject};
    OK(cuptiProfilerHostDeinitialize(&release));
    ProfilerDeInitialize end = {sizeof end, NULL};
    OK(cuptiProfilerDeInitialize(&end));
}

static U extra[64], notices[6][32];
static void extra_done(Handle ctx, U stream, uint8_t *p, size_t capacity, size_t n) {
    assert(!ctx && !stream && capacity == 512 && n <= capacity);
    void *cursor = NULL;
    int rc;
    while (!(rc = cuptiActivityGetNextRecord(p, n, &cursor))) {
        U kind = word(cursor, 0);
        assert(kind < 64);
        extra[kind]++;
        if (kind == 10) {
            assert(wide(cursor, 144) >= 2000 && wide(cursor, 144) < 2008);
            assert(wide(cursor, 24) > wide(cursor, 16));
        }
        if (kind == 45) assert(wide(cursor, 16) == 128);
        if (kind == 49) assert(wide(cursor, 24) == 128 && word(cursor, 56) == 8);
        if (kind == 37) assert(word(cursor, 8) == 9);
        if (kind == 22) assert(wide(cursor, 8) == 256 && word(cursor, 44) == 1);
    }
    assert(rc == 12);
    free(p);
}

static void notice(Handle data, U domain, U id, const Info *info) {
    assert(!data && info && domain >= 3 && domain <= 5 && id < 32);
    notices[domain][id]++;
}

static void extensions(Handle driver) {
    Handle sub, stream, memory;
    U id;
    Q value;
    struct {size_t size; void *reserved; size_t device; const char *name;} chip = {0};
    chip.size = sizeof chip;
    OK(cuptiGetDeviceId((Handle)8, &id));
    assert(id == 2);
    OK(cuptiGetGraphId((Handle)8, &id));
    assert(id == 8);
    OK(cuptiGetGraphExecId((Handle)88, &id));
    assert(id == 88);
    OK(cuptiGetGraphNodeId((Handle)2000, &value));
    assert(value == 2000);
    OK(cuptiGetStreamId(NULL, STREAM, &id));
    assert(id == 9);
    OK(cuptiGetStreamIdEx(NULL, NULL, 1, &id));
    assert(id);
    OK(cuptiGetTimestamp(&value));
    assert(value);
    OK(cuptiDeviceGetChipName(&chip));
    assert(!strcmp(chip.name, "sm_90"));
    OK(cuptiSubscribe(&sub, notice, NULL));
    for (U d = 3; d <= 5; ++d) OK(cuptiEnableDomain(1, sub, d));
    OK(cuptiActivityRegisterCallbacks(request, extra_done));
    U kinds[] = {12,17,22,37,45};
    for (size_t i = 0; i < 5; ++i) OK(cuptiActivityEnable(kinds[i]));
    OK(cuptiActivityEnableContext((Handle)8, 49));
    OK(cudaMalloc(&memory, 128));
    OK(cudaFree(memory));
    OK(cuptiActivityDisableContext((Handle)8, 49));
    OK(cudaMalloc(&memory, 128));
    OK(cudaFree(memory));
    Handle first = (Handle)2000, middle, last = (Handle)2002, copy;
    OK(cuGraphAddEmptyNode(&middle, (Handle)55, &first, 1));
    OK(cuGraphAddDependencies((Handle)55, &middle, &last, 1));
    OK(cuGraphClone(&copy, (Handle)8));
    OK(cuGraphDestroy(copy));
    assert(notices[3][13] == 1 && notices[3][15] == 2);
    assert(notices[3][11] == 1 && notices[3][20] == 8 && notices[3][10] == 1);
    OK(cudaStreamCreate(&stream));
    OK(cudaMemcpyPeerAsync(memory, 2, memory, 1, 256, stream));
    OK(cudaStreamSynchronize(stream));
    OK(cudaStreamDestroy(stream));
    OK(cuCtxSynchronize());
    nvtxMarkA("instant");
    nvtxRangePushA("range");
    nvtxRangePop();
    nvtxRangeEnd(nvtxRangeStartA("async"));
    OK(cuptiActivityFlushAll(0));
    assert(extra[45] == 2 && extra[49] == 2 && extra[37] == 2);
    assert(extra[12] == 5 && extra[17] == 1 && extra[22] == 1);
    OK(cuptiActivityDisableContext((Handle)8, 17));
    OK(cuptiActivityFlushAll(0));
    assert(extra[17] == 1);
    OK(cuptiActivityDisable(17));
    OK(cuptiActivityEnableContext((Handle)8, 17));
    OK(cuptiActivityFlushAll(0));
    assert(extra[17] == 2);
    assert(notices[3][3] == 1 && notices[3][4] == 1);
    assert(notices[4][1] && notices[4][2] && notices[5][1] && notices[5][11]);
    OK(cuptiUnsubscribe(sub));
    OK(cuptiFinalize());
    if (!getenv("EXPECT_NODES")) return;
    void (*stats)(U *) = dlsym(driver, "mock_stats");
    U before[6], after[6];
    Handle exec;
    OK(cuptiActivityRegisterCallbacks(request, extra_done));
    OK(cuptiActivityEnable(10));
    OK(cuptiSubscribe(&sub, notice, NULL));
    OK(cuptiEnableCallback(1, sub, 3, 19));
    OK(cuGraphInstantiate(&exec, (Handle)8, NULL, NULL, 0));
    stats(before);
    for (U step = 0; step < 19; ++step) {
        OK(cuGraphLaunch(exec, STREAM));
        OK(cuCtxSynchronize());
        stats(after);
        if (getenv("EXPECT_BANKS") && step < 8) assert(after[5] == before[5]);
    }
    OK(cuptiActivityFlushAll(1));
    stats(after);
    assert(extra[10] == 19 * 8);
    assert(after[5] - before[5] == 19 * 9 && after[1] - before[1] == 19 * 9 + 1);
    assert(after[0] - before[0] == 19);
    OK(cuGraphExecDestroy(exec));
    assert(notices[3][19] == 1);
    OK(cuptiUnsubscribe(sub));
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
  extensions(driver);
  sampling();
  assert(!live());
  dlclose(driver);
  dlclose(runtime);
  printf("CUDA %u: %u APIs, %u buffers, %u kernels, %u graph nodes\n", PROFILE,
         calls, returns, kernels, graph_nodes);
}
