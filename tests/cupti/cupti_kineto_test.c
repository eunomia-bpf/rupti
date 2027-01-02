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
static U stream_id, graph_raw[128], graph_id[128];
static U handle_id(uintptr_t raw) {
  U id;
  OK(cuptiGetGraphId((Handle)raw, &id));
  assert(id);
  return id;
}
static U context_id(void) {
  U id;
  OK(cuptiGetContextId((Handle)8, &id));
  assert(id);
  return id;
}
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
         info->uid == context_id());
  if (!info->site) {
    assert(info->id == ++calls && !info->result && calls < 128);
    if ((domain == 1 && id == 514) || (domain == 2 && id == 311)) {
      Handle exec = *(Handle const *)info->params;
      graph_raw[calls] = (uintptr_t)exec;
      OK(cuptiGetGraphExecId(exec, &graph_id[calls]));
    }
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
    assert(word(p, 40) == 2 && word(p, 44) == context_id() && word(p, 48) == stream_id);
    const char *name = (const char *)wide(p, 104);
    assert(word(p, 156) == graph_id[id]);
    U graph = graph_raw[id];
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
      assert(graph == 88 && wide(p, 144) == 55 && api[id] == 514);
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
    assert(word(p, 32) == 2 && word(p, 36) == context_id() && word(p, 40) == stream_id);
    if (k == 1)
      assert(p[4] == 1 && p[6] == 3 && p[7] == 1 && word(p, 48) == id &&
             (PROFILE == 12 || wide(p, 88) == 1));
    else
      assert(word(p, 4) == 42 && word(p, 48) == 0x30001);
    break;
  case 36:
    assert(word(p, 16) == handle_id(77) && wide(p, 40) > BASE && wide(p, 48) == sequence);
    break;
  case 38:
    id = word(p, 24);
    assert(id && id <= calls && api[id] && wide(p, 8) > BASE &&
           wide(p, 16) >= wide(p, 8));
    if (word(p, 4) == 2)
      assert(word(p, 36) == handle_id(77) && (PROFILE == 12 || wide(p, 40) == sequence));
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
  // Anchor, first start and one end per kernel (zero per-launch cuEventQuery).
  assert(now[0] == base[0] && now[1] == base[1] + 397);
  // Context metadata is now captured at bind time.
  assert(now[2] == base[2] && now[3] == base[3]);
  assert(now[4] == base[4]);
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
  assert(now[0] == base[0] && now[5] == base[5]);
  ready(1);
  OK(cuptiActivityFlushAll(1));
  stats(now);
  assert(samples == capacity + 6 + batch && now[4] == base[4]);
  assert(now[0] - base[0] == batch && now[5] - base[5] == batch + 1);

  ready(0);
  stats(base);
  for (U i = 0; i < pressure; i++)
    OK(LAUNCH());
  stats(now);
  assert(now[0] == base[0] && now[5] == base[5]);
  ready(1);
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
#include "profiler_params.h"

static void sampling(void) {
    ProfilerInitialize init = {sizeof init, NULL};
    OK(cuptiProfilerInitialize(&init));
    ProfilerHostInitialize host = {sizeof host, NULL, 1, "GH100", NULL, NULL};
    OK(cuptiProfilerHostInitialize(&host));
    const char *names[] = {"sm__cycles_active.sum", "gpu__time_duration.sum",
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
            sizeof setup, NULL, object, image.configImageSize, config, 4096, 50000, 1, 0};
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
        PmSamplingGetCounterDataInfo info = {sizeof info, NULL, data, n, 0, 0, 0};
        OK(cuptiPmSamplingStart(&start));
        for (int i = 0; i < 100 && info.numCompletedSamples < 2; ++i) {
            usleep(1000);
            OK(cuptiPmSamplingDecodeData(&decode));
            OK(cuptiPmSamplingGetCounterDataInfo(&info));
        }
        OK(cuptiPmSamplingStop(&stop));
        OK(cuptiPmSamplingDecodeData(&decode));
        OK(cuptiPmSamplingGetCounterDataInfo(&info));
        assert(info.numTotalSamples == 2 && info.numCompletedSamples == 2);
        PmSamplingCounterDataGetSampleInfo sample = {sizeof sample, NULL, object, data, n, 0, 0, 0};
        OK(cuptiPmSamplingCounterDataGetSampleInfo(&sample));
        assert(sample.endTimestamp - sample.startTimestamp == 500);
        double values[5] = {0};
        ProfilerHostEvaluateToGpuValues evaluate = {
            sizeof evaluate, NULL, host.pHostObject, data, n, 0, names, 5, values};
        OK(cuptiProfilerHostEvaluateToGpuValues(&evaluate));
        // names[3] is dram__bytes.sum over raw 32-byte sectors.
        for (U i = 0; i < 5; ++i)
            assert(values[i] == (i == 1 ? 500 : i == 3 ? 128 : i + 1));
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
        if (kind == 49) assert(wide(cursor, 24) == 128 && word(cursor, 56) == context_id());
        if (kind == 37) assert(word(cursor, 8) == stream_id);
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
    assert(id == handle_id(8));
    OK(cuptiGetGraphExecId((Handle)88, &id));
    assert(id == handle_id(88));
    OK(cuptiGetGraphNodeId((Handle)2000, &value));
    assert(value == 2000);
    OK(cuptiGetStreamId(NULL, STREAM, &id));
    assert(id == stream_id);
    OK(cuptiGetStreamIdEx(NULL, NULL, 1, &id));
    assert(id);
    OK(cuptiGetTimestamp(&value));
    assert(value);
    OK(cuptiDeviceGetChipName(&chip));
    assert(!strcmp(chip.name, "GH100"));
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
    // Issue #85: non-etbl LD_PRELOAD graph-exec update APIs must refresh without drops.
    int (*set_kn)(Handle, Handle, const void *) = dlsym(RTLD_DEFAULT, "cuGraphExecKernelNodeSetParams");
    int (*upd_v1)(Handle, Handle, Handle *, int *) = dlsym(RTLD_DEFAULT, "cuGraphExecUpdate");
    int (*upd_v2)(Handle, Handle, void *) = dlsym(RTLD_DEFAULT, "cuGraphExecUpdate_v2");
    assert(set_kn && upd_v1 && upd_v2);
    struct { Handle f; Dim grid, block; U shared; Handle *args, *extra; } upd_kp = {
        (Handle)78, {7, 2, 3}, {32, 4, 1}, 16, NULL, NULL};
    OK(set_kn(exec, (Handle)2100, &upd_kp));
    Handle err_node = NULL;
    int upd_res = -1;
    OK(upd_v1(exec, (Handle)8, &err_node, &upd_res));
    assert(upd_res == 0);
    int upd_info[8] = {-1};
    OK(upd_v2(exec, (Handle)8, upd_info));
    assert(upd_info[0] == 0);
    OK(cuGraphLaunch(exec, STREAM));
    OK(cuCtxSynchronize());
    OK(cuptiActivityFlushAll(1));
    assert(extra[10] == 20 * 8);
    OK(cuGraphExecDestroy(exec));
    assert(notices[3][19] == 1);
    OK(cuptiUnsubscribe(sub));
    OK(cuptiFinalize());
}


// Issue #8 regression: dlopen("libcuda.so.1", RTLD_LOCAL) + dlsym() interception.
static U dlsym_drivers, dlsym_kernels;
static void dlsym_done(Handle ctx, U stream, uint8_t *p, size_t capacity, size_t n) {
  (void)ctx; (void)stream; (void)capacity;
  void *cursor = NULL;
  int rc;
  while (!(rc = cuptiActivityGetNextRecord(p, n, &cursor))) {
    U kind = word(cursor, 0);
    if (kind == 4) dlsym_drivers++;
    if (kind == 10) dlsym_kernels++;
  }
  assert(rc == 12);
  free(p);
}
static void dlsym_interception(const char *driver_path) {
  Handle h = dlopen(driver_path, RTLD_LAZY | RTLD_LOCAL);
  assert(h);
  Handle (*raw_launch)(void) = dlsym(h, "mock_raw_launch");
  Handle (*raw_gpa)(void) = dlsym(h, "mock_raw_gpa");
  void (*ready)(U) = dlsym(h, "mock_ready");
  assert(raw_launch && raw_gpa && ready);
  typedef int (*LaunchFn)(Handle, U, U, U, U, U, U, U, Handle, Handle *, Handle *);
  typedef int (*GpaV2Fn)(const char *, Handle *, int, Q, int *);
  typedef int (*LaunchExFn)(const rupti_launch_config *, Handle, Handle *, Handle *);
  LaunchFn fn_launch = (LaunchFn)dlsym(h, "cuLaunchKernel");
  GpaV2Fn fn_gpa = (GpaV2Fn)dlsym(h, "cuGetProcAddress_v2");
  assert((Handle)fn_launch != raw_launch() && (Handle)fn_gpa != raw_gpa());
  Handle ex_ptr = NULL;
  int st = -1;
  OK(fn_gpa("cuLaunchKernelEx", &ex_ptr, 12000, 0, &st));
  assert(!st && ex_ptr && ex_ptr != dlsym(h, "mock_launch_ex"));
  LaunchExFn fn_ex = (LaunchExFn)ex_ptr;

  dlsym_drivers = 0;
  dlsym_kernels = 0;
  ready(1);
  OK(cuptiActivityRegisterCallbacks(request, dlsym_done));
  OK(cuptiActivityEnable(4));
  OK(cuptiActivityEnable(10));
  OK(fn_launch((Handle)77, 7, 2, 3, 32, 4, 1, 16, STREAM, NULL, NULL));
  rupti_launch_config cfg = {{7, 2, 3}, {32, 4, 1}, 16, STREAM, NULL, 0};
  OK(fn_ex(&cfg, (Handle)77, NULL, NULL));
  OK(cuptiActivityFlushAll(1));
  assert(dlsym_drivers == 2 && dlsym_kernels == 2);
  OK(cuptiFinalize());
  dlclose(h);
}

// Issue #9 regression: float32 precision loss at 250s anchor age & periodic re-anchoring.
static Q synth_offset_ns;
static Q synth_now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (Q)ts.tv_sec * 1000000000ULL + (Q)ts.tv_nsec + synth_offset_ns;
}
static U prec_count;
static Q prec_last_start, prec_last_end, prec_last_dur;
static void prec_done(Handle ctx, U stream, uint8_t *p, size_t capacity, size_t n) {
  (void)ctx; (void)stream; (void)capacity;
  void *cursor = NULL;
  int rc;
  while (!(rc = cuptiActivityGetNextRecord(p, n, &cursor))) {
    assert(word(cursor, 0) == 10);
    Q s_ns = wide(cursor, 16), e_ns = wide(cursor, 24);
    assert(e_ns > s_ns);
    prec_last_start = s_ns;
    prec_last_end = e_ns;
    prec_last_dur = e_ns - s_ns;
    prec_count++;
  }
  assert(rc == 12);
  free(p);
}
static void precision_and_reanchor(Handle driver) {
  void (*stats)(U *) = dlsym(driver, "mock_stats");
  void (*ready)(U) = dlsym(driver, "mock_ready");
  void (*jump)(U) = dlsym(driver, "mock_jump_clock");
  void (*small)(U) = dlsym(driver, "mock_small_step");
  assert(stats && ready && jump && small);
  small(1);
  ready(1);
  prec_count = 0;
  prec_last_start = prec_last_end = prec_last_dur = 0;
  synth_offset_ns = 0;

  // Part 1: default CLOCK_MONOTONIC (ticks_per_ns == 1.0 exact) verifies
  // exact 1000 ns duration preservation at 250s float32 anchor age.
  OK(cuptiActivityRegisterCallbacks(request, prec_done));
  OK(cuptiActivityEnable(10));
  OK(LAUNCH());
  OK(cuptiActivityFlushAll(1));
  assert(prec_count == 1 && prec_last_dur == 1000ULL);

  jump(250000000U);
  OK(LAUNCH());
  OK(cuptiActivityFlushAll(1));
  assert(prec_count == 2 && prec_last_dur == 1000ULL);
  OK(cuptiFinalize());

  // Part 2: custom timestamp callback verifies periodic monotonic re-anchoring
  // after REANCHOR_NS (2s) with empty queue. Tolerate QEMU clock-rate jitter.
  prec_count = 0;
  prec_last_start = prec_last_end = prec_last_dur = 0;
  synth_offset_ns = 0;
  OK(cuptiActivityRegisterTimestampCallback(synth_now));
  OK(cuptiActivityRegisterCallbacks(request, prec_done));
  OK(cuptiActivityEnable(10));
  OK(LAUNCH());
  OK(cuptiActivityFlushAll(1));
  assert(prec_count == 1 && prec_last_dur > 0);
  Q end_before_reanchor = prec_last_end;

  U before[6], after[6];
  stats(before);
  synth_offset_ns += 3000000000ULL;
  OK(LAUNCH());
  stats(after);
  // Expect 3 cuEventRecord calls: re-anchor + start + end.
  assert(after[1] - before[1] == 3);
  OK(cuptiActivityFlushAll(1));
  assert(prec_count == 2 && prec_last_dur > 0);
  assert(prec_last_start >= end_before_reanchor);

  OK(cuptiFinalize());
  small(0);
}

// Issue #10 regression: NVTX3 InitializeInjectionNvtx2 + domains + registered strings + fork.
typedef struct {
  uint16_t version, size;
  uint32_t category;
  int32_t color_type;
  uint32_t color;
  int32_t payload_type, reserved0;
  uint64_t payload;
  int32_t message_type;
  union {
    const char *ascii;
    const void *unicode;
    void *registered;
  } message;
} TestNvtxAttr;

typedef void (*TestNvtxFn)(void);
typedef struct {
  size_t struct_size;
  int (*get_table)(uint32_t module, TestNvtxFn ***out_table, unsigned int *out_size);
} TestNvtxCbTable;
typedef struct {
  size_t struct_size;
  uint32_t version, reserved0;
  void (*set_ver)(uint32_t version);
} TestNvtxVerTable;

static TestNvtxFn core_fns[16], core2_fns[16];
static TestNvtxFn *core_ptrs[16], *core2_ptrs[16];
static uint32_t injected_nvtx_ver;
static void test_set_ver(uint32_t v) { injected_nvtx_ver = v; }
static int test_get_table(uint32_t module, TestNvtxFn ***out_table, unsigned int *out_size) {
  if (module == 1) {
    *out_table = core_ptrs;
    *out_size = 16;
    return 1;
  }
  if (module == 5) {
    *out_table = core2_ptrs;
    *out_size = 16;
    return 1;
  }
  return 0;
}
static TestNvtxCbTable test_cb_tbl = {sizeof(TestNvtxCbTable), test_get_table};
static TestNvtxVerTable test_ver_tbl = {sizeof(TestNvtxVerTable), 3, 0, test_set_ver};
static const void *test_get_export(uint32_t id) {
  if (id == 1) return &test_cb_tbl;
  if (id == 3) return &test_ver_tbl;
  return NULL;
}

static U nvtx3_markers, nvtx3_reg_seen, nvtx3_ascii_seen, nvtx3_starts, nvtx3_ends;
static void nvtx3_done(Handle ctx, U stream, uint8_t *p, size_t capacity, size_t n) {
  (void)ctx; (void)stream; (void)capacity;
  void *cursor = NULL;
  int rc;
  while (!(rc = cuptiActivityGetNextRecord(p, n, &cursor))) {
    if (word(cursor, 0) == 12) {
      nvtx3_markers++;
      U flags = word(cursor, 4);
      if (flags == 2) nvtx3_starts++;
      else if (flags == 4) nvtx3_ends++;
      const char *name = *(const char **)((uint8_t *)cursor + 40);
      if (name && !strcmp(name, "ncclAllReduce")) nvtx3_reg_seen++;
      if (name && !strcmp(name, "ncclSend")) nvtx3_ascii_seen++;
    }
  }
  assert(rc == 12);
  free(p);
}

static void nvtx3_injection(void) {
  const char *inj_path = getenv("NVTX_INJECTION64_PATH");
  assert(inj_path && !strcmp(inj_path, PROFILE == 12 ? "libcupti.so.12" : "libcupti.so.13"));
  Handle injection = dlopen(inj_path, RTLD_NOW | RTLD_LOCAL);
  assert(injection && dlsym(injection, "InitializeInjectionNvtx2") ==
                          dlsym(RTLD_DEFAULT, "InitializeInjectionNvtx2"));
  dlclose(injection);
  for (int i = 0; i < 16; i++) {
    core_fns[i] = NULL;
    core2_fns[i] = NULL;
    core_ptrs[i] = &core_fns[i];
    core2_ptrs[i] = &core2_fns[i];
  }
  injected_nvtx_ver = 0;
  int (*init_nvtx)(const void *(*)(uint32_t)) = dlsym(RTLD_DEFAULT, "InitializeInjectionNvtx2");
  assert(init_nvtx && init_nvtx(test_get_export) == 1);
  assert(injected_nvtx_ver == 3);
  assert(core_fns[1] && core_fns[2] && core_fns[4] && core_fns[5] && core_fns[7] && core_fns[8] &&
         core_fns[9] && core_fns[11]);
  assert(core2_fns[1] && core2_fns[2] && core2_fns[3] && core2_fns[4] && core2_fns[5] &&
         core2_fns[10] && core2_fns[12] && core2_fns[14]);

  void *(*dom_create)(const char *) = (void *(*)(const char *))core2_fns[12];
  void (*dom_destroy)(void *) = (void (*)(void *))core2_fns[14];
  void *(*reg_str)(void *, const char *) = (void *(*)(void *, const char *))core2_fns[10];
  void (*dom_mark)(void *, const TestNvtxAttr *) = (void (*)(void *, const TestNvtxAttr *))core2_fns[1];
  Q (*dom_start)(void *, const TestNvtxAttr *) = (Q (*)(void *, const TestNvtxAttr *))core2_fns[2];
  void (*dom_end)(void *, Q) = (void (*)(void *, Q))core2_fns[3];
  int (*dom_push)(void *, const TestNvtxAttr *) = (int (*)(void *, const TestNvtxAttr *))core2_fns[4];
  int (*dom_pop)(void *) = (int (*)(void *))core2_fns[5];
  void (*mark_ex)(const TestNvtxAttr *) = (void (*)(const TestNvtxAttr *))core_fns[1];
  int (*push_ex)(const TestNvtxAttr *) = (int (*)(const TestNvtxAttr *))core_fns[8];
  int (*pop_core)(void) = (int (*)(void))core_fns[11];

  // Domains and registered strings created before profiling starts must resolve later.
  void *nccl = dom_create("NCCL");
  assert(nccl);
  void *s_allreduce = reg_str(nccl, "ncclAllReduce");
  assert(s_allreduce);

  nvtx3_markers = nvtx3_reg_seen = nvtx3_ascii_seen = nvtx3_starts = nvtx3_ends = 0;
  OK(cuptiActivityRegisterCallbacks(request, nvtx3_done));
  OK(cuptiActivityEnable(12));

  TestNvtxAttr reg_attr = {.version = 3, .size = sizeof(TestNvtxAttr), .message_type = 3, .message = {.registered = s_allreduce}};
  TestNvtxAttr asc_attr = {.version = 3, .size = sizeof(TestNvtxAttr), .message_type = 1, .message = {.ascii = "ncclSend"}};

  dom_push(nccl, &reg_attr);
  dom_push(nccl, &asc_attr);
  dom_pop(nccl);
  dom_pop(nccl);
  dom_mark(nccl, &reg_attr);
  Q rid = dom_start(nccl, &asc_attr);
  assert(rid);
  dom_end(nccl, rid);
  push_ex(&asc_attr);
  pop_core();
  mark_ex(&asc_attr);
  dom_destroy(nccl);

  OK(cuptiActivityFlushAll(1));
  assert(nvtx3_markers == 10 && nvtx3_reg_seen == 2 && nvtx3_ascii_seen == 4);
  assert(nvtx3_starts == 4 && nvtx3_ends == 4);

  // Issue #43: message_type 0 (text == NULL) PushEx/StartEx must emit START, not END.
  nvtx3_markers = nvtx3_starts = nvtx3_ends = 0;
  TestNvtxAttr null_attr = {.version = 3, .size = sizeof(TestNvtxAttr), .message_type = 0};
  push_ex(&null_attr);
  pop_core();
  Q null_id = dom_start(nccl, &null_attr);
  assert(null_id);
  dom_end(nccl, null_id);
  OK(cuptiActivityFlushAll(1));
  assert(nvtx3_markers == 4 && nvtx3_starts == 2 && nvtx3_ends == 2);

  // Issue #43: Disable/Enable(MARKER) must drop open Push/Start state so the
  // later Pop/End emits zero orphan END records in the new phase.
  nvtx3_markers = nvtx3_starts = nvtx3_ends = 0;
  Q open_id = dom_start(nccl, &asc_attr);
  assert(open_id);
  push_ex(&asc_attr);
  OK(cuptiActivityDisable(12));
  OK(cuptiActivityEnable(12));
  pop_core();
  dom_end(nccl, open_id);
  OK(cuptiActivityFlushAll(1));
  assert(nvtx3_markers == 2 && nvtx3_starts == 2 && nvtx3_ends == 0);

  // Fork child must bypass NVTX3 emission cleanly without touching parent state.
  pid_t child = fork();
  assert(child >= 0);
  if (!child) {
    assert(dom_create("child") == NULL);
    assert(reg_str(nccl, "child") == NULL);
    dom_push(nccl, &asc_attr);
    dom_pop(nccl);
    _exit(0);
  }
  int ws = 0;
  assert(waitpid(child, &ws, 0) == child && WIFEXITED(ws) && !WEXITSTATUS(ws));
  OK(cuptiFinalize());
}


// Issue #13 regression: nested runtime->driver capture call while inside==true
// must resolve/forward instead of returning cudaErrorInitializationError (3),
// and fork children calling an unresolved CUDA symbol must also forward cleanly.
static U nested_driver_apis, nested_runtime_apis;
static void nested_done(Handle c, U s, uint8_t *b, size_t size, size_t valid) {
  (void)c;
  (void)s;
  (void)size;
  for (void *p = NULL; !cuptiActivityGetNextRecord(b, valid, &p);) {
    U kind = word(p, 0);
    if (kind == 4)
      nested_driver_apis++;
    else if (kind == 5)
      nested_runtime_apis++;
  }
  free(b);
}

static void nested_capture_and_fork_test(void) {
  // First-ever capture call in process: cuStreamBeginCapture_v2 & cuStreamEndCapture
  // have never been called directly, and profiling is disabled (mask == 0).
  Handle g = NULL;
  assert(cudaStreamBeginCapture(STREAM, 0) == 0);
  assert(cudaStreamEndCapture(STREAM, &g) == 0 && g != NULL);

  // Fork child calling a never-before-resolved CUDA symbol must forward cleanly.
  pid_t child = fork();
  assert(child >= 0);
  if (!child) {
    _exit(cudaEventRecord((Handle)99, STREAM) == 0 ? 0 : 1);
  }
  int ws = 0;
  assert(waitpid(child, &ws, 0) == child && WIFEXITED(ws) && !WEXITSTATUS(ws));
}

static void nested_capture_active_test(void) {
  // Active driver+runtime API tracing (mask != 0): nested driver call inside==true
  // must forward cleanly without double-recording driver APIs.
  nested_driver_apis = nested_runtime_apis = 0;
  OK(cuptiActivityRegisterCallbacks(request, nested_done));
  OK(cuptiActivityEnable(4));
  OK(cuptiActivityEnable(5));
  Handle g = NULL;
  assert(cudaStreamBeginCapture(STREAM, 0) == 0);
  assert(cudaStreamEndCapture(STREAM, &g) == 0 && g != NULL);
  OK(cuptiActivityDisable(4));
  OK(cuptiActivityDisable(5));
  OK(cuptiActivityFlushAll(1));
  assert(nested_runtime_apis == 2 && nested_driver_apis == 0);
  OK(cuptiFinalize());
}

// Issue #14 regression: enabling only SYNCHRONIZATION (38) must NOT implicitly
// emit CUPTI_ACTIVITY_KIND_CUDA_EVENT (36) records (for both event_time=0 and 1),
// while still updating event sequence correlation for STREAM_WAIT_EVENT.
// Issues #18 & #19 regression: __cudaLaunchKernel CBID 505/506 normalized to 211/214,
// and high-frequency runtime APIs emit expected CBIDs when RUNTIME is enabled.
static U rt_seen[512], rt_cb_seen[512];
static void rt_done(Handle ctx, U stream, uint8_t *p, size_t capacity, size_t n) {
  (void)ctx; (void)stream; (void)capacity;
  for (void *cur = NULL; !cuptiActivityGetNextRecord(p, n, &cur);) {
    if (word(cur, 0) == 5) {
      U cbid = word(cur, 4);
      assert(cbid != 505 && cbid != 506);
      if (cbid < 512) rt_seen[cbid]++;
    }
  }
  free(p);
}
static void rt_cb(Handle u, U dom, U cbid, const Info *info) {
  (void)u;
  if (dom == 2 && !info->site) {
    assert(cbid != 505 && cbid != 506);
    if (cbid < 512) rt_cb_seen[cbid]++;
  }
}
static void runtime_cbid_and_coverage(void) {
  memset(rt_seen, 0, sizeof rt_seen);
  memset(rt_cb_seen, 0, sizeof rt_cb_seen);
  int (*l505)(Handle, Dim, Dim, Handle *, size_t, Handle) = dlsym(RTLD_DEFAULT, "__cudaLaunchKernel");
  int (*l506)(Handle, Dim, Dim, Handle *, size_t, Handle) = dlsym(RTLD_DEFAULT, "__cudaLaunchKernel_ptsz");
  int (*gle)(void) = dlsym(RTLD_DEFAULT, "cudaGetLastError");
  int (*ple)(void) = dlsym(RTLD_DEFAULT, "cudaPeekAtLastError");
  int (*eq)(Handle) = dlsym(RTLD_DEFAULT, "cudaEventQuery");
  int (*dga)(int *, int, int) = dlsym(RTLD_DEFAULT, "cudaDeviceGetAttribute");
  int (*occ)(int *, const void *, int, size_t, U) =
      dlsym(RTLD_DEFAULT, "cudaOccupancyMaxActiveBlocksPerMultiprocessorWithFlags");
  int (*cap)(Handle, int *) = dlsym(RTLD_DEFAULT, "cudaStreamIsCapturing");
  int (*cap_ptsz)(Handle, int *) = dlsym(RTLD_DEFAULT, "cudaStreamIsCapturing_ptsz");
  int (*gfs)(Handle *, const void *) = dlsym(RTLD_DEFAULT, "cudaGetFuncBySymbol");
  assert(l505 && l506 && gle && ple && eq && dga && occ && cap && cap_ptsz && gfs);
  Handle sub = NULL;
  OK(cuptiSubscribe(&sub, rt_cb, NULL));
  OK(cuptiEnableDomain(1, sub, 2));
  OK(cuptiActivityRegisterCallbacks(request, rt_done));
  OK(cuptiActivityEnable(5));
  OK(l505(FUNC, GRID, BLOCK, NULL, 16, STREAM));
  OK(l506(FUNC, GRID, BLOCK, NULL, 16, STREAM));
  OK(gle());
  OK(ple());
  OK(eq((Handle)77));
  int val = 0, st = 0;
  OK(dga(&val, 1, 0));
  OK(occ(&val, FUNC, 128, 0, 0));
  OK(cap(STREAM, &st));
  OK(cap_ptsz(STREAM, &st));
  Handle fn_out = NULL;
  OK(gfs(&fn_out, FUNC));
  OK(cuptiActivityFlushAll(1));
  const U ids[] = {211, 214, 10, 11, 138, 200, 251, 317, 318, 336};
  for (size_t i = 0; i < sizeof ids / sizeof *ids; ++i)
    assert(rt_seen[ids[i]] == 1 && rt_cb_seen[ids[i]] == 1);
  OK(cuptiUnsubscribe(sub));
  OK(cuptiFinalize());
}

static U sync_types[5];
static U sync_only_events, sync_only_syncs, sync_only_wait_ev;
static Q sync_only_wait_seq;
static void sync_only_done(Handle c, U s, uint8_t *b, size_t size, size_t valid) {
  (void)c;
  (void)s;
  (void)size;
  for (void *p = NULL; !cuptiActivityGetNextRecord(b, valid, &p);) {
    U kind = word(p, 0);
    if (kind == 36)
      sync_only_events++;
    else if (kind == 38) {
      sync_only_syncs++;
      U type = word(p, 4);
      assert(type >= 1 && type <= 4);
      sync_types[type]++;
      if (word(p, 4) == 2) {
        sync_only_wait_ev = word(p, 36);
        sync_only_wait_seq = PROFILE == 12 ? 0 : wide(p, 40);
      }
    }
  }
  free(b);
}

static void sync_without_cuda_event_test(void) {
  OK(cuptiActivityRegisterCallbacks(request, sync_only_done));
  OK(cuptiActivityEnable(38));
  for (uint8_t ts = 0; ts <= 1; ++ts) {
    OK(cuptiActivityEnableCudaEventDeviceTimestamps(ts));
    sync_only_events = sync_only_syncs = sync_only_wait_ev = 0;
    sync_only_wait_seq = 0;
    OK(cudaEventRecord((Handle)77, STREAM));
    OK(cudaStreamWaitEvent(STREAM, (Handle)77, 0));
    OK(cuptiActivityFlushAll(1));
    assert(sync_only_events == 0);
    assert(sync_only_syncs == 1 && sync_only_wait_ev == handle_id(77));
    if (PROFILE != 12)
      assert(sync_only_wait_seq != 0);
  }
  // Explicitly enabling kind 36 emits CUDA_EVENT records as requested.
  OK(cuptiActivityEnableCudaEventDeviceTimestamps(0));
  OK(cuptiActivityEnable(36));
  sync_only_events = sync_only_syncs = 0;
  OK(cudaEventRecord((Handle)77, STREAM));
  OK(cudaStreamWaitEvent(STREAM, (Handle)77, 0));
  OK(cuptiActivityFlushAll(1));
  assert(sync_only_events == 1 && sync_only_syncs == 1);
  memset(sync_types, 0, sizeof sync_types);
  int (*thread_sync)(void) = dlsym(RTLD_DEFAULT, "cudaThreadSynchronize");
  int (*device_sync)(void) = dlsym(RTLD_DEFAULT, "cudaDeviceSynchronize");
  int (*event_sync)(Handle) = dlsym(RTLD_DEFAULT, "cudaEventSynchronize");
  int (*record)(Handle, Handle, U) = dlsym(RTLD_DEFAULT, "cudaEventRecordWithFlags");
  int (*ptsz)(Handle, Handle, U) = dlsym(RTLD_DEFAULT, "cudaEventRecordWithFlags_ptsz");
  assert(thread_sync && device_sync && event_sync && record && ptsz);
  OK(record((Handle)77, STREAM, 1));
  OK(ptsz((Handle)77, STREAM, 1));
  OK(event_sync((Handle)77));
  OK(cudaStreamWaitEvent(STREAM, (Handle)77, 0));
  OK(cudaStreamSynchronize(STREAM));
  OK(thread_sync());
  OK(device_sync());
  OK(cuptiActivityFlushAll(1));
  assert(sync_only_events == 3 && sync_types[1] == 1 && sync_types[2] == 1 &&
         sync_types[3] == 1 && sync_types[4] == 2);
  OK(cuptiActivityDisable(36));
  OK(cuptiActivityDisable(38));
  OK(cuptiFinalize());
}

// Issue #17 regression: cuLaunchKernel/cuLaunchKernelEx accept CUkernel handles
// where cuFuncGetName fails; the name must come from cuKernelGetName.
static U ck_named, ck_done_count;
static void ck_done(Handle ctx, U stream, uint8_t *p, size_t capacity, size_t n) {
  (void)ctx; (void)stream; (void)capacity;
  for (void *cur = NULL; !cuptiActivityGetNextRecord(p, n, &cur);) {
    assert(word(cur, 0) == 10);
    const char *name = (const char *)wide(cur, 104);
    if (!strcmp(name, "library_kernel")) ck_named++;
    ck_done_count++;
  }
  free(p);
}
static void cuda_library_names(void) {
  ck_named = ck_done_count = 0;
  OK(cuptiActivityRegisterCallbacks(request, ck_done));
  OK(cuptiActivityEnable(10));
  OK(cuLaunchKernel((Handle)78, 7, 2, 3, 32, 4, 1, 16, STREAM, NULL, NULL));
  Handle extended, address;
  int status = -1;
  OK(cuGetProcAddress_v2("cuLaunchKernelEx", &extended, 12000, 0, &status));
  assert(!status && extended && extended != dlsym(RTLD_DEFAULT, "mock_launch_ex"));
  rupti_launch_config cfg = {{7, 2, 3}, {32, 4, 1}, 16, STREAM, NULL, 0};
  OK(((rupti_launch_ex_fn)extended)(&cfg, (Handle)78, NULL, NULL));
  OK(cuptiActivityFlushAll(1));
  assert(ck_done_count == 2 && ck_named == 2);
  OK(cuptiFinalize());
  (void)address;
}

// Issue #18 regression: CUDA 13 __cudaLaunchKernel must report the public
// cudaLaunchKernel CBID (211), not 505, so Kineto names and correlates launches.
static U ul_calls, ul_ids;
static void ul_cb(Handle data, U domain, U id, const Info *info) {
  assert(data == &sub && domain == 2);
  if (info->site) return;
  ul_calls++;
  ul_ids = id;
}
static void ul_done(Handle ctx, U stream, uint8_t *p, size_t capacity, size_t n) {
  (void)ctx; (void)stream; (void)capacity;
  for (void *cur = NULL; !cuptiActivityGetNextRecord(p, n, &cur);) {
    assert(word(cur, 0) == 5 && word(cur, 4) == 211);
  }
  free(p);
}
static void runtime_launch_cbid(void) {
  ul_calls = ul_ids = 0;
  OK(cuptiSubscribe(&sub, ul_cb, &sub));
  OK(cuptiEnableCallback(1, sub, 2, 211));
  OK(cuptiActivityRegisterCallbacks(request, ul_done));
  OK(cuptiActivityEnable(5));
  OK(__cudaLaunchKernel(FUNC, GRID, BLOCK, NULL, 16, STREAM));
  OK(cuptiActivityFlushAll(1));
  assert(ul_calls == 1 && ul_ids == 211);
  OK(cuptiActivityDisable(5));
  OK(cuptiUnsubscribe(sub));
  OK(cuptiFinalize());
}

static void *thread_error(void *arg) {
  assert(!cuptiGetLastError());
  assert(cuptiActivityEnable(UINT32_MAX) == 21);
  assert(cuptiGetLastError() == 21 && !cuptiGetLastError());
  return arg;
}

static void modern_queries(void) {
  // In the zero-based order of cupti_result_index_spec.
  static const struct { int code; const char *name; } results[] = {
    {0, "CUPTI_SUCCESS"},
    {1, "CUPTI_ERROR_INVALID_PARAMETER"},
    {3, "CUPTI_ERROR_INVALID_CONTEXT"},
    {12, "CUPTI_ERROR_MAX_LIMIT_REACHED"},
    {18, "CUPTI_ERROR_QUEUE_EMPTY"},
    {19, "CUPTI_ERROR_INVALID_HANDLE"},
    {21, "CUPTI_ERROR_INVALID_KIND"},
    {27, "CUPTI_ERROR_NOT_SUPPORTED"},
    {35, "CUPTI_ERROR_INSUFFICIENT_PRIVILEGES"},
    {39, "CUPTI_ERROR_MULTIPLE_SUBSCRIBERS_NOT_SUPPORTED"},
    {2, "CUPTI_ERROR_INVALID_DEVICE"},
    {7, "CUPTI_ERROR_INVALID_OPERATION"},
    {10, "CUPTI_ERROR_PARAMETER_SIZE_NOT_SUFFICIENT"},
    {13, "CUPTI_ERROR_NOT_READY"},
    {15, "CUPTI_ERROR_NOT_INITIALIZED"},
    {17, "CUPTI_ERROR_INVALID_METRIC_NAME"},
    {46, "CUPTI_ERROR_INVALID_CHIP_NAME"},
    {8, "CUPTI_ERROR_OUT_OF_MEMORY"},
  };
  const char *msg, *name;
  for (size_t i = 0; i < sizeof results / sizeof *results; ++i) {
    OK(cuptiGetErrorMessage(results[i].code, &msg));
    OK(cuptiGetResultString(results[i].code, &name));
    assert(*msg && !strcmp(name, results[i].name));
  }
  assert(cuptiGetErrorMessage(-1, &msg) == 1 && !strcmp(msg, "Unknown CUPTI error"));
  U id, type;
  assert(cuptiGetContextId(NULL, &id) == 3);
  OK(cuptiGetContextId((Handle)8, &id));
  assert(id && id != handle_id(8));
  pthread_t thread;
  assert(!pthread_create(&thread, NULL, thread_error, NULL));
  assert(!pthread_join(thread, NULL));
  assert(cuptiGetLastError() == 3 && !cuptiGetLastError());

  int supported;
  OK(cuptiComputeCapabilitySupported(5, 9, &supported));
  assert(!supported);
  OK(cuptiComputeCapabilitySupported(6, 0, &supported));
  assert(supported);
  OK(cuptiDeviceSupported(0, &supported));
  assert(supported);
  assert(cuptiDeviceSupported(1, &supported) == 2);
  OK(cuptiDeviceVirtualizationMode(0, &type));
  assert(!type);
  OK(cuptiGetThreadIdType(&type));
  assert(type == 0);
  OK(cuptiSetThreadIdType(0));
  OK(cuptiGetThreadIdType(&type));
  assert(type == 0);
  OK(cuptiActivityFlushPeriod(25));
  OK(cuptiActivityFlushPeriod(0));
  OK(cuptiActivityEnableLatencyTimestamps(1));
  OK(cuptiActivityEnableLaunchAttributes(1));
  OK(cuptiActivityEnableAllSyncRecords(1));
  for (U attr = 0; attr <= 2; attr += 2) {
    size_t n = 0, v = attr ? 64 : 123, got = 0;
    assert(cuptiActivityGetAttribute(attr, &n, &got) == 10 && n == sizeof v && !got);
    OK(cuptiActivitySetAttribute(attr, &n, &v));
    OK(cuptiActivityGetAttribute(attr, &n, &got));
    assert(got == v);
  }
  for (U attr = 9; attr <= 17; attr += 8) {
    uint8_t enabled = 1, got = 0;
    size_t n = 1;
    OK(cuptiActivitySetAttribute(attr, &n, &enabled));
    n = 8;
    OK(cuptiActivityGetAttribute(attr, &n, &got));
    assert(n == 1 && got == 1);
  }
  assert(cuptiActivityFlush((Handle)8, UINT32_MAX, 1) == 7);
  OK(cuptiFinalize());
  OK(cuptiGetThreadIdType(&type));
  assert(type == 0);

  size_t count;
  const U *domains;
  OK(cuptiSupportedDomains(&count, &domains));
  assert(count == 5);
  char old[64], long_name[80];
  SubscriberParams params = {sizeof params, "trace", old, sizeof old};
  Handle other = NULL;
  OK(cuptiSubscribe_v2(&sub, callback, &sub, &params));
  assert(cuptiSubscribe_v2(&other, callback, NULL, &params) == 39);
  assert(!other && !strcmp(old, "CUPTI for trace"));
  OK(cuptiEnableAllDomains(1, sub));
  for (U d = 1; d <= count; ++d) {
    U on, last = d <= 2 ? 1023 : 63;
    assert(domains[d - 1] == d);
    OK(cuptiGetCallbackState(&on, sub, d, last));
    assert(on == 1);
    OK(cuptiEnableCallback(0, sub, d, last));
    OK(cuptiGetCallbackState(&on, sub, d, last));
    assert(!on);
    assert(cuptiGetCallbackState(&on, sub, d, last + 1) == 1);
  }
  OK(cuptiEnableAllDomains(0, sub));
  OK(cuptiUnsubscribe(sub));
  assert(cuptiGetCallbackState(&id, sub, 1, 1) == 19);
  OK(cuptiSubscribe(&sub, callback, &sub));
  assert(cuptiSubscribe_v2(&other, callback, NULL, &params) == 39 && !strcmp(old, "CUPTI"));
  OK(cuptiUnsubscribe(sub));
  memset(long_name, 'x', sizeof long_name - 1);
  long_name[sizeof long_name - 1] = 0;
  params.subscriberName = long_name;
  OK(cuptiSubscribe_v2(&sub, callback, &sub, &params));
  assert(cuptiSubscribe_v2(&other, callback, NULL, &params) == 39);
  assert(!memcmp(old, "CUPTI for ", 10) && old[62] == 'x' && !old[63]);
  params.oldSubscriberSize = 4;
  assert(cuptiSubscribe_v2(&other, callback, NULL, &params) == 39);
  assert(!strcmp(old, "CUP") && old[4] == 'I');
  OK(cuptiFinalize());
  OK(cuptiSubscribe_v2(&sub, callback, &sub, NULL));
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
  nested_capture_and_fork_test();
  modern_queries();
  U (*live)(void) = dlsym(driver, "mock_live");
  void (*ready)(U) = dlsym(driver, "mock_ready");
  assert(live && ready && !live());
  // Libraries cache these addresses before the first profiling range.
  Handle launch, ptsz, start, extended, address;
  int status = -1;
  Handle (*raw_launch)(void) = dlsym(driver, "mock_raw_launch");
  Handle (*raw_gpa)(void) = dlsym(driver, "mock_raw_gpa");
  assert(raw_launch && raw_gpa);
  OK(cuGetProcAddress_v2("cuLaunchKernel", &launch, 12000, 0, &status));
  assert(!status && launch && launch != raw_launch());
  assert(dlsym(driver, "cuLaunchKernel") == launch);
  assert(dlsym(driver, "cuGetProcAddress_v2") == (Handle)cuGetProcAddress_v2);
  assert((Handle)cuGetProcAddress_v2 != raw_gpa());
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
  OK(cuptiGetResultString(8, &str));
  assert(!strcmp(str, "CUPTI_ERROR_OUT_OF_MEMORY"));
  OK(cuptiGetResultString(12, &str));
  assert(!strcmp(str, "CUPTI_ERROR_MAX_LIMIT_REACHED"));
  OK(cuptiGetStreamId(NULL, STREAM, &stream_id));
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
  dlsym_interception(argv[2]);
  cuda_library_names();
  runtime_launch_cbid();
  precision_and_reanchor(driver);
  nested_capture_active_test();
  sync_without_cuda_event_test();
  runtime_cbid_and_coverage();
  nvtx3_injection();
  assert(!live());
  dlclose(driver);
  dlclose(runtime);
  printf("CUDA %u: %u APIs, %u buffers, %u kernels, %u graph nodes\n", PROFILE,
         calls, returns, kernels, graph_nodes);
}
