#include "cupti_test.h"
#ifndef MOCK_DEVICE
#define MOCK_DEVICE 2
#endif
static int lookup(const char *name, Handle *out, int version, Q flags,
                  int *status) {
  if (version < 0)
    return 1;
  Handle driver = dlopen("libcuda.so.1", RTLD_LAZY | RTLD_NOLOAD);
  assert(driver);
  if (!strcmp(name, "cuLaunchKernel") && flags == 2)
    name = "cuLaunchKernel_ptsz";
  if (!strcmp(name, "cuStreamBeginCapture") && version >= 10010)
    name = "cuStreamBeginCapture_v2";
  if (!strcmp(name, "cuLaunchKernelEx"))
    name = "mock_launch_ex";
  *out = dlsym(driver, name);
  dlclose(driver);
  if (status)
    *status = *out ? 0 : 1;
  return 0;
}
static int instantiate(Handle *out, Handle g) {
  assert(g == (Handle)18 || g == (Handle)150 || g == (Handle)1201 || g == (Handle)32);
  *out = (Handle)((uintptr_t)g + 1000);
  return 0;
}
#ifdef RUNTIME
int cudaMalloc(Handle *out, size_t bytes) {
    assert(bytes == 128);
    *out = (Handle)4096;
    return 0;
}
int cudaFree(Handle p) { return p != (Handle)4096; }
int cudaStreamCreate(Handle *out) { *out = STREAM; return 0; }
int cudaStreamDestroy(Handle stream) { return stream != STREAM; }
int cudaMemcpyPeerAsync(Handle dst, int dc, Handle src, int sc, size_t bytes, Handle stream) {
    return !dst || !src || dc != 2 || sc != 1 || bytes != 256 || stream != STREAM;
}
int cudaGraphInstantiate(Handle *out, Handle g, Q flags) {
  assert(!flags);
  return instantiate(out, g);
}
int cudaGraphInstantiateWithFlags(Handle *out, Handle g, Q flags) {
  assert(flags == 1);
  return instantiate(out, g);
}
int cudaGraphInstantiateWithParams(Handle *out, Handle g, Handle params) {
  assert(params == (Handle)71);
  return instantiate(out, g);
}
int cudaGraphLaunch(Handle exec, Handle stream) {
  if (exec == (Handle)1018) {
    void (*run)(void) = dlsym(RTLD_DEFAULT, "mock_replay");
    assert(run);
    run();
  }
  assert((uintptr_t)exec > 1000 && stream == STREAM);
  return 0;
}
int cudaGraphExecDestroy(Handle exec) {
  assert((uintptr_t)exec > 1000);
  return 0;
}
int cudaGetDriverEntryPoint(const char *name, Handle *out, Q flags,
                            int *status) {
  return lookup(name, out, 13000, flags, status);
}
int cudaGetDriverEntryPointByVersion(const char *name, Handle *out, U version,
                                     Q flags, int *status) {
  return lookup(name, out, version, flags, status);
}
int cudaLaunchKernel(Handle f, Dim grid, Dim block, Handle *args, size_t bytes,
                     Handle stream) {
  assert(f == FUNC && grid.x == 7 && block.y == 4 && !args && bytes == 16 &&
         (stream == STREAM || stream == (Handle)10));
  return 0;
}
int __cudaLaunchKernel(Handle f, Dim grid, Dim block, Handle *args, size_t bytes,
                       Handle stream) {
  assert(f == FUNC && grid.x == 7 && block.y == 4 && !args && bytes == 16 &&
         (stream == STREAM || stream == (Handle)10));
  return 0;
}
int cudaLaunchKernelExC(const rupti_runtime_config *c, Handle f, Handle *args) {
  return cudaLaunchKernel(f, c->grid, c->block, args, c->smem, c->stream);
}
int __cudaLaunchKernel_ptsz(Handle f, Dim grid, Dim block, Handle *args, size_t bytes,
                            Handle stream) {
  return cudaLaunchKernel(f, grid, block, args, bytes, stream);
}
int cudaGetLastError(void) { return 0; }
int cudaPeekAtLastError(void) { return 0; }
int cudaEventQuery(Handle e) { return e ? 0 : 1; }
int cudaDeviceGetAttribute(int *v, int attr, int dev) {
  (void)attr; (void)dev;
  if (v) *v = 1;
  return 0;
}
int cudaOccupancyMaxActiveBlocksPerMultiprocessorWithFlags(int *n, const void *f, int bs,
                                                           size_t smem, U flags) {
  (void)f; (void)bs; (void)smem; (void)flags;
  if (n) *n = 4;
  return 0;
}
int cudaStreamIsCapturing(Handle s, int *status) {
  (void)s;
  if (status) *status = 0;
  return 0;
}
int cudaStreamIsCapturing_ptsz(Handle s, int *status) {
  return cudaStreamIsCapturing(s, status);
}
int cudaThreadSynchronize(void) { return 0; }
int cudaDeviceSynchronize(void) { return 0; }
int cudaEventSynchronize(Handle e) { return !e; }
int cudaEventRecordWithFlags(Handle e, Handle s, U flags) {
  return !e || s != STREAM || flags != 1;
}
int cudaEventRecordWithFlags_ptsz(Handle e, Handle s, U flags) {
  return !e || s != STREAM || flags != 1;
}
int cudaGetFuncBySymbol(Handle *out, const void *sym) {
  if (out) *out = (Handle)sym;
  return 0;
}
int cudaFuncGetName(const char **out, Handle f) {
  assert(f == FUNC);
  *out = "runtime_kernel";
  return 0;
}
int cudaMemcpyAsync(Handle dst, const void *src, size_t n, U dir, Handle s) {
  assert(s == STREAM && dir == 1);
  memcpy(dst, src, n);
  return 0;
}
int cudaMemsetAsync(Handle dst, int v, size_t n, Handle s) {
  assert(s == STREAM);
  memset(dst, v, n);
  return 0;
}
int cudaEventRecord(Handle e, Handle s) {
  assert(e && s == STREAM);
  return 0;
}
int cudaStreamWaitEvent(Handle s, Handle e, U flags) {
  assert(e && s == STREAM && !flags);
  return 0;
}
int cudaStreamSynchronize(Handle s) {
  assert(s == STREAM);
  errno = EAGAIN;
  return 0;
}
int cudaStreamBeginCapture(Handle s, U mode) {
  Handle driver = dlopen("libcuda.so.1", RTLD_LAZY | RTLD_NOLOAD);
  assert(driver);
  int (*gpa)(const char *, Handle *, int, Q, int *) =
      dlsym(driver, "cuGetProcAddress_v2");
  assert(gpa);
  Handle fn = NULL;
  int status = -1;
  assert(!gpa("cuStreamBeginCapture", &fn, 12000, 0, &status) && !status && fn);
  dlclose(driver);
  return ((int (*)(Handle, U))fn)(s, mode);
}
int cudaStreamEndCapture(Handle s, Handle *g) {
  Handle driver = dlopen("libcuda.so.1", RTLD_LAZY | RTLD_NOLOAD);
  assert(driver);
  int (*fn)(Handle, Handle *) = dlsym(driver, "cuStreamEndCapture");
  assert(fn);
  dlclose(driver);
  return fn(s, g);
}
#else
int cuGetProcAddress(const char *name, Handle *out, int version, Q flags) {
  return lookup(name, out, version, flags, NULL);
}
static int local_cu_gpa_v2(const char *name, Handle *out, int version, Q flags,
                           int *status) {
  return lookup(name, out, version, flags, status);
}
int cuGetProcAddress_v2(const char *name, Handle *out, int version, Q flags,
                        int *status) __attribute__((alias("local_cu_gpa_v2")));
static _Atomic U live, clock_tick, capturing, ready = 1, added, removed, links, small_step;
static Handle markers[2];
static _Atomic U queries, devices, captures, contexts, completed, intervals;
static _Thread_local Handle context = (Handle)8;
int cuCtxSetCurrent(Handle c) { context = c; return 0; }
void mock_complete(U n) { completed = n; }
void mock_stats(U *out) {
  U stats[] = {queries, clock_tick, devices, captures, contexts, intervals};
  memcpy(out, stats, sizeof stats);
}
U mock_live(void) { return live; }
void mock_ready(U value) { ready = value; }
void mock_jump_clock(U tick) { clock_tick = tick; }
void mock_small_step(U v) { small_step = v; }
// Exercise synchronous reentry during a real symbol lookup.
static int (*nested)(void);
static U lookups;
U mock_arm(int (*fn)(void)) { nested = fn; return lookups; }
static int sync_impl(void) { return 0; }
static int (*resolve_sync(void))(void) {
  if (nested) {
    ++lookups;
    assert(nested() == 3);
  }
  return sync_impl;
}
int cuCtxSynchronize(void) __attribute__((ifunc("resolve_sync")));
int cuCtxGetCurrent(Handle *out) {
  contexts++;
  *out = context;
  return 0;
}
int cuCtxGetDevice(int *device) {
  devices++;
  *device = MOCK_DEVICE;
  return 0;
}
int cuStreamIsCapturing(Handle s, int *state) {
  assert(s == STREAM);
  captures++;
  *state = capturing;
  return 0;
}
int cuEventCreate(Handle *out, U flags) {
  assert(!flags && !capturing);
  *out = calloc(1, sizeof(U));
  assert(*out);
  live++;
  return 0;
}
int cuEventDestroy_v2(Handle e) {
  assert(live);
  live--;
  free(e);
  return 0;
}
int cuEventRecord(Handle e, Handle s) {
  assert(!capturing && (s == STREAM || s == (Handle)10));
  *(U *)e = ++clock_tick;
  return 0;
}
int cuEventQuery(Handle e) {
  assert(*(U *)e);
  queries++;
  return ready || *(U *)e <= completed ? 0 : 600;
}
int cuEventElapsedTime(float *ms, Handle a, Handle b) {
  assert(*(U *)a && *(U *)b >= *(U *)a);
  intervals++;
  if (small_step) {
    *ms = (float)((double)(*(U *)b - *(U *)a) * 0.001);
  } else {
    *ms = (*(U *)b - *(U *)a) * 0.125f;
  }
  return 0;
}
int cuFuncGetName(const char **out, Handle f) {
  if (f != (Handle)77) return 1;
  *out = "driver_kernel";
  return 0;
}
int cuKernelGetName(const char **out, Handle f) {
  if (f != (Handle)78) return 1;
  *out = "library_kernel";
  return 0;
}
static Q *mapped;
#ifdef DEVICE_STAMPS
static Q *device_stamps;
static Handle allocation_context, previous_context;
static int context_pushed;
int cuCtxPushCurrent_v2(Handle c) {
  assert(!context_pushed);
  previous_context = context;
  context = c;
  context_pushed = 1;
  return 0;
}
int cuCtxPopCurrent_v2(Handle *out) {
  assert(context_pushed);
  *out = context;
  context = previous_context;
  context_pushed = 0;
  return 0;
}
int cuMemAlloc_v2(Q *out, size_t bytes) {
  assert(!device_stamps && bytes == 8 * (1 + 256 * 64));
  allocation_context = context;
  *out = (uintptr_t)(device_stamps = malloc(bytes));
  return !device_stamps;
}
int cuMemFree_v2(Q ptr) {
  assert(ptr == (uintptr_t)device_stamps);
  free(device_stamps);
  device_stamps = NULL;
  return 0;
}
int cuMemsetD8_v2(Q ptr, unsigned char value, size_t bytes) {
  assert(ptr == (uintptr_t)device_stamps && bytes == 8 * (1 + 256 * 64) && !value);
  memset(device_stamps, value, bytes);
  return 0;
}
static int refuse_copy;
void refuse_stamp_copy(void) { refuse_copy = 1; }
int cuMemcpyDtoH_v2(void *out, Q ptr, size_t bytes) {
  assert(context == allocation_context);
  assert(ptr >= (uintptr_t)(device_stamps + 1) && bytes && bytes % 512 == 0);
  assert(ptr + bytes <= (uintptr_t)(device_stamps + 1 + 256 * 64));
  if (refuse_copy) return 1;
  memcpy(out, (void *)(uintptr_t)ptr, bytes);
  return 0;
}
#define STAMP_BASE device_stamps
#define STAMP_STRIDE 64
#define HOST_BYTES 2048
#else
#define STAMP_BASE mapped
#define STAMP_STRIDE 65
#define HOST_BYTES (8 * (1 + 256 * 65))
#endif
static U stamps;
static Q *unpublished;
int cuMemHostAlloc(Handle *out, size_t bytes, U flags) {
  if (!getenv("MOCK_STAMPS")) return 1;
  assert(!mapped && flags == 2 && bytes == HOST_BYTES);
  *out = mapped = calloc(1, bytes);
  return !mapped;
}
int cuMemHostGetDevicePointer_v2(Q *out, Handle host, U flags) {
  assert(host == mapped && !flags);
  *out = (uintptr_t)mapped;
  return 0;
}
int cuMemFreeHost(Handle host) {
  assert(host == mapped);
  free(host);
  mapped = NULL;
  return 0;
}
int cuModuleLoadData(Handle *out, const char *ptx) {
  assert(strstr(ptx, "%globaltimer") && strstr(ptx, "membar.sys"));
  *out = (Handle)777;
  return 0;
}
int cuModuleUnload(Handle m) {
  assert(m == (Handle)777 && !mapped);
  return 0;
}
int cuStreamSynchronize(Handle stream) { return stream != NULL; }
int cuGraphAddKernelNode(Handle *out, Handle g, Handle *deps, size_t n, void *params) {
  struct { Handle f; Dim grid, block; U shared; Handle *args, *extra; } k;
  memcpy(&k, params, sizeof k);
  U i = *(U *)k.args[1];
#ifdef DEVICE_STAMPS
  assert(*(Q *)k.args[2] == (uintptr_t)mapped);
#endif
  assert(g == (Handle)108 && *(Q *)k.args[0] == (uintptr_t)STAMP_BASE && i == stamps);
  assert(k.grid.x == 1 && k.block.x == 1 && n == (i ? 2 : 0));
  if (i) {
    assert((uintptr_t)deps[0] == 2099 + i && (uintptr_t)deps[1] == 5999 + i);
    assert(k.f == (i == 8 ? (Handle)780 : (Handle)779));
  }
  if (i == 4 && getenv("MOCK_STAMP_FAILURE")) {
    stamps = 0;
    return 1;
  }
  *out = (Handle)(uintptr_t)(6000 + stamps++);
  return 0;
}
void publish_stamp(void) {
  assert(unpublished);
  *unpublished = *STAMP_BASE;
  unpublished = NULL;
}
int cuModuleGetFunction(Handle *out, Handle m, const char *n) {
  if (m == (Handle)777) {
    *out = !strcmp(n,"rupti_ts_probe") ? (Handle)777 :
           !strcmp(n,"rupti_ts_begin") ? (Handle)778 :
           !strcmp(n,"rupti_ts_mark") ? (Handle)779 : (Handle)780;
    return 0;
  }
  assert(!m && !strcmp(n, "driver_kernel"));
  *out = (Handle)77;
  return 0;
}
static int local_cu_launch(Handle f, U x, U y, U z, U a, U b, U c, U bytes,
                           Handle s, Handle *args, Handle *extra) {
  if (f == (Handle)777) {
    assert(*(Q *)args[0] == (uintptr_t)mapped && !s);
    *mapped = 10000;
    return 0;
  }
  assert((f == (Handle)77 || f == (Handle)78) && x == 7 && y == 2 && z == 3 && a == 32 &&
         b == 4 && c == 1 && bytes == 16 && s == STREAM && !args && !extra);
  return 0;
}
int cuLaunchKernel(Handle f, U x, U y, U z, U a, U b, U c, U bytes, Handle s,
                   Handle *args, Handle *extra) __attribute__((alias("local_cu_launch")));
int cuLaunchKernel_ptsz(Handle f, U x, U y, U z, U a, U b, U c, U bytes,
                        Handle s, Handle *args, Handle *extra) {
  return cuLaunchKernel(f, x, y, z, a, b, c, bytes, s, args, extra);
}
int mock_launch_ex(const rupti_launch_config *config, Handle f, Handle *args,
                   Handle *extra) {
  assert(config->smem == 16 && config->stream == STREAM &&
         (f == (Handle)77 || f == (Handle)78) && !args && !extra);
  return 0;
}
int cuStreamBeginCapture_v2(Handle s, U mode) {
  assert(s == STREAM && !mode);
  capturing = 1;
  return 0;
}
int cuStreamEndCapture(Handle s, Handle *g) {
  assert(s == STREAM && capturing);
  *g = (Handle)18;
  capturing = 0;
  return 0;
}
int rupti_pm_snapshot(uint32_t ordinal, Q (*now)(void), rupti_counter_snapshot *sample) {
    static U tick;
    if (ordinal || !now) return -1;
    ++tick;
    sample->time = 500 * tick;
    for (U i = 0; i < 5; ++i) sample->words[i] = (tick - 4) * (i + 1);
    return 0;
}
static Handle chain[9];
static U boundaries, bridges;
static int cloned;
int cuDeviceGetAttribute(int *out, int attr, int index) {
    if (index || (attr != 75 && attr != 76)) return 1;
    *out = attr == 75 ? 9 : 0;
    return 0;
}
int cuGraphAddEmptyNode(Handle *out, Handle graph, const Handle *deps, size_t count) {
  assert(graph == (Handle)55 && count == 1 && *deps == (Handle)2000);
  *out = (Handle)2001;
  return 0;
}
int cuGraphClone(Handle *out, Handle source) {
    if (source != (Handle)8) return 1;
    *out = (Handle)108;
    cloned = 1;
    return 0;
}
int cuGraphDestroy(Handle source) {
    assert(cloned && source == (Handle)108);
    cloned = 0;
    return 0;
}
int cuGraphNodeFindInClone(Handle *out, Handle source, Handle copy) {
    assert(cloned && copy == (Handle)108);
    *out = (Handle)((uintptr_t)source + 100);
    return 0;
}
int cuGraphExecEventRecordNodeSetEvent(Handle exec, Handle node, Handle event) {
    assert(cloned && exec == (Handle)1008 && (uintptr_t)node >= 5000 && (uintptr_t)node < 5009);
    chain[(uintptr_t)node - 5000] = event;
    return 0;
}
int cuGraphGetNodes(Handle g, Handle *array, size_t *n) {
  if (g == (Handle)108) {
    if (array) for (size_t i = 0; i < 8; ++i) array[i] = (Handle)(2100+i);
    *n = 8;
    return 0;
  }
  if (g != (Handle)18) {
    size_t count = (uintptr_t)g;
    if (array) {
      assert(*n == count);
      for (size_t i = 0; i < count; i++)
        array[i] = (Handle)(2000 + i);
    }
    *n = count;
    return 0;
  }
  *n = 1;
  if (array)
    *array = (Handle)55;
  return 0;
}
int cuGraphGetEdges(Handle g, Handle *a, Handle *b, size_t *count) {
  if (g == (Handle)8 || g == (Handle)108) {
    if (a) for (size_t i = 0; i < 7; ++i) {
      a[i] = (Handle)(2000 + 100 * cloned + i);
      b[i] = (Handle)(2001 + 100 * cloned + i);
    }
    *count = 7;
    return 0;
  }
  assert(g == (Handle)18 || g == (Handle)32);
  *count = g == (Handle)32 ? 129 : 0;
  return 0;
}
int cuGraphNodeGetType(Handle n, int *out) {
  assert(n == (Handle)55 || (uintptr_t)n >= 2000);
  *out = n == (Handle)3200 ? 1 : 0;
  return 0;
}
int cuGraphKernelNodeGetParams(Handle n, void *out) {
  struct {
    Handle f;
    Dim grid, block;
    U shared;
  } p = {(Handle)77, GRID, BLOCK, 16};
  assert(n == (Handle)55 || (uintptr_t)n >= 2000);
  memcpy(out, &p, sizeof p);
  return 0;
}
int cuGraphAddDependencies(Handle g, const Handle *a, const Handle *b,
                           size_t n) {
  if (g == (Handle)55) {
    assert(n == 1 && *a == (Handle)2001 && *b == (Handle)2002);
    return 0;
  }
  if (g == (Handle)8 || g == (Handle)108) {
    if (stamps) {
      assert(stamps == 1 && n == 1 && *a == (Handle)6000 && *b == (Handle)2100);
      return 0;
    }
    assert(n == 1 && (uintptr_t)*a == 5000 + bridges);
    assert((uintptr_t)*b == 2000u + 100u * cloned + bridges);
    bridges++;
    return 0;
  }
  assert(g == (Handle)18 && *a == (Handle)101 && *b == (Handle)55 && n == 1);
  links++;
  return 0;
}
int cuGraphAddEventRecordNode(Handle *out, Handle g, const Handle *dep,
                              size_t n, Handle e) {
  if (g == (Handle)8 || g == (Handle)108) {
    assert(boundaries < 9 && n == !!boundaries);
    assert(!n || (uintptr_t)*dep == 1999u + 100u * cloned + boundaries);
    *out = (Handle)(uintptr_t)(5000 + boundaries);
    chain[boundaries++] = e;
    return 0;
  }
  assert(g == (Handle)18 && added < 2 && n == added &&
         (!n || *dep == (Handle)55));
  markers[added++] = e;
  *out = (Handle)(uintptr_t)(100 + added);
  return 0;
}
int cuGraphDestroyNode(Handle n) {
  if ((uintptr_t)n >= 5000) { assert(!cloned); return 0; }
  assert(n == (Handle)101 || n == (Handle)102);
  removed++;
  return 0;
}
int cuGraphInstantiate(Handle *out, Handle g, Handle *err, char *log,
                       size_t n) {
  if (g == (Handle)8 || g == (Handle)108) {
    if (stamps)
      assert(stamps == 9 && !boundaries && !bridges);
    else
      assert(boundaries == 9 && bridges == 8);
    *out = (Handle)1008;
    return 0;
  }
  assert(g == (Handle)18 && !err && !log && !n && added == 2 * links && links <= 1 &&
         !removed);
  *out = (Handle)88;
  return 0;
}
int cuGraphInstantiateWithFlags(Handle *out, Handle g, Q flags) {
  assert(flags == 1);
  return instantiate(out, g);
}
int cuGraphInstantiateWithParams(Handle *out, Handle g, Handle params) {
  assert(params == (Handle)71);
  return instantiate(out, g);
}
void mock_replay(void) {
  assert(removed == added);
  for (U i = 0; i < added; i++)
    *(U *)markers[i] = ++clock_tick;
}
int cuGraphLaunch(Handle exec, Handle stream) {
  if (exec == (Handle)1008) {
    if (stamps) {
      Q slot = *STAMP_BASE % 256;
      Q *row = STAMP_BASE + 1 + slot * STAMP_STRIDE;
      for (U i = 0; i < 9; ++i) row[i] = 10000 + 100 * *STAMP_BASE + i;
      ++*STAMP_BASE;
#ifdef DEVICE_STAMPS
      Q *done = mapped + slot;
#else
      Q *done = row + 64;
#endif
      if (*STAMP_BASE == 1) unpublished = done;
      else *done = *STAMP_BASE;
      assert(!live && !queries && !intervals);
      return 0;
    }
    for (U i = 0; i < 9; ++i) *(U *)chain[i] = ++clock_tick;
    return 0;
  }
  if ((uintptr_t)exec > 1000) {
    assert(stream == STREAM);
    return 0;
  }
  assert(exec == (Handle)88 && stream == STREAM && removed == added);
  mock_replay();
  return 0;
}
static void (*before_destroy)(void);
void mock_destroy_hook(void (*hook)(void)) { before_destroy = hook; }
int cuGraphExecKernelNodeSetParams(Handle x, Handle node, const void *params) {
  assert((x == (Handle)88 || (uintptr_t)x > 1000) && node && params);
  return 0;
}
int cuGraphExecUpdate(Handle x, Handle g, Handle *err, int *res) {
  assert((x == (Handle)88 || (uintptr_t)x > 1000) && g == (Handle)8);
  if (err) *err = NULL;
  if (res) *res = 0;
  return 0;
}
int cuGraphExecUpdate_v2(Handle x, Handle g, void *info) {
  assert((x == (Handle)88 || (uintptr_t)x > 1000) && g == (Handle)8);
  if (info) *(int *)info = 0;
  return 0;
}
int cuGraphExecDestroy(Handle exec) {
  if (before_destroy && exec == (Handle)88)
    before_destroy();
  assert(exec == (Handle)88 || (uintptr_t)exec > 1000);
  return 0;
}
Handle mock_raw_launch(void) { return (Handle)local_cu_launch; }
Handle mock_raw_gpa(void) { return (Handle)local_cu_gpa_v2; }
#endif
