#define _GNU_SOURCE
#include "rupti.h"
#include <dlfcn.h>
#include <errno.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#define TLS static __thread __attribute__((tls_model("initial-exec")))
#define LOAD(p) atomic_load_explicit(&(p), memory_order_relaxed)
#define BIT(k) (UINT64_C(1) << (k))
#define CALLBACK BIT(63)
#define STRING_(x) #x
#define STRING(x) STRING_(x)
#define RUNTIME "libcudart.so." STRING(PROFILE)
#define DRIVER "libcuda.so.1"
typedef unsigned U;
typedef uint64_t Q;
typedef void *H;
typedef const void *C;
typedef rupti_dim3 Dim;
typedef rupti_runtime_config Config;
typedef rupti_launch_config Launch;
typedef void (*Request)(unsigned char **, size_t *, size_t *);
typedef void (*Complete)(H, U, unsigned char *, size_t, size_t);
typedef Q (*Clock)(void);
typedef void (*Callback)(H, U, U, const void *);
typedef struct {
  U site;
  const char *name;
  const void *params;
  int *result;
  const char *symbol;
  H context;
  U uid;
  Q *data;
  U id;
} Info;
typedef struct {
  U kind, cbid;
  Q start, end;
  U pid, tid, id;
  int result;
} Api;
typedef struct {
  U kind, id, device, context, stream, detail;
  Q bytes;
  const char *name;
  Dim grid, block;
  U dynamic, graph;
  Q node;
  U event, runtime;
  Q sequence;
} Work;
_Static_assert(sizeof(Info) == 72 && offsetof(Info, id) == 64 &&
                   offsetof(Info, data) == 56,
               "callback");
_Static_assert(sizeof(Work) == 96 && offsetof(Work, node) == 72 &&
                   sizeof(Api) == 40,
               "packet");
#include "private.h"
extern int stack_push(H, U, Q, int *);
extern int stack_pop(H, U, Q *, int *);
extern void emit_api(const Api *, const void *);
extern void emit_work(const Work *, Q, Q, int);
extern size_t record_size(U);
extern size_t gpu_begin(uintptr_t, Q, const Work *);
extern void gpu_end(size_t, bool);
extern void gpu_flush(bool);

static _Atomic(Clock) clock_fn;
static _Atomic(double) ticks_per_ns = 1;
static Q raw_ns(void) {
  struct timespec t = {0};
  clock_gettime(CLOCK_MONOTONIC_RAW, &t);
  return (Q)t.tv_sec * 1000000000 + t.tv_nsec;
}
// Kineto can register a counter in CPU ticks. Measure its rate once
// during registration. Discrete logical clocks retain unit increments.
static double rate(Clock f) {
  Q t0 = raw_ns(), a = f(), t1 = raw_ns();
  Q begin = t0 + (t1 - t0) / 2;
  for (U i = 0; i < 50000 && raw_ns() - begin < 250000; i++) {
  }
  t0 = raw_ns();
  Q b = f();
  t1 = raw_ns();
  Q end = t0 + (t1 - t0) / 2;
  if (end <= begin || b <= a + 1)
    return 1.0;
  double ratio = (double)(b - a) / (double)(end - begin);
  return ratio > 0.99 && ratio < 1.01 ? 1.0 : ratio;
}
static _Atomic(Request) request;
static _Atomic(Complete) complete;
static _Atomic(Callback) subscriber;
static _Atomic(H) user;
static atomic_uintptr_t handle, serial;
static atomic_uint next_id, generation;
static atomic_size_t drops;
static atomic_bool event_time, per_thread;
TLS bool inside;
TLS Q stack[75];
TLS U epoch, pid, tid;
TLS int last_error;
static int result(int rc) {
  if (rc)
    last_error = rc;
  return rc;
}
static void reset_stack(void) {
  U g = LOAD(generation);
  if (epoch != g) {
    memset(stack, 0, sizeof stack);
    epoch = g;
  }
}
int cuptiActivityPushExternalCorrelationId(U k, Q id) {
  reset_stack();
  return stack_push(stack, k, id, &last_error);
}
int cuptiActivityPopExternalCorrelationId(U k, Q *out) {
  reset_stack();
  return stack_pop(stack, k, out, &last_error);
}
Q timestamp(void) {
  Clock f = LOAD(clock_fn);
  if (f)
    return f();
  struct timespec t = {0};
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (Q)t.tv_sec * 1000000000 + t.tv_nsec;
}
int cuptiGetTimestamp(Q *out) {
  if (!out)
    return result(1);
  int saved = errno;
  *out = timestamp();
  errno = saved;
  return 0;
}

static void flush_buffers(void);
static void poll_graphs(void);
int cuptiActivityFlushAll(U flags) {
  (void)flags;
  int saved = errno;
  bool prev = inside;
  inside = true;
  gpu_flush(false);
  poll_graphs();
  flush_buffers();
  inside = prev;
  errno = saved;
  return 0;
}
int cuptiActivityRegisterTimestampCallback(Clock f) {
  if (!f)
    return result(1);
  int saved = errno;
  if (clock_fn != f) {
    gpu_flush(true);
    ticks_per_ns = rate(f);
  }
  clock_fn = f;
  errno = saved;
  return 0;
}
int cuptiActivityRegisterCallbacks(Request r, Complete c) {
  if (!r || !c)
    return result(1);
  if (request && (request != r || complete != c))
    cuptiActivityFlushAll(1);
  complete = c;
  request = r;
  return 0;
}

void lost(void) { atomic_fetch_add_explicit(&drops, 1, memory_order_relaxed); }
int cuptiActivityGetNumDroppedRecords(H ctx, U stream, size_t *out) {
  (void)ctx;
  (void)stream;
  if (!out)
    return result(1);
  *out = atomic_exchange(&drops, 0);
  return 0;
}
typedef struct {
  atomic_bool busy;
  unsigned char *data;
  size_t capacity, max, count, used;
  Complete done;
} Buffer;
static Buffer buffers[8];
static void deliver(Buffer *b) {
  if (b->data)
    b->done(NULL, 0, b->data, b->capacity, b->used);
  b->data = NULL;
  b->used = b->count = b->max = b->capacity = 0;
}
static void flush_buffers(void) {
  for (U i = 0; i < 8; i++) {
    Buffer *b = &buffers[i];
    if (!atomic_exchange_explicit(&b->busy, true, memory_order_acquire)) {
      deliver(b);
      atomic_store_explicit(&b->busy, false, memory_order_release);
    }
  }
}
void append_record(const void *data, size_t n) {
  Request r = LOAD(request);
  if (!r) {
    lost();
    return;
  }
  for (U i = 0; i < 8; i++) {
    Buffer *b = &buffers[(i + (LOAD(per_thread) ? tid : 0)) % 8];
    if (atomic_exchange_explicit(&b->busy, true, memory_order_acquire))
      continue;
    if (n > b->capacity - b->used || (b->max && b->count >= b->max))
      deliver(b);
    if (!b->data) {
      b->done = complete;
      if (b->done)
        r(&b->data, &b->capacity, &b->max);
    }
    if (!b->data || b->capacity < n || (uintptr_t)b->data % 8) {
      deliver(b);
      lost();
    } else {
      memcpy(b->data + b->used, data, n);
      b->used += n;
      b->count++;
    }
    atomic_store_explicit(&b->busy, false, memory_order_release);
    return;
  }
  lost();
}
int cuptiActivityGetNextRecord(unsigned char *base, size_t len, void **cursor) {
  if (!base || !cursor || (uintptr_t)base % 8 ||
      len > UINTPTR_MAX - (uintptr_t)base)
    return result(1);
  size_t pos = 0, n;
  if (*cursor) {
    pos = (uintptr_t)*cursor - (uintptr_t)base;
    if (pos % 8 || pos > len || len - pos < 4)
      return result(1);
    U k;
    memcpy(&k, base + pos, 4);
    n = record_size(k);
    if (!n || n > len - pos)
      return result(21);
    pos += n;
  }
  if (pos == len)
    return result(12);
  if (len - pos < 4)
    return result(1);
  U kind;
  memcpy(&kind, base + pos, 4);
  n = record_size(kind);
  if (!n || n > len - pos)
    return result(21);
  *cursor = base + pos;
  return 0;
}

typedef struct {
  U domain, id;
  const char *name;
  atomic_uint_fast64_t mask;
  atomic_bool callback, activity;
  _Atomic(H) bypass, dispatch;
  bool cleanup, ptsz;
} Site;
#include "sites.h"
static atomic_uint_fast64_t kinds;
static atomic_bool live_graphs;
static void refresh(void) {
  for (Site *s = sites; s->name; s++) {
    Q m = kinds;
    Q api = BIT(s->domain == 1 ? 4 : 5);
    m = (m & ~(BIT(4) | BIT(5))) | (s->activity ? api : 0);
    if (s->callback)
      m |= CALLBACK;
    if (s->cleanup && live_graphs)
      m |= BIT(62);
    s->mask = m;
    if (m)
      s->bypass = NULL;
  }
}
static int activity(U k, bool on) {
  if (!record_size(k) && k != 17)
    return result(21);
  if (on)
    atomic_fetch_or(&kinds, BIT(k));
  else {
    atomic_fetch_and(&kinds, ~BIT(k));
    // Idle wrappers skip ID allocation. Leave a gap so a new collection
    // cannot borrow an event from before the unobserved launches.
    if (k == 3 || k == 10)
      atomic_fetch_add_explicit(&next_id, 1, memory_order_relaxed);
  }
  if (k == 4 || k == 5)
    for (Site *s = sites; s->name; s++)
      if (s->domain == k - 3)
        s->activity = on;
  refresh();
  return 0;
}
int cuptiActivityEnable(U k) { return activity(k, true); }
int cuptiActivityDisable(U k) { return activity(k, false); }
static int filter(U domain, U id, uint8_t enable) {
  if (!id || id >= 1024 || enable > 1)
    return result(1);
  for (Site *s = sites; s->name; s++)
    if (s->domain == domain && s->id == id)
      s->activity = enable;
  refresh();
  return 0;
}
int cuptiActivityEnableRuntimeApi(U id, uint8_t enable) {
  return filter(2, id, enable);
}
int cuptiActivityEnableDriverApi(U id, uint8_t enable) {
  return filter(1, id, enable);
}
int cuptiActivityEnableCudaEventDeviceTimestamps(uint8_t enable) {
  if (enable > 1)
    return result(1);
  event_time = enable;
  return 0;
}
int cuptiActivitySetAttribute(U attribute, size_t *size, H value) {
  if (!size || !*size || !value)
    return result(1);
  if (attribute == 9)
    per_thread = *(uint8_t *)value != 0;
  return 0;
}
int cuptiSubscribe(H *out, Callback f, H data) {
  if (!out || !f)
    return result(1);
  uintptr_t empty = 0, token = atomic_fetch_add(&serial, 1) + 1;
  if (!atomic_compare_exchange_strong(&handle, &empty, token))
    return result(39);
  user = data;
  subscriber = f;
  *out = (H)token;
  return 0;
}
static int callbacks(U on, H h, U domain, U id) {
  if (!h || (uintptr_t)h != handle)
    return result(19);
  if (on > 1 || domain > 6 || id >= 1024)
    return result(1);
  for (Site *s = sites; s->name; s++)
    if ((!domain || s->domain == domain) && (!id || s->id == id))
      s->callback = on;
  refresh();
  return 0;
}
int cuptiEnableCallback(U on, H h, U domain, U id) {
  return domain && id ? callbacks(on, h, domain, id) : result(1);
}
int cuptiEnableDomain(U on, H h, U domain) {
  return domain ? callbacks(on, h, domain, 0) : result(1);
}
int cuptiEnableAllDomains(U on, H h) { return callbacks(on, h, 0, 0); }
int cuptiUnsubscribe(H h) {
  int rc = callbacks(0, h, 0, 0);
  if (!rc) {
    subscriber = NULL;
    user = NULL;
    handle = 0;
  }
  return rc;
}
int cuptiGetCallbackName(U domain, U id, const char **out) {
  if (!out)
    return result(1);
  for (Site *s = sites; s->name; s++)
    if (s->domain == domain && s->id == id) {
      *out = s->name;
      return 0;
    }
  return result(1);
}
int cuptiGetVersion(U *out) {
  if (!out)
    return result(1);
  *out = PROFILE == 12 ? 24 : 130001;
  return 0;
}
int cuptiGetResultString(int rc, const char **out) {
  if (!out)
    return result(1);
  switch (rc) {
  case 0:
    *out = "CUPTI_SUCCESS";
    break;
  case 1:
    *out = "CUPTI_ERROR_INVALID_PARAMETER";
    break;
  case 12:
    *out = "CUPTI_ERROR_MAX_LIMIT_REACHED";
    break;
  case 18:
    *out = "CUPTI_ERROR_QUEUE_EMPTY";
    break;
  case 19:
    *out = "CUPTI_ERROR_INVALID_HANDLE";
    break;
  case 21:
    *out = "CUPTI_ERROR_INVALID_KIND";
    break;
  case 39:
    *out = "CUPTI_ERROR_MULTIPLE_SUBSCRIBERS_NOT_SUPPORTED";
    break;
  default:
    *out = "CUPTI_ERROR_UNKNOWN";
    return result(1);
  }
  return 0;
}
int cuptiGetLastError(void) {
  int rc = last_error;
  last_error = 0;
  return rc;
}

// Pin the defining DSO before publishing a cached address. A failed lookup
// stays retryable for applications that load a local CUDA handle later.
static H resolve(_Atomic(H) *cache, const char *name, const char *library) {
  int saved = errno;
  H p = dlsym(RTLD_NEXT, name);
  if (!p) {
    H h = dlopen(library, RTLD_NOLOAD | RTLD_LAZY | RTLD_NODELETE);
    if (!h && !strcmp(library, RUNTIME))
      h = dlopen("libcudart.so", RTLD_NOLOAD | RTLD_LAZY | RTLD_NODELETE);
    if (h) {
      p = dlsym(h, name);
      dlclose(h);
    }
  } else {
    Dl_info info;
    if (dladdr(p, &info)) {
      H h = dlopen(info.dli_fname, RTLD_NOLOAD | RTLD_LAZY | RTLD_NODELETE);
      if (h)
        dlclose(h);
    }
  }
  if (p)
    atomic_store_explicit(cache, p, memory_order_relaxed);
  errno = saved;
  return p;
}
#define NEXT(name, lib)                                                        \
  ({                                                                           \
    static _Atomic(H) addr;                                                    \
    H ptr = LOAD(addr);                                                        \
    ptr ? ptr : resolve(&addr, #name, lib);                                    \
  })
#define CALL(name, signature, params)                                          \
  ({                                                                           \
    int(*fn) signature = NEXT(name, DRIVER);                                   \
    fn ? fn params : 3;                                                        \
  })
static H current(void) {
  H ctx = NULL;
  CALL(cuCtxGetCurrent, (H *), (&ctx));
  return ctx;
}
static U uid(H value) {
  uintptr_t v = (uintptr_t)value;
  return (U)(v ^ (v >> 32));
}
int cuptiGetContextId(H ctx, U *out) {
  if (!out)
    return result(1);
  int saved = errno;
  if (!ctx)
    ctx = current();
  errno = saved;
  *out = ctx ? uid(ctx) : 1;
  return 0;
}
int cuptiGetStreamIdEx(H ctx, H stream, uint8_t per_thread, U *out) {
  (void)ctx;
  if (!out)
    return result(1);
  *out =
      (stream == (H)2 || (!stream && per_thread)) ? (U)gettid() : uid(stream);
  return 0;
}
int cuptiGetDeviceId(H ctx, U *out) {
  if (!out)
    return result(1);
  int saved = errno;
  bool push = ctx && ctx != current();
  if (push && CALL(cuCtxPushCurrent_v2, (H), (ctx))) {
    errno = saved;
    return result(3);
  }
  int device = 0;
  CALL(cuCtxGetDevice, (int *), (&device));
  *out = device;
  if (push)
    CALL(cuCtxPopCurrent_v2, (H *), (&ctx));
  errno = saved;
  return 0;
}
int make_event(Q *out) {
  H e = NULL;
  int rc = CALL(cuEventCreate, (H *, U), (&e, 0));
  if (!rc)
    *out = (Q)e;
  return rc;
}
int drop_event(Q e) {
  int (*destroy)(H) = NEXT(cuEventDestroy_v2, DRIVER);
  return destroy ? destroy((H)e) : CALL(cuEventDestroy, (H), ((H)e));
}
int put_event(Q e, Q stream) {
  return CALL(cuEventRecord, (H, H), ((H)e, (H)stream));
}
int ready_event(Q e) { return CALL(cuEventQuery, (H), ((H)e)); }
int elapsed(float *ms, Q a, Q b) {
  int rc = CALL(cuEventElapsedTime, (float *, H, H), (ms, (H)a, (H)b));
  if (!rc)
    *ms = (float)(*ms * LOAD(ticks_per_ns));
  return rc;
}

// Names outlive asynchronous completion and CUDA module unloading.
typedef struct {
  atomic_uintptr_t key;
  char name[512];
} Symbol;
static Symbol names[4096];
static const char *symbol(H function, U domain, const char *given) {
  uintptr_t key = (uintptr_t)function;
  if (!key)
    return "<unknown>";
  for (U i = 0; i < 16; i++) {
    Symbol *p = &names[((key >> 4) + i) % 4096];
    uintptr_t old = atomic_load_explicit(&p->key, memory_order_acquire);
    if (old == key && key != UINTPTR_MAX)
      return p->name;
    if (old)
      continue;
    if (!given) {
      int (*lookup)(const char **, H) = domain == 2
                                            ? NEXT(cudaFuncGetName, RUNTIME)
                                            : NEXT(cuFuncGetName, DRIVER);
      if (!lookup || lookup(&given, function) || !given)
        return "<unknown>";
    }
    if (!atomic_compare_exchange_strong(&p->key, &old, UINTPTR_MAX))
      continue;
    size_t n = strnlen(given, sizeof p->name - 1);
    memcpy(p->name, given, n);
    p->name[n] = 0;
    atomic_store_explicit(&p->key, key, memory_order_release);
    return p->name;
  }
  return "<unknown>";
}

typedef struct {
  Work w;
  H stream, function;
} Op;
static Op kernel(H f, Dim grid, Dim block, Q bytes, H stream) {
  return (Op){.w = {.kind = 10, .grid = grid, .block = block, .dynamic = bytes},
              .stream = stream,
              .function = f};
}
static Op runtime_ex(const Config *c, H f) {
  return c ? kernel(f, c->grid, c->block, c->smem, c->stream) : (Op){0};
}
static Op driver_ex(const Launch *c, H f) {
  if (!c)
    return (Op){0};
  Dim g, b;
  memcpy(&g, c->grid, sizeof g);
  memcpy(&b, c->block, sizeof b);
  return kernel(f, g, b, c->smem, c->stream);
}
static Op copy(U dir, size_t bytes, H stream) {
  U from = dir == 1 || dir == 9 ? 1 : dir == 2 || dir == 8 || dir == 10 ? 3 : 0;
  U to = dir == 2 || dir == 9 ? 1 : dir == 1 || dir == 8 || dir == 10 ? 3 : 0;
  return (Op){.w = {.kind = 1,
                    .detail = dir | (from << 8) | (to << 16) | (1 << 24),
                    .bytes = bytes},
              .stream = stream};
}
static Op batch(C data, size_t n, bool volume, H stream) {
  size_t bytes = 0;
  for (size_t i = 0; data && i < n; i++) {
    if (volume) {
      size_t shape[3];
      memcpy(shape, (const uint8_t *)data + 112 * i + 80, sizeof shape);
      bytes += shape[0] * shape[1] * shape[2];
    } else
      bytes += ((const size_t *)data)[i];
  }
  Op op = copy(0, bytes, stream);
  op.w.sequence = n;
  return op;
}
static Op rectangular(C desc, H stream, U dimensions) {
  size_t size[3] = {0, 0, 1};
  if (desc)
    memcpy(size, (const char *)desc + (dimensions == 2 ? 112 : 176),
           dimensions * sizeof(size_t));
  return copy(0, size[0] * size[1] * size[2], stream);
}
static U direction(U d) { return d == 0 ? 9 : d == 3 ? 8 : d > 3 ? 0 : d; }
static Op fill(U v, Q bytes, H stream) {
  return (Op){.w = {.kind = 2, .detail = v, .bytes = bytes}, .stream = stream};
}
static atomic_uint_fast64_t sequences[4096];
static Op sync_op(U type, H stream, H event) {
  U id = uid(event);
  Q seq = event ? LOAD(sequences[id % 4096]) : 0;
  return (Op){.w = {.kind = type ? 38 : 36,
                    .detail = type,
                    .event = event ? id : UINT32_MAX,
                    .sequence = seq},
              .stream = stream};
}
typedef struct {
  Site *site;
  Callback callback;
  H data, ctx;
  Info info;
  Q correlation, mask;
  Api api;
  Work w;
  size_t ticket;
} Call;
static atomic_uint capture_depth;
static void capture_change(int rc, bool begin) {
  if (begin) {
    if (!rc)
      atomic_fetch_add_explicit(&capture_depth, 1, memory_order_relaxed);
  } else if (!rc || rc == 901) { // End also consumes an invalidated capture.
    U depth = LOAD(capture_depth);
    while (depth &&
           !atomic_compare_exchange_weak(&capture_depth, &depth, depth - 1)) {
    }
  }
}
static bool capturing(H stream) {
  if (!LOAD(capture_depth))
    return false;
  int state = 0;
  int (*check)(H, int *) = NEXT(cuStreamIsCapturing, DRIVER);
  return !check || check(stream, &state) || state;
}
static U device_for(H ctx) {
  TLS H previous;
  TLS U cached;
  if (ctx && previous == ctx)
    return cached;
  int device = 0;
  if (!CALL(cuCtxGetDevice, (int *), (&device))) {
    previous = ctx;
    cached = device;
  }
  return device;
}
static void enter(Call *c, Site *site, Q mask, Op op, const void *params) {
  if (!tid) {
    tid = gettid();
    pid = getpid();
  }
  U id = atomic_fetch_add_explicit(&next_id, 1, memory_order_relaxed) + 1;
  c->mask = mask;
  c->site = site;
  c->api = (Api){.kind = site->domain + 3,
                 .cbid = site->id,
                 .pid = pid,
                 .tid = tid,
                 .id = id};
  Work *w = &c->w;
  *w = op.w;
  if (site->ptsz && !op.stream)
    op.stream = (H)2;
  w->id = id;
  w->runtime = site->domain == 2;
  w->stream = w->kind == 38 && (w->detail == 1 || w->detail == 4) ? UINT32_MAX
              : op.stream == (H)2                                 ? tid
                                  : uid(op.stream);
  if (w->kind == 10 && !(mask & BIT(10)))
    w->kind = 3;
  if (w->kind == 36) {
    w->sequence = id;
    if (mask & BIT(38))
      mask |= BIT(36);
  }
  if (!(mask & BIT(w->kind)))
    w->kind = 0;
  c->callback = mask & CALLBACK ? subscriber : NULL;
  H ctx = c->ctx = w->kind || c->callback ? current() : NULL;
  w->context = ctx ? uid(ctx) : 1;
  if (w->kind)
    w->device = device_for(ctx);
  if (op.function && (w->kind || c->callback))
    w->name = symbol(op.function, site->domain, NULL);
  if (c->callback) {
    c->data = user;
    c->info = (Info){0,   site->name, params,          NULL, w->name,
                     ctx, w->context, &c->correlation, id};
    c->callback(c->data, site->domain, site->id, &c->info);
  }
  if (w->kind && !w->graph && w->kind != 38 && (w->kind != 36 || event_time) &&
      !capturing(op.stream)) {
    c->ticket = gpu_begin((uintptr_t)ctx, (Q)op.stream, w);
    if (!c->ticket)
      lost();
  }
  c->api.start = timestamp();
}
static void leave(Call *c, int rc) {
  Q end = timestamp();
  c->api.end = end < c->api.start ? c->api.start : end;
  c->api.result = rc;
  if (c->ticket)
    gpu_end(c->ticket, rc == 0);
  if (c->mask & BIT(c->api.kind)) {
    reset_stack();
    emit_api(&c->api, c->mask & BIT(39) ? stack : NULL);
  }
  if (c->w.kind == 38)
    emit_work(&c->w, c->api.start, c->api.end, rc);
  if (c->w.kind == 36 && !rc) {
    sequences[c->w.event % 4096] = c->w.sequence;
    if (!event_time)
      emit_work(&c->w, 0, 0, 0);
  }
  if (c->callback && c->callback == subscriber) {
    c->info.site = 1;
    c->info.result = &rc;
    c->callback(c->data, c->site->domain, c->site->id, &c->info);
  }
}
#include "graph.h"
typedef struct {
  Site *site;
  H wrapper, thunk;
  _Atomic(H) target;
} DriverHook;
static void redirect(int, const char *, H *, Q, const int *, bool);
#include "wrappers.h"

// The driver chooses an ABI from the requested version and stream flags.
// Match its actual result against the exported variants, including when a
// base name selects a newer signature. Never guess an ABI from a suffix.
static void redirect(int rc, const char *name, H *out, Q flags,
                     const int *status, bool ptsz) {
  if (rc || !name || !out || (status && *status) || !*out)
    return;
  size_t n = strlen(name);
  DriverHook *launch = NULL;
  for (DriverHook *h = hooks; h->site; ++h) {
    Site *s = h->site;
    if (strncmp(name, s->name, n))
      continue;
    const char *suffix = s->name + n;
    if (*suffix && strcmp(suffix, "_v2") && strcmp(suffix, "_ptsz") &&
        strcmp(suffix, "_v2_ptsz"))
      continue;
    if (*out == h->wrapper || *out == h->thunk)
      return;
    H target = LOAD(h->target);
    if (!target)
      target = resolve(&h->target, s->name, DRIVER);
    if (*out == target) {
      *out = h->wrapper;
      return;
    }
    if (h->thunk &&
        (s->ptsz == (flags == 2 || (!flags && ptsz)) || (!*suffix && s->ptsz)))
      launch = h;
  }
  // Some drivers return private dispatch addresses for the fixed-signature
  // launch APIs. Keep that exact target separate from direct ELF calls.
  if (launch) {
    H empty = NULL;
    if (atomic_compare_exchange_strong(&launch->site->dispatch, &empty, *out) ||
        empty == *out)
      *out = launch->thunk;
  }
}

int cuptiFinalize(void) {
  int saved = errno;
  bool prev = inside;
  inside = true;
  kinds = 0;
  for (Site *s = sites; s->name; s++)
    s->activity = s->callback = false;
  refresh();
  subscriber = NULL;
  user = NULL;
  handle = 0;
  poll_graphs();
  gpu_flush(true);
  flush_buffers();
  request = NULL;
  complete = NULL;
  clock_fn = NULL;
  ticks_per_ns = 1;
  event_time = false;
  per_thread = false;
  drops = 0;
  generation++;
  last_error = 0;
  inside = prev;
  errno = saved;
  return 0;
}
