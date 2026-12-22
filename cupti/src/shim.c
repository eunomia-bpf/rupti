#define _GNU_SOURCE
#include "rupti.h"
#include <dlfcn.h>
#include <errno.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <string.h>
#include <time.h>
#include <pthread.h>
#include <stdlib.h>
#include <unistd.h>
#define TLS static __thread __attribute__((tls_model("initial-exec")))
#define LOAD(p) atomic_load_explicit(&(p), memory_order_relaxed)
#define BIT(k) (UINT64_C(1) << (k))
#define CALLBACK BIT(63)
#define STRING_(x) #x
#define STRING(x) STRING_(x)
#define RUNTIME "libcudart.so." STRING(PROFILE)
#define DRIVER "libcuda.so.1"
typedef unsigned U; typedef uint64_t Q; typedef void *H; typedef const void *C; typedef struct { U x,y,z; } Dim;
typedef struct { Dim grid,block; size_t smem; H stream,attrs; U count; } Config;
typedef struct { Dim grid,block; U smem; H stream,attrs; U count; } Launch; typedef void (*Request)(unsigned char **, size_t *, size_t *);
typedef void (*Complete)(H, U, unsigned char *, size_t, size_t); typedef Q (*Clock)(void); typedef void (*Callback)(H, U, U, const void *);
typedef struct { U site; const char *name; C params; int *result; const char *symbol; H context; U uid; Q *data; U id; } Info;
typedef struct { U kind, cbid; Q start, end; U pid, tid, id; int result; } Api;
typedef struct { U kind, id, device, context, stream, detail; Q bytes; const char *name; Dim grid, block;
    U dynamic, graph; Q node; U event, runtime; Q sequence; } Work;
_Static_assert(sizeof(Info) == 72 && offsetof(Info, id) == 64 && offsetof(Info, data) == 56, "callback");
_Static_assert(sizeof(Work) == 96 && offsetof(Work, node) == 72 && sizeof(Api) == 40, "packet");
#include "private.h"
extern Q site_mask(Q,bool,bool,bool,bool); extern bool select_work(Work *,Q,U,bool,U,bool);
extern U depth_after(U,int,bool); extern int stack_push(H, U, Q), stack_pop(H, U, Q *); extern void stack_reset(H);
typedef struct { size_t capacity,limit,count,used; } Window; extern bool reserve(Window *,size_t);
extern U uid(H), copy_detail(U), route(Q,Q,Q,Q,bool,bool); extern void graph_work(Work *,const Work *,U,U);
extern void emit_api(const Api *, const void *); extern void emit_work(const Work *, Q, Q, int);
extern int next_record(uint8_t *,size_t,void **);
int cuptiActivityGetNextRecord(uint8_t *p,size_t n,void **c){return next_record(p,n,c);}
extern size_t record_size(U); extern size_t gpu_begin(uintptr_t, Q, const Work *, size_t *); TLS size_t lane;
extern void gpu_end(size_t, bool), gpu_flush(bool);
static _Atomic(Clock) clock_fn; static _Atomic(double) ticks_per_ns = 1;
static Q clock_ns(clockid_t id) { struct timespec t = {0}; clock_gettime(id, &t); return (Q)t.tv_sec * 1000000000 + t.tv_nsec; }
static bool can_call(void);
static double rate(Clock f) {
  Q t0 = clock_ns(CLOCK_MONOTONIC_RAW), a = can_call() ? f() : 0, t1 = clock_ns(CLOCK_MONOTONIC_RAW); Q begin = t0 + (t1 - t0) / 2;
  for (U i = 0; i < 50000 && clock_ns(CLOCK_MONOTONIC_RAW) - begin < 250000; i++) {}
  t0 = clock_ns(CLOCK_MONOTONIC_RAW); Q b = can_call() ? f() : 0; t1 = clock_ns(CLOCK_MONOTONIC_RAW); Q end = t0 + (t1 - t0) / 2;
  if (end <= begin || b <= a + 1) return 1.0;
  double ratio = (double)(b - a) / (double)(end - begin); return ratio > 0.99 && ratio < 1.01 ? 1.0 : ratio;
}
static _Atomic(Request) request; static _Atomic(Complete) complete; static _Atomic(Callback) subscriber; static _Atomic(H) user;
static atomic_uintptr_t handle, serial; static atomic_uint next_id, generation;
static atomic_size_t drops; static atomic_bool event_time, per_thread; TLS atomic_bool inside, in_resolve; TLS Q stack[75];
TLS U epoch, pid, tid, ctx_epoch, device; TLS H cached_ctx;
static atomic_uint owner, users; static U graph_budget;
enum { FINISH, REOPEN, SHUTDOWN, EXITING=1u<<31 };
static bool foreign_pid(void) {
  U self=getpid(), zero=0; if (!LOAD(owner)) atomic_compare_exchange_strong(&owner,&zero,self); return LOAD(owner)!=self;
}
extern U gate_operand(U), fork_event(U,bool,bool), fork_gen(U,bool), user_gate(U,bool,U);
static void on_fork(void) { generation=fork_event(LOAD(generation),true,true); }
static bool claim_user(bool close) { U old=LOAD(users), next;
  do { next=user_gate(old,close,LOAD(generation)); if (next==old) return false; }
  while (!atomic_compare_exchange_weak_explicit(&users,&old,next,memory_order_acq_rel,memory_order_relaxed));
  return true;
}
extern bool callback_open(U,U);
static bool can_call(void) { return callback_open(atomic_load_explicit(&users,memory_order_acquire),LOAD(generation)); }
static bool child(void) { return LOAD(generation)==UINT32_MAX; }
__attribute__((constructor)) static void init(void) {
  bool registered=!foreign_pid() && !pthread_atfork(NULL,NULL,on_fork);
  if (!registered) generation=fork_event(LOAD(generation),false,false);
  const char *p=getenv("RUPTI_GRAPH_NODE_BUDGET"); U n=0;
  if (p) { while (*p>='0' && *p<='9') { n=n*10+(*p++-'0'); if (n>32) n=32; } if (!*p) graph_budget=n; }
}
__attribute__((destructor)) static void shutdown_profile(void) { atomic_fetch_or_explicit(&users,gate_operand(SHUTDOWN),memory_order_acq_rel); }
static void finish(void) { atomic_fetch_sub_explicit(&users,gate_operand(FINISH),memory_order_release); atomic_store_explicit(&inside,false,memory_order_release); }
static bool begin(void) { if (LOAD(inside) || LOAD(in_resolve) || child()) return false;
  atomic_store_explicit(&inside,true,memory_order_relaxed);
  if (claim_user(false)) return true;
  inside=false; return false;
}
#define BAD(p) (!(p) || (uintptr_t)(p)%__alignof__(*(p)) || (uintptr_t)(p)>UINTPTR_MAX-sizeof(*(p)))
static void reset_stack(void) { U g = LOAD(generation); if (epoch != g) { stack_reset(stack); epoch = g; } }
int cuptiActivityPushExternalCorrelationId(U k, Q id) { if (!begin()) return 12; reset_stack(); int rc=stack_push(stack,k,id); finish(); return rc; }
int cuptiActivityPopExternalCorrelationId(U k, Q *out) { if ((out && BAD(out)) || !begin()) return 1; reset_stack(); int rc=stack_pop(stack,k,out); finish(); return rc; }
Q timestamp(void) { Clock f = LOAD(clock_fn); return f && can_call() ? f() : clock_ns(CLOCK_MONOTONIC); }
static void flush_buffers(void); static void poll_graphs(void);
int cuptiActivityFlushAll(U flags) {
  (void)flags; if (!begin()) return 12; int saved=errno;
  gpu_flush(false); poll_graphs(); flush_buffers(); finish(); errno = saved; return 0;
}
int cuptiActivityRegisterTimestampCallback(Clock f) { if (!f || !begin()) return 1;
  int saved=errno; if (clock_fn != f) { gpu_flush(true); ticks_per_ns = rate(f); }
  clock_fn = f; finish(); errno = saved; return 0;
}
int cuptiActivityRegisterCallbacks(Request r, Complete c) { if (!r || !c || inside || in_resolve || child() || LOAD(users)) return 1;
  if (request && (request != r || complete != c) && cuptiActivityFlushAll(1)) return 12;
  complete = c; request = r; return 0;
}
static void lose(size_t n) { size_t d=LOAD(drops);
  while (n && !atomic_compare_exchange_weak(&drops,&d,n>SIZE_MAX-d ? SIZE_MAX : d+n)) {} }
void lost(void) { lose(1); }
int cuptiActivityGetNumDroppedRecords(H ctx, U stream, size_t *out) {
  (void)ctx; (void)stream; if (BAD(out)) return 1;
  *out = atomic_exchange(&drops, 0); return 0;
}
typedef struct { atomic_bool busy; unsigned char *data; Window window; Complete done; } Buffer;
static Buffer buffers[8];
static void deliver(Buffer *b) {
  if (b->data && can_call()) b->done(NULL, 0, b->data, b->window.capacity, b->window.used);
  b->data = NULL; b->window=(Window){0};
}
static void flush_buffers(void) {
  for (Buffer *b=buffers; b<buffers+8; ++b) if (!atomic_exchange_explicit(&b->busy,true,memory_order_acquire)) {
    deliver(b); atomic_store_explicit(&b->busy,false,memory_order_release);
  }
}
void append_record(const unsigned char *data, size_t n, size_t count) {
  Request r = LOAD(request); if (!r) { lose(count); return; }
  for (U i = 0; i < 8; i++) {
    Buffer *b = &buffers[(i + (LOAD(per_thread) ? tid : 0)) % 8];
    if (atomic_exchange_explicit(&b->busy, true, memory_order_acquire)) continue;
    Window *w=&b->window;
    while (count) {
      size_t pos=w->used;
      if (count>1 && (!w->limit || w->limit-w->count>=count) && reserve(w,n)) {
        memcpy(b->data+pos,data,n); w->count+=count-1; break;
      }
      size_t len=count>1 ? 24 : n;
      if (!reserve(w,len)) {
        deliver(b); pos=0; b->done=complete;
        if (b->done && can_call()) r(&b->data,&w->capacity,&w->limit);
        if (!b->data || (uintptr_t)b->data%8 || w->capacity>INTPTR_MAX ||
            (uintptr_t)b->data>UINTPTR_MAX-w->capacity || !reserve(w,len)) { deliver(b); lost(); }
      }
      if (b->data) memcpy(b->data+pos,data,len);
      data+=len; n-=len; count--;
    }
    atomic_store_explicit(&b->busy, false, memory_order_release); return;
  }
  lose(count);
}
typedef struct { U domain, id; const char *name; atomic_uint_fast64_t mask; atomic_bool callback, activity;
    _Atomic(H) bypass, dispatch; bool cleanup, ptsz; } Site;
#include "sites.h"
static atomic_uint_fast64_t kinds; static atomic_bool live_graphs;
static void refresh(void) {
  for (Site *s=sites; s->name; ++s)
    if ((s->mask=site_mask(kinds,s->domain==1,s->activity,s->callback,s->cleanup && live_graphs))) s->bypass=NULL;
}
static int activity(U k, bool on) { if (k>=63 || (!record_size(k) && k != 17)) return 21;
  if (on) atomic_fetch_or(&kinds,BIT(k)); else atomic_fetch_and(&kinds,~BIT(k));
  if (!on && (k==3 || k==10)) atomic_fetch_add_explicit(&next_id,1,memory_order_relaxed);
  if (k == 4 || k == 5) for (Site *s = sites; s->name; s++) if (s->domain == k - 3) s->activity = on;
  refresh(); return 0;
}
int cuptiActivityEnable(U k) { return activity(k, true); }
int cuptiActivityDisable(U k) { return activity(k, false); }
static int filter(U domain, U id, uint8_t enable) { if (!id || id >= 1024 || enable > 1) return 1;
  for (Site *s = sites; s->name; s++) if (s->domain == domain && s->id == id) s->activity = enable;
  refresh(); return 0;
}
int cuptiActivityEnableRuntimeApi(U id, uint8_t enable) { return filter(2, id, enable); }
int cuptiActivityEnableDriverApi(U id, uint8_t enable) { return filter(1, id, enable); }
int cuptiActivityEnableCudaEventDeviceTimestamps(uint8_t enable) { if (enable > 1) return 1; event_time = enable; return 0; }
int cuptiActivitySetAttribute(U attribute, size_t *size, H value) { if (BAD(size) || !*size || !value) return 1;
  if (attribute == 9) { per_thread = *(uint8_t *)value != 0; } return 0;
}
int cuptiSubscribe(H *out, Callback f, H data) { if (child() || BAD(out) || !f) return 1;
  uintptr_t empty = 0, token = atomic_fetch_add(&serial, 1) + 1;
  if (!atomic_compare_exchange_strong(&handle, &empty, token)) return 39;
  user = data; subscriber = f; *out = (H)token; return 0;
}
static int callbacks(U on, H h, U domain, U id) { if (child() || !h || (uintptr_t)h != handle) return 19;
  if (on > 1 || domain > 6 || id >= 1024) return 1;
  for (Site *s = sites; s->name; s++) if ((!domain || s->domain == domain) && (!id || s->id == id)) s->callback = on;
  refresh(); return 0;
}
int cuptiEnableCallback(U on, H h, U domain, U id) { return domain && id ? callbacks(on, h, domain, id) : 1; }
int cuptiEnableDomain(U on, H h, U domain) { return domain ? callbacks(on, h, domain, 0) : 1; }
int cuptiUnsubscribe(H h) { int rc = callbacks(0, h, 0, 0); if (!rc) { subscriber = NULL; user = NULL; handle = 0; } return rc; }
int cuptiGetCallbackName(U domain, U id, const char **out) { if (BAD(out)) return 1;
  for (Site *s = sites; s->name; s++) if (s->domain == domain && s->id == id) { *out = s->name; return 0; }
  return 1;
}
int cuptiGetVersion(U *out) { if (BAD(out)) return 1; *out = PROFILE == 12 ? 24 : 130001; return 0; }
int cuptiGetResultString(int rc, const char **out) {
  static const char *const names[]={
    [0]="CUPTI_SUCCESS",[1]="CUPTI_ERROR_INVALID_PARAMETER",[12]="CUPTI_ERROR_MAX_LIMIT_REACHED",
    [18]="CUPTI_ERROR_QUEUE_EMPTY",[19]="CUPTI_ERROR_INVALID_HANDLE",[21]="CUPTI_ERROR_INVALID_KIND",
    [39]="CUPTI_ERROR_MULTIPLE_SUBSCRIBERS_NOT_SUPPORTED"};
  if (BAD(out)) return 1;
  const char *name = (U)rc<40 ? names[rc] : NULL; *out=name?name:"CUPTI_ERROR_UNKNOWN"; return !name;
}
static H resolve(_Atomic(H) *cache, const char *name, const char *library) { if (in_resolve || foreign_pid() || (LOAD(users)&EXITING)) return NULL;
  in_resolve=true; int saved = errno; H p = dlsym(RTLD_NEXT, name);
  if (!p) {
    H h = dlopen(library, RTLD_NOLOAD | RTLD_LAZY | RTLD_NODELETE);
    if (!h && !strcmp(library, RUNTIME)) h = dlopen("libcudart.so", RTLD_NOLOAD | RTLD_LAZY | RTLD_NODELETE);
    if (h) { p = dlsym(h, name); dlclose(h); }
  } else {
    Dl_info info;
    H h=dladdr(p,&info) ? dlopen(info.dli_fname,RTLD_NOLOAD|RTLD_LAZY|RTLD_NODELETE) : NULL;
    if (h) dlclose(h); else p=NULL;
  }
  H empty=NULL; if (p) atomic_compare_exchange_strong(cache,&empty,p);
  in_resolve=false; errno=saved; return *cache;
}
#define NEXT(name,lib) ({ static _Atomic(H) addr; H ptr=addr; ptr ? ptr : resolve(&addr,#name,lib); })
#define CALL(name,signature,params) ({ int(*fn) signature=NEXT(name,DRIVER); fn ? fn params : 3; })
static H current(void) { U g=LOAD(generation); if (cached_ctx && ctx_epoch==g) return cached_ctx;
  H ctx=NULL; int d=0; cached_ctx=NULL; device=0;
  if (CALL(cuCtxGetCurrent,(H *),(&ctx)) || !ctx || CALL(cuCtxGetDevice,(int *),(&d))) return ctx;
  device=d; ctx_epoch=g; return cached_ctx=ctx;
}
int make_event(Q *out) { H e = NULL; int rc = CALL(cuEventCreate, (H *, U), (&e, 0)); if (!rc) *out = (Q)e; return rc; }
int drop_event(Q e) {
  int (*destroy)(H) = NEXT(cuEventDestroy_v2, DRIVER); return destroy ? destroy((H)e) : CALL(cuEventDestroy, (H), ((H)e));
}
int put_event(Q e, Q stream) { return CALL(cuEventRecord, (H, H), ((H)e, (H)stream)); }
int ready_event(Q e) { return CALL(cuEventQuery, (H), ((H)e)); }
int elapsed(float *ms, Q a, Q b) { int rc = CALL(cuEventElapsedTime, (float *, H, H), (ms, (H)a, (H)b));
  if (!rc) *ms = (float)(*ms * LOAD(ticks_per_ns));
  return rc;
}
// Names outlive asynchronous completion and CUDA module unloading.
typedef struct { atomic_uintptr_t key; char name[512]; } Symbol;
static Symbol names[4096];
static const char *symbol(H function, U domain, const char *given) {
  uintptr_t key = (uintptr_t)function;
  if (!key || key==UINTPTR_MAX) return "<unknown>";
  for (U i = 0; i < 16; i++) {
    Symbol *p = &names[((key >> 4) + i) % 4096]; uintptr_t old = atomic_load_explicit(&p->key, memory_order_acquire);
    if (old == key) return p->name;
    if (old) continue;
    if (!given) {
      int (*lookup)(const char **, H) = domain == 2 ? NEXT(cudaFuncGetName, RUNTIME) : NEXT(cuFuncGetName, DRIVER);
      if (!lookup || lookup(&given, function) || !given) return "<unknown>";
    }
    if (!atomic_compare_exchange_strong(&p->key, &old, UINTPTR_MAX)) continue;
    size_t n = strnlen(given, sizeof p->name - 1); memcpy(p->name, given, n);
    p->name[n] = 0; atomic_store_explicit(&p->key, key, memory_order_release); return p->name;
  }
  return "<unknown>";
}
typedef struct { Work w; H stream, function; } Op;
static Op kernel(H f, Dim grid, Dim block, Q bytes, H stream) {
  return (Op){.w = {.kind = 10, .grid = grid, .block = block, .dynamic = bytes},.stream = stream,.function = f};
}
static Op runtime_ex(const Config *c, H f) { return c ? kernel(f, c->grid, c->block, c->smem, c->stream) : (Op){0}; }
static Op driver_ex(const Launch *c, H f) { if (!c) return (Op){0}; return kernel(f,c->grid,c->block,c->smem,c->stream); }
static Op copy(U dir, size_t bytes, H stream) { return (Op){.w={.kind=1,.detail=copy_detail(dir),.bytes=bytes},.stream=stream}; }
static Op batch(C data, size_t n, bool volume, H stream) { size_t bytes = 0;
  if (!data || n>65536 || (uintptr_t)data>UINTPTR_MAX-n*112 || (uintptr_t)data%8) return (Op){0};
  for (size_t i=0; i<n; i++) {
    if (!volume) { bytes+=((const size_t *)data)[i]; continue; }
    size_t shape[3]; memcpy(shape,(const uint8_t *)data+112*i+80,sizeof shape);
    bytes+=shape[0]*shape[1]*shape[2];
  }
  Op op = copy(0, bytes, stream); op.w.sequence = n; return op;
}
static Op rectangular(C desc, H stream, U dimensions) { size_t size[3] = {0, 0, 1};
  if (desc) memcpy(size, (const char *)desc + (dimensions == 2 ? 112 : 176), dimensions * sizeof(size_t));
  return copy(0, size[0] * size[1] * size[2], stream);
}
static U direction(U d) { return d == 0 ? 9 : d == 3 ? 8 : d > 3 ? 0 : d; }
static Op fill(U v, Q bytes, H stream) { return (Op){.w = {.kind = 2, .detail = v, .bytes = bytes}, .stream = stream}; }
static atomic_uint_fast64_t sequences[4096];
static Op sync_op(U type, H stream, H event) { U id=event ? uid(event) : UINT32_MAX; Q seq=event ? LOAD(sequences[id%4096]) : 0;
  return (Op){.w={.kind=type?38:36,.detail=type,.event=id,.sequence=seq},.stream=stream};
}
typedef struct { Site *site; Callback callback; H data, ctx; Info info; Q correlation, mask; Api api; Work w;
    size_t ticket; } Call;
static atomic_uint capture_depth;
static void capture_change(int rc, bool begin) {
  U d=LOAD(capture_depth), next; do { next=depth_after(d,rc,begin); } while(next!=d && !atomic_compare_exchange_weak(&capture_depth,&d,next));
}
static bool capturing(H stream) {
  int state=0; if (!LOAD(capture_depth)) return false; int (*check)(H, int *) = NEXT(cuStreamIsCapturing, DRIVER);
  return !check || check(stream, &state) || state;
}
static void enter(Call *c, Site *site, Q mask, Op op, const void *params) {
  if (!tid) { tid = gettid(); pid = LOAD(owner); }
  U id = atomic_fetch_add_explicit(&next_id, 1, memory_order_relaxed) + 1; c->mask = mask;
  c->site = site; c->api = (Api){.kind = site->domain + 3,.cbid = site->id,.pid = pid,.tid = tid,.id = id};
  Work *w = &c->w; *w = op.w; if (site->ptsz && !op.stream) op.stream = (H)2;
  bool time=select_work(w,mask,id,site->domain==2,op.stream==(H)2 ? tid : uid(op.stream),event_time);
  c->callback = mask & CALLBACK ? subscriber : NULL; H ctx = c->ctx = w->kind || c->callback ? current() : NULL;
  w->context = ctx ? uid(ctx) : 1;
  if (w->kind) w->device = device;
  if (op.function && (w->kind || c->callback)) w->name = symbol(op.function, site->domain, NULL);
  if (c->callback && can_call()) {
    c->data=user; c->info=(Info){0,site->name,params,NULL,w->name,ctx,w->context,&c->correlation,id};
    c->callback(c->data, site->domain, site->id, &c->info);
  }
  if (time && !capturing(op.stream)) { c->ticket = gpu_begin((uintptr_t)ctx, (Q)op.stream, w,&lane); if (!c->ticket) lost(); }
  c->api.start = timestamp();
}
static void leave(Call *c, int rc) { Q end = timestamp(); c->api.end = end < c->api.start ? c->api.start : end; c->api.result = rc;
  if (c->ticket) gpu_end(c->ticket, rc == 0);
  if (c->mask & BIT(c->api.kind)) { reset_stack(); emit_api(&c->api, c->mask & BIT(39) ? stack : NULL); }
  if (c->w.kind == 38) emit_work(&c->w, c->api.start, c->api.end, rc);
  if (c->w.kind == 36 && !rc) { sequences[c->w.event % 4096] = c->w.sequence; if (!event_time) emit_work(&c->w, 0, 0, 0); }
  if (c->callback && c->callback == subscriber && can_call()) {
    c->info.site = 1; c->info.result = &rc; c->callback(c->data, c->site->domain, c->site->id, &c->info);
  }
}
#include "graph.h"
typedef struct { Site *site; H wrapper, thunk; _Atomic(H) target; } DriverHook;
static void redirect(int, const char *, H *, Q, const int *, bool);
#include "wrappers.h"
static void redirect(int rc, const char *name, H *out, Q flags, const int *status, bool ptsz) {
  if (rc || !name || BAD(out) || (status && (BAD(status) || *status)) || !*out) return;
  size_t n=strnlen(name,128); if (n==128) return; DriverHook *launch=NULL;
  for (DriverHook *h = hooks; h->site; ++h) {
    Site *s = h->site; if (strncmp(name, s->name, n)) continue;
    const char *suffix = s->name + n;
    if (*suffix && strcmp(suffix, "_v2") && strcmp(suffix, "_v3") && strcmp(suffix, "_v4") && strcmp(suffix, "_ptsz") && strcmp(suffix, "_v2_ptsz")) continue;
    if (*out == h->wrapper || *out == h->thunk) return;
    H target = LOAD(h->target); if (!target) target = resolve(&h->target, s->name, DRIVER);
    if (*out == target) { *out = h->wrapper; return; }
    if (h->thunk && (s->ptsz == (flags == 2 || (!flags && ptsz)) || (!*suffix && s->ptsz))) launch = h;
  }
  // Keep private launch targets separate from direct ELF calls.
  if (launch) { H empty = NULL;
    if (atomic_compare_exchange_strong(&launch->site->dispatch, &empty, *out) || empty == *out) *out = launch->thunk;
  }
}
int cuptiFinalize(void) { if (inside || in_resolve || foreign_pid() || child() || !claim_user(true)) return 12;
  int saved=errno; inside=true; kinds=0;
  for (Site *s = sites; s->name; s++) s->activity = s->callback = false;
  refresh(); subscriber = NULL; user = NULL; handle = 0; poll_graphs(); gpu_flush(true); flush_buffers(); request = NULL;
  complete = NULL; clock_fn = NULL; ticks_per_ns = 1; event_time = false;
  per_thread = false; drops = 0; generation=fork_gen(LOAD(generation),false); cached_ctx=NULL; atomic_fetch_and_explicit(&users,gate_operand(REOPEN),memory_order_acq_rel); inside=false; errno = saved; return 0;
}
