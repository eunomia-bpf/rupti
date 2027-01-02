#define _GNU_SOURCE
#include "rupti.h"
#include <dlfcn.h>
#include <errno.h>
#include <link.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <sys/syscall.h>
#include <unistd.h>

#define THREAD_LOCAL static _Thread_local __attribute__((tls_model("initial-exec")))
/* Clang rejects atomic builtins on _Atomic(void *) (gcc accepts them),
   so load through a void ** alias: same object, same alignment. */
#define LOAD(p) __atomic_load_n((void **)&(p), __ATOMIC_RELAXED)
#define STRING_(x) #x
#define STRING(x) STRING_(x)
#define RUNTIME "libcudart.so." STRING(PROFILE)
#define DRIVER "libcuda.so.1"

typedef struct {
    uint32_t x, y, z;
} Dimensions;

typedef struct {
    Dimensions grid, block;
    size_t shared_bytes;
    void *stream, *attributes;
    uint32_t count;
} RuntimeLaunchConfig;

typedef struct {
    Dimensions grid, block;
    uint32_t shared_bytes;
    void *stream, *attributes;
    uint32_t count;
} DriverLaunchConfig;

typedef void (*ApiCallback)(void *, uint32_t, uint32_t, const void *);

typedef struct {
    uint32_t site;
    const char *name;
    const void *params;
    int *result;
    const char *kernel_name;
    void *context;
    uint32_t uid;
    uint64_t *data;
    uint32_t id;
} CallbackInfo;

typedef struct {
    uint32_t kind, cbid;
    uint64_t start, end;
    uint32_t pid, tid, id;
    int result;
} ApiRecord;

typedef struct {
    uint32_t kind, id, device, context, stream, detail;
    uint64_t bytes;
    const char *name;
    Dimensions grid, block;
    uint32_t dynamic, graph;
    uint64_t node;
    uint32_t event, runtime;
    uint64_t sequence;
} Work;

typedef struct {
    void *graph, *original, *node, *source;
    int type;
    void *dependency, *exec;
} GraphInfo;

typedef struct {
    Work work;
    void *stream, *function;
    Dimensions cluster;
} Operation;

typedef struct {
    uint32_t domain, id;
    const char *name;
    atomic_uint_fast64_t mask;
    atomic_bool callback, activity_enabled;
    _Atomic(void *) bypass, dispatch, target;
    bool cleanup, ptsz;
} Site;

typedef struct {
    Site *site;
    void *wrapper, *thunk;
} DriverHook;

typedef struct {
    Site *site;
    ApiCallback callback;
    void *data, *context, *stream;
    CallbackInfo info;
    uint64_t correlation, mask;
    ApiRecord api;
    Work work;
    size_t ticket;
    bool event_record;
} Call;

typedef struct {
    uint8_t *tls_page_ptr;
    void *cached_ctx;
    size_t lane;
    uint32_t callback_depth, epoch, pid, tid, ctx_epoch, device;
    uint32_t nvtx_depth, nvtx_range_gen, nvtx_range_ep, scoped_drain;
} ShimTlsCore;

_Static_assert(sizeof(CallbackInfo) == 72 && offsetof(CallbackInfo, id) == 64 &&
                   offsetof(CallbackInfo, data) == 56,
               "callback");
_Static_assert(sizeof(Work) == 96 && offsetof(Work, node) == 72 && sizeof(ApiRecord) == 40,
               "packet");
_Static_assert(sizeof(Operation) == 128, "operation");
_Static_assert(sizeof(Site) == 64 && offsetof(Site, target) == 48, "site");
_Static_assert(sizeof(DriverHook) == 24, "driver hook");
_Static_assert(sizeof(Call) == 280 && offsetof(Call, info) == 40 &&
                   offsetof(Call, api) == 128 && offsetof(Call, work) == 168 &&
                   offsetof(Call, ticket) == 264 && offsetof(Call, event_record) == 272,
               "call");
_Static_assert(sizeof(ShimTlsCore) == 64 && offsetof(ShimTlsCore, device) == 44, "tls core");
_Static_assert(RTLD_LAZY == 1 && RTLD_NOLOAD == 4 && RTLD_NODELETE == 0x1000 &&
                   RTLD_DI_LINKMAP == 2 && offsetof(struct link_map, l_addr) == 0,
               "glibc rtld constants");

// Keep static PT_TLS at 66 bytes (`initial-exec`) so late dlopen("libcupti.so.13")
// never exhausts glibc static TLS surplus and never imports __tls_get_addr.
THREAD_LOCAL atomic_bool inside, in_resolve;
THREAD_LOCAL ShimTlsCore tls_core;

#define cached_ctx (tls_core.cached_ctx)

#include "private.h"

extern void rust_cupti_init(void);
extern void rust_cupti_shutdown(void);
extern void *rust_intercept_dlsym(void *, const char *);
extern bool begin(void);
extern void finish(void);
extern bool etbl_active(void);
extern void *resolve(_Atomic(void *) *, const char *, const char *);
extern void *current_context(void);
extern void forget_id(void *);
extern void remember_context(void *, uint32_t);
extern void remember_primary(void *, uint32_t);
extern void forget_context(void *);
extern void forget_primary(uint32_t);
extern void context_gone(void *, int);
extern void bind_symbol(void *, void *, bool, const char *);
extern void invalidate_symbols(void *);
extern void capture_change(int, bool);
extern void resource(uint32_t, void *, void *);
extern void graph_notice(uint32_t, GraphInfo);
extern void dependencies(void *, void *const *, void *const *, size_t);
extern void created_node(void *, void *, void *const *, size_t);
extern void cloned(void *, void *);
extern Operation kernel(void *, Dimensions, Dimensions, uint64_t, void *);
extern Operation runtime_launch(const RuntimeLaunchConfig *, void *);
extern Operation driver_launch(const DriverLaunchConfig *, void *);
extern Operation copy_op(uint32_t, size_t, void *);
extern Operation batch_copy(const void *, size_t, bool, void *);
extern Operation rectangular_copy(const void *, void *, uint32_t);
extern uint32_t direction(uint32_t);
extern Operation fill_op(uint32_t, uint64_t, void *);
extern Operation sync_transfer(Operation);
extern Operation sync_op(uint32_t, void *, void *);
extern Operation graph_op(void *, void *);
extern Operation peer_copy(size_t, void *, uint32_t, uint32_t, void *, void *, bool);
extern void stream_event(const Call *, void *, uint32_t, int, bool);
extern void memory_event(const Call *, uint64_t, size_t, uint32_t, bool);
extern void async_memory(const Call *, uint64_t, size_t, bool, void *);
extern int instantiate(const Call *, rupti_instantiate_fn, void **, void *, void **, char *,
                       size_t);
extern int with_flags(const Call *, int (*)(void **, void *, uint64_t), void **, void *, uint64_t);
extern int with_params(const Call *, int (*)(void **, void *, void *), void **, void *, void *);
extern int replay(Call *, int (*)(void *, void *), void *, void *);
extern int destroy_exec(int (*)(void *), void *);
extern int update_exec(int (*)(void *, void *, void **, int *), void *, void *, void **, int *);
extern int update_exec_v2(int (*)(void *, void *, void *), void *, void *, void *);
extern int update_node(uint32_t, int (*)(void *, void *, const void *), void *, void *, const void *);
extern int update_node4(uint32_t, int (*)(void *, void *, const void *, void *), void *, void *, const void *, void *);
extern void enter(Call *, Site *, uint64_t, Operation, const void *);
extern void leave(Call *, int);
extern void redirect(int, const char *, void **, uint64_t, const int *, bool);

#include "sites.h"
#include "wrappers.h"

ShimTlsCore *shim_tls_core_ptr(void) { return &tls_core; }
atomic_bool *shim_tls_inside_ptr(void) { return &inside; }
atomic_bool *shim_tls_in_resolve_ptr(void) { return &in_resolve; }
Site *shim_sites_ptr(void) { return sites; }
const DriverHook *shim_hooks_ptr(void) { return hooks; }

// The driver accepts flags in cuStreamCreate. Some loaders use the runtime spelling.
int cuStreamCreateWithFlags(void **out, uint32_t flags) {
    return cuStreamCreate(out, flags);
}

__attribute__((constructor)) static void init(void) { rust_cupti_init(); }
__attribute__((destructor)) static void shutdown_profile(void) { rust_cupti_shutdown(); }

void *rupti_dlsym_old(void *h, const char *symbol) { return rust_intercept_dlsym(h, symbol); }
void *rupti_dlsym_new(void *h, const char *symbol) { return rust_intercept_dlsym(h, symbol); }

#if defined(__aarch64__)
__asm__(".symver rupti_dlsym_old,dlsym@GLIBC_2.17");
#else
__asm__(".symver rupti_dlsym_old,dlsym@GLIBC_2.2.5");
#endif
__asm__(".symver rupti_dlsym_new,dlsym@@GLIBC_2.34");
