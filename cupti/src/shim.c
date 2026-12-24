#define _GNU_SOURCE
#include "rupti.h"
#include <dlfcn.h>
#include <link.h>
#include <errno.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <time.h>
#include <pthread.h>
#include <sched.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

#define THREAD_LOCAL static _Thread_local __attribute__((tls_model("initial-exec")))
#define LOAD(p) atomic_load_explicit(&(p), memory_order_relaxed)
#define ACTIVITY_BIT(k) (UINT64_C(1) << (k))
#define CALLBACK_BIT ACTIVITY_BIT(63)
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

typedef void (*BufferRequest)(unsigned char **, size_t *, size_t *);
typedef void (*BufferComplete)(void *, uint32_t, unsigned char *, size_t, size_t);
typedef uint64_t (*TimestampCallback)(void);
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

_Static_assert(sizeof(CallbackInfo) == 72 && offsetof(CallbackInfo, id) == 64 &&
                   offsetof(CallbackInfo, data) == 56,
               "callback");
_Static_assert(sizeof(Work) == 96 && offsetof(Work, node) == 72 && sizeof(ApiRecord) == 40,
               "packet");

// Rust entry points used by the preload library.
#include "private.h"
typedef struct {
    void *graph, *original, *node, *source;
    int type;
    void *dependency, *exec;
} GraphInfo;
#define EXTRA_BIT ACTIVITY_BIT(61)
extern const char *cbid_static_name(uint32_t, uint32_t);
extern bool scope_is_scoped(void);
extern uint64_t scope_domain_bits(uint32_t);
extern void scope_domain_update(uint32_t, uint32_t, bool);
extern uint64_t scoped_mask(void *, uint64_t);
extern void report_callback(uint32_t, uint32_t, const void *);
extern void reset_scopes(void);
extern void resource(uint32_t, void *, void *);
extern void graph_notice(uint32_t, GraphInfo);
extern void dependencies(void *, void *const *, void *const *, size_t);
extern void created_node(void *, void *, void *const *, size_t);
extern void cloned(void *, void *);
extern void stream_event_rs(uint64_t, uint32_t, uint32_t, void *, void *, uint32_t, int, bool);
extern void flush_overhead(uint64_t);
extern void reset_allocations(void);
extern void allocation_event_rs(uint64_t, uint32_t, uint32_t, uint32_t, uint64_t, size_t, uint32_t, bool, bool, void *);
extern void peer_copy_fill(Work *, uint32_t, uint32_t, void *, void *, bool);
extern void reset_markers(void);
extern void nvtx_advance_start_epoch(void);
extern void nvtx_shutdown(void);
extern uint64_t site_mask(uint64_t, bool, bool, bool, bool);
extern bool select_work(Work *, uint64_t, uint32_t, bool, uint32_t, bool);
extern uint32_t depth_after(uint32_t, int, bool);
extern int stack_push(void *, uint32_t, uint64_t);
extern int stack_pop(void *, uint32_t, uint64_t *);
extern void stack_reset(void *);

typedef struct {
    size_t capacity, limit, count, used;
} BufferWindow;

extern bool reserve(BufferWindow *, size_t);
static uint32_t uid(void *);
extern uint32_t next_handle(uint32_t);
extern uint32_t lookup_handle(uint64_t, uint64_t, uint32_t);
extern size_t buffer_bound(bool, size_t);
extern size_t buffer_probe_count(size_t, bool, bool);
extern size_t buffer_probe_slot(size_t, size_t, size_t, bool, bool, bool);
extern uint32_t sync_mem_op_kind(uint32_t, uint32_t);
extern uint64_t alloc_extent_bytes(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t channel_elem_bytes(int32_t, int32_t, int32_t, int32_t);
extern uint32_t copy_detail(uint32_t);
extern uint32_t copy_detail_mem(uint32_t, uint32_t, uint32_t);
extern uint32_t runtime_memcpy_dir(uint32_t, uint32_t, uint32_t);
extern uint32_t sm_shared_memory_executed(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t, uint32_t);
extern uint8_t sanitize_shared_memory_config(int32_t);
extern uint8_t kernel_shmem_limit_config(uint32_t, uint32_t, uint32_t, uint32_t);
extern uint64_t kernel_local_memory_total(uint32_t, const uint32_t[3], const uint32_t[3], uint64_t, uint64_t);
extern bool etbl_set_in_alloc(bool);
extern bool etbl_in_hw_cb(void);
extern bool etbl_is_default_stream(void *ctx, void *stream);
extern bool etbl_in_internal_cb(void);
extern bool etbl_stream_capturing(void *);
extern uint64_t etbl_fast_mask(void *);
extern uint32_t etbl_tls_depth(void);
extern uint32_t etbl_tls_corr_id(void);
extern void etbl_tls_reset_epoch(void);
extern void etbl_tls_reset_qmd_cache(void);
extern void etbl_on_callback(void *, uint32_t, uint32_t, const void *);
extern void etbl_unsubscribe_driver(void);
extern void graph_configure(size_t, size_t, uint32_t);
extern bool graph_has_live(void);
extern void poll_graphs(bool);
extern void retire_modules(void);
extern void context_gone(void *, int);
extern int graph_instantiate(uint64_t, rupti_instantiate_fn, void **, void *, void **, char *, size_t);
extern int graph_instantiate_flags(uint64_t, int (*)(void **, void *, uint64_t), void **, void *, uint64_t);
extern int graph_instantiate_params(uint64_t, int (*)(void **, void *, void *), void **, void *, void *);
extern int graph_replay(void *, const char *, bool, uint32_t, uint64_t, Work *, size_t *, size_t *,
                        int (*)(void *, void *), void *, void *);
extern int graph_destroy_exec(int (*)(void *), void *);
extern void emit_api(const ApiRecord *, const void *);
extern void emit_work(const Work *, uint64_t, uint64_t, int);
extern int next_record(uint8_t *, size_t, void **);

int cuptiActivityGetNextRecord(uint8_t *buffer, size_t bytes, void **record) {
    return next_record(buffer, bytes, record);
}

extern size_t record_size(uint32_t);
extern size_t gpu_begin(uintptr_t, uint64_t, const Work *, size_t *);
THREAD_LOCAL size_t lane;
extern void gpu_end(size_t, bool);
extern void gpu_flush(bool);
extern void gpu_break_chain(uintptr_t);
extern uint32_t hw_normalize_cbid(uint32_t);
extern bool etbl_active(void);
extern bool etbl_ensure_init(void);
extern void etbl_sync_domains(void);
extern void etbl_drain(bool);
extern void etbl_finalize(void);
extern void etbl_recalibrate_all(void);
extern void etbl_retire_ctx(void *, int);
extern void etbl_set_api_bit(uint32_t, uint32_t, bool);
extern void etbl_set_api_all(uint32_t, bool);
extern void etbl_set_cb_bit(uint32_t, uint32_t, bool);
extern void etbl_set_cb_all(uint32_t, bool);
extern void etbl_reset_bits(void);
extern const char *etbl_cached_cb_name(uint32_t, uint32_t);

// Calibrate the callback against the midpoint of each pair of host timestamps.
static _Atomic(TimestampCallback) clock_fn;
static _Atomic(double) ticks_per_ns = 1;

static uint64_t clock_ns(clockid_t id) {
    struct timespec now = {0};
    clock_gettime(id, &now);
    return (uint64_t)now.tv_sec * 1000000000 + now.tv_nsec;
}

static bool can_call(void);

static double measure_clock_rate(TimestampCallback read_ticks) {
    uint64_t before = clock_ns(CLOCK_MONOTONIC_RAW);
    uint64_t first_ticks = can_call() ? read_ticks() : 0;
    uint64_t after = clock_ns(CLOCK_MONOTONIC_RAW);
    uint64_t begin = before + (after - before) / 2;
    for (uint32_t i = 0; i < 50000 && clock_ns(CLOCK_MONOTONIC_RAW) - begin < 250000; i++) {
    }
    before = clock_ns(CLOCK_MONOTONIC_RAW);
    uint64_t last_ticks = can_call() ? read_ticks() : 0;
    after = clock_ns(CLOCK_MONOTONIC_RAW);
    uint64_t end = before + (after - before) / 2;
    if (end <= begin || last_ticks <= first_ticks + 1) {
        return 1.0;
    }
    double ratio = (double)(last_ticks - first_ticks) / (double)(end - begin);
    return ratio > 0.99 && ratio < 1.01 ? 1.0 : ratio;
}

static _Atomic(BufferRequest) request;
static _Atomic(BufferComplete) complete;
static _Atomic(ApiCallback) subscriber;
static _Atomic(void *) user;
static atomic_uintptr_t handle, serial;
static atomic_uint active_callbacks;
static atomic_bool subscribed;
THREAD_LOCAL unsigned callback_depth;

// The second check closes the race between admission and unsubscribe.
static bool callback_enter(void) {
    if (!subscribed) return false;
    atomic_fetch_add(&active_callbacks, 1);
    if (!subscribed) {
        atomic_fetch_sub(&active_callbacks, 1);
        return false;
    }
    ++callback_depth;
    return true;
}

static void callback_leave(void) {
    --callback_depth;
    atomic_fetch_sub(&active_callbacks, 1);
}

static atomic_uint_fast64_t kinds;
static atomic_uint next_id, generation;
static atomic_size_t drops;
static atomic_bool event_time, per_thread;
THREAD_LOCAL atomic_bool inside, in_resolve;
// Keep static PT_TLS tiny (<160 B) so late dlopen("libcupti.so.13") inside
// PyTorch/libgomp processes never hits glibc's static TLS surplus limit.
// Per-thread scratch (external-id stack, NVTX range stack, export-table TLS)
// lives in a lock-free 256-slot BSS slab with anonymous mmap overflow.
#define TLS_PAGE_BYTES 4096u
#define TLS_POOL_SLOTS 256u
#define TLS_OFF_STACK  0u
#define TLS_OFF_NVTX   640u
#define TLS_OFF_ETBL     1664u
#define TLS_OFF_DISPATCH 3584u

static _Alignas(64) uint8_t tls_pool[TLS_POOL_SLOTS][TLS_PAGE_BYTES];
static atomic_uint tls_pool_used[TLS_POOL_SLOTS];
static _Alignas(64) uint8_t tls_emergency[TLS_PAGE_BYTES];
static atomic_int tls_key_state;
static pthread_key_t tls_key;
THREAD_LOCAL uint8_t *tls_page_ptr;

static void tls_page_dtor(void *ptr) {
    if (!ptr || ptr == tls_emergency) {
        return;
    }
    uintptr_t p = (uintptr_t)ptr;
    uintptr_t base = (uintptr_t)tls_pool;
    if (p >= base && p < base + sizeof(tls_pool)) {
        size_t idx = (size_t)(p - base) / TLS_PAGE_BYTES;
        memset(ptr, 0, TLS_PAGE_BYTES);
        atomic_store_explicit(&tls_pool_used[idx], 0, memory_order_release);
    } else {
        munmap(ptr, TLS_PAGE_BYTES);
    }
}

__attribute__((noinline)) static uint8_t *tls_page_alloc(void) {
    if (LOAD(tls_key_state) == 0) {
        int expected = 0;
        if (atomic_compare_exchange_strong_explicit(&tls_key_state, &expected, 1,
                                                    memory_order_acq_rel, memory_order_relaxed)) {
            int rc = pthread_key_create(&tls_key, tls_page_dtor);
            atomic_store_explicit(&tls_key_state, rc == 0 ? 2 : -1, memory_order_release);
        }
    }
    uint8_t *slot = NULL;
    static atomic_uint tls_hint;
    uint32_t start = atomic_fetch_add_explicit(&tls_hint, 1, memory_order_relaxed);
    for (uint32_t i = 0; i < TLS_POOL_SLOTS; ++i) {
        uint32_t idx = (start + i) & (TLS_POOL_SLOTS - 1);
        if (atomic_load_explicit(&tls_pool_used[idx], memory_order_relaxed) == 0 &&
            atomic_exchange_explicit(&tls_pool_used[idx], 1, memory_order_acq_rel) == 0) {
            slot = tls_pool[idx];
            break;
        }
    }
    if (!slot) {
        void *m = mmap(NULL, TLS_PAGE_BYTES, PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        slot = (m && m != MAP_FAILED) ? (uint8_t *)m : tls_emergency;
    }
    tls_page_ptr = slot;
    if (atomic_load_explicit(&tls_key_state, memory_order_acquire) == 2 && slot != tls_emergency) {
        (void)pthread_setspecific(tls_key, slot);
    }
    return slot;
}

static inline uint8_t *tls_page(void) {
    uint8_t *p = tls_page_ptr;
    return __builtin_expect(p != NULL, 1) ? p : tls_page_alloc();
}

static inline uint64_t *ext_stack(void) {
    return (uint64_t *)(tls_page() + TLS_OFF_STACK);
}
_Static_assert(sizeof(uint64_t[75]) <= TLS_OFF_NVTX - TLS_OFF_STACK, "ext_stack fits");
THREAD_LOCAL uint32_t epoch, pid, tid, ctx_epoch, device;
THREAD_LOCAL void *cached_ctx;

// Admission, teardown and fork transitions share the Rust gate operations.
static atomic_uint owner, users;
static uint32_t graph_budget;
static size_t graph_limit, graph_banks;
extern size_t configure_limits(size_t, size_t);
extern bool gpu_anchor(uintptr_t, uint64_t, uint64_t *, uint64_t *);

static size_t capacity_value(const char *name) {
    const char *value = getenv(name);
    size_t result = 0;
    while (value && *value) {
        if (*value < '0' || *value > '9' || result > 256) {
            return 0;
        }
        result = result * 10 + (*value++ - '0');
    }
    return result;
}

enum { FINISH, REOPEN, SHUTDOWN, EXITING = 1u << 31 };

static bool foreign_pid(void) {
    uint32_t self = getpid(), zero = 0;
    if (!LOAD(owner)) {
        atomic_compare_exchange_strong(&owner, &zero, self);
    }
    return LOAD(owner) != self;
}

extern uint32_t gate_operand(uint32_t);
extern uint32_t fork_event(uint32_t, bool, bool);
extern uint32_t fork_gen(uint32_t, bool);
extern uint32_t user_gate(uint32_t, bool, uint32_t);

static void on_fork(void) {
    generation = fork_event(LOAD(generation), true, true);
}

static bool claim_user(bool close) {
    uint32_t old = LOAD(users), next;
    do {
        next = user_gate(old, close, LOAD(generation));
        if (next == old) {
            return false;
        }
    } while (!atomic_compare_exchange_weak_explicit(&users, &old, next, memory_order_acq_rel,
                                                    memory_order_relaxed));
    return true;
}

extern bool callback_open(uint32_t, uint32_t);

static bool can_call(void) {
    return callback_open(atomic_load_explicit(&users, memory_order_acquire), LOAD(generation));
}

static bool in_fork_child(void) {
    return LOAD(generation) == UINT32_MAX;
}

__attribute__((constructor)) static void init(void) {
    bool registered = !foreign_pid() && !pthread_atfork(NULL, NULL, on_fork);
    if (!registered) {
        generation = fork_event(LOAD(generation), false, false);
    }
    graph_limit = configure_limits(capacity_value("RUPTI_GRAPH_CAPACITY"),
                                   capacity_value("RUPTI_TIMELINES"));
    graph_banks = capacity_value("RUPTI_GRAPH_BANKS");
    if (graph_banks > 8 || graph_banks == 0) {
        graph_banks = 1;
    }
    const char *value = getenv("RUPTI_GRAPH_NODE_BUDGET");
    uint32_t budget = 0;
    if (value) {
        while (*value >= '0' && *value <= '9') {
            budget = budget * 10 + (*value++ - '0');
            if (budget > 2048) {
                budget = 2048;
            }
        }
        if (!*value) {
            graph_budget = budget;
        }
    }
    graph_configure(graph_limit, graph_banks, graph_budget);
    if (!getenv("NVTX_INJECTION64_PATH")) {
        Dl_info info;
        if (dladdr((void *)init, &info) && info.dli_fname && *info.dli_fname) {
            const char *soname = "libcupti.so." STRING(PROFILE);
            const char *chosen = info.dli_fname;
            void *h = dlopen(soname, RTLD_NOLOAD | RTLD_LAZY);
            if (h) {
                // Compare the mapping itself, even if a dependency exports the same symbols.
                struct link_map *map = NULL;
                if (!dlinfo(h, RTLD_DI_LINKMAP, &map) && map &&
                    (void *)map->l_addr == info.dli_fbase) {
                    chosen = soname;
                }
                dlclose(h);
            }
            setenv("NVTX_INJECTION64_PATH", chosen, 0);
        }
    }
}

__attribute__((destructor)) static void shutdown_profile(void) {
    uint32_t prev = atomic_fetch_or_explicit(&users, gate_operand(SHUTDOWN), memory_order_acq_rel);
    if ((prev & 0x3fffffffu) == 0) nvtx_shutdown();
}

static void finish(void) {
    atomic_fetch_sub_explicit(&users, gate_operand(FINISH), memory_order_release);
    atomic_store_explicit(&inside, false, memory_order_release);
}

static bool begin(void) {
    if (LOAD(inside) || LOAD(in_resolve) || in_fork_child()) {
        return false;
    }
    atomic_store_explicit(&inside, true, memory_order_relaxed);
    if (claim_user(false)) {
        return true;
    }
    inside = false;
    return false;
}

#define INVALID_POINTER(p)                                                                         \
    (!(p) || (uintptr_t)(p) % __alignof__(*(p)) || (uintptr_t)(p) > UINTPTR_MAX - sizeof(*(p)))

static void reset_stack(void) {
    uint32_t current_epoch = LOAD(generation);
    if (epoch != current_epoch) {
        stack_reset(ext_stack());
        epoch = current_epoch;
    }
}

// Thread-local external correlation stack: never invokes user callbacks, so no
// global `users` CAS pin is needed on the 100k+/step PyTorch RecordFunction path.
int cuptiActivityPushExternalCorrelationId(uint32_t kind, uint64_t id) {
    if (in_fork_child() || (LOAD(users) & EXITING) || LOAD(inside) || LOAD(in_resolve)) {
        return 12;
    }
    reset_stack();
    return stack_push(ext_stack(), kind, id);
}

int cuptiActivityPopExternalCorrelationId(uint32_t kind, uint64_t *out) {
    if ((out && INVALID_POINTER(out)) || in_fork_child() || (LOAD(users) & EXITING) ||
        LOAD(inside) || LOAD(in_resolve)) {
        return 1;
    }
    reset_stack();
    return stack_pop(ext_stack(), kind, out);
}

uint64_t timestamp(void) {
    TimestampCallback read_ticks = LOAD(clock_fn);
    return read_ticks && can_call() ? read_ticks() : clock_ns(CLOCK_MONOTONIC);
}

static bool flush_buffers(void);
static uint64_t current_mask(void);

int cuptiActivityFlushAll(uint32_t flags) {
    (void)flags;
    if (!begin()) {
        return 12;
    }
    int saved = errno;
    uint64_t start = (current_mask() & ACTIVITY_BIT(17)) ? timestamp() : 0;
    etbl_drain(true);
    gpu_flush(false);
    poll_graphs(false);
    if (start) flush_overhead(start);
    bool flushed = flush_buffers();
    finish();
    errno = saved;
    return flushed ? 0 : 12;
}

int cuptiActivityRegisterTimestampCallback(TimestampCallback read_ticks) {
    if (!read_ticks || !begin()) {
        return 1;
    }
    int saved = errno;
    bool changed = (clock_fn != read_ticks);
    if (changed) {
        etbl_drain(true);
        poll_graphs(true);
        gpu_flush(true);
        ticks_per_ns = measure_clock_rate(read_ticks);
    }
    clock_fn = read_ticks;
    if (changed) {
        etbl_recalibrate_all();
    }
    finish();
    errno = saved;
    return 0;
}

int cuptiActivityRegisterCallbacks(BufferRequest request_buffer, BufferComplete complete_buffer) {
    if (!request_buffer || !complete_buffer || inside || in_resolve || in_fork_child() ||
        LOAD(users)) {
        return 1;
    }
    if (request && (request != request_buffer || complete != complete_buffer) &&
        cuptiActivityFlushAll(1)) {
        return 12;
    }
    complete = complete_buffer;
    request = request_buffer;
    return 0;
}

static void count_drops(size_t count) {
    size_t previous = LOAD(drops);
    while (count && !atomic_compare_exchange_weak(&drops, &previous,
                                                  count > SIZE_MAX - previous ? SIZE_MAX
                                                                              : previous + count)) {
    }
}

static atomic_size_t drops_pool, drops_etbl, drops_graph, drops_other;
static atomic_int debug_env_state; // 0=uninit, 1=off, 2=on
static atomic_bool debug_backend_logged;

static bool rupti_debug_enabled(void) {
    int st = atomic_load_explicit(&debug_env_state, memory_order_acquire);
    if (!st) {
        const char *v = getenv("RUPTI_DEBUG");
        st = (v && v[0] && v[0] != '0') ? 2 : 1;
        atomic_store_explicit(&debug_env_state, st, memory_order_release);
    }
    return st == 2;
}

static size_t dbg_append_str(char *buf, size_t pos, size_t cap, const char *s) {
    while (*s && pos < cap) buf[pos++] = *s++;
    return pos;
}

static size_t dbg_append_u64(char *buf, size_t pos, size_t cap, uint64_t v) {
    char tmp[24];
    size_t n = 0;
    do {
        tmp[n++] = (char)('0' + (v % 10));
        v /= 10;
    } while (v && n < sizeof tmp);
    while (n && pos < cap) buf[pos++] = tmp[--n];
    return pos;
}

static void rupti_debug_emit(const char *buf, size_t len) {
    (void)syscall(SYS_write, 2, buf, len);
}

static void rupti_debug_log_backend(const char *backend) {
    if (!rupti_debug_enabled()) return;
    if (atomic_exchange_explicit(&debug_backend_logged, true, memory_order_acq_rel)) return;
    char buf[96];
    size_t n = 0;
    n = dbg_append_str(buf, n, sizeof buf, "[rupti] backend=");
    n = dbg_append_str(buf, n, sizeof buf, backend);
    n = dbg_append_str(buf, n, sizeof buf, "\n");
    rupti_debug_emit(buf, n);
}

static void rupti_debug_log_finalize(bool etbl_was_active) {
    if (!rupti_debug_enabled()) return;
    size_t p = atomic_exchange_explicit(&drops_pool, 0, memory_order_acq_rel);
    size_t e = atomic_exchange_explicit(&drops_etbl, 0, memory_order_acq_rel);
    size_t g = atomic_exchange_explicit(&drops_graph, 0, memory_order_acq_rel);
    size_t o = atomic_exchange_explicit(&drops_other, 0, memory_order_acq_rel);
    char buf[192];
    size_t n = 0;
    n = dbg_append_str(buf, n, sizeof buf, "[rupti] finalize backend=");
    n = dbg_append_str(buf, n, sizeof buf, etbl_was_active ? "etbl" : "events");
    n = dbg_append_str(buf, n, sizeof buf, " drops_total=");
    n = dbg_append_u64(buf, n, sizeof buf, (uint64_t)(p + e + g + o));
    n = dbg_append_str(buf, n, sizeof buf, " pool=");
    n = dbg_append_u64(buf, n, sizeof buf, (uint64_t)p);
    n = dbg_append_str(buf, n, sizeof buf, " etbl=");
    n = dbg_append_u64(buf, n, sizeof buf, (uint64_t)e);
    n = dbg_append_str(buf, n, sizeof buf, " graph=");
    n = dbg_append_u64(buf, n, sizeof buf, (uint64_t)g);
    n = dbg_append_str(buf, n, sizeof buf, " other=");
    n = dbg_append_u64(buf, n, sizeof buf, (uint64_t)o);
    n = dbg_append_str(buf, n, sizeof buf, "\n");
    rupti_debug_emit(buf, n);
    atomic_store_explicit(&debug_backend_logged, false, memory_order_release);
}

static void lost_pool(void) {
    atomic_fetch_add_explicit(&drops_pool, 1, memory_order_relaxed);
    count_drops(1);
}

static void lost_etbl(void) {
    atomic_fetch_add_explicit(&drops_etbl, 1, memory_order_relaxed);
    count_drops(1);
}

static void lost_graph(void) {
    atomic_fetch_add_explicit(&drops_graph, 1, memory_order_relaxed);
    count_drops(1);
}

void lost(void) {
    atomic_fetch_add_explicit(&drops_other, 1, memory_order_relaxed);
    count_drops(1);
}

int cuptiActivityGetNumDroppedRecords(void *context, uint32_t stream, size_t *out) {
    (void)context;
    (void)stream;
    if (INVALID_POINTER(out)) {
        return 1;
    }
    *out = atomic_exchange(&drops, 0);
    return 0;
}

typedef struct {
    atomic_bool busy;
    unsigned char *data;
    BufferWindow window;
    BufferComplete done;
} Buffer;

enum { BUFFER_COUNT = 64, EXTERNAL_RECORD_BYTES = 24 };

static Buffer buffers[BUFFER_COUNT];
static atomic_size_t pool_limit = BUFFER_COUNT, buffer_size = SIZE_MAX;
static atomic_uint ordered_owner;

static void deliver(Buffer *buffer) {
    if (buffer->data && can_call()) {
        buffer->done(NULL, 0, buffer->data, buffer->window.capacity, buffer->window.used);
    }
    buffer->data = NULL;
    buffer->window = (BufferWindow){0};
}

static bool flush_buffers(void) {
    if (!tid) tid = (uint32_t)gettid();
    bool flushed = true;
    uint64_t deadline = 0;
    for (Buffer *buffer = buffers; buffer < buffers + BUFFER_COUNT; ++buffer) {
        while (atomic_exchange_explicit(&buffer->busy, true, memory_order_acquire)) {
            if (!deadline) deadline = clock_ns(CLOCK_MONOTONIC) + 1000000000;
            if (clock_ns(CLOCK_MONOTONIC) >= deadline) {
                flushed = false;
                goto next;
            }
            sched_yield();
        }
        if (buffer == buffers) {
            atomic_store_explicit(&ordered_owner, tid, memory_order_relaxed);
        }
        deliver(buffer);
        if (buffer == buffers) {
            atomic_store_explicit(&ordered_owner, 0, memory_order_relaxed);
        }
        atomic_store_explicit(&buffer->busy, false, memory_order_release);
    next: ;
    }
    return flushed;
}

static void append_to_buffer(Buffer *buffer, BufferRequest request_buffer,
                             const unsigned char *data, size_t bytes, size_t count) {
    BufferWindow *window = &buffer->window;
    while (count) {
        // Copy the whole group when possible. Otherwise split off one correlation record.
        size_t offset = window->used;
        if (count > 1 && (!window->limit || window->limit - window->count >= count) &&
            reserve(window, bytes)) {
            memcpy(buffer->data + offset, data, bytes);
            window->count += count - 1;
            break;
        }
        size_t record_bytes = count > 1 ? EXTERNAL_RECORD_BYTES : bytes;
        if (!reserve(window, record_bytes)) {
            deliver(buffer);
            offset = 0;
            buffer->done = complete;
            if (buffer->done && can_call()) {
                request_buffer(&buffer->data, &window->capacity, &window->limit);
                size_t cap = LOAD(buffer_size);
                if (window->capacity > cap) window->capacity = cap;
            }
            if (!buffer->data || (uintptr_t)buffer->data % 8 || window->capacity > INTPTR_MAX ||
                (uintptr_t)buffer->data > UINTPTR_MAX - window->capacity ||
                !reserve(window, record_bytes)) {
                deliver(buffer);
                lost();
            }
        }
        if (buffer->data) {
            memcpy(buffer->data + offset, data, record_bytes);
        }
        data += record_bytes;
        bytes -= record_bytes;
        count--;
    }
}

void append_record(const unsigned char *data, size_t bytes, size_t count, bool ordered) {
    BufferRequest request_buffer = LOAD(request);
    if (!request_buffer) {
        count_drops(count);
        return;
    }
    if (!tid) tid = (uint32_t)gettid();
    size_t pool = LOAD(pool_limit);
    bool reserve_ordered = (LOAD(kinds) & ACTIVITY_BIT(12)) != 0;
    size_t tries = buffer_probe_count(pool, ordered, reserve_ordered);
    if (!tries) {
        count_drops(count);
        return;
    }
    if (ordered) {
        if (atomic_load_explicit(&ordered_owner, memory_order_relaxed) == tid) {
            count_drops(count);
            return;
        }
        size_t slot = buffer_probe_slot(pool, 0, tid, LOAD(per_thread), true, reserve_ordered);
        Buffer *buffer = &buffers[slot];
        uint64_t deadline = 0;
        while (atomic_exchange_explicit(&buffer->busy, true, memory_order_acquire)) {
            if (!deadline) deadline = clock_ns(CLOCK_MONOTONIC) + 1000000000;
            if (clock_ns(CLOCK_MONOTONIC) >= deadline) {
                count_drops(count);
                return;
            }
            sched_yield();
        }
        atomic_store_explicit(&ordered_owner, tid, memory_order_relaxed);
        append_to_buffer(buffer, request_buffer, data, bytes, count);
        atomic_store_explicit(&ordered_owner, 0, memory_order_relaxed);
        atomic_store_explicit(&buffer->busy, false, memory_order_release);
        return;
    }
    bool pt = LOAD(per_thread);
    for (size_t i = 0; i < tries; i++) {
        size_t slot = buffer_probe_slot(pool, i, tid, pt, false, reserve_ordered);
        Buffer *buffer = &buffers[slot];
        if (atomic_exchange_explicit(&buffer->busy, true, memory_order_acquire)) {
            continue;
        }
        if (slot == 0) {
            atomic_store_explicit(&ordered_owner, tid, memory_order_relaxed);
        }
        append_to_buffer(buffer, request_buffer, data, bytes, count);
        if (slot == 0) {
            atomic_store_explicit(&ordered_owner, 0, memory_order_relaxed);
        }
        atomic_store_explicit(&buffer->busy, false, memory_order_release);
        return;
    }
    count_drops(count);
}

typedef struct {
    uint32_t domain, id;
    const char *name;
    atomic_uint_fast64_t mask;
    atomic_bool callback, activity_enabled;
    _Atomic(void *) bypass, dispatch, target;
    bool cleanup, ptsz;
} Site;

#include "sites.h"


// A shard serializes insertion and removal of a key. Each shard has 256
// slots. The shared counter cannot wrap or overlap a per-thread stream ID.
enum { ID_SHARDS = 256, ID_SLOTS = 256 };
typedef struct { uintptr_t key; uint32_t id; } HandleSlot;
static struct {
    atomic_bool busy;
    HandleSlot slots[ID_SLOTS];
} identifiers[ID_SHARDS];
static atomic_uint last_handle = 0x7fffffff;

static uint32_t handle_hash(uintptr_t key) {
    key ^= key >> 33;
    key *= UINT64_C(0xff51afd7ed558ccd);
    return (uint32_t)(key ^ (key >> 33));
}

static uint32_t mapped_id(void *object, bool remove) {
    uintptr_t key = (uintptr_t)object;
    if (!key || in_fork_child()) return 0;
    uint32_t hash = handle_hash(key), shard = hash % ID_SHARDS, id = 0;
    while (atomic_exchange_explicit(&identifiers[shard].busy, true, memory_order_acquire))
        sched_yield();
    HandleSlot *empty = NULL;
    for (unsigned i = 0; i < ID_SLOTS; ++i) {
        HandleSlot *slot = &identifiers[shard].slots[((hash >> 8) + i) % ID_SLOTS];
        if (!slot->id && !empty) empty = slot;
        if (!slot->key) break;
        id = lookup_handle(key, slot->key, slot->id);
        if (id) {
            if (remove) slot->id = 0; // Tombstone preserves the probe chain.
            break;
        }
    }
    if (!remove && !id && empty) {
        unsigned last = LOAD(last_handle);
        do {
            id = next_handle(last);
        } while (id && !atomic_compare_exchange_weak(&last_handle, &last, id));
        if (id) *empty = (HandleSlot){key, id};
    }
    atomic_store_explicit(&identifiers[shard].busy, false, memory_order_release);
    return id;
}

static uint32_t uid(void *object) {
    if ((uintptr_t)object <= 1) return (uintptr_t)object;
    if (object == (void *)2) return (uint32_t)gettid();
    return mapped_id(object, false);
}

static void forget_id(void *object) {
    mapped_id(object, true);
}

static uint32_t ctx_default_stream_id(void *ctx) {
    return ctx ? mapped_id((void *)((uintptr_t)ctx | 1u), false) : 0;
}

enum { STREAM_PRIO_CAP = 4096 };
static atomic_uint_fast64_t stream_prios[STREAM_PRIO_CAP];

static void remember_stream_prio(uint32_t sid, int prio) {
    if (!sid) return;
    uint64_t packed = ((uint64_t)sid << 32) | (uint32_t)prio;
    uint32_t base = handle_hash(sid) & (STREAM_PRIO_CAP - 1);
    for (uint32_t i = 0; i < 8; ++i) {
        atomic_uint_fast64_t *s = &stream_prios[(base + i) & (STREAM_PRIO_CAP - 1)];
        uint64_t cur = atomic_load_explicit(s, memory_order_acquire);
        if (cur == 0 || (uint32_t)(cur >> 32) == sid) {
            if (atomic_compare_exchange_strong_explicit(s, &cur, packed, memory_order_acq_rel,
                                                        memory_order_relaxed)) {
                return;
            }
            if ((uint32_t)(cur >> 32) == sid) {
                atomic_store_explicit(s, packed, memory_order_release);
                return;
            }
        }
    }
    atomic_store_explicit(&stream_prios[base], packed, memory_order_release);
}

static bool lookup_stream_prio(uint32_t sid, int *out) {
    if (!sid) return false;
    uint32_t base = handle_hash(sid) & (STREAM_PRIO_CAP - 1);
    for (uint32_t i = 0; i < 8; ++i) {
        uint64_t v = atomic_load_explicit(&stream_prios[(base + i) & (STREAM_PRIO_CAP - 1)],
                                          memory_order_acquire);
        if ((uint32_t)(v >> 32) == sid) {
            *out = (int)(uint32_t)v;
            return true;
        }
    }
    return false;
}

// A zero ordinal marks a pending publication. Look through tombstones
// before inserting so a later bind cannot duplicate an existing key.
enum { CONTEXT_CAP = 4096 };
typedef struct { atomic_uintptr_t key; atomic_uint dev; } DeviceSlot;
static DeviceSlot contexts[CONTEXT_CAP];
static atomic_uint context_epoch;
static _Atomic(void *) primary_context[256];

static bool context_device(void *ctx, uint32_t *out, bool record) {
    uintptr_t key = (uintptr_t)ctx;
    if (!key || key == UINTPTR_MAX || in_fork_child()) return false;
    uint32_t hash = handle_hash(key);
    for (;;) {
        DeviceSlot *free_slot = NULL;
        uintptr_t expected = 0;
        for (unsigned i = 0; i < CONTEXT_CAP; ++i) {
            DeviceSlot *s = &contexts[(hash+i) % CONTEXT_CAP];
            uintptr_t k = s->key;
            if (k == key) {
                if (record) return true; // The ordinal is immutable until destroy.
                unsigned d = s->dev;
                if (!d || s->key != key) return false;
                *out = d - 1;
                return true;
            }
            if (record && !free_slot && (!k || k == UINTPTR_MAX)) {
                free_slot = s;
                expected = k;
            }
            if (!k) break;
        }
        if (!free_slot) return false;
        if (atomic_compare_exchange_strong(&free_slot->key, &expected, key)) {
            free_slot->dev = *out + 1;
            return true;
        }
    }
}

static void remember_context(void *ctx, uint32_t ordinal) {
    context_device(ctx, &ordinal, true);
}

static void remember_primary(void *ctx, unsigned ordinal) {
    if (ordinal < 256) primary_context[ordinal] = ctx;
    remember_context(ctx, ordinal);
}

static void forget_context(void *ctx) {
    if (!ctx) return;
    uint32_t hash = handle_hash((uintptr_t)ctx);
    for (unsigned i = 0; i < CONTEXT_CAP; ++i) {
        DeviceSlot *s = &contexts[(hash+i) % CONTEXT_CAP];
        if (!s->key) break;
        if (s->key == (uintptr_t)ctx) {
            s->dev = 0;
            s->key = UINTPTR_MAX;
        }
    }
    atomic_fetch_add(&context_epoch, 1);
    cached_ctx = NULL;
    forget_id(ctx);
}

static void forget_primary(unsigned ordinal) {
    if (ordinal < 256) forget_context(atomic_exchange(&primary_context[ordinal], NULL));
}


static bool sync_memory_op(unsigned d, unsigned id) {
    return sync_mem_op_kind(d, id) != 0;
}

static bool stream_lifecycle_op(unsigned d, unsigned id) {
    if (d == 1) {
        return id == 124 || id == 127 || id == 326 || id == 367;
    }
    return id == 129 || id == 130 || id == 198 || id == 201 || id == 202;
}

static bool async_allocator(unsigned d, unsigned id) {
    return d == 1 ? (id >= 598 && id <= 601) || id == 611 || id == 612
                  : (id >= 373 && id <= 376) || id == 391 || id == 392;
}

static bool sync_transfer_id(unsigned d, unsigned id) {
    return d == 1 ? (id >= 249 && id <= 251) || id == 276 || id == 278 || id == 280 ||
                    (id >= 397 && id <= 399) || (id >= 411 && id <= 413)
                  : id == 31 || id == 49 || id == 215 || id == 233;
}

static void refresh(void) {
    uint64_t k = LOAD(kinds);
    if (k || LOAD(subscribed) || scope_is_scoped() || scope_domain_bits(3) || scope_domain_bits(4)) {
        etbl_ensure_init();
    }
    if (etbl_active()) {
        etbl_sync_domains();
        for (Site *site = sites; site->name; ++site) {
            site->mask = 0;
        }
        return;
    }
    for (Site *site = sites; site->name; ++site) {
        uint64_t mask = site_mask(k, site->domain == 1, site->activity_enabled, site->callback,
                                  site->cleanup && graph_has_live());
        if (scope_is_scoped() || scope_domain_bits(3) || scope_domain_bits(4)) mask |= EXTRA_BIT;
        site->mask = mask;
        if (mask) {
            site->bypass = NULL;
        }
    }
}

static int set_activity(uint32_t kind, bool on) {
    if (in_fork_child()) return 12;
    if (kind >= 61 || !record_size(kind)) {
        return 21;
    }
    if (on) {
        atomic_fetch_or(&kinds, ACTIVITY_BIT(kind));
    } else {
        atomic_fetch_and(&kinds, ~ACTIVITY_BIT(kind));
    }
    if (!on && (kind == 1 || kind == 2 || kind == 3 || kind == 10)) {
        gpu_break_chain(0);
    }
    if (!on && (kind == 3 || kind == 10)) {
        atomic_fetch_add_explicit(&next_id, 1, memory_order_relaxed);
    }
    if (!on && kind == 12) {
        nvtx_advance_start_epoch();
    }
    if (kind == 4 || kind == 5) {
        etbl_set_api_all(kind - 3, on);
        for (Site *site = sites; site->name; site++) {
            if (site->domain == kind - 3) {
                site->activity_enabled = on;
            }
        }
    }
    refresh();
    return 0;
}

int cuptiActivityEnable(uint32_t kind) {
    return set_activity(kind, true);
}

int cuptiActivityDisable(uint32_t kind) {
    return set_activity(kind, false);
}

static int set_api_activity(uint32_t domain, uint32_t id, uint8_t enable) {
    if (!id || id >= 1024 || enable > 1) {
        return 1;
    }
    etbl_set_api_bit(domain, id, enable != 0);
    for (Site *site = sites; site->name; site++) {
        if (site->domain == domain && site->id == id) {
            site->activity_enabled = enable;
        }
    }
    refresh();
    return 0;
}

int cuptiActivityEnableRuntimeApi(uint32_t id, uint8_t enable) {
    return set_api_activity(2, id, enable);
}

int cuptiActivityEnableDriverApi(uint32_t id, uint8_t enable) {
    return set_api_activity(1, id, enable);
}

int cuptiActivityEnableCudaEventDeviceTimestamps(uint8_t enable) {
    if (enable > 1) {
        return 1;
    }
    event_time = enable;
    return 0;
}

int cuptiActivitySetAttribute(uint32_t attribute, size_t *size, void *value) {
    if (INVALID_POINTER(size) || !*size || !value) {
        return 1;
    }
    if (in_fork_child()) return 12;
    if (attribute == 9 || attribute == 17) {
        uint8_t on = *(uint8_t *)value;
        if (on > 1) return 1;
        if (attribute == 9) per_thread = on;
        else event_time = on;
        return 0;
    }
    if (attribute != 0 && attribute != 2) return 27;
    if (*size != sizeof(size_t) || INVALID_POINTER((size_t *)value)) return 1;
    size_t n = buffer_bound(attribute == 2, *(size_t *)value);
    if (!n) return 1;
    if (attribute == 2) pool_limit = n;
    else buffer_size = n;
    return 0;
}

int cuptiSubscribe(void **out, ApiCallback callback, void *data) {
    if (in_fork_child() || INVALID_POINTER(out) || !callback) {
        return 1;
    }
    uintptr_t empty = 0, token = atomic_fetch_add(&serial, 1) + 1;
    if (!atomic_compare_exchange_strong(&handle, &empty, token)) {
        return 39;
    }
    user = data;
    subscriber = callback;
    subscribed = true;
    refresh();
    *out = (void *)token;
    return 0;
}

static int set_callbacks(uint32_t on, void *subscription, uint32_t domain, uint32_t id) {
    if (in_fork_child() || !subscription || (uintptr_t)subscription != handle) {
        return 19;
    }
    if (on > 1 || domain > 5 || id >= 1024 || (domain >= 3 && id >= 64)) {
        return 1;
    }
    for (uint32_t d = 3; d <= 5; ++d) {
        if (!domain || domain == d) scope_domain_update(d, id, on != 0);
    }
    if (domain <= 2) {
        if (!id) {
            etbl_set_cb_all(domain, on != 0);
        } else {
            etbl_set_cb_bit(domain, id, on != 0);
        }
    }
    for (Site *site = sites; site->name; site++) {
        if ((!domain || site->domain == domain) && (!id || site->id == id)) {
            site->callback = on;
        }
    }
    refresh();
    return 0;
}

int cuptiEnableCallback(uint32_t on, void *subscription, uint32_t domain, uint32_t id) {
    return domain && id ? set_callbacks(on, subscription, domain, id) : 1;
}

int cuptiEnableDomain(uint32_t on, void *subscription, uint32_t domain) {
    return domain ? set_callbacks(on, subscription, domain, 0) : 1;
}

int cuptiUnsubscribe(void *subscription) {
    if (callback_depth || inside) return 12;
    if (in_fork_child() || !subscription || (uintptr_t)subscription != handle ||
        !atomic_exchange(&subscribed, false)) return 19;
    set_callbacks(0, subscription, 0, 0);
    while (atomic_load(&active_callbacks)) sched_yield();
    subscriber = NULL;
    user = NULL;
    etbl_finalize();
    handle = 0;
    return 0;
}


int cuptiGetCallbackName(uint32_t domain, uint32_t id, const char **out) {
    if (INVALID_POINTER(out)) {
        return 1;
    }
    for (Site *site = sites; site->name; site++) {
        if (site->domain == domain && site->id == id) {
            *out = site->name;
            return 0;
        }
    }
    const char *cached = etbl_cached_cb_name(domain, id);
    if (cached) {
        *out = cached;
        return 0;
    }
    const char *static_name = cbid_static_name(domain, id);
    if (static_name) {
        *out = static_name;
        return 0;
    }
    return 1;
}

int cuptiGetVersion(uint32_t *out) {
    if (INVALID_POINTER(out)) {
        return 1;
    }
    *out = PROFILE == 12 ? 24 : 130001;
    return 0;
}

int cuptiGetResultString(int rc, const char **out) {
    static const char *const names[] = {[0] = "CUPTI_SUCCESS",
                                        [1] = "CUPTI_ERROR_INVALID_PARAMETER",
                                        [12] = "CUPTI_ERROR_MAX_LIMIT_REACHED",
                                        [18] = "CUPTI_ERROR_QUEUE_EMPTY",
                                        [19] = "CUPTI_ERROR_INVALID_HANDLE",
                                        [21] = "CUPTI_ERROR_INVALID_KIND",
                                        [3] = "CUPTI_ERROR_INVALID_CONTEXT",
                                        [27] = "CUPTI_ERROR_NOT_SUPPORTED",
                                        [35] = "CUPTI_ERROR_INSUFFICIENT_PRIVILEGES",
                                        [39] = "CUPTI_ERROR_MULTIPLE_SUBSCRIBERS_NOT_SUPPORTED"};
    if (INVALID_POINTER(out)) {
        return 1;
    }
    const char *name = (uint32_t)rc < 40 ? names[rc] : NULL;
    *out = name ? name : "CUPTI_ERROR_UNKNOWN";
    return !name;
}

typedef void *(*DlsymFn)(void *, const char *);

static DlsymFn real_dlsym_fn(void) {
    static _Atomic(void *) cached;
    void *fn = LOAD(cached);
    if (fn) {
        return (DlsymFn)fn;
    }
#if defined(__aarch64__)
    static const char *const vers[] = {"GLIBC_2.34", "GLIBC_2.17", NULL};
#else
    static const char *const vers[] = {"GLIBC_2.34", "GLIBC_2.2.5", NULL};
#endif
    for (size_t i = 0; vers[i]; ++i) {
        fn = dlvsym(RTLD_NEXT, "dlsym", vers[i]);
        if (fn) {
            void *empty = NULL;
            atomic_compare_exchange_strong(&cached, &empty, fn);
            return (DlsymFn)LOAD(cached);
        }
    }
    return NULL;
}

static void *resolve(_Atomic(void *) *cache, const char *name, const char *library) {
    if (in_resolve) {
        return NULL;
    }
    DlsymFn real_dlsym = real_dlsym_fn();
    if (!real_dlsym) {
        return NULL;
    }
    in_resolve = true;
    int saved = errno;
    void *address = real_dlsym(RTLD_NEXT, name);
    if (!address) {
        void *library_handle = dlopen(library, RTLD_NOLOAD | RTLD_LAZY | RTLD_NODELETE);
        if (!library_handle && !strcmp(library, RUNTIME)) {
            library_handle = dlopen("libcudart.so", RTLD_NOLOAD | RTLD_LAZY | RTLD_NODELETE);
        }
        if (library_handle) {
            address = real_dlsym(library_handle, name);
            dlclose(library_handle);
        }
    } else {
        Dl_info info;
        void *library_handle = dladdr(address, &info)
                                   ? dlopen(info.dli_fname, RTLD_NOLOAD | RTLD_LAZY | RTLD_NODELETE)
                                   : NULL;
        if (library_handle) {
            dlclose(library_handle);
        } else {
            address = NULL;
        }
    }
    void *empty = NULL;
    if (address) {
        atomic_compare_exchange_strong(cache, &empty, address);
    }
    in_resolve = false;
    errno = saved;
    return *cache;
}

// Keep a separate cache for each entry point and pin its defining library.
static void *load_symbol(_Atomic(void *) *cache, const char *name, const char *library) {
    void *address = *cache;
    return address ? address : resolve(cache, name, library);
}

static void *current_context(void) {
    static _Atomic(void *) get_context, get_device;
    if (in_fork_child()) return NULL;
    uint32_t current_epoch = LOAD(context_epoch);
    if (cached_ctx && ctx_epoch == current_epoch) {
        return cached_ctx;
    }
    void *context = NULL;
    int ordinal = 0;
    cached_ctx = NULL;
    device = 0;
    int (*read_context)(void **) = load_symbol(&get_context, "cuCtxGetCurrent", DRIVER);
    if (!read_context || read_context(&context) || !context) {
        return context;
    }
    int (*read_device)(int *) = load_symbol(&get_device, "cuCtxGetDevice", DRIVER);
    if (!read_device || read_device(&ordinal)) {
        return context;
    }
    remember_context(context, ordinal);
    device = ordinal;
    ctx_epoch = current_epoch;
    cached_ctx = context;
    return context;
}

static uint64_t current_mask(void) {
    uint64_t mask = LOAD(kinds);
    return scope_is_scoped() ? scoped_mask(current_context(), mask) : mask;
}


int make_event(uint64_t *out) {
    void *event = NULL;
    static _Atomic(void *) cache;
    int (*driver)(void **, uint32_t) = load_symbol(&cache, "cuEventCreate", DRIVER);
    int rc = (driver ? driver(&event, 0) : 3);
    if (!rc) {
        *out = (uint64_t)event;
    }
    return rc;
}

int drop_event(uint64_t event) {
    static _Atomic(void *) versioned, legacy;
    int (*destroy)(void *) = load_symbol(&versioned, "cuEventDestroy_v2", DRIVER);
    if (!destroy) {
        destroy = load_symbol(&legacy, "cuEventDestroy", DRIVER);
    }
    return destroy ? destroy((void *)event) : 3;
}

int put_event(uint64_t event, uint64_t stream) {
    static _Atomic(void *) cache;
    int (*driver)(void *, void *) = load_symbol(&cache, "cuEventRecord", DRIVER);
    return (driver ? driver((void *)event, (void *)stream) : 3);
}

int ready_event(uint64_t event) {
    static _Atomic(void *) cache;
    int (*driver)(void *) = load_symbol(&cache, "cuEventQuery", DRIVER);
    return (driver ? driver((void *)event) : 3);
}

int elapsed(float *ms, uint64_t start, uint64_t end) {
    static _Atomic(void *) cache;
    int (*driver)(float *, void *, void *) = load_symbol(&cache, "cuEventElapsedTime", DRIVER);
    int rc = (driver ? driver(ms, (void *)start, (void *)end) : 3);
    if (!rc) {
        *ms = (float)(*ms * LOAD(ticks_per_ns));
    }
    return rc;
}

// The lookup table is recyclable. Records (and graph executables) retain
// immutable snapshots so an unload cannot rename a previously queued launch.
typedef struct {
    uint16_t registers;
    uint8_t config, cache_config;
    uint32_t shared, local, executed;
    Dimensions cluster;
    uint32_t padding;
} KernelResources;
_Static_assert(sizeof(KernelResources) == 32 && offsetof(KernelResources, cluster) == 16,
               "kernel resources");
typedef struct {
    uint32_t channel_id, channel_type;
    uint32_t max_potential_cluster_size, max_active_clusters;
    uint64_t local_memory_total;
    int32_t priority;
    uint8_t is_carveout_requested, carveout_requested, shmem_limit_config, pad;
} KernelExtra;
_Static_assert(sizeof(KernelExtra) == 32 && offsetof(KernelExtra, local_memory_total) == 16 &&
                   offsetof(KernelExtra, priority) == 24 &&
                   offsetof(KernelExtra, is_carveout_requested) == 28 &&
                   offsetof(KernelExtra, carveout_requested) == 29 &&
                   offsetof(KernelExtra, shmem_limit_config) == 30,
               "kernel extra");

typedef struct {
    void *cu_func;
    uint32_t dev, max_dyn_smem;
    uint8_t carveout_req, is_carveout_req, has_attrs, pad;
    uint32_t pad2;
} SymbolExtra;
_Static_assert(sizeof(SymbolExtra) == 24 && offsetof(SymbolExtra, pad2) == 20, "symbol extra");

typedef struct {
    atomic_uint static_bytes_plus_one;
    KernelResources resources;
    SymbolExtra extra;
    char name[1024];
} Symbol;
typedef struct {
    atomic_uintptr_t key;
    _Atomic(Symbol *) symbol;
    void *owner;
    atomic_uint domain, ordinal;
    bool library;
    uint64_t pending;
    const char *given;
} Binding;
enum { NAME_CAP = 8192, SNAPSHOT_CAP = 65536 };
static Binding names[NAME_CAP];
static Symbol snapshots[SNAPSHOT_CAP];
static uint32_t snapshot_index[SNAPSHOT_CAP], snapshot_count;
static uint64_t binding_serial;
static atomic_bool symbol_lock;
static void lock_symbols(void) {
    while (atomic_exchange_explicit(&symbol_lock, true, memory_order_acquire)) sched_yield();
}
static atomic_uint symbol_epoch;

typedef struct {
    atomic_uchar state;
    uint32_t cc_major, cc_minor, mp_count, max_threads_per_mp, max_smem_optin, max_smem_per_block;
    atomic_uint_fast64_t stack_limit;
} DevProps;
static DevProps dev_props[256];

static uint64_t query_stack_limit(DevProps *d) {
    uint64_t cur = atomic_load_explicit(&d->stack_limit, memory_order_relaxed);
    if (cur || in_fork_child() || etbl_in_hw_cb()) return cur;
    static _Atomic(void *) limit_fn;
    int (*get_lim)(size_t *, int) = load_symbol(&limit_fn, "cuCtxGetLimit", DRIVER);
    if (!get_lim) return 0;
    bool prev = etbl_set_in_alloc(true);
    size_t slim = 0;
    if (!get_lim(&slim, 0) && slim > 0) {
        cur = (uint64_t)slim;
        atomic_store_explicit(&d->stack_limit, cur, memory_order_relaxed);
    }
    etbl_set_in_alloc(prev);
    return cur;
}

static DevProps *get_dev_props(uint32_t dev) {
    if (dev >= 256) return NULL;
    DevProps *d = &dev_props[dev];
    if (atomic_load_explicit(&d->state, memory_order_acquire) == 2) {
        if (!atomic_load_explicit(&d->stack_limit, memory_order_relaxed)) query_stack_limit(d);
        return d;
    }
    if (in_fork_child() || etbl_in_hw_cb()) return NULL;
    uint8_t expected = 0;
    if (!atomic_compare_exchange_strong_explicit(&d->state, &expected, 1,
                                                 memory_order_acq_rel, memory_order_acquire)) {
        return atomic_load_explicit(&d->state, memory_order_acquire) == 2 ? d : NULL;
    }
    static _Atomic(void *) attr_fn;
    int (*get_attr)(int *, int, int) = load_symbol(&attr_fn, "cuDeviceGetAttribute", DRIVER);
    bool prev = etbl_set_in_alloc(true);
    int v = 0;
    if (get_attr) {
        if (!get_attr(&v, 75, (int)dev) && v > 0) d->cc_major = (uint32_t)v;
        if (!get_attr(&v, 76, (int)dev) && v >= 0) d->cc_minor = (uint32_t)v;
        if (!get_attr(&v, 16, (int)dev) && v > 0) d->mp_count = (uint32_t)v;
        if (!get_attr(&v, 39, (int)dev) && v > 0) d->max_threads_per_mp = (uint32_t)v;
        if (!get_attr(&v, 97, (int)dev) && v > 0) d->max_smem_optin = (uint32_t)v;
        if (!get_attr(&v, 8, (int)dev) && v > 0) d->max_smem_per_block = (uint32_t)v;
    }
    etbl_set_in_alloc(prev);
    query_stack_limit(d);
    atomic_store_explicit(&d->state, 2, memory_order_release);
    return d;
}

static Symbol *kernel_snapshot(const char *name, KernelResources resources, SymbolExtra extra) {
    if (!name) name = "<unknown>";
    size_t len = strnlen(name, sizeof snapshots[0].name - 1);
    uint32_t hash = 2166136261u;
    for (size_t i = 0; i < len; ++i)
        hash = (hash ^ (unsigned char)name[i]) * 16777619u;
    for (unsigned i = 0; i < SNAPSHOT_CAP; ++i) {
        uint32_t *index = &snapshot_index[(hash+i) % SNAPSHOT_CAP];
        Symbol *s;
        if (!*index) {
            s = &snapshots[snapshot_count];
            *index = ++snapshot_count;
            memcpy(s->name, name, len);
            s->name[len] = 0;
            s->resources = resources;
            s->extra = extra;
            s->static_bytes_plus_one = resources.shared + 1;
            return s;
        }
        s = &snapshots[*index - 1];
        if (!memcmp(&s->resources, &resources, sizeof resources) &&
            s->extra.cu_func == extra.cu_func && s->extra.dev == extra.dev &&
            s->extra.max_dyn_smem == extra.max_dyn_smem &&
            s->extra.carveout_req == extra.carveout_req &&
            s->extra.is_carveout_req == extra.is_carveout_req &&
            s->extra.has_attrs == extra.has_attrs &&
            !strncmp(s->name, name, len) && !s->name[len]) return s;
    }
    return NULL;
}

static atomic_int ctx_cache_cfg = -1;
static atomic_int ctx_shmem_cfg = -1;
static int refresh_ctx_cache_cfg(void) {
    static _Atomic(void *) ctx_cache_fn, ctx_shmem_fn;
    int (*get_cache)(int *) = load_symbol(&ctx_cache_fn, "cuCtxGetCacheConfig", DRIVER);
    int (*get_shmem)(int *) = load_symbol(&ctx_shmem_fn, "cuCtxGetSharedMemConfig", DRIVER);
    bool prev = etbl_set_in_alloc(true);
    int sc = -1;
    if (get_shmem && !get_shmem(&sc)) {
        atomic_store_explicit(&ctx_shmem_cfg, sanitize_shared_memory_config(sc), memory_order_relaxed);
    }
    int cc = -1;
    int out = -1;
    if (get_cache && !get_cache(&cc) && cc >= 0 && cc <= 15) {
        atomic_store_explicit(&ctx_cache_cfg, cc, memory_order_relaxed);
        out = cc;
    }
    etbl_set_in_alloc(prev);
    return out;
}

static KernelResources query_resources(void *fn, bool library, uint32_t domain, uint32_t dev,
                                       SymbolExtra *extra_out) {
    KernelResources r = {0};
    SymbolExtra ex = {.dev = dev};
    if (in_fork_child()) {
        if (extra_out) *extra_out = ex;
        return r;
    }
    static _Atomic(void *) runtime_fn, func_attr, kernel_attr;
    if (domain == 2) {
        // A host stub is not a CUfunction. Resolve it before using driver APIs.
        int (*get)(void **, void *) = load_symbol(&runtime_fn, "cudaGetFuncBySymbol", RUNTIME);
        void *resolved = NULL;
        if (!get || get(&resolved, fn) || !resolved) {
            if (extra_out) *extra_out = ex;
            return r;
        }
        fn = resolved;
    }
    ex.cu_func = library ? NULL : fn;
    int (*func)(int *, int, void *) = library ? NULL :
        load_symbol(&func_attr, "cuFuncGetAttribute", DRIVER);
    int (*kernel)(int *, int, void *, int) = library || !func ?
        load_symbol(&kernel_attr, "cuKernelGetAttribute", DRIVER) : NULL;
    int values[6] = {0, 0, 0, 0, 0, -1};
    // 1=SHARED_SIZE_BYTES, 3=LOCAL_SIZE_BYTES, 4=NUM_REGS, 7=CACHE_MODE_CA,
    // 8=MAX_DYNAMIC_SHARED_SIZE_BYTES, 9=PREFERRED_SHARED_MEMORY_CARVEOUT.
    const int attrs[] = {1, 3, 4, 7, 8, 9};
    unsigned got = 0;
    for (unsigned i = 0; i < 6; ++i) {
        int v = 0;
        // A failed attribute query does not change the type of the handle.
        if (func ? func(&v, attrs[i], fn) : (!kernel || kernel(&v, attrs[i], fn, dev))) continue;
        ++got;
        if (v >= 0) values[i] = v;
    }
    ex.has_attrs = got > 0;
    int cc = atomic_load_explicit(&ctx_cache_cfg, memory_order_relaxed);
    if (!etbl_in_internal_cb() && !etbl_in_hw_cb()) {
        int live = refresh_ctx_cache_cfg();
        if (live >= 0) cc = live;
    }
    if (cc >= 0 && cc <= 15) {
        r.cache_config = (uint8_t)(((unsigned)cc << 4) | (unsigned)cc);
    } else if (values[3] > 0 && values[3] <= 15) {
        r.cache_config = (uint8_t)(((unsigned)values[3] << 4) | (unsigned)values[3]);
    }
    r.shared = (uint32_t)values[0];
    r.local = (uint32_t)values[1];
    if (values[2] <= UINT16_MAX) r.registers = (uint16_t)values[2];
    int scfg = atomic_load_explicit(&ctx_shmem_cfg, memory_order_relaxed);
    r.config = sanitize_shared_memory_config(scfg);
    ex.max_dyn_smem = (uint32_t)values[4];
    if (values[5] >= 0 && values[5] <= 100) {
        ex.is_carveout_req = 1;
        ex.carveout_req = (uint8_t)values[5];
    }
    const DevProps *dp = ex.has_attrs ? get_dev_props(dev) : NULL;
    if (dp && dp->cc_major > 0) {
        r.executed = sm_shared_memory_executed(dp->cc_major, dp->cc_minor, dp->max_smem_optin,
                                               r.shared, 0, ex.is_carveout_req ? ex.carveout_req : 0);
    } else {
        r.executed = (uint32_t)values[4];
    }
    if (extra_out) *extra_out = ex;
    return r;
}

static const char *lookup_name(void *fn, uint32_t domain, bool *library) {
    static _Atomic(void *) rt, driver, kernel;
    const char *name = NULL;
    int (*get)(const char **, void *) = domain == 2
        ? load_symbol(&rt, "cudaFuncGetName", RUNTIME)
        : load_symbol(&driver, "cuFuncGetName", DRIVER);
    if (get && !get(&name, fn) && name) return name;
    if (domain == 1) {
        get = load_symbol(&kernel, "cuKernelGetName", DRIVER);
        if (get && !get(&name, fn) && name) {
            *library = true;
            return name;
        }
    }
    return NULL;
}

static Binding *find_binding(uintptr_t key, unsigned domain, unsigned dev, bool insert) {
    uint32_t hash = handle_hash(key) ^ domain ^ (dev << 3);
    Binding *empty = NULL;
    for (unsigned i = 0; i < NAME_CAP; ++i) {
        Binding *b = &names[(hash+i) % NAME_CAP];
        uintptr_t old = b->key;
        if (old == key && b->domain == domain && b->ordinal == dev) return b;
        if (!old || old == UINTPTR_MAX) {
            if (!empty) empty = b;
            if (!old) break;
        }
    }
    if (!empty || !insert) return NULL;
    empty->domain = domain;
    empty->ordinal = dev;
    empty->key = key;
    return empty;
}

static void bind_symbol(void *function, void *owner, bool library, const char *given) {
    if (in_fork_child() || !function || !given) return;
    lock_symbols();
    Binding *b = find_binding((uintptr_t)function, 1, device, true);
    if (b) {
        b->owner = owner;
        b->library = library;
        Symbol *text = kernel_snapshot(given, (KernelResources){0}, (SymbolExtra){0});
        b->given = text ? text->name : NULL;
    }
    atomic_store_explicit(&symbol_lock, false, memory_order_release);
}

static void invalidate_symbols(void *owner) {
    if (in_fork_child()) return;
    lock_symbols();
    for (size_t i = 0; i < NAME_CAP; ++i) {
        Binding *b = &names[i];
        if (!b->key || b->key == UINTPTR_MAX || (owner && b->owner && b->owner != owner)) continue;
        b->key = owner ? UINTPTR_MAX : 0;
        b->pending = 0;
        b->symbol = NULL;
        b->owner = NULL;
        b->given = NULL;
        b->library = false;
    }
    atomic_fetch_add(&symbol_epoch, 1);
    atomic_store_explicit(&symbol_lock, false, memory_order_release);
}

static Symbol *kernel_symbol(void *function, uint32_t domain, const char *given) {
    uintptr_t key = (uintptr_t)function;
    if (!key || key == UINTPTR_MAX || in_fork_child()) return NULL;
    unsigned dev = device;
    Binding *b = find_binding(key, domain, dev, false);
    Symbol *s = b ? b->symbol : NULL;
    if (s && b->key == key && b->domain == domain && b->ordinal == dev) return s;

    // Never hold the registry across loader or driver calls. A racing
    // launch can use the registered name while the first query runs.
    lock_symbols();
    b = find_binding(key, domain, dev, true);
    if (!b || b->symbol || b->pending) {
        s = b ? b->symbol : NULL;
        if (b && !s && b->given) s = kernel_snapshot(b->given, (KernelResources){0}, (SymbolExtra){0});
        atomic_store_explicit(&symbol_lock, false, memory_order_release);
        return s;
    }
    uint64_t ticket = b->pending = ++binding_serial;
    bool library = b->library;
    if (!given) given = b->given;
    atomic_store_explicit(&symbol_lock, false, memory_order_release);
    if (!given) given = lookup_name(function, domain, &library);
    SymbolExtra extra = {0};
    KernelResources resources = query_resources(function, library, domain, dev, &extra);
    lock_symbols();
    if (b->pending == ticket) {
        b->pending = 0;
        s = kernel_snapshot(given, resources, extra);
        b->symbol = s;
    } else s = NULL;
    atomic_store_explicit(&symbol_lock, false, memory_order_release);
    return s;
}

static const char *kernel_name(void *function, uint32_t domain, const char *given) {
    Symbol *symbol = kernel_symbol(function, domain, given);
    return symbol ? symbol->name : "<unknown>";
}

typedef struct { uint32_t id, pad; uint64_t value[8]; } LaunchAttribute;
static Dimensions launch_cluster(const LaunchAttribute *attrs, uint32_t count) {
    Dimensions cluster = {0};
    if (INVALID_POINTER(attrs) || count > 65536 || (uintptr_t)attrs > UINTPTR_MAX - count*sizeof *attrs)
        return cluster;
    for (uint32_t i = 0; i < count; ++i) {
        if (attrs[i].id == 4) {
            memcpy(&cluster, attrs[i].value, sizeof cluster);
            break;
        }
    }
    return cluster;
}

static void set_cluster(Work *w, Dimensions d) {
    w->sequence = d.x | ((uint64_t)d.y << 32);
    w->runtime = d.z;
}

static const Symbol *symbol_from_name(const char *name) {
    uintptr_t offset = (uintptr_t)name - (uintptr_t)snapshots[0].name;
    if (offset < sizeof snapshots && offset % sizeof(Symbol) == 0)
        return &snapshots[offset / sizeof(Symbol)];
    return NULL;
}

void kernel_resources(const Work *w, KernelResources *out) {
    const Symbol *sym = symbol_from_name(w->name);
    if (sym) *out = sym->resources;
    out->cluster = (Dimensions){w->sequence, w->sequence >> 32, w->runtime};
}

enum { CGA_CACHE_CAP = 1024 };
typedef struct {
    atomic_bool busy;
    uint64_t key;
    uint64_t packed;
} CgaSlot;
static CgaSlot cga_cache[CGA_CACHE_CAP];

static void query_cga_occupancy(uint32_t dev, Dimensions grid, Dimensions block, uint32_t dyn,
                                void *cu_func, Dimensions cl, uint32_t *pot_out,
                                uint32_t *act_out) {
    uint64_t csz = (uint64_t)cl.x * (uint64_t)cl.y * (uint64_t)cl.z;
    if (!cu_func || csz <= 1 || in_fork_child()) return;
    uint64_t bsz = (uint64_t)block.x * (uint64_t)block.y * (uint64_t)block.z;
    uint64_t key = (uintptr_t)cu_func ^ ((uint64_t)dev * UINT64_C(0x9e3779b97f4a7c15)) ^
                   (bsz << 17) ^ ((uint64_t)dyn << 33) ^ (csz << 50);
    if (!key) key = 1;
    CgaSlot *slot = &cga_cache[handle_hash(key) & (CGA_CACHE_CAP - 1)];
    while (atomic_exchange_explicit(&slot->busy, true, memory_order_acquire)) sched_yield();
    bool hit = slot->key == key;
    uint64_t cached = slot->packed;
    atomic_store_explicit(&slot->busy, false, memory_order_release);
    if (hit) {
        if (pot_out) *pot_out = (uint32_t)cached;
        if (act_out) *act_out = (uint32_t)(cached >> 32);
        return;
    }
    if (etbl_in_hw_cb()) return;
    static _Atomic(void *) pot_fn, act_fn;
    int (*get_pot)(int *, void *, const DriverLaunchConfig *) =
        load_symbol(&pot_fn, "cuOccupancyMaxPotentialClusterSize", DRIVER);
    int (*get_act)(int *, void *, const DriverLaunchConfig *) =
        load_symbol(&act_fn, "cuOccupancyMaxActiveClusters", DRIVER);
    if (!get_pot && !get_act) return;
    LaunchAttribute attr = {.id = 4};
    memcpy(attr.value, &cl, sizeof cl);
    DriverLaunchConfig cfg = {
        .grid = grid, .block = block, .shared_bytes = dyn,
        .stream = NULL, .attributes = &attr, .count = 1,
    };
    int pot = 0, act = 0, rc_pot = 1, rc_act = 1;
    bool prev = etbl_set_in_alloc(true);
    if (get_pot) rc_pot = get_pot(&pot, cu_func, &cfg);
    if (get_act) rc_act = get_act(&act, cu_func, &cfg);
    etbl_set_in_alloc(prev);
    if (rc_pot && rc_act) return;
    uint32_t upot = (!rc_pot && pot > 0) ? (uint32_t)pot : 0;
    uint32_t uact = (!rc_act && act > 0) ? (uint32_t)act : 0;
    uint64_t packed = (uint64_t)upot | ((uint64_t)uact << 32);
    while (atomic_exchange_explicit(&slot->busy, true, memory_order_acquire)) sched_yield();
    slot->key = key;
    slot->packed = packed;
    atomic_store_explicit(&slot->busy, false, memory_order_release);
    if (pot_out) *pot_out = upot;
    if (act_out) *act_out = uact;
}

void kernel_extra(const Work *w, KernelResources *k, KernelExtra *ext) {
    const Symbol *sym = symbol_from_name(w->name);
    k->config = sanitize_shared_memory_config((int32_t)k->config);
    ext->channel_id = w->stream & 0x3fu;
    ext->channel_type = 1;
    int prio = 0;
    if (lookup_stream_prio(w->stream, &prio)) ext->priority = prio;
    DevProps *dp = get_dev_props(w->device);
    uint32_t max_dyn = (sym && sym->extra.has_attrs) ? sym->extra.max_dyn_smem : 0;
    uint32_t def_smem = dp ? dp->max_smem_per_block : 0;
    ext->shmem_limit_config = kernel_shmem_limit_config(k->shared, w->dynamic, max_dyn, def_smem);
    if (!sym || !sym->extra.has_attrs) return;
    ext->is_carveout_requested = sym->extra.is_carveout_req;
    ext->carveout_requested = sym->extra.carveout_req;
    if (dp && dp->cc_major > 0) {
        k->executed = sm_shared_memory_executed(
            dp->cc_major, dp->cc_minor, dp->max_smem_optin, k->shared, w->dynamic,
            sym->extra.is_carveout_req ? sym->extra.carveout_req : 0);
        uint64_t slim = atomic_load_explicit(&dp->stack_limit, memory_order_relaxed);
        if (dp->mp_count > 0 && dp->max_threads_per_mp > 0 && slim > 0) {
            uint32_t g[3] = {w->grid.x, w->grid.y, w->grid.z};
            uint32_t b[3] = {w->block.x, w->block.y, w->block.z};
            ext->local_memory_total = kernel_local_memory_total(
                k->local, g, b, slim,
                (uint64_t)dp->mp_count * (uint64_t)dp->max_threads_per_mp);
        }
    }
    query_cga_occupancy(w->device, w->grid, w->block, w->dynamic, sym->extra.cu_func, k->cluster,
                        &ext->max_potential_cluster_size, &ext->max_active_clusters);
}

// This entry is used only by the software graph paths with real CUgraphNodes.
void graph_cluster(Work *w) {
    static _Atomic(void *) cache;
    if ((w->kind != 3 && w->kind != 10) || !w->node || in_fork_child()) return;
    // The graph registry serializes software replays. A recycled exec
    // pointer receives a new graph ID, so cannot inherit an old cluster.
    typedef struct { uint64_t node; uint32_t graph; Dimensions dims; } ClusterEntry;
    static ClusterEntry entries[65536];
    ClusterEntry *entry = &entries[handle_hash(w->node ^ ((uint64_t)w->graph << 32)) % 65536];
    if (entry->node != w->node || entry->graph != w->graph) {
        int (*get)(void *, int, void *) =
            load_symbol(&cache, "cuGraphKernelNodeGetAttribute", DRIVER);
        uint64_t value[8] = {0};
        *entry = (ClusterEntry){.node = w->node, .graph = w->graph};
        if (get && !get((void *)(uintptr_t)w->node, 4, value))
            memcpy(&entry->dims, value, sizeof entry->dims);
    }
    set_cluster(w, entry->dims);
}

typedef struct {
    Work work;
    void *stream, *function;
    Dimensions cluster;
} Operation;

static Operation kernel(void *function, Dimensions grid, Dimensions block, uint64_t bytes,
                        void *stream) {
    return (Operation){.work = {.kind = 10, .grid = grid, .block = block, .dynamic = bytes},
                       .stream = stream,
                       .function = function};
}

static Operation runtime_launch(const RuntimeLaunchConfig *config, void *function) {
    if (!config) {
        return (Operation){0};
    }
    Operation op = kernel(function, config->grid, config->block, config->shared_bytes, config->stream);
    op.cluster = launch_cluster(config->attributes, config->count);
    return op;
}

static Operation driver_launch(const DriverLaunchConfig *config, void *function) {
    if (!config) {
        return (Operation){0};
    }
    Operation op = kernel(function, config->grid, config->block, config->shared_bytes, config->stream);
    op.cluster = launch_cluster(config->attributes, config->count);
    return op;
}

static Operation copy_op(uint32_t direction_code, size_t bytes, void *stream) {
    return (Operation){.work = {.kind = 1, .detail = copy_detail(direction_code), .bytes = bytes},
                       .stream = stream};
}

// CUDA 3D batch operations store a three-word extent at byte 80.
enum { BATCH_STRIDE = 112, EXTENT_OFFSET = 80 };

static Operation batch_copy(const void *data, size_t count, bool volume, void *stream) {
    size_t bytes = 0;
    if (!data || count > 65536 || (uintptr_t)data > UINTPTR_MAX - count * BATCH_STRIDE ||
        (uintptr_t)data % 8) {
        return (Operation){0};
    }
    for (size_t i = 0; i < count; i++) {
        if (!volume) {
            bytes += ((const size_t *)data)[i];
            continue;
        }
        size_t shape[3];
        memcpy(shape, (const uint8_t *)data + BATCH_STRIDE * i + EXTENT_OFFSET, sizeof shape);
        bytes += shape[0] * shape[1] * shape[2];
    }
    Operation op = copy_op(0, bytes, stream);
    op.work.sequence = count;
    return op;
}

static Operation rectangular_copy(const void *desc, void *stream, uint32_t dimensions) {
    size_t size[3] = {0, 0, 1};
    if (desc) {
        memcpy(size, (const char *)desc + (dimensions == 2 ? 112 : 176),
               dimensions * sizeof(size_t));
    }
    return copy_op(0, size[0] * size[1] * size[2], stream);
}

static uint32_t etbl_ptr_mem_kind(const void *ptr) {
    if (!ptr || in_fork_child()) return 0;
    static _Atomic(void *) ptr_attr_fn;
    int (*get_attr)(void *, int, uint64_t) = load_symbol(&ptr_attr_fn, "cuPointerGetAttribute", DRIVER);
    if (!get_attr) return 0;
    bool prev = etbl_set_in_alloc(true);
    unsigned int is_managed = 0, mtype = 0;
    int rc_m = get_attr(&is_managed, 8, (uintptr_t)ptr); // CU_POINTER_ATTRIBUTE_IS_MANAGED = 8
    int rc_t = get_attr(&mtype, 2, (uintptr_t)ptr);      // CU_POINTER_ATTRIBUTE_MEMORY_TYPE = 2
    etbl_set_in_alloc(prev);
    if (!rc_m && is_managed) return 5;
    if (rc_t == 1) return 1; // CUDA_ERROR_INVALID_VALUE => unregistered pageable host pointer
    if (rc_t) return 0;      // transient context/init error => unknown (do not misclassify!)
    if (mtype == 1) return 2; // CU_MEMORYTYPE_HOST -> PINNED
    if (mtype == 2) return 3; // CU_MEMORYTYPE_DEVICE -> DEVICE
    if (mtype == 3) return 4; // CU_MEMORYTYPE_ARRAY -> ARRAY
    if (mtype == 4) return 5; // CU_MEMORYTYPE_UNIFIED -> MANAGED
    return 0;
}

static uint32_t resolve_rt_memcpy_detail(const void *dst, const void *src, uint32_t rt_kind) {
    uint32_t src_mem = (rt_kind == 0 || rt_kind == 1 || rt_kind == 4) ? etbl_ptr_mem_kind(src) : 0;
    uint32_t dst_mem = (rt_kind == 0 || rt_kind == 2 || rt_kind == 4) ? etbl_ptr_mem_kind(dst) : 0;
    uint32_t dir = runtime_memcpy_dir(rt_kind, src_mem, dst_mem);
    return copy_detail_mem(dir, src_mem, dst_mem);
}

static uint32_t direction(uint32_t kind) {
    return runtime_memcpy_dir(kind, 0, 0);
}

static Operation fill_op(uint32_t value, uint64_t bytes, void *stream) {
    return (Operation){.work = {.kind = 2, .detail = value, .bytes = bytes}, .stream = stream};
}

static Operation sync_transfer(Operation op) {
    if (op.work.kind == 1) op.work.detail &= 0xffffff;
    else op.work.event = 1;
    return op;
}

enum { EVENT_SLOTS = 4096 };

static atomic_uint_fast64_t sequences[EVENT_SLOTS];

static Operation sync_op(uint32_t type, void *stream, void *event) {
    uint32_t id = event ? uid(event) : UINT32_MAX;
    uint64_t sequence = event ? LOAD(sequences[id % EVENT_SLOTS]) : 0;
    return (Operation){
        .work = {.kind = type ? 38 : 36, .detail = type, .event = id, .sequence = sequence},
        .stream = stream};
}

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

static atomic_uint capture_depth;

static void capture_change(int rc, bool begin) {
    uint32_t depth = LOAD(capture_depth), next;
    do {
        next = depth_after(depth, rc, begin);
    } while (next != depth && !atomic_compare_exchange_weak(&capture_depth, &depth, next));
}

static bool capturing(void *stream) {
    int state = 0;
    if (!LOAD(capture_depth)) {
        return false;
    }
    static _Atomic(void *) query;
    int (*check)(void *, int *) = load_symbol(&query, "cuStreamIsCapturing", DRIVER);
    return !check || check(stream, &state) || state;
}

static void enter(Call *call, Site *site, uint64_t mask, Operation op, const void *params) {
    if (!tid) {
        tid = gettid();
        pid = LOAD(owner);
    }
    uint32_t id = atomic_fetch_add_explicit(&next_id, 1, memory_order_relaxed) + 1;
    void *context = (mask & EXTRA_BIT) ? current_context() : NULL;
    mask = scoped_mask(context, mask);
    call->mask = mask;
    call->site = site;
    uint32_t norm_id = site->domain == 2 ? hw_normalize_cbid(site->id) : site->id;
    call->api =
        (ApiRecord){.kind = site->domain + 3, .cbid = norm_id, .pid = pid, .tid = tid, .id = id};
    Work *work = &call->work;
    *work = op.work;
    call->event_record = (op.work.kind == 36);
    if (site->ptsz && !op.stream) {
        op.stream = (void *)2;
    }
    call->stream = op.stream;
    bool should_time = select_work(work, mask, id, site->domain == 2,
                                   op.stream == (void *)2 ? tid : uid(op.stream), event_time);
    call->callback = (mask & CALLBACK_BIT) && callback_enter() ? subscriber : NULL;
    if (!context && (work->kind || call->callback || (mask & (ACTIVITY_BIT(45) |
        ACTIVITY_BIT(49) | ACTIVITY_BIT(37))))) context = current_context();
    call->context = context;
    if (op.work.kind == 38 && op.work.detail >= 1 && op.work.detail <= 4)
        gpu_break_chain((uintptr_t)context);
    work->context = context ? uid(context) : 1;
    work->device = device;
    if (op.work.kind == 10) set_cluster(work, op.cluster);
    if (op.function && (work->kind || call->callback)) {
        work->name = kernel_name(op.function, site->domain, NULL);
    }
    if (call->callback && can_call()) {
        call->data = user;
        call->info = (CallbackInfo){
            .name = site->name,
            .params = params,
            .kernel_name = work->name,
            .context = context,
            .uid = work->context,
            .data = &call->correlation,
            .id = id,
        };
        call->callback(call->data, site->domain, norm_id, &call->info);
    }
    if (work->kind == 22 && site->domain == 1) {
        if (work->grid.y == work->context) work->grid.x = device;
        if (work->block.y == work->context) work->block.x = device;
    }
    if (should_time && !capturing(op.stream)) {
        call->ticket = gpu_begin((uintptr_t)context, (uint64_t)op.stream, work, &lane);
        if (!call->ticket) {
            lost();
        }
    }
    call->api.start = timestamp();
}

static void leave(Call *call, int rc) {
    uint64_t end = timestamp();
    call->api.end = end < call->api.start ? call->api.start : end;
    call->api.result = rc;
    if (call->ticket) {
        gpu_end(call->ticket, rc == 0);
    }
    if (call->mask & ACTIVITY_BIT(call->api.kind)) {
        reset_stack();
        emit_api(&call->api, call->mask & ACTIVITY_BIT(39) ? ext_stack() : NULL);
    }
    if (!rc && call->work.detail >= 3 && call->work.detail <= 4 &&
        (call->site->id == 17 || call->site->id == 800 || call->site->id == 126 ||
         call->site->id == 440 || call->site->id == 131 || call->site->id == 239 ||
         call->site->id == 165)) {
        void *sync[2] = {call->context, call->stream};
        report_callback(4, call->work.detail == 3 ? 1 : 2, sync);
    }
    if (call->work.kind == 38) {
        emit_work(&call->work, call->api.start, call->api.end, rc);
    }
    if (call->event_record && !rc && (call->mask & (ACTIVITY_BIT(36) | ACTIVITY_BIT(38)))) {
        sequences[call->work.event % EVENT_SLOTS] = call->work.sequence;
    }
    if (call->work.kind == 36 && !rc && !event_time) {
        emit_work(&call->work, 0, 0, 0);
    }
    if (call->callback && call->callback == subscriber && can_call()) {
        call->info.site = 1;
        call->info.result = &rc;
        call->callback(call->data, call->site->domain, call->api.cbid, &call->info);
    }
    if (call->callback) callback_leave();
}

typedef struct {
    uint32_t size;
    uint32_t _pad0;
    uint64_t contextUid;
    uint64_t _res0;
    uint64_t _res1;
    uint64_t *correlationData;
    void *functionReturnValue;
    const char *functionName;
    const void *functionParams;
    void *context;
    uint64_t _res2;
    uint32_t cbid;
    uint32_t callbackSite;
    const char *symbolName;
    uint64_t _res3;
} EtblApiCbData;

static inline Operation graph_op(void *exec, void *stream) {
    Operation op = kernel(NULL, (Dimensions){1, 1, 1}, (Dimensions){1, 1, 1}, 0, stream);
    op.work.graph = uid(exec);
    if (!op.work.graph) {
        op.work.graph = 1;
    }
    return op;
}
static inline int instantiate(Call *call, rupti_instantiate_fn real, void **out, void *graph_handle,
                              void **error, char *log, size_t n) {
    return graph_instantiate(call->mask, real, out, graph_handle, error, log, n);
}
static inline int with_flags(Call *call, int (*real)(void **, void *, uint64_t), void **out,
                             void *graph_handle, uint64_t flags) {
    return graph_instantiate_flags(call->mask, real, out, graph_handle, flags);
}
static inline int with_params(Call *call, int (*real)(void **, void *, void *), void **out,
                              void *graph_handle, void *params) {
    return graph_instantiate_params(call->mask, real, out, graph_handle, params);
}
static inline int replay(Call *call, int (*real)(void *, void *), void *exec, void *stream) {
    return graph_replay(call->context, call->site->name, call->site->ptsz, call->api.id,
                        call->mask, &call->work, &call->ticket, &lane, real, exec, stream);
}
static inline int destroy_exec(int (*real)(void *), void *exec) {
    return graph_destroy_exec(real, exec);
}
void *shim_dyn_current_context(void) { return current_context(); }
bool shim_dyn_capturing(void *s) { return capturing(s); }
const void *shim_dyn_clock_fn(void) { return (const void *)LOAD(clock_fn); }
void shim_dyn_count_drops(size_t n) { count_drops(n); }
void shim_dyn_lost_graph(void) { lost_graph(); }
const char *shim_dyn_kernel_name(void *fn) { return kernel_name(fn, 1, NULL); }
double shim_ticks_per_ns(void) { return LOAD(ticks_per_ns); }
int shim_tls_device(void) { return (int)device; }
void shim_lost_etbl(void) { lost_etbl(); }
static inline void stream_event(Call *call, void *stream, uint32_t flags, int priority, bool create) {
    stream_event_rs(call->mask, call->api.id, call->work.context, call->context, stream, flags, priority, create);
}
static inline void memory_event(Call *call, uint64_t address, size_t bytes, uint32_t kind, bool alloc) {
    allocation_event_rs(call->mask, call->api.id, call->work.context, call->work.device, address, bytes, kind, alloc, false, NULL);
}
static inline void async_memory(Call *call, uint64_t address, size_t bytes, bool alloc, void *stream) {
    if (!stream && call->site && call->site->ptsz) stream = (void *)2;
    allocation_event_rs(call->mask, call->api.id, call->work.context, call->work.device, address, bytes, 3, alloc, true, stream);
}
static inline Operation peer_copy(size_t bytes, void *stream, uint32_t src, uint32_t dst, void *source, void *target, bool async) {
    Operation op = copy_op(10, bytes, stream);
    peer_copy_fill(&op.work, src, dst, source, target, async);
    return op;
}
static void etbl_dispatch(void *, uint32_t, uint32_t, const void *);
static void detach_driver(void);
static void stamp_metadata(Work *);
// Driver ToolsCallback registration also covers callers that retained private
// entry points before CUPTI was loaded. Pair entry/exit with the existing
// correlation stack. Only the outermost allocator owns the lifetime event.
typedef struct {
    Dimensions cluster, launch_grid, launch_block;
    uint32_t epoch, symbols, shared;
    Work transfer;
    uint64_t start;
    bool stamped, launch_dims_valid;
} DispatchState;
_Static_assert(sizeof(DispatchState) <= TLS_PAGE_BYTES - TLS_OFF_DISPATCH,
               "dispatch state fits");
static atomic_uint dispatch_epoch, dispatch_readers;
static atomic_bool detaching;

static DispatchState *dispatch_state(void) {
    return (DispatchState *)(tls_page() + TLS_OFF_DISPATCH);
}

static inline void etbl_want_bit(uint64_t bits[2][16], uint32_t pub_dom, uint32_t id) {
    if (pub_dom >= 1 && pub_dom <= 2 && id > 0 && id < 1024) {
        bits[pub_dom - 1][id >> 6] |= UINT64_C(1) << (id & 63);
    }
}

static uint32_t dispatch_shared_bytes(void) {
    return dispatch_state()->shared;
}

static uint32_t dispatch_transfer_detail(void) {
    DispatchState *s = dispatch_state();
    return s->transfer.kind == 1 ? s->transfer.detail : 0;
}

static bool dispatch_launch_dims(Dimensions *grid, Dimensions *block, uint32_t *shared) {
    DispatchState *s = dispatch_state();
    if (!s->launch_dims_valid) return false;
    *grid = s->launch_grid;
    *block = s->launch_block;
    *shared = s->shared;
    return true;
}

static void collect_metadata_bits(uint64_t want[2][16], uint64_t k) {
    bool all = scope_is_scoped();
    bool mem_on = all || (k & (ACTIVITY_BIT(45) | ACTIVITY_BIT(49)));
    bool strm_on = all || (k & ACTIVITY_BIT(37)) || scope_domain_bits(3);
    for (Site *s = sites; s->name; ++s) {
        uint32_t d = s->domain, id = s->id;
        if ((async_allocator(d, id) || sync_memory_op(d, id)) && mem_on)
            etbl_want_bit(want, d, id);
        if (stream_lifecycle_op(d, id) && strm_on)
            etbl_want_bit(want, d, id);
        if (sync_transfer_id(d, id) && (all || (k & 6)))
            etbl_want_bit(want, d, id);
        if (all || (k & (ACTIVITY_BIT(3) | ACTIVITY_BIT(10)))) {
            if ((d == 1 && (id == 22 || id == 680)) ||
                (d == 2 && (id == 430 || id == 431))) etbl_want_bit(want, d, id);
        }
    }
    if (mem_on) {
        static const uint32_t drv_mem[] = {29, 31, 33, 244};
        static const uint32_t rt_mem[] = {21, 23, 24, 140};
        for (unsigned i = 0; i < sizeof drv_mem / sizeof *drv_mem; ++i)
            etbl_want_bit(want, 1, drv_mem[i]);
        for (unsigned i = 0; i < sizeof rt_mem / sizeof *rt_mem; ++i)
            etbl_want_bit(want, 2, rt_mem[i]);
    }
    if (strm_on) {
        etbl_want_bit(want, 2, 130); // cudaStreamDestroy_v3020
    }
    if (all || (k & (ACTIVITY_BIT(3) | ACTIVITY_BIT(10)))) {
        static const uint32_t drv_launch[] = {307, 367, 442, 477, 478, 652, 653};
        static const uint32_t rt_launch[] = {202, 211, 214, 269, 270, 430, 431, 505, 506};
        for (unsigned i = 0; i < sizeof drv_launch / sizeof *drv_launch; ++i)
            etbl_want_bit(want, 1, drv_launch[i]);
        for (unsigned i = 0; i < sizeof rt_launch / sizeof *rt_launch; ++i)
            etbl_want_bit(want, 2, rt_launch[i]);
    }
    if (all || (k & (ACTIVITY_BIT(1) | ACTIVITY_BIT(22)))) {
        static const uint32_t rt_mc[] = {31, 41, 215, 225};
        for (unsigned i = 0; i < sizeof rt_mc / sizeof *rt_mc; ++i)
            etbl_want_bit(want, 2, rt_mc[i]);
    }
    if (all || (k & ACTIVITY_BIT(2))) {
        static const uint32_t rt_ms[] = {49, 51, 233, 235};
        for (unsigned i = 0; i < sizeof rt_ms / sizeof *rt_ms; ++i)
            etbl_want_bit(want, 2, rt_ms[i]);
    }
    static const uint32_t lifecycle[] = {10,11,14,15,122,127,235,303,322,323,324,325,326,
                                         386,389,517,545,645,757};
    if (k || all || subscribed)
        for (unsigned i = 0; i < sizeof lifecycle / sizeof *lifecycle; ++i)
            etbl_want_bit(want, 1, lifecycle[i]);
}

static void driver_metadata(uint32_t id, const uintptr_t *p) {
    if (!p) return;
    switch (id) {
    case 11: case 322: forget_context((void *)p[0]); if (p[0]) forget_id((void *)((uintptr_t)p[0] | 1u)); break;
    case 22: case 680: invalidate_symbols((void *)p[0]); break;
    case 122: case 127: case 325: case 326: case 516: case 517:
        forget_id((void *)p[0]); break;
    case 389: case 545: forget_primary(*(const unsigned *)p); break;
    case 386:
        if (p[0]) remember_primary(*(void **)p[0], p[1]);
        break;
    case 10: case 14: case 15: case 235: case 303: case 323: case 324: case 645: case 757:
        cached_ctx = NULL;
        current_context();
        break;
    }
}

static void transfer_enter(DispatchState *s, unsigned domain, unsigned id, const uintptr_t *p) {
    Operation op;
    bool ptds = domain == 2 ? id >= 215 : id >= 397;
    if (domain == 2) {
        op = id == 31 || id == 215
                 ? (Operation){.work = {.kind = 1,
                                        .detail = resolve_rt_memcpy_detail(
                                            (const void *)p[0], (const void *)p[1], (uint32_t)p[3]),
                                        .bytes = (uint64_t)p[2]}}
                 : fill_op((uint8_t)p[1], p[2], NULL);
    } else if (id <= 251 || id >= 411) {
        unsigned shift = id >= 411 ? id-411 : id-249;
        op = fill_op(p[1] & (UINT32_MAX >> (32-(8u << shift))), p[2] << shift, NULL);
    } else {
        op = copy_op(id == 276 || id == 397 ? 1 : id == 278 || id == 398 ? 2 : 8, p[2], NULL);
    }
    s->transfer = sync_transfer(op).work;
    s->transfer.stream = ptds ? tid : 0;
    s->transfer.runtime = domain == 2;
    s->start = timestamp();
    s->stamped = false;
}

static void dispatch_sync_memory(Call *call, uint32_t mop, const void *raw) {
    const uintptr_t *p = (const uintptr_t *)raw;
    const uint8_t *b = (const uint8_t *)raw;
    uint32_t tag = (mop >> 4) & 0xfu, mkind = mop & 7u;
    bool alloc = (mop & 8u) != 0;
    uintptr_t address = 0;
    size_t bytes = 0;
    if (tag == 1) {
        address = p[0];
        if (alloc) {
            if (!address) return;
            memcpy(&address, (const void *)address, sizeof address);
            bytes = (size_t)p[1];
        }
    } else if (tag == 2) {
        address = p[0];
        bytes = (size_t)p[1];
    } else if (tag == 3) {
        uint32_t dev32 = 0;
        if (alloc) {
            if (!p[0]) return;
            memcpy(&dev32, (const void *)p[0], sizeof dev32);
            uint32_t sz32 = 0;
            memcpy(&sz32, b + 8, sizeof sz32);
            bytes = sz32;
        } else {
            memcpy(&dev32, raw, sizeof dev32);
        }
        address = dev32;
    } else if (tag == 4) {
        if (!p[0]) return;
        uint32_t dev32 = 0, pitch32 = 0, w32 = 0, h32 = 0;
        memcpy(&dev32, (const void *)p[0], sizeof dev32);
        if (p[1]) memcpy(&pitch32, (const void *)p[1], sizeof pitch32);
        memcpy(&w32, b + 16, sizeof w32);
        memcpy(&h32, b + 20, sizeof h32);
        address = dev32;
        bytes = (size_t)alloc_extent_bytes(pitch32 ? pitch32 : w32, h32, 1, 1);
    } else if (tag == 5) {
        if (!p[0]) return;
        memcpy(&address, (const void *)p[0], sizeof address);
        size_t pitch = 0;
        if (p[1]) memcpy(&pitch, (const void *)p[1], sizeof pitch);
        bytes = (size_t)alloc_extent_bytes(pitch ? pitch : (size_t)p[2], (size_t)p[3], 1, 1);
    } else if (tag == 6) {
        if (!p[0]) return;
        memcpy(&address, (const void *)p[0], sizeof address);
        uint64_t elem = 0;
        if (p[1]) {
            int32_t ch[4] = {0};
            memcpy(ch, (const void *)p[1], sizeof ch);
            elem = channel_elem_bytes(ch[0], ch[1], ch[2], ch[3]);
        }
        size_t h = (size_t)p[3];
        bytes = (size_t)alloc_extent_bytes((size_t)p[2], h ? h : 1, 1, elem);
    } else if (tag == 7) {
        if (!p[0]) return;
        uintptr_t pp[2] = {0, 0};
        memcpy(pp, (const void *)p[0], sizeof pp);
        address = pp[0];
        size_t row = pp[1] ? (size_t)pp[1] : (size_t)p[1];
        size_t h = (size_t)p[2], dp = (size_t)p[3];
        bytes = (size_t)alloc_extent_bytes(row, h ? h : 1, dp ? dp : 1, 1);
    }
    memory_event(call, address, bytes, mkind, alloc);
}

static void dispatch_exit(DispatchState *s, const EtblApiCbData *cb, unsigned d, unsigned id) {
    const uintptr_t *p = cb->functionParams;
    bool ok = !cb->functionReturnValue || !*(const int *)cb->functionReturnValue;
    if ((d == 1 && (id == 307 || id == 442 || id == 477 || id == 478 || id == 652 || id == 653)) ||
        (d == 2 && (id == 211 || id == 214 || id == 269 || id == 270 || id == 430 || id == 431 ||
                    id == 505 || id == 506))) {
        s->launch_dims_valid = false;
        s->shared = 0;
    }
    if (ok && d == 1) driver_metadata(id, p);
    if (etbl_tls_depth() != 1) return;
    uint64_t mask = etbl_fast_mask(cb->context);
    if (ok && s->transfer.kind && !s->stamped &&
        !etbl_stream_capturing(s->transfer.stream ? (void *)2 : NULL) &&
        (mask & ACTIVITY_BIT(s->transfer.kind))) {
        s->transfer.id = etbl_tls_corr_id();
        s->transfer.context = uid(cb->context);
        if (!s->transfer.stream && cb->context)
            s->transfer.stream = ctx_default_stream_id(cb->context);
        s->transfer.device = device;
        emit_work(&s->transfer, s->start, timestamp(), 0);
    }
    s->transfer.kind = 0;
    if (!ok || !p) return;
    Call call = {.mask = mask, .context = cb->context, .api.id = etbl_tls_corr_id(),
                 .work = {.context = uid(cb->context), .device = device}};
    if (async_allocator(d, id)) {
        bool alloc = id != 375 && id != 376 && id != 600 && id != 601;
        bool pool = id == 391 || id == 392 || id == 611 || id == 612;
        uintptr_t stream = p[alloc ? (pool ? 3 : 2) : 1];
        if (!stream && (d == 1 ? (id == 599 || id == 601 || id == 612) : !(id & 1)))
            stream = 2;
        uintptr_t address = p[0];
        if (alloc && address) memcpy(&address, (void *)address, sizeof address);
        async_memory(&call, address, alloc ? p[1] : 0, alloc, (void *)stream);
        return;
    }
    uint32_t mop = sync_mem_op_kind(d, id);
    if (mop) {
        dispatch_sync_memory(&call, mop, cb->functionParams);
        return;
    }
    if (stream_lifecycle_op(d, id)) {
        bool create = d == 1 ? (id == 124 || id == 367) : (id == 129 || id == 198 || id == 202);
        if (create) {
            void *out = (void *)p[0];
            if (!out) return;
            void *strm = NULL;
            memcpy(&strm, out, sizeof strm);
            uint32_t flags = (d == 2 && id == 129) ? 0u : (uint32_t)p[1];
            int prio = ((d == 1 && id == 367) || (d == 2 && id == 202))
                           ? (int)(uint32_t)(p[1] >> 32)
                           : 0;
            stream_event(&call, strm, flags, prio, true);
        } else {
            void *strm = (void *)p[0];
            stream_event(&call, strm, 0, 0, false);
            if (d == 2) forget_id(strm);
        }
    }
}

static void dispatch_metadata(unsigned domain, unsigned id, const EtblApiCbData *cb) {
    DispatchState *s = dispatch_state();
    unsigned d = domain - 5;
    const uintptr_t *p = cb->functionParams;
    if (cb->context && cb->context != cached_ctx) {
        cached_ctx = NULL;
        if (!context_device(cb->context, &device, false)) current_context();
    }
    if (cb->callbackSite) {
        dispatch_exit(s, cb, d, id);
        return;
    }
    if (!etbl_tls_depth()) {
        s->cluster = (Dimensions){0};
        s->launch_grid = (Dimensions){0};
        s->launch_block = (Dimensions){0};
        s->shared = 0;
        s->launch_dims_valid = false;
        s->transfer.kind = 0;
        if (p && sync_transfer_id(d,id)) transfer_enter(s,d,id,p);
        if (p && ((d == 1 && (id == 127 || id == 326)) || (d == 2 && (id == 130 || id == 201))))
            resource(4, cb->context, (void *)p[0]);
    }
    // Capture public-ABI launch geometry & sharedMemBytes across all driver/runtime branches.
    if (p && domain == 6 && (id == 652 || id == 653)) {
        Operation op = driver_launch((void *)p[0], NULL);
        s->cluster = op.cluster;
        s->launch_grid = op.work.grid;
        s->launch_block = op.work.block;
        s->shared = op.work.dynamic;
        s->launch_dims_valid = true;
        if (p[1] && (uint64_t)op.cluster.x * op.cluster.y * op.cluster.z > 1) {
            query_cga_occupancy(device, op.work.grid, op.work.block, op.work.dynamic,
                                (void *)p[1], op.cluster, NULL, NULL);
        }
    }
    if (p && domain == 7 && (id == 430 || id == 431)) {
        Operation op = runtime_launch((void *)p[0], NULL);
        s->cluster = op.cluster;
        s->launch_grid = op.work.grid;
        s->launch_block = op.work.block;
        s->shared = op.work.dynamic;
        s->launch_dims_valid = true;
    }
    if (p && domain == 6 && (id == 307 || id == 442 || id == 477 || id == 478)) {
        s->launch_grid = (Dimensions){(uint32_t)p[1], (uint32_t)(p[1] >> 32), (uint32_t)p[2]};
        s->launch_block = (Dimensions){(uint32_t)(p[2] >> 32), (uint32_t)p[3], (uint32_t)(p[3] >> 32)};
        s->shared = (uint32_t)p[4];
        s->launch_dims_valid = true;
    }
    if (p && domain == 7 &&
        (id == 211 || id == 214 || id == 269 || id == 270 || id == 505 || id == 506)) {
        s->launch_grid = (Dimensions){(uint32_t)p[1], (uint32_t)(p[1] >> 32), (uint32_t)p[2]};
        s->launch_block = (Dimensions){(uint32_t)(p[2] >> 32), (uint32_t)p[3], (uint32_t)(p[3] >> 32)};
        s->shared = (uint32_t)p[5];
        s->launch_dims_valid = true;
    }
}

static void etbl_dispatch(void *ud, uint32_t domain, uint32_t id, const void *data) {
    if (!data || in_fork_child() || !begin()) return;
    atomic_fetch_add(&dispatch_readers, 1);
    if (!detaching && etbl_active() && !etbl_in_internal_cb()) {
        DispatchState *state = dispatch_state();
        if (state->epoch != LOAD(dispatch_epoch)) {
            etbl_tls_reset_epoch();
            *state = (DispatchState){.epoch = LOAD(dispatch_epoch)};
        }
        if (state->symbols != LOAD(symbol_epoch)) {
            etbl_tls_reset_qmd_cache();
            state->symbols = LOAD(symbol_epoch);
        }
        if (!tid) { tid = gettid(); pid = LOAD(owner); }
        if (domain == 6 || domain == 7) dispatch_metadata(domain, id, data);
        etbl_on_callback(ud, domain, id, data);
    }
    atomic_fetch_sub(&dispatch_readers, 1);
    finish();
}

static void detach_driver(void) {
    detaching = true;
    while (atomic_load(&dispatch_readers)) sched_yield();
    atomic_fetch_add(&dispatch_epoch, 1);
    etbl_unsubscribe_driver();
    detaching = false;
}

int InitializeInjection(void) {
    return !in_fork_child() && etbl_ensure_init();
}

static void stamp_metadata(Work *w) {
    DispatchState *s = dispatch_state();
    if (w->kind == 10 || w->kind == 3) {
        if (etbl_tls_depth()) set_cluster(w, s->cluster);
    } else if (s->transfer.kind == w->kind) {
        s->stamped = true;
        if (w->kind != 1) w->event = s->transfer.event;
        w->runtime = s->transfer.runtime;
        w->detail = s->transfer.detail;
    }
}

THREAD_LOCAL uint32_t nvtx_depth, nvtx_range_gen, nvtx_range_ep;
bool shim_in_fork_child(void) { return in_fork_child(); }
bool shim_foreign_pid(void) { return foreign_pid(); }
uint32_t shim_uid(void *object) { return uid(object); }
uint32_t shim_handle_hash(uintptr_t key) { return handle_hash(key); }
uint64_t shim_timestamp(void) { return timestamp(); }
uint32_t shim_gettid(void) { return (uint32_t)gettid(); }
uint32_t shim_owner_pid(void) { return LOAD(owner); }
uint32_t shim_tls_pid(void) { return pid; }
void shim_refresh(void) { refresh(); }
bool shim_callback_enter(void) { return callback_enter(); }
void shim_callback_leave(void) { callback_leave(); }
void shim_dispatch_cb(uint32_t d, uint32_t id, const void *data) {
    ApiCallback cb = subscriber;
    if (cb && can_call()) cb(user, d, id, data);
}
uint32_t shim_ctx_default_stream_id(void *ctx) { return ctx_default_stream_id(ctx); }
bool shim_context_device(void *ctx, uint32_t *out) { return context_device(ctx, out, false); }
bool shim_query_current_device(void *ctx, uint32_t *out) {
    cached_ctx = NULL;
    void *cur = current_context();
    if (cur && cached_ctx && (!ctx || cur == ctx)) { *out = device; return true; }
    return false;
}
void shim_clear_cached_ctx(void) { cached_ctx = NULL; }
void shim_remember_context(void *ctx, uint32_t ordinal) { remember_context(ctx, ordinal); }
bool shim_inside_or_resolve(void) { return inside || in_resolve; }
bool shim_begin(void) { return begin(); }
void shim_finish(void) { finish(); }
void *shim_load_driver_sym(_Atomic(void *) *cache, const char *name) { return load_symbol(cache, name, DRIVER); }
void shim_lost(void) { lost(); }
void shim_lost_pool(void) { lost_pool(); }
void shim_remember_stream_prio(uint32_t sid, int prio) { remember_stream_prio(sid, prio); }
uint64_t shim_current_mask(void) { return current_mask(); }
uint32_t shim_generation(void) { return LOAD(generation); }
void *shim_resolve_nvtx(_Atomic(void *) *cache, const char *name) { return resolve(cache, name, "libnvToolsExt.so.1"); }
_Static_assert(64u * 16u <= TLS_OFF_ETBL - TLS_OFF_NVTX, "nvtx frame stack fits TLS page");
void *shim_nvtx_tls(uint32_t **d, uint32_t **g, uint32_t **e) {
    *d = &nvtx_depth; *g = &nvtx_range_gen; *e = &nvtx_range_ep;
    return tls_page() + TLS_OFF_NVTX;
}
void *shim_load_rupti_sym(_Atomic(void *) *cache, const char *name) {
    return load_symbol(cache, name, "librupti.so");
}
uintptr_t shim_next_serial(void) { return atomic_fetch_add(&serial, 1) + 1; }
const char *shim_qmd_kernel_info(void *fn, uint32_t *out_shared) {
    Symbol *symbol = kernel_symbol(fn, 1, NULL);
    *out_shared = symbol ? symbol->resources.shared : 0;
    return symbol ? symbol->name : "<unknown>";
}
uint32_t shim_qmd_next_corr_id(void) {
    return atomic_fetch_add_explicit(&next_id, 1, memory_order_relaxed) + 1;
}
uint8_t *shim_etbl_tls_page(void) { return tls_page(); }
bool shim_users_exiting(void) { return (LOAD(users) & EXITING) != 0; }
uint64_t shim_kinds(void) { return LOAD(kinds); }
uint32_t shim_capture_depth(void) { return LOAD(capture_depth); }
void shim_capture_change(int rc, bool begin) { capture_change(rc, begin); }
const void *shim_subscriber_ptr(void) { return (const void *)LOAD(subscriber); }
void shim_invoke_subscriber(const void *sub, uint32_t domain, uint32_t id, const CallbackInfo *info) {
    ApiCallback cb = (ApiCallback)sub;
    if (subscriber == cb) cb(user, domain, id, info);
}
bool shim_can_call(void) { return can_call(); }
void shim_ensure_tid_pid(uint32_t *out_pid, uint32_t *out_tid) {
    if (!tid) {
        tid = gettid();
        pid = LOAD(owner);
    }
    *out_pid = pid;
    *out_tid = tid;
}
bool shim_lookup_stream_prio(uint32_t sid, int *out) { return lookup_stream_prio(sid, out); }
void shim_refresh_ctx_cache_cfg(void) { (void)refresh_ctx_cache_cfg(); }
void shim_get_dev_props(uint32_t dev) { (void)get_dev_props(dev); }
size_t *shim_lane_ptr(void) { return &lane; }
void shim_event_seq_store(uint32_t ev_id, uint64_t val) { sequences[ev_id % EVENT_SLOTS] = val; }
uint64_t shim_event_seq_load(uint32_t ev_id) { return LOAD(sequences[ev_id % EVENT_SLOTS]); }
const void *shim_ext_stack_reset_and_get(bool want_stack) {
    reset_stack();
    return want_stack ? ext_stack() : NULL;
}
uint32_t shim_dispatch_transfer_detail(void) { return dispatch_transfer_detail(); }
uint32_t shim_dispatch_shared_bytes(void) { return dispatch_shared_bytes(); }
bool shim_dispatch_launch_dims(Dimensions *grid, Dimensions *block, uint32_t *shared) {
    return dispatch_launch_dims(grid, block, shared);
}
uint32_t shim_resolve_rt_memcpy_detail(const void *dst, const void *src, uint32_t rt_kind) {
    return resolve_rt_memcpy_detail(dst, src, rt_kind);
}
void shim_stamp_metadata(Work *w) { stamp_metadata(w); }
void shim_collect_metadata_bits(uint64_t want[2][16], uint64_t k) { collect_metadata_bits(want, k); }
const void *shim_etbl_dispatch_fn(void) { return (const void *)etbl_dispatch; }
void shim_detach_driver(void) { detach_driver(); }
void shim_debug_log_backend(const char *backend) { rupti_debug_log_backend(backend); }
extern int profiler_cleanup(void);
__attribute__((destructor)) static void pm_unload(void) {
    if (!in_fork_child()) profiler_cleanup();
}

typedef struct {
    Site *site;
    void *wrapper, *thunk;
} DriverHook;

static void redirect(int, const char *, void **, uint64_t, const int *, bool);
#include "wrappers.h"

// The driver accepts flags in cuStreamCreate. Some loaders use the runtime spelling.
int cuStreamCreateWithFlags(void **out, uint32_t flags) {
    return cuStreamCreate(out, flags);
}

static void redirect(int rc, const char *name, void **out, uint64_t flags, const int *status,
                     bool ptsz) {
    if (rc || !name || INVALID_POINTER(out) || (status && (INVALID_POINTER(status) || *status)) ||
        !*out || foreign_pid() || in_fork_child() || (LOAD(users) & EXITING)) {
        return;
    }
    size_t length = strnlen(name, 128);
    if (length == 128) {
        return;
    }
    DriverHook *launch = NULL;
    for (DriverHook *hook = hooks; hook->site; ++hook) {
        Site *site = hook->site;
        if (strncmp(name, site->name, length)) {
            continue;
        }
        const char *suffix = site->name + length;
        if (*suffix && strcmp(suffix, "_v2") && strcmp(suffix, "_v3") && strcmp(suffix, "_v4") &&
            strcmp(suffix, "_ptsz") && strcmp(suffix, "_v2_ptsz")) {
            continue;
        }
        if (*out == hook->wrapper || *out == hook->thunk) {
            return;
        }
        void *target = LOAD(site->target);
        if (!target) {
            target = resolve(&site->target, site->name, DRIVER);
        }
        if (*out == target) {
            *out = hook->wrapper;
            return;
        }
        if (hook->thunk &&
            (site->ptsz == (flags == 2 || (!flags && ptsz)) || (!*suffix && site->ptsz))) {
            launch = hook;
        }
    }
    // Keep private launch targets separate from direct ELF calls.
    if (launch) {
        void *empty = NULL;
        if (atomic_compare_exchange_strong(&launch->site->dispatch, &empty, *out) ||
            empty == *out) {
            *out = launch->thunk;
        }
    }
}

static void *dlsym_redirect(const char *symbol, void *addr) {
    for (DriverHook *hook = hooks; hook->site; ++hook) {
        Site *site = hook->site;
        if (strcmp(symbol, site->name)) {
            continue;
        }
        if (addr == hook->wrapper || addr == hook->thunk) {
            return addr;
        }
        void *target = LOAD(site->target);
        if (!target) {
            target = resolve(&site->target, site->name, DRIVER);
        }
        return addr == target ? hook->wrapper : addr;
    }
    return addr;
}

static void *intercept_dlsym(void *h, const char *symbol) {
    DlsymFn real = real_dlsym_fn();
    if (!real) {
        return NULL;
    }
    void *addr = real(h, symbol);
    if (!addr || !symbol || LOAD(inside) || LOAD(in_resolve) || h == RTLD_NEXT ||
        foreign_pid() || in_fork_child() || (LOAD(users) & EXITING) ||
        symbol[0] != 'c' || symbol[1] != 'u') {
        return addr;
    }
    return dlsym_redirect(symbol, addr);
}

void *rupti_dlsym_old(void *h, const char *symbol) {
    return intercept_dlsym(h, symbol);
}

void *rupti_dlsym_new(void *h, const char *symbol) {
    return intercept_dlsym(h, symbol);
}

#if defined(__aarch64__)
__asm__(".symver rupti_dlsym_old,dlsym@GLIBC_2.17");
#else
__asm__(".symver rupti_dlsym_old,dlsym@GLIBC_2.2.5");
#endif
__asm__(".symver rupti_dlsym_new,dlsym@@GLIBC_2.34");

int cuptiFinalize(void) {
    if (inside || in_resolve || foreign_pid() || in_fork_child() || !claim_user(true)) {
        return 12;
    }
    int saved = errno;
    inside = true;
    kinds = 0;
    reset_scopes();
    reset_allocations();
    profiler_cleanup();
    etbl_reset_bits();
    for (Site *site = sites; site->name; site++) {
        site->callback = false;
        site->activity_enabled = false;
    }
    refresh();
    subscribed = false;
    while (atomic_load(&active_callbacks)) sched_yield();
    subscriber = NULL;
    user = NULL;
    handle = 0;
    bool etbl_was = etbl_active();
    etbl_finalize();
    poll_graphs(true);
    retire_modules();
    gpu_flush(true);
    rupti_debug_log_finalize(etbl_was);
    flush_buffers();
    request = NULL;
    complete = NULL;
    clock_fn = NULL;
    ticks_per_ns = 1;
    event_time = false;
    per_thread = false;
    pool_limit = BUFFER_COUNT;
    buffer_size = SIZE_MAX;
    reset_markers();
    invalidate_symbols(NULL);
    if (!graph_has_live()) {
        memset(snapshot_index, 0, sizeof snapshot_index);
        snapshot_count = 0;
    }
    atomic_fetch_add(&context_epoch, 1);
    drops = 0;
    generation = fork_gen(LOAD(generation), false);
    cached_ctx = NULL;
    atomic_fetch_and_explicit(&users, gate_operand(REOPEN), memory_order_acq_rel);
    inside = false;
    errno = saved;
    return 0;
}
