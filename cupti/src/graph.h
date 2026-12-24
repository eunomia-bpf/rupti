typedef struct {
    void *function;
    Dimensions grid, block;
    uint32_t shared;
    void **args, **extra;
} KernelParams;

enum {
    GRAPH_MAX_NODES = 4096,
    EVENT_NODES = sizeof(((rupti_graph *)0)->slots) / sizeof(rupti_graph_slot)
};

// The event ABI has fixed arrays. Larger graphs use the dynamic PTX planner.
static uint32_t graph_node_budget(void) {
    const char *mode = getenv("RUPTI_GRAPH_TIMING");
    if (mode && !strcmp(mode, "whole"))
        return 0;
    const char *p = getenv("RUPTI_GRAPH_NODE_BUDGET");
    if (!p)
        return GRAPH_MAX_NODES;
    uint32_t n = 0;
    for (; *p; ++p) {
        if (*p < '0' || *p > '9')
            return 0;
        if (n < GRAPH_MAX_NODES)
            n = n * 10 + (*p - '0');
    }
    return n > GRAPH_MAX_NODES ? GRAPH_MAX_NODES : n;
}

typedef struct Stamps Stamps;
typedef struct DynStamps DynStamps;
typedef struct {
    void *exec, *source, *context;
    bool hardware, whole;
    Stamps *ts;
    DynStamps *dyn;
    size_t sources, kernels, capacity;
    const char *label;
    rupti_graph graph;
    Work *nodes;
    Work launch[8];
    uint32_t count;
    size_t active, banks, markers;
    void *clone;
    int (*free_clone)(void *);
    int (*retarget)(void *, void *, void *);
    rupti_instantiate_fn instantiate;
    bool retained, invalid;
    uint64_t event_nodes[64], events[8][64], *originals, *copies;
    rupti_graph extra[7];
} Graph;

static Graph graphs[256];
static atomic_uint graph_high;
static atomic_bool graph_busy;
static atomic_bool graph_locks[256], event_fifo;
static _Atomic(void *) graph_keys[256];

static void graph_publish(Graph *slot, void *exec) {
    size_t i = slot - graphs;
    slot->exec = exec;
    atomic_store_explicit(&graph_keys[i], exec, memory_order_release);
    if (i >= graph_high)
        graph_high = i + 1;
}

static void graph_unlock(Graph *slot) {
    atomic_store_explicit(&graph_locks[slot - graphs], false, memory_order_release);
}

// Untracked executables can be destroyed while another driver's destroy
// callback is blocked. They have no local metadata or resources to release.
static bool graph_registered(void *exec) {
    size_t high = atomic_load_explicit(&graph_high, memory_order_acquire);
    for (size_t i = 0; exec && i < high; ++i)
        if (atomic_load_explicit(&graph_keys[i], memory_order_acquire) == exec)
            return true;
    return false;
}

// Serialize submissions only within one executable. Its device sequence and
// host submission order must agree, including during polling and destruction.
static Graph *graph_lock(void *exec) {
    if (!exec || !LOAD(live_graphs))
        return NULL;
    size_t high = atomic_load_explicit(&graph_high, memory_order_acquire);
    for (size_t i = 0; i < high; ++i) {
        if (atomic_load_explicit(&graph_keys[i], memory_order_acquire) != exec)
            continue;
        while (atomic_exchange_explicit(&graph_locks[i], true, memory_order_acquire)) {}
        if (atomic_load_explicit(&graph_keys[i], memory_order_acquire) == exec)
            return &graphs[i];
        graph_unlock(&graphs[i]);
    }
    return NULL;
}

static void *graph_map(size_t bytes) {
    void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    return p == MAP_FAILED ? NULL : p;
}

static size_t graph_storage_bytes(size_t count) {
    return count * (sizeof(Work) + 2 * sizeof(uint64_t));
}

static void graph_free_storage(Graph *g) {
    atomic_store_explicit(&graph_keys[g - graphs], NULL, memory_order_release);
    if (g->nodes)
        munmap(g->nodes, graph_storage_bytes(g->capacity));
    g->nodes = NULL;
    g->exec = NULL;
}

static bool graph_storage(Graph *g, size_t count) {
    if (!count || count > GRAPH_MAX_NODES)
        return false;
    g->nodes = graph_map(graph_storage_bytes(count));
    if (!g->nodes)
        return false;
    g->capacity = count;
    g->originals = (uint64_t *)(g->nodes + count);
    g->copies = g->originals + count;
    return true;
}

// Only the public event ABI shares a single completion FIFO.
static void event_enter(void) {
    while (atomic_exchange_explicit(&event_fifo, true, memory_order_acquire)) {}
}

THREAD_LOCAL Graph *building;
THREAD_LOCAL int (*instantiate_flags)(void **, void *, uint64_t);
THREAD_LOCAL uint64_t flags_arg;
THREAD_LOCAL int (*instantiate_params)(void **, void *, void *);
THREAD_LOCAL void *params_arg;

static int nodes(uint64_t graph_handle, uint64_t *n, size_t *count) {
    static _Atomic(void *) cache;
    int (*driver)(void *, void **, size_t *) = load_symbol(&cache, "cuGraphGetNodes", DRIVER);
    int rc = (driver ? driver((void *)graph_handle, (void **)n, count) : 3);
    if (!rc && !n && building) {
        building->sources = *count;
    }
    return rc;
}

static int node_type(uint64_t n, int *type) {
    static _Atomic(void *) cache;
    int (*driver)(void *, int *) = load_symbol(&cache, "cuGraphNodeGetType", DRIVER);
    return (driver ? driver((void *)n, type) : 3);
}

static int params(uint64_t node, uint64_t *function) {
    KernelParams params_data = {0};
    static _Atomic(void *) cache;
    int (*driver)(void *, KernelParams *) =
        load_symbol(&cache, "cuGraphKernelNodeGetParams", DRIVER);
    if (!driver || driver((void *)node, &params_data) || !building || building->count >= EVENT_NODES) {
        return 1;
    }
    *function = (uint64_t)params_data.function;
    Work *work = &building->nodes[building->count++];
    *work =
        kernel(params_data.function, params_data.grid, params_data.block, params_data.shared, NULL)
            .work;
    work->node = node;
    if (building->clone) {
        for (size_t i = 0; i < building->sources; ++i) {
            if (building->copies[i] == node)
                work->node = building->originals[i];
        }
    }
    work->name = kernel_name(params_data.function, 1, NULL);
    return 0;
}

static int edges(uint64_t graph_handle, uint64_t *a, uint64_t *b, size_t *n) {
    static _Atomic(void *) cache;
    int (*driver)(void *, void **, void **, size_t *) =
        load_symbol(&cache, "cuGraphGetEdges", DRIVER);
    return (driver ? driver((void *)graph_handle, (void **)a, (void **)b, n) : 3);
}

static int add_event(uint64_t *node, uint64_t graph_handle, const uint64_t *deps, size_t n,
                     uint64_t e) {
    static _Atomic(void *) cache;
    int (*driver)(void **, void *, void *const *, size_t, void *) =
        load_symbol(&cache, "cuGraphAddEventRecordNode", DRIVER);
    if (!driver)
        return 3;
    int rc = driver((void **)node, (void *)graph_handle, (void *const *)deps, n, (void *)e);
    if (!rc && building && building->clone && building->markers < 64) {
        size_t i = building->markers++;
        building->event_nodes[i] = *node;
        building->events[0][i] = e;
    }
    return rc;
}

static int link_nodes(uint64_t graph_handle, const uint64_t *a, const uint64_t *b, size_t n) {
    static _Atomic(void *) cache;
    int (*driver)(void *, void *const *, void *const *, size_t) =
        load_symbol(&cache, "cuGraphAddDependencies", DRIVER);
    return (driver ? driver((void *)graph_handle, (void *const *)a, (void *const *)b, n) : 3);
}

static int remove_node(uint64_t node) {
    if (building && building->retained)
        return 0;
    static _Atomic(void *) cache;
    int (*driver)(void *) = load_symbol(&cache, "cuGraphDestroyNode", DRIVER);
    return (driver ? driver((void *)node) : 3);
}

// Capture dependencies are node handles. An event wait may expose several
// parents, so sample only the single new leaf after a work submission.
typedef struct { void *graph; uint64_t node; uint32_t stream; } CaptureNode;
static CaptureNode capture_nodes[4 * GRAPH_MAX_NODES];
static atomic_bool capture_busy;

static uint32_t capture_stream(void *graph, uint64_t node, void *stream) {
    size_t cap = sizeof capture_nodes / sizeof *capture_nodes;
    size_t i = (node ^ (node >> 9)) % cap;
    uint32_t result = 0;
    while (atomic_exchange(&capture_busy, true)) {}
    for (size_t k = 0; k < cap; ++k, i = (i + 1) % cap) {
        CaptureNode *c = &capture_nodes[i];
        if (!c->node || (c->node == node && c->graph == graph) || (!c->graph && stream)) {
            if (stream)
                *c = (CaptureNode){graph, node, uid(stream)};
            result = c->stream;
            break;
        }
    }
    capture_busy = false;
    return result;
}

static void capture_forget(void *graph) {
    while (atomic_exchange(&capture_busy, true)) {}
    for (size_t i = 0; i < sizeof capture_nodes / sizeof *capture_nodes; ++i)
        if (capture_nodes[i].graph == graph)
            capture_nodes[i].graph = NULL;
    capture_busy = false;
}

static bool graph_order_nodes(void *, uint64_t *, size_t);

static void *graph_child(uint64_t node) {
    static _Atomic(void *) key;
    int (*child)(void *, void **) = load_symbol(&key, "cuGraphChildGraphNodeGetGraph", DRIVER);
    void *sub = NULL;
    return child && !child((void *)node, &sub) ? sub : NULL;
}

// Read through child graph nodes without modifying the application's graph.
// Use the actual child node handles, even after the source graph is destroyed.
static bool graph_describe_nodes(Graph *g, void *graph, size_t *remaining, unsigned depth,
                                 uint64_t container) {
    size_t n = 0;
    if (depth > 64 || nodes((uintptr_t)graph, NULL, &n))
        return false;
    if (n > *remaining) {
        g->whole = true;
        return false;
    }
    if (!n)
        return true;
    *remaining -= n;
    uint64_t *list = graph_map(n * sizeof *list);
    if (!list)
        return false;
    bool ok = graph_order_nodes(graph, list, n);
    for (size_t i = 0; ok && i < n; ++i) {
        int type;
        if (node_type(list[i], &type)) {
            ok = false;
            break;
        }
        if (type == 4) {
            void *sub = graph_child(list[i]);
            ok = sub && graph_describe_nodes(g, sub, remaining, depth + 1,
                                             container ? container : list[i]);
            continue;
        }
        if (type < 0 || type > 2)
            continue;
        if (g->count >= g->capacity) {
            ok = false;
            break;
        }
        g->originals[g->count] = container;
        Work *w = &g->nodes[g->count];
        *w = (Work){.kind = type ? (uint32_t)type : 10, .node = list[i],
                    .graph = uid(graph), .stream = capture_stream(graph, list[i], NULL)};
        if (!type) {
            static _Atomic(void *) key;
            int (*get)(void *, KernelParams *) =
                load_symbol(&key, "cuGraphKernelNodeGetParams", DRIVER);
            KernelParams kp = {0};
            if (!get || get((void *)list[i], &kp)) {
                ok = false;
                break;
            }
            g->copies[g->count] = (uintptr_t)kp.function;
            w->block = kp.block;
            w->grid = kp.grid;
            w->dynamic = kp.shared;
        }
        ++g->count;
    }
    munmap(list, n * sizeof *list);
    return ok;
}

static void graph_metadata(Graph *g, void *source) {
    size_t budget = graph_node_budget();
    g->count = 0;
    g->whole = false;
    g->source = source;
    if (!g->nodes && !graph_storage(g, budget))
        return;
    if (budget > g->capacity) budget = g->capacity;
    if (!graph_describe_nodes(g, source, &budget, 0, 0))
        g->count = 0;
}

// A successful child setter preserves topology. Replace just its contiguous
// group of leaves, even when the original parent graph has been destroyed.
static void graph_update_child(Graph *g, uint64_t container, void *child) {
    size_t first = 0, count = g->count;
    while (first < count && g->originals[first] != container)
        ++first;
    if (first == count)
        return;
    size_t end = first;
    while (end < count && g->originals[end] == container)
        ++end;
    size_t remaining = g->capacity;
    g->count = first;
    bool ok = child && graph_describe_nodes(g, child, &remaining, 1, container);
    g->count = ok && g->count == end ? count : 0;
}

#include "banks.h"
#include "ptx_graph.h"
extern void dyn_strip_injected(void);
extern bool dyn_order_nodes(void *, uint64_t *, size_t);
extern DynStamps *dyn_splice_graph(void *, void *, int, size_t);
extern void dyn_drain(DynStamps *);
extern void dyn_begin_launch(DynStamps *, bool);
extern uint32_t dyn_end_launch(DynStamps *, const Work *, uint64_t);
extern void dyn_poll(DynStamps *, bool);
extern int dyn_hw_ring_idx(const DynStamps *);
extern void dyn_release(DynStamps *, bool);
extern void dyn_retire_modules(void);
extern void dyn_update_node(DynStamps *, uint32_t, uint64_t, const void *);

int shim_dyn_edges(uint64_t g, uint64_t *a, uint64_t *b, size_t *n) { return edges(g, a, b, n); }
int shim_dyn_link_nodes(uint64_t g, const uint64_t *a, const uint64_t *b, size_t n) {
    return link_nodes(g, a, b, n);
}
void *shim_dyn_current_context(void) { return current_context(); }
bool shim_dyn_capturing(void *s) { return capturing(s); }
const void *shim_dyn_clock_fn(void) { return (const void *)LOAD(clock_fn); }
void shim_dyn_count_drops(size_t n) { count_drops(n); }
void shim_dyn_lost_graph(void) { lost_graph(); }
const char *shim_dyn_kernel_name(void *fn) { return kernel_name(fn, 1, NULL); }
void *shim_dyn_graph_child(uint64_t node) { return graph_child(node); }
uint32_t shim_dyn_capture_stream(void *g, uint64_t node) { return capture_stream(g, node, NULL); }

static bool graph_order_nodes(void *graph, uint64_t *list, size_t n) {
    if (n == 1) {
        size_t actual = n;
        return !nodes((uintptr_t)graph, list, &actual) && actual == n;
    }
    return dyn_order_nodes(graph, list, n);
}

static void drain(Graph *slot, size_t index) {
    rupti_graph *state = bank(slot, index);
    rupti_record record;
    while (rupti_ring_pop(&record) == 1) {
        if (record.kind != 9) {
            continue;
        }
        for (uint32_t i = 0; i < slot->count; i++) {
            Work work = slot->nodes[i];
            if (work.node != record.object) {
                continue;
            }
            graph_work(&work, &slot->launch[index], record.b, slot->launch[index].stream);
            emit_work(&work, record.time, record.time + record.a, 0);
            break;
        }
    }
    count_drops(state->lost);
    state->lost = 0;
}

static void poll_graphs(bool release) {
    if (!live_graphs || atomic_exchange(&graph_busy, true)) {
        return;
    }
    for (Graph *slot = graphs; slot < graphs + graph_limit; slot++) {
        if (!slot->exec || atomic_exchange_explicit(&graph_locks[slot - graphs], true,
                                                   memory_order_acquire))
            continue;
        if (slot->ts) {
            drain_stamps(slot);
            if (release) {
                StampRing *q = &slot->ts->ring;
                count_drops(q->pending);
                while (q->pending)
                    stamp_shift(q, false);
            }
            graph_unlock(slot);
            continue;
        }
        if (slot->dyn) {
            dyn_poll(slot->dyn, release);
            graph_unlock(slot);
            continue;
        }
        event_enter();
        for (size_t i = 0; i < slot->banks; ++i) {
            rupti_graph *state = bank(slot, i);
            if (state->pending) {
                rupti_graph_poll(state);
                drain(slot, i);
            }
            if (release) {
                if (state->pending)
                    lost_graph();
                state->pending = state->epoch = state->ptimer = 0;
            }
        }
        event_fifo = false;
        graph_unlock(slot);
    }
    graph_busy = false;
}

static int via_flags(void **out, void *graph_handle, void **error, char *log, size_t n) {
    (void)error;
    (void)log;
    (void)n;
    return instantiate_flags(out, graph_handle, flags_arg);
}

static int via_params(void **out, void *graph_handle, void **error, char *log, size_t n) {
    (void)error;
    (void)log;
    (void)n;
    return instantiate_params(out, graph_handle, params_arg);
}

static char *decimal(char *cursor, size_t n) {
    size_t scale = 1000;
    while (scale > 1 && scale > n) {
        scale /= 10;
    }
    do {
        *cursor++ = '0' + n / scale;
        n %= scale;
        scale /= 10;
    } while (scale);
    return cursor;
}

static void describe(Graph *slot, void *graph_handle) {
    if (!slot->sources && nodes((uint64_t)graph_handle, NULL, &slot->sources)) {
        return;
    }
    static uint64_t list[GRAPH_MAX_NODES];
    size_t n = slot->sources;
    if (!n || n > GRAPH_MAX_NODES) {
        return;
    }
    bool known = !nodes((uint64_t)graph_handle, list, &n) && n == slot->sources;
    for (size_t i = 0; known && i < n; i++) {
        int type;
        known = !node_type(list[i], &type);
        if (known && !type) {
            slot->kernels++;
        }
    }
    if (!known) {
        return;
    }

    static struct {
        size_t sources, kernels;
        char text[80];
    } labels[128];

    for (size_t i = 0; i < 128; i++) {
        if (!labels[i].sources) {
            labels[i].sources = n;
            labels[i].kernels = slot->kernels;
            char *cursor = decimal(stpcpy(labels[i].text, "<graph:"), n);
            strcpy(decimal(stpcpy(cursor, "_nodes,"), slot->kernels), "_kernels>");
        }
        if (labels[i].sources == n && labels[i].kernels == slot->kernels) {
            slot->label = labels[i].text;
            break;
        }
    }
}

static int instantiate(Call *call, rupti_instantiate_fn real, void **out, void *graph_handle,
                       void **error, char *log, size_t n) {
    if (!(call->mask & (ACTIVITY_BIT(10) | ACTIVITY_BIT(3))) ||
        atomic_exchange(&graph_busy, true)) {
        return real(out, graph_handle, error, log, n);
    }
    Graph *slot = NULL;
    for (uint32_t i = 0; i < graph_limit; i++) {
        if (!graphs[i].exec && !graphs[i].graph.owner) {
            slot = &graphs[i];
            break;
        }
    }
    if (!slot) {
        lost_graph();
        graph_busy = false;
        return real(out, graph_handle, error, log, n);
    }
    memset(slot, 0, offsetof(Graph, extra));
    slot->graph.api =
        (rupti_graph_api){{timestamp, make_event, drop_event, put_event, ready_event, elapsed},
                          nodes,
                          node_type,
                          params,
                          edges,
                          add_event,
                          link_nodes,
                          remove_node};
    static _Atomic(void *) destroy_node;
    building = slot;
    slot->banks = 1;
    slot->instantiate = real;
    int rc = 0;
    size_t budget = graph_node_budget();
    bool legacy = budget && graph_budget && graph_storage(slot, EVENT_NODES);
    bool ts_ineligible = !legacy;
    if (!legacy || !try_stamps(slot, graph_handle, out, error, log, n, &ts_ineligible)) {
        DynStamps *ds = NULL;
        const char *mode = getenv("RUPTI_GRAPH_TIMING");
        if (ts_ineligible && budget && !(mode && !strcmp(mode, "events")) && !INVALID_POINTER(out) &&
            load_symbol(&destroy_node, "cuGraphDestroyNode", DRIVER)) {
            ds = dyn_splice_graph(graph_handle, current_context(), -1, budget);
            if (ds) {
                rc = real(out, graph_handle, error, log, n);
                dyn_strip_injected();
                if (!rc && *out) {
                    slot->dyn = ds;
                } else {
                    dyn_release(ds, false);
                    ds = NULL;
                }
            }
        }
        if (!ds) {
            if (legacy && graph_banks > 1)
                prepare_clone(slot, graph_handle, true);
            void *source = slot->clone ? slot->clone : graph_handle;
            rc = legacy && load_symbol(&destroy_node, "cuGraphDestroyNode", DRIVER)
                     ? rupti_graph_instantiate(&slot->graph, graph_budget, via_source, out,
                                               source, error, log, n)
                     : real(out, graph_handle, error, log, n);
        }
    }
    if (slot->clone && !slot->graph.exec) {
        slot->free_clone(slot->clone);
        slot->clone = NULL;
    }
    if (slot->clone)
        prepare_banks(slot);
    building = NULL;
    if (!rc && out && *out) {
        int saved = errno;
        if (!slot->ts && !slot->dyn && !slot->graph.exec) {
            describe(slot, graph_handle);
        }
        graph_publish(slot, *out);
        if (!atomic_exchange(&live_graphs, true)) {
            refresh();
        }
        errno = saved;
    } else {
        graph_free_storage(slot);
    }
    graph_busy = false;
    return rc;
}

static int with_flags(Call *call, int (*real)(void **, void *, uint64_t), void **out,
                      void *graph_handle, uint64_t flags) {
    instantiate_flags = real;
    flags_arg = flags;
    return instantiate(call, via_flags, out, graph_handle, NULL, NULL, 0);
}

static int with_params(Call *call, int (*real)(void **, void *, void *), void **out,
                       void *graph_handle, void *params) {
    instantiate_params = real;
    params_arg = params;
    return instantiate(call, via_params, out, graph_handle, NULL, NULL, 0);
}

static Operation graph_op(void *exec, void *stream) {
    Operation op = kernel(NULL, (Dimensions){1, 1, 1}, (Dimensions){1, 1, 1}, 0, stream);
    op.work.graph = uid(exec);
    if (!op.work.graph) {
        op.work.graph = 1;
    }
    return op;
}

static int replay(Call *call, int (*real)(void *, void *), void *exec, void *stream) {
    void *queue = !stream && call->site->ptsz ? (void *)2 : stream;
    Graph *slot = graph_lock(exec);
    int saved = errno;
    if (slot && slot->ts) {
        int rc = launch_stamps(slot, call, real, stream);
        graph_unlock(slot);
        return rc;
    }
    if (slot && slot->dyn) {
        DynStamps *ds = slot->dyn;
        dyn_begin_launch(ds, false);
        errno = saved;
        int rc = real(slot->exec, stream);
        if (!rc) {
            uint32_t drops = dyn_end_launch(ds, &call->work, call->mask);
            for (uint32_t d = 0; d < drops; ++d)
                lost_graph();
        }
        graph_unlock(slot);
        return rc;
    }
    uint32_t mode = route((uint64_t)exec, slot ? slot->graph.owner : 0, pid,
                          slot ? slot->graph.exec : 0, call->work.kind != 0, capturing(queue));
    if (mode == 1 && !slot->invalid && rotate_bank(slot)) {
        size_t index = slot->active;
        rupti_graph *state = bank(slot, index);
        bool pending = state->pending;
        uint64_t anchor = 0, base = 0;
        gpu_anchor((uintptr_t)call->context, (uintptr_t)queue, &anchor, &base);
        if (!pending) {
            state->epoch = anchor;
            state->ptimer = base;
        }
        errno = saved;
        event_enter();
        int rc = rupti_graph_launch(state, call->api.id, real, exec, stream);
        saved = errno;
        if (pending || state->lost) {
            drain(slot, index);
        }
        slot->launch[index] = call->work;
        event_fifo = false;
        graph_unlock(slot);
        errno = saved;
        return rc;
    }
    call->work.name = slot && slot->label ? slot->label : call->site->name;
    if (slot) {
        graph_unlock(slot);
    }
    if (!mode) {
        errno = saved;
        return real(exec, stream);
    }
    call->ticket = gpu_begin((uintptr_t)call->context, (uint64_t)queue, &call->work, &lane);
    if (!call->ticket) {
        lost_graph();
    }
    errno = saved;
    return real(exec, stream);
}

static int destroy_exec(int (*real)(void *), void *exec) {
    exec_destroy_notice(exec);
    if (!live_graphs || !graph_registered(exec))
        return real(exec);
    while (atomic_exchange(&graph_busy, true)) {}
    for (Graph *slot = graphs; slot < graphs + graph_limit; slot++) {
        if (exec && slot->exec == exec) {
            while (atomic_exchange(&graph_locks[slot - graphs], true)) {}
            int rc, saved = errno;
            if (slot->ts) {
                drain_stamps(slot);
                errno = saved;
                rc = real(exec);
                saved = errno;
                if (!rc)
                    release_stamps(slot, false);
                errno = saved;
            } else if (slot->dyn) {
                dyn_drain(slot->dyn);
                errno = saved;
                rc = real(exec);
                saved = errno;
                if (!rc) {
                    dyn_release(slot->dyn, false);
                    slot->dyn = NULL;
                }
                errno = saved;
            } else if (slot->graph.exec) {
                event_enter();
                for (size_t i = 1; i < slot->banks; ++i) {
                    rupti_graph *state = bank(slot, i);
                    if (state->pending) {
                        rupti_graph_poll(state);
                        drain(slot, i);
                    }
                }
                errno = saved;
                rc = rupti_graph_destroy(&slot->graph, real, exec);
                saved = errno;
                drain(slot, 0);
                if (!rc) {
                    if (slot->clone)
                        slot->free_clone(slot->clone);
                    for (size_t i = 1; i < slot->banks; ++i) {
                        rupti_graph *state = bank(slot, i);
                        if (state->pending)
                            lost_graph();
                        state->pending = state->exec = 0;
                        rupti_graph_release(state);
                    }
                    slot->banks = 0;
                }
                event_fifo = false;
                errno = saved;
            } else {
                rc = real(exec);
            }
            if (!rc) {
                graph_free_storage(slot);
                while (graph_high && !graphs[graph_high - 1].exec)
                    --graph_high;
            }
            bool any = false;
            for (uint32_t j = 0; j < graph_limit; j++) {
                any |= graphs[j].exec != NULL;
            }
            live_graphs = any;
            if (!any) {
                refresh();
            }
            graph_unlock(slot);
            graph_busy = false;
            return rc;
        }
    }
    graph_busy = false;
    return real(exec);
}
