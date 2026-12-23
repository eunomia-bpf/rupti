typedef struct {
    void *function;
    Dimensions grid, block;
    uint32_t shared;
    void **args, **extra;
} KernelParams;

typedef struct Stamps Stamps;
typedef struct DynStamps DynStamps;
typedef struct {
    void *exec;
    Stamps *ts;
    DynStamps *dyn;
    size_t sources, kernels;
    const char *label;
    rupti_graph graph;
    Work nodes[32];
    Work launch[8];
    uint32_t count;
    size_t active, banks, markers;
    void *clone;
    int (*free_clone)(void *);
    int (*retarget)(void *, void *, void *);
    rupti_instantiate_fn instantiate;
    bool retained, invalid;
    uint64_t event_nodes[64], events[8][64], originals[32], copies[32];
    rupti_graph extra[7];
} Graph;

static Graph graphs[256];
static uint32_t graph_high;
static atomic_bool graph_busy;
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
    if (!driver || driver((void *)node, &params_data) || !building || building->count >= 32) {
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

#include "banks.h"
#include "ptx_graph.h"
#include "dyn_graph.h"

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
        if (slot->ts) {
            drain_stamps(slot);
            if (release) {
                StampRing *q = &slot->ts->ring;
                count_drops(q->pending);
                while (q->pending)
                    stamp_shift(q, false);
            }
            continue;
        }
        if (slot->dyn) {
            dyn_drain(slot->dyn);
            if (release) {
                StampRing *q = &slot->dyn->ring;
                count_drops(q->pending);
                while (q->pending)
                    stamp_shift(q, false);
            }
            continue;
        }
        for (size_t i = 0; i < slot->banks; ++i) {
            rupti_graph *state = bank(slot, i);
            if (state->pending) {
                rupti_graph_poll(state);
                drain(slot, i);
            }
            if (release) {
                if (state->pending)
                    lost();
                state->pending = state->epoch = state->ptimer = 0;
            }
        }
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
    static uint64_t list[4096];
    size_t n = slot->sources;
    if (!n || n > 4096) {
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
        lost();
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
    bool ts_ineligible = false;
    if (!try_stamps(slot, graph_handle, out, error, log, n, &ts_ineligible)) {
        DynStamps *ds = NULL;
        const char *mode = getenv("RUPTI_GRAPH_TIMING");
        if (ts_ineligible && graph_budget && !(mode && !strcmp(mode, "events")) && !INVALID_POINTER(out) &&
            load_symbol(&destroy_node, "cuGraphDestroyNode", DRIVER)) {
            ds = dyn_splice_graph(graph_handle, current_context(), -1, graph_budget);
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
            if (graph_budget && graph_banks > 1)
                prepare_clone(slot, graph_handle, true);
            void *source = slot->clone ? slot->clone : graph_handle;
            rc = graph_budget && load_symbol(&destroy_node, "cuGraphDestroyNode", DRIVER)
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
        slot->exec = *out;
        uint32_t high = (uint32_t)(slot - graphs) + 1;
        if (high > graph_high)
            graph_high = high;
        if (!slot->ts && !slot->dyn && !slot->graph.exec) {
            describe(slot, graph_handle);
        }
        if (!atomic_exchange(&live_graphs, true)) {
            refresh();
        }
        errno = saved;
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
    Graph *slot = NULL;
    bool locked = live_graphs && !atomic_exchange(&graph_busy, true);
    if (locked) {
        for (uint32_t i = 0; i < graph_high; i++) {
            if (exec && graphs[i].exec == exec) {
                slot = &graphs[i];
                break;
            }
        }
    }
    int saved = errno;
    if (slot && slot->ts) {
        int rc = launch_stamps(slot, call, real, stream);
        graph_busy = false;
        return rc;
    }
    if (slot && slot->dyn) {
        DynStamps *ds = slot->dyn;
        StampRing *q = &ds->ring;
        if (q->pending == DYN_BANKS)
            dyn_drain(ds);
        errno = saved;
        int rc = real(slot->exec, stream);
        if (!rc) {
            if (q->pending == DYN_BANKS)
                lost();
            ds->work[q->submitted & (DYN_BANKS - 1)] = call->work;
            if (ds->module->clock != clock_fn) {
                ds->work[q->submitted & (DYN_BANKS - 1)].kind = 0;
                lost();
            }
            stamp_shift(q, true);
        }
        graph_busy = false;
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
        int rc = rupti_graph_launch(state, call->api.id, real, exec, stream);
        saved = errno;
        if (pending || state->lost) {
            drain(slot, index);
        }
        slot->launch[index] = call->work;
        graph_busy = false;
        errno = saved;
        return rc;
    }
    call->work.name = slot && slot->label ? slot->label : call->site->name;
    if (locked) {
        graph_busy = false;
    }
    if (!mode) {
        errno = saved;
        return real(exec, stream);
    }
    call->ticket = gpu_begin((uintptr_t)call->context, (uint64_t)queue, &call->work, &lane);
    if (!call->ticket) {
        lost();
    }
    errno = saved;
    return real(exec, stream);
}

static int destroy_exec(int (*real)(void *), void *exec) {
    exec_destroy_notice(exec);
    if (!live_graphs || atomic_exchange(&graph_busy, true)) {
        return real(exec);
    }
    for (Graph *slot = graphs; slot < graphs + graph_limit; slot++) {
        if (exec && slot->exec == exec) {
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
                            lost();
                        state->pending = state->exec = 0;
                        rupti_graph_release(state);
                    }
                    slot->banks = 0;
                }
                errno = saved;
            } else {
                rc = real(exec);
            }
            if (!rc) {
                slot->exec = NULL;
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
            graph_busy = false;
            return rc;
        }
    }
    graph_busy = false;
    return real(exec);
}
