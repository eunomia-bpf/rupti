typedef struct {
    void *function;
    Dimensions grid, block;
    uint32_t shared;
    void **args, **extra;
} KernelParams;

typedef struct {
    void *exec;
    size_t sources, kernels;
    const char *label;
    rupti_graph graph;
    Work nodes[32];
    Work launch;
    uint32_t count;
} Graph;

static Graph graphs[32];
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
    return (driver ? driver((void **)node, (void *)graph_handle, (void *const *)deps, n, (void *)e)
                   : 3);
}

static int link_nodes(uint64_t graph_handle, const uint64_t *a, const uint64_t *b, size_t n) {
    static _Atomic(void *) cache;
    int (*driver)(void *, void *const *, void *const *, size_t) =
        load_symbol(&cache, "cuGraphAddDependencies", DRIVER);
    return (driver ? driver((void *)graph_handle, (void *const *)a, (void *const *)b, n) : 3);
}

static int remove_node(uint64_t node) {
    static _Atomic(void *) cache;
    int (*driver)(void *) = load_symbol(&cache, "cuGraphDestroyNode", DRIVER);
    return (driver ? driver((void *)node) : 3);
}

static void drain(Graph *slot) {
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
            graph_work(&work, &slot->launch, record.b, uid((void *)record.stream));
            emit_work(&work, record.time, record.time + record.a, 0);
            break;
        }
    }
    count_drops(slot->graph.lost);
    slot->graph.lost = 0;
}

static void poll_graphs(void) {
    if (!live_graphs || atomic_exchange(&graph_busy, true)) {
        return;
    }
    for (Graph *slot = graphs; slot < graphs + 32; slot++) {
        if (slot->graph.pending) {
            rupti_graph_poll(&slot->graph);
            drain(slot);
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
    for (uint32_t i = 0; i < 32; i++) {
        if (!graphs[i].exec && !graphs[i].graph.owner) {
            slot = &graphs[i];
            break;
        }
    }
    if (!slot) {
        graph_busy = false;
        return real(out, graph_handle, error, log, n);
    }
    memset(slot, 0, sizeof *slot);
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
    int rc = graph_budget && load_symbol(&destroy_node, "cuGraphDestroyNode", DRIVER)
                 ? rupti_graph_instantiate(&slot->graph, graph_budget, real, out, graph_handle,
                                           error, log, n)
                 : real(out, graph_handle, error, log, n);
    building = NULL;
    if (!rc && out && *out) {
        int saved = errno;
        slot->exec = *out;
        if (!slot->graph.exec) {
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
        for (uint32_t i = 0; i < 32; i++) {
            if (exec && graphs[i].exec == exec) {
                slot = &graphs[i];
                break;
            }
        }
    }
    int saved = errno;
    uint32_t mode = route((uint64_t)exec, slot ? slot->graph.owner : 0, pid,
                          slot ? slot->graph.exec : 0, call->work.kind != 0, capturing(queue));
    if (mode == 1) {
        rupti_graph_poll(&slot->graph);
        drain(slot);
        slot->launch = call->work;
        errno = saved;
        int rc = rupti_graph_launch(&slot->graph, call->api.id, real, exec, stream);
        saved = errno;
        drain(slot);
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
    if (!live_graphs || atomic_exchange(&graph_busy, true)) {
        return real(exec);
    }
    for (Graph *slot = graphs; slot < graphs + 32; slot++) {
        if (exec && slot->exec == exec) {
            int rc, saved = errno;
            if (slot->graph.exec) {
                rupti_graph_poll(&slot->graph);
                drain(slot);
                errno = saved;
                rc = rupti_graph_destroy(&slot->graph, real, exec);
                saved = errno;
                drain(slot);
                errno = saved;
            } else {
                rc = real(exec);
            }
            if (!rc) {
                slot->exec = NULL;
            }
            bool any = false;
            for (uint32_t j = 0; j < 32; j++) {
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
