// GPU stamps stay in device memory; only completion generations cross the bus.
#define TS_ARGS "(.param .u64 base, .param .u32 slot) {\n" \
                ".reg .b64 b,q,row,t,i; .reg .b32 s;\n" \
                "ld.param.u64 b,[base]; ld.param.u32 s,[slot];\n"
#define TS_END_ARGS "(.param .u64 base, .param .u32 slot, .param .u64 completed) {\n" \
                ".reg .b64 b,q,row,t,i,d; .reg .b32 s;\n" \
                "ld.param.u64 b,[base]; ld.param.u32 s,[slot];\n"
#define TS_HOST_ROW "and.b64 row,q,63; mul.lo.u64 row,row,520; add.u64 row,row,b;\n" \
                    "add.u64 row,row,8; mul.wide.u32 i,s,8; add.u64 i,i,row;\n"
#define TS_DEVICE_ROW "and.b64 row,q,63; mul.lo.u64 row,row,512; add.u64 row,row,b;\n" \
                      "add.u64 row,row,8; mul.wide.u32 i,s,8; add.u64 i,i,row;\n"
#define TS_WRITE "mov.u64 t,%globaltimer; st.global.u64 [i],t;\n"
#define TS_PROGRAM(ROW, END_ARGS, PUBLISH) \
    ".version 6.0\n.target sm_60\n.address_size 64\n" \
    ".visible .entry rupti_ts_probe(.param .u64 dst) {\n" \
    ".reg .b64 i,t; ld.param.u64 i,[dst];\n" TS_WRITE "ret; }\n" \
    ".visible .entry rupti_ts_begin" TS_ARGS \
    "atom.global.add.u64 q,[b],1;\n" ROW TS_WRITE "ret; }\n" \
    ".visible .entry rupti_ts_mark" TS_ARGS \
    "ld.global.u64 q,[b]; sub.u64 q,q,1;\n" ROW TS_WRITE "ret; }\n" \
    ".visible .entry rupti_ts_end" END_ARGS \
    "ld.global.u64 q,[b]; sub.u64 q,q,1;\n" ROW \
    ".reg .pred join; setp.eq.u32 join,s,64; @join bra publish;\n" TS_WRITE \
    "publish: " PUBLISH "ret; }\n"

static const char stamp_ptx[] = TS_PROGRAM(TS_HOST_ROW, TS_ARGS,
    "add.u64 q,q,1; membar.sys; st.global.u64 [row+512],q; ");
static const char device_stamp_ptx[] = TS_PROGRAM(TS_DEVICE_ROW, TS_END_ARGS,
    "ld.param.u64 d,[completed]; and.b64 i,q,63; mul.lo.u64 i,i,8; add.u64 d,d,i; "
    "add.u64 q,q,1; membar.sys; st.global.u64 [d],q; ");

typedef struct {
    uint64_t raw[64];
    _Atomic uint64_t done;
} StampRow;
typedef struct {
    uint64_t sequence;
    StampRow rows[64];
} StampBuffer;
_Static_assert(sizeof(StampRow) == 520 && offsetof(StampBuffer, rows) == 8, "stamp PTX");

typedef struct {
    uint64_t sequence;
    uint64_t raw[64][64];
} DeviceStampBuffer;
_Static_assert(sizeof(DeviceStampBuffer) == 32776 &&
               offsetof(DeviceStampBuffer, raw) == 8, "device stamp PTX");

typedef struct {
    void *ctx, *module, *begin, *mark, *end;
    int64_t offset;
    uint64_t anchor;
    double rate;
    TimestampCallback clock;
    int ordinal;
    unsigned refs;
    bool retired, device;
} StampModule;

typedef struct {
    uint64_t head, pending, submitted, drained, lost;
} StampRing;
struct Stamps {
    StampModule *module;
    StampBuffer *host;
    uint64_t gpu, gpu_done;
    _Atomic uint64_t *done;
    bool device;
    StampRing ring;
    Work work[64];
    uint64_t (*raw)[64];
};
static StampModule modules[16];

extern size_t stamp_plan(rupti_graph *, uint64_t, size_t);
extern void stamp_shift(StampRing *, bool);
extern void stamp_decode(const uint64_t *, const rupti_graph_slot *, int64_t, uint64_t,
                         double, const Work *);

static Stamps stamps[256];
static int (*free_host)(void *);
static int (*alloc_device)(uint64_t *, size_t);
static int (*free_device)(uint64_t);
static int (*copy_stamps)(void *, uint64_t, size_t);
static int (*zero_device)(uint64_t, unsigned char, size_t);
static int (*unload_module)(void *);
static int (*sync_context)(void);
static int (*push_context)(void *);
static int (*pop_context)(void **);
static bool enter_module(StampModule *, bool *);
static void leave_module(bool);

static StampModule *stamp_module(Stamps *s, void *ctx) {
    StampModule *m = NULL;
    for (size_t i = 0; i < 16; ++i) {
        if (modules[i].ctx == ctx && modules[i].clock == clock_fn &&
            modules[i].device == s->device && !modules[i].retired)
            return &modules[i];
        if (!modules[i].ctx)
            m = &modules[i];
    }
    if (!m)
        return NULL;
    static _Atomic(void *) ld, fn, launch, sync;
    int (*load)(void **, const void *) = load_symbol(&ld, "cuModuleLoadData", DRIVER);
    int (*get)(void **, void *, const char *) = load_symbol(&fn, "cuModuleGetFunction", DRIVER);
    int (*run)(void *, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned,
               void *, void **, void **) = load_symbol(&launch, "cuLaunchKernel", DRIVER);
    int (*wait)(void *) = load_symbol(&sync, "cuStreamSynchronize", DRIVER);
    if (!load || !get || !run || !wait || load(&m->module, s->device ? device_stamp_ptx : stamp_ptx))
        return NULL;
    void *probe = NULL;
    if (get(&m->begin, m->module, "rupti_ts_begin") ||
        get(&m->mark, m->module, "rupti_ts_mark") ||
        get(&m->end, m->module, "rupti_ts_end") ||
        get(&probe, m->module, "rupti_ts_probe"))
        goto fail;
    uint64_t probe_gpu = s->device ? s->gpu_done : s->gpu;
    void *args[] = {&probe_gpu};
    uint64_t t0 = timestamp();
    if (run(probe, 1, 1, 1, 1, 1, 1, 0, NULL, args, NULL) || wait(NULL))
        goto fail;
    uint64_t t1 = timestamp(), gpu = s->device ?
        atomic_load_explicit(s->done, memory_order_acquire) : s->host->sequence;
    if (!gpu || t1 < t0 || t1 > INT64_MAX || gpu > INT64_MAX)
        goto fail;
    m->anchor = t0 + (t1 - t0) / 2;
    m->offset = (int64_t)m->anchor - (int64_t)gpu;
    m->clock = clock_fn;
    m->rate = ticks_per_ns;
    m->ctx = ctx;
    m->device = s->device;
    m->ordinal = device;
    return m;
fail:
    unload_module(m->module);
    *m = (StampModule){0};
    return NULL;
}

static bool add_stamp(Graph *g, uint64_t *out, void *fn, uint32_t index,
                      const uint64_t *deps, size_t n) {
    static _Atomic(void *) cache;
    int (*add)(void **, void *, void *const *, size_t, const KernelParams *) =
        load_symbol(&cache, "cuGraphAddKernelNode", DRIVER);
    void *args[] = {&g->ts->gpu, &index, &g->ts->gpu_done};
    KernelParams k = {fn, {1, 1, 1}, {1, 1, 1}, 0, args, NULL};
    return add && !add((void **)out, g->clone, (void *const *)deps, n, &k);
}

static bool splice_stamps(Graph *g) {
    StampModule *m = g->ts->module;
    uint64_t markers[64], ends[EVENT_NODES], deps[EVENT_NODES];
    if (!add_stamp(g, markers, m->begin, 0, NULL, 0))
        return false;
    bool linear = true;
    for (unsigned i = 0; i < g->count; ++i) {
        rupti_graph_slot *k = &g->graph.slots[i];
        uint32_t mask = g->graph.plan[k->end - 1];
        if (mask) {
            size_t n = 0;
            for (unsigned j = 0; j < EVENT_NODES; ++j)
                if (mask & (1u << j))
                    deps[n++] = g->graph.nodes[j];
            if (!add_stamp(g, &markers[k->start], m->mark, k->start, deps, n))
                return false;
        }
        if ((!k->start || mask) &&
            link_nodes((uintptr_t)g->clone, &markers[k->start], &k->node, 1))
            return false;
        linear = linear && k->start == i && k->end == i + 1;
        bool final = linear && i + 1 == g->count;
        deps[0] = k->node;
        deps[1] = markers[k->start];
        if (!add_stamp(g, &markers[k->end], final ? m->end : m->mark, k->end, deps, 2))
            return false;
        ends[i] = markers[k->end];
    }
    // Fan-out can leave earlier shadow ends independent of the last kernel.
    uint64_t join;
    return linear || add_stamp(g, &join, m->end, 64, ends, g->count);
}

static bool try_stamps(Graph *g, void *source, void **out, void **err, char *log, size_t len, bool *ineligible) {
    *ineligible = false;
    const char *mode = getenv("RUPTI_GRAPH_TIMING");
    if (!graph_budget || (mode && !strcmp(mode, "events")) || INVALID_POINTER(out))
        return false;
    static _Atomic(void *) alloc, map, release, unload, sync, push, pop;
    int (*pin)(void **, size_t, unsigned) = load_symbol(&alloc, "cuMemHostAlloc", DRIVER);
    if (!pin)
        return false;
    int (*gpu_ptr)(uint64_t *, void *, unsigned) =
        load_symbol(&map, "cuMemHostGetDevicePointer_v2", DRIVER);
    free_host = load_symbol(&release, "cuMemFreeHost", DRIVER);
    unload_module = load_symbol(&unload, "cuModuleUnload", DRIVER);
    sync_context = load_symbol(&sync, "cuCtxSynchronize", DRIVER);
    push_context = load_symbol(&push, "cuCtxPushCurrent_v2", DRIVER);
    pop_context = load_symbol(&pop, "cuCtxPopCurrent_v2", DRIVER);
    static _Atomic(void *) dev_alloc, dev_free, dev_copy, dev_zero;
    alloc_device = load_symbol(&dev_alloc, "cuMemAlloc_v2", DRIVER);
    free_device = load_symbol(&dev_free, "cuMemFree_v2", DRIVER);
    copy_stamps = load_symbol(&dev_copy, "cuMemcpyDtoH_v2", DRIVER);
    zero_device = load_symbol(&dev_zero, "cuMemsetD8_v2", DRIVER);
    void *ctx = current_context();
    if (!ctx || !gpu_ptr || !free_host || !unload_module || !sync_context || capturing(NULL))
        return false;
    prepare_clone(g, source, false);
    if (!g->clone) {
        // The fixed-size planner cannot clone large graphs. The dynamic
        // backend operates directly on the original graph in this case.
        *ineligible = true;
        return false;
    }
    Stamps *s = &stamps[g - graphs];
    g->ts = s;
    s->device = alloc_device && free_device && copy_stamps && zero_device;
    size_t host_bytes = s->device ? 64 * sizeof(uint64_t) : sizeof *s->host;
    bool planned = stamp_plan(&g->graph, (uintptr_t)g->clone, graph_budget) != 0;
    if (!planned) {
        *ineligible = true;
    }
    if (planned && s->device)
        s->raw = graph_map(64 * sizeof *s->raw);
    bool ok = planned && (!s->device || s->raw) && !pin((void **)&s->host, host_bytes, 2);
    if (ok) {
        memset(s->host, 0, host_bytes);
        if (s->device) {
            s->done = (_Atomic uint64_t *)s->host;
            ok = !gpu_ptr(&s->gpu_done, s->host, 0) &&
                 !alloc_device(&s->gpu, sizeof(DeviceStampBuffer)) &&
                 !zero_device(s->gpu, 0, sizeof(DeviceStampBuffer));
        } else {
            ok = !gpu_ptr(&s->gpu, s->host, 0);
        }
    }
    if (ok) {
        s->module = stamp_module(s, ctx);
        if (s->device)
            atomic_store_explicit(s->done, 0, memory_order_relaxed);
        else
            s->host->sequence = 0;
        ok = s->module && splice_stamps(g) &&
             !g->instantiate(out, g->clone, err, log, len);
    }
    g->free_clone(g->clone);
    g->clone = NULL;
    if (ok) {
        ++s->module->refs;
        return true;
    }
    if (s->device && s->gpu)
        free_device(s->gpu);
    if (s->host)
        free_host(s->host);
    if (s->raw)
        munmap(s->raw, 64 * sizeof *s->raw);
    memset(s, 0, sizeof *s);
    g->ts = NULL;
    g->count = 0;
    memset(g->graph.slots, 0, sizeof g->graph.slots);
    memset(g->graph.plan, 0, sizeof g->graph.plan);
    return false;
}

static void drain_stamps(Graph *g) {
    Stamps *s = g->ts;
    StampRing *q = &s->ring;
    uint64_t expected = q->submitted - q->pending + 1;
    size_t count = 0;
    while (count < q->pending) {
        size_t slot = (q->head + count) & 63;
        _Atomic uint64_t *done = s->device ? &s->done[slot] : &s->host->rows[slot].done;
        if (atomic_load_explicit(done, memory_order_acquire) != expected + count)
            break;
        ++count;
    }
    if (!count)
        return;
    uint64_t (*raw)[64] = s->raw;
    if (s->device) {
        size_t first = count < 64 - q->head ? count : 64 - q->head;
        uint64_t base = s->gpu + offsetof(DeviceStampBuffer, raw);
        bool pushed = false;
        int rc = 201;
        if (enter_module(s->module, &pushed)) {
            rc = copy_stamps(raw, base + q->head * sizeof raw[0], first * sizeof raw[0]);
            if (!rc && first < count)
                rc = copy_stamps(raw[first], base, (count - first) * sizeof raw[0]);
            leave_module(pushed);
        }
        if (rc) {
            count_drops(count);
            while (count--)
                stamp_shift(q, false);
            return;
        }
    }
    for (size_t j = 0; j < count; ++j) {
        const uint64_t *row = s->device ? raw[j] : s->host->rows[q->head].raw;
        Work *launch = &s->work[q->head];
        for (unsigned i = 0; launch->kind && i < g->count; ++i) {
            Work w = g->nodes[i];
            graph_work(&w, launch, launch->id, launch->stream);
            StampModule *m = s->module;
            stamp_decode(row, &g->graph.slots[i], m->offset, m->anchor, m->rate, &w);
        }
        stamp_shift(q, false);
    }
}

static int launch_stamps(Graph *g, Call *call, int (*real)(void *, void *), void *stream) {
    Stamps *s = g->ts;
    StampRing *q = &s->ring;
    int saved = errno;
    if (q->pending == 64)
        drain_stamps(g);
    errno = saved;
    int rc = real(g->exec, stream);
    if (!rc) {
        if (q->pending == 64)
            lost_graph();
        s->work[q->submitted & 63] = call->work;
        if (s->module->clock != clock_fn) {
            s->work[q->submitted & 63].kind = 0;
            lost_graph();
        }
        stamp_shift(q, true);
    }
    return rc;
}

// A live executable still references its stamp allocations after cuptiFinalize.
// Retire its calibration immediately, but keep the allocation until destroy.
static bool enter_module(StampModule *m, bool *pushed) {
    if (current_context() == m->ctx)
        return true;
    *pushed = push_context && pop_context && !push_context(m->ctx);
    return *pushed;
}

static void leave_module(bool pushed) {
    void *old;
    if (pushed)
        pop_context(&old);
}

static void retire_modules(void) {
    for (StampModule *m = modules; m < modules + 16; ++m) {
        if (!m->ctx)
            continue;
        m->retired = true;
        bool pushed = false;
        if (!m->refs && enter_module(m, &pushed)) {
            unload_module(m->module);
            *m = (StampModule){0};
            leave_module(pushed);
        }
    }
}

static void release_stamps(Graph *g, bool dead) {
    Stamps *s = g->ts;
    StampModule *m = s->module;
    bool pushed = false;
    bool current = !dead && enter_module(m, &pushed);
    if (current && s->ring.pending) {
        sync_context();
        drain_stamps(g);
    }
    count_drops(s->ring.pending);
    if (current && s->device)
        free_device(s->gpu);
    free_host(s->host);
    --m->refs;
    if (current && !m->refs && m->retired) {
        unload_module(m->module);
        *m = (StampModule){0};
    }
    leave_module(pushed);
    if (s->raw)
        munmap(s->raw, 64 * sizeof *s->raw);
    memset(s, 0, sizeof *s);
    g->ts = NULL;
}

static void context_gone(void *context, int ordinal) {
    if (!graph_budget || atomic_exchange(&graph_busy, true))
        return;
    for (StampModule *m = modules; m < modules + 16; ++m) {
        if (!m->ctx || (context ? m->ctx != context : m->ordinal != ordinal))
            continue;
        // A primary reset leaves non-primary contexts on the same device alive.
        if (!context && push_context && pop_context && !push_context(m->ctx)) {
            leave_module(true);
            m->retired = true;
            continue;
        }
        for (Graph *g = graphs; g < graphs + graph_limit; ++g) {
            if (g->ts && g->ts->module == m) {
                while (atomic_exchange(&graph_locks[g - graphs], true)) {}
                release_stamps(g, true);
                graph_free_storage(g);
                graph_unlock(g);
            }
        }
        *m = (StampModule){0};
    }
    while (graph_high && !graphs[graph_high - 1].exec)
        --graph_high;
    bool any = false;
    for (Graph *g = graphs; g < graphs + graph_limit; ++g)
        any |= g->exec != NULL;
    if (!any && atomic_exchange(&live_graphs, false))
        refresh();
    graph_busy = false;
}
