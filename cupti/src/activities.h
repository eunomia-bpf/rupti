typedef struct {
    void *context, *stream, *descriptor;
} ResourceInfo;
typedef struct {
    void *graph, *original, *node, *source;
    int type;
    void *dependency, *exec;
} GraphInfo;

static void resource(uint32_t id, void *ctx, void *stream) {
    ResourceInfo info = {ctx, stream, NULL};
    report_callback(3, id, &info);
}

static void graph_notice(uint32_t id, GraphInfo info) {
    report_callback(3, id, &info);
}

static void dependencies(void *graph, void *const *from, void *const *to, size_t n) {
    if (!LOAD(domains[0]) || !from || !to)
        return;
    for (size_t i = 0; i < n; i++) {
        graph_notice(15, (GraphInfo){.graph = graph, .node = to[i], .dependency = from[i]});
    }
}

static void created_node(void *graph, void *node, void *const *deps, size_t count) {
    if (!LOAD(domains[0]))
        return;
    GraphInfo info = {.graph = graph, .node = node, .type = -1};
    node_type((uintptr_t)node, &info.type);
    graph_notice(13, info);
    for (size_t i = 0; deps && i < count; ++i) {
        info.dependency = deps[i];
        graph_notice(15, info);
    }
}

static void cloned(void *graph, void *original) {
    if (!LOAD(domains[0]))
        return;
    GraphInfo info = {.graph = graph, .original = original};
    graph_notice(11, info);
    static _Atomic(void *) cache;
    int (*find)(void **, void *, void *) = load_symbol(&cache, "cuGraphNodeFindInClone", DRIVER);
    size_t n = 0;
    if (!find || nodes((uintptr_t)original, NULL, &n) || n > 65536) {
        lost_pool();
        return;
    }
    if (!n) return;
    size_t capacity = n;
    size_t bytes = n * sizeof(uint64_t);
    uint64_t *source = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (source == MAP_FAILED || nodes((uintptr_t)original, source, &n) || n > capacity) {
        if (source != MAP_FAILED) munmap(source, bytes);
        lost_pool();
        return;
    }
    for (size_t i = 0; i < n; ++i) {
        info.source = (void *)source[i];
        if (find(&info.node, info.source, graph)) {
            lost_pool();
            continue;
        }
        info.type = -1;
        node_type(source[i], &info.type);
        graph_notice(20, info);
    }
    munmap(source, bytes);
}

static void stream_event(Call *call, void *stream, uint32_t flags, int priority, bool create) {
    if (create) {
        if ((uintptr_t)stream > 2) {
            int eff_prio = priority;
            if (priority != 0 && !in_fork_child()) {
                static _Atomic(void *) prio_fn;
                int (*get_prio)(void *, int *) = load_symbol(&prio_fn, "cuStreamGetPriority", DRIVER);
                int clamped = 0;
                if (get_prio) {
                    bool prev = etbl_set_in_alloc(true);
                    if (!get_prio(stream, &clamped)) eff_prio = clamped;
                    etbl_set_in_alloc(prev);
                }
            }
            remember_stream_prio(uid(stream), eff_prio);
        }
        resource(3, call->context, stream);
    }
    if (!(call->mask & ACTIVITY_BIT(37)))
        return;
    Work work = {.kind = 37,
                 .id = call->api.id,
                 .context = call->work.context,
                 .stream = uid(stream),
                 .dynamic = (uint32_t)priority,
                 .detail = create ? (flags & 1 ? 2u : 1u) : 0};
    emit_work(&work, 0, 0, 0);
}

static void flush_overhead(uint64_t start) {
    Work work = {.kind = 17, .dynamic = LOAD(owner), .stream = gettid()};
    emit_work(&work, start, timestamp(), 0);
}

typedef struct {
    atomic_bool busy;
    uint64_t address, bytes, start;
    uint32_t kind, context;
} Allocation;
enum { ALLOC_CAP = 65536 };
static Allocation allocations[ALLOC_CAP];

static void reset_allocations(void) {
    for (size_t i = 0; i < ALLOC_CAP; ++i)
        allocations[i].address = allocations[i].kind = 0;
}

static void allocation_event(Call *call, uint64_t address, size_t bytes, uint32_t kind,
                             bool alloc, bool async, void *stream) {
    if (!address || !(call->mask & (ACTIVITY_BIT(45) | ACTIVITY_BIT(49))))
        return;
    uint64_t stamp = timestamp(), start = 0;
    uint32_t context = call->work.context;
    size_t hash = handle_hash(address);
    bool tracked = false;
    for (size_t step = 0; step < ALLOC_CAP; ++step) {
        Allocation *entry = &allocations[(hash + step) % ALLOC_CAP];
        while (atomic_exchange_explicit(&entry->busy, true, memory_order_acquire))
            sched_yield();
        bool unused = !entry->address && !entry->kind;
        if (alloc && !entry->address) {
            entry->address = address;
            entry->bytes = bytes;
            entry->start = stamp;
            entry->kind = kind;
            entry->context = context;
            tracked = true;
        } else if (!alloc && entry->address == address &&
                   (kind == 2 ? entry->kind == 2 : entry->context == context)) {
            bytes = entry->bytes;
            kind = entry->kind;
            start = entry->start;
            entry->address = 0;
            tracked = true;
        }
        entry->busy = false;
        if (tracked || unused)
            break;
    }
    if (!tracked && alloc)
        lost_pool();
    Work work = {.kind = 49,
                 .event = alloc ? 1u : 2u,
                 .id = call->api.id,
                 .context = context,
                 .device = call->work.device,
                 .dynamic = pid,
                 .detail = kind,
                 .node = address,
                 .bytes = bytes,
                 .stream = async ? uid(stream) : UINT32_MAX,
                 .sequence = async};
    if (call->mask & ACTIVITY_BIT(49))
        emit_work(&work, stamp, stamp, 0);
    if ((call->mask & ACTIVITY_BIT(45)) && (!tracked || !alloc)) {
        work.kind = 45;
        emit_work(&work, alloc ? stamp : start, alloc ? 0 : stamp, 0);
    }
}

static void memory_event(Call *call, uint64_t address, size_t bytes, uint32_t kind, bool alloc) {
    allocation_event(call, address, bytes, kind, alloc, false, NULL);
}

static void async_memory(Call *call, uint64_t address, size_t bytes, bool alloc, void *stream) {
    if (!stream && call->site && call->site->ptsz) stream = (void *)2;
    allocation_event(call, address, bytes, 3, alloc, true, stream);
}

static Operation peer_copy(size_t bytes, void *stream, uint32_t src, uint32_t dst, void *source,
                           void *target, bool async) {
    Operation op = copy_op(10, bytes, stream);
    op.work.kind = 22;
    if (!async)
        op.work.detail &= 0xffffff;
    op.work.grid.x = src;
    op.work.grid.y = uid(source);
    op.work.block.x = dst;
    op.work.block.y = uid(target);
    return op;
}

static void exec_destroy_notice(void *exec) {
    graph_notice(19, (GraphInfo){.exec = exec});
}
