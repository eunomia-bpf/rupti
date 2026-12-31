// Exercise the actual driver callbacks and both timestamp paths without a GPU.
#include "cupti_test.h"
#include <stdio.h>
#include <time.h>
#include <sys/wait.h>
#include <unistd.h>
#include <pthread.h>

typedef struct {
    Handle fn;
    Dim grid, block;
    U shared;
    Handle *args, *extra;
} Params;

#define ROOT 50001
#define CHILD 50002
#define LEAF 50003
#define NODE(i) ((Q)0x20000 + (i))
#define EXEC 9900
#define MEMORY 8
typedef struct {
    Q src[4];
    U from;
    Q src_fields[6];
    Q dst[4];
    U to;
    Q dst_fields[6];
    Q width, height, depth;
} Copy;
typedef struct {
    Q dst, pitch;
    U value, size;
    Q width, height;
} Fill;
_Static_assert(sizeof(Copy) == 200 && sizeof(Fill) == 40, "graph memory parameters");

#ifdef ETBL_DRIVER
int cuEventCreate(Handle *event, U flags) {
    static Q serial;
    assert(!flags);
    *event = (Handle)++serial;
    return 0;
}
int cuEventRecord(Handle event, Handle stream) { return !event || !stream; }
int cuEventQuery(Handle event) { return !event; }
int cuEventDestroy_v2(Handle event) { return !event; }
int cuEventElapsedTime(float *ms, Handle start, Handle end) {
    *ms = 0.125f;
    return !start || !end;
}
static Q captured, capture_graph;
static Q *gpu, *done;
static Q *gpu_ring[1024], *done_ring[1024];
static U slots_ring[1024], ring_count;
static U slots, added, wide, allocations;
void capture(Q graph, Q node) {
    capture_graph = graph;
    captured = node;
}
int cuStreamGetCaptureInfo_v2(Handle stream, int *status, Q *id, Handle *graph, const Q **deps,
                              size_t *count) {
    assert(stream);
    *status = 1;
    *id = 41;
    *graph = (Handle)capture_graph;
    *deps = &captured;
    *count = 1;
    return 0;
}
static int memory_nodes;
int cuGraphMemcpyNodeGetParams(Handle node, Copy *out) {
    assert(!((Q)node & 1));
    *out = (Copy){.from = 1, .to = 2, .width = 8, .height = 2, .depth = 2};
    return 0;
}
int cuGraphMemsetNodeGetParams(Handle node, Fill *out) {
    assert((Q)node & 1);
    *out = (Fill){.value = 3, .size = 4, .width = 5, .height = 2};
    return 0;
}
int cuGraphGetNodes(Handle graph, Handle *out, size_t *count) {
    memory_nodes = (Q)graph == MEMORY;
    size_t n = (Q)graph < ROOT ? (Q)graph : 1;
    if (out) {
        assert(*count == n);
        for (size_t i = 0; i < n; ++i)
            out[i] = (Handle)((Q)graph == ROOT    ? CHILD
                              : (Q)graph == CHILD ? LEAF
                                                  : NODE(n - 1 - i));
    }
    *count = n;
    return 0;
}
int cuGraphNodeGetType(Handle node, int *type) {
    *type = memory_nodes ? 1 + ((Q)node & 1) : (Q)node == CHILD ? 4 : 0;
    return 0;
}
int cuGraphChildGraphNodeGetGraph(Handle node, Handle *sub) {
    assert((Q)node == CHILD);
    *sub = (Handle)CHILD;
    return 0;
}
int cuGraphKernelNodeGetParams(Handle node, Params *out) {
    assert(node);
    *out = (Params){FUNC, {7, 2, 3}, {32, 4, 2}, 11, NULL, NULL};
    return 0;
}
int cuGraphGetEdges(Handle graph, Handle *a, Handle *b, size_t *count) {
    Q n = (Q)graph;
    size_t e = n == ROOT ? 0 : 2 * (n - 2);
    if (a) {
        assert(*count == e);
        for (Q i = 1; i + 1 < n; ++i) {
            a[2 * i - 2] = (Handle)NODE(0);
            b[2 * i - 2] = a[2 * i - 1] = (Handle)NODE(i);
            b[2 * i - 1] = (Handle)NODE(n - 1);
        }
        if (n == 513)
            b[1] = (Handle)NODE(0); // cycle
    }
    *count = e;
    return 0;
}
int cuModuleLoadData(Handle *out, const char *ptx) {
    assert(strstr(ptx, "rupti_dyn_begin") && strstr(ptx, "%globaltimer"));
    *out = (Handle)201;
    return 0;
}
int cuModuleGetFunction(Handle *out, Handle mod, const char *name) {
    assert(mod);
    *out = (Handle)(uintptr_t)(strstr(name, "_end") ? 3 : strstr(name, "_mark") ? 2 : 1);
    return 0;
}
int cuModuleUnload(Handle mod) { return !mod; }
int cuCtxSynchronize(void) { return 0; }
int cuStreamSynchronize(Handle stream) { return !!stream; }
int cuLaunchKernel(Handle f, U x, U y, U z, U a, U b, U c, U s, Handle st, Handle *args,
                   Handle *extra) {
    assert(f && x && y && z && a && b && c && !s && !st && args && !extra);
    return 0;
}
int cuMemAlloc_v2(Q *ptr, size_t n) {
    *ptr = (Q)calloc(1, n);
    ++allocations;
    return !*ptr;
}
int cuMemFree_v2(Q ptr) {
    assert(allocations);
    --allocations;
    free((void *)ptr);
    return 0;
}
static U refused, refuse;
U refuse_copies(U on) {
    U count = refused;
    refused = 0;
    refuse = on;
    return count;
}
int cuMemcpyDtoH_v2(void *dst, Q src, size_t n) {
    if (refuse) {
        ++refused;
        return 1;
    }
    memcpy(dst, (void *)src, n);
    return 0;
}
int cuMemsetD8_v2(Q dst, unsigned char v, size_t n) {
    memset((void *)dst, v, n);
    return 0;
}
int cuGraphAddKernelNode(Handle *out, Handle graph, Handle *deps, size_t n, const Params *kp) {
    assert(graph && kp && (!n || deps));
    if ((Q)kp->fn == 2 && n > wide)
        wide = n;
    *out = (Handle)(uintptr_t)(80000 + ++added);
    gpu = *(Q **)kp->args[0];
    slots = *(U *)kp->args[1];
    assert(*(U *)kp->args[2] <= slots);
    if ((Q)kp->fn == 3) {
        done = *(Q **)kp->args[3];
        if (ring_count < 1024) {
            gpu_ring[ring_count] = gpu;
            done_ring[ring_count] = done;
            slots_ring[ring_count] = slots;
            ++ring_count;
        }
    }
    return 0;
}
int cuGraphAddDependencies(Handle graph, const Handle *a, const Handle *b, size_t n) {
    assert(graph && n == 1 && *a && *b && *a != *b);
    return 0;
}
int cuGraphDestroyNode(Handle n) {
    assert((Q)n == 80000 + added);
    --added;
    return 0;
}
static void publish_buf(Q *g, Q *d, U s, U n) {
    assert(!added && s == n + (n == 1 ? 1 : 2) && d && g);
    struct timespec t;
    assert(!clock_gettime(CLOCK_MONOTONIC, &t));
    Q q = (*g)++, bank = q % 256;
    Q *row = g + 1 + s * bank;
    Q base = (Q)t.tv_sec * 1000000000 + t.tv_nsec;
    row[0] = base;
    for (U i = 0; i < n; ++i)
        row[n - i] = base + 100 * (i + 1);
    if (n > 1)
        row[n + 1] = base + 100 * n - 10;
    d[bank] = q + 1;
}
void publish(U n) {
    if (n > 1)
        assert(wide == n - 2);
    publish_buf(gpu, done, slots, n);
}
void publish_at(U idx, U n) {
    assert(idx < ring_count);
    publish_buf(gpu_ring[idx], done_ring[idx], slots_ring[idx], n);
}
void reset_ring(void) { ring_count = 0; }
void check_released(void) {
    assert(!added && !allocations);
    wide = 0;
    ring_count = 0;
}
#else
void fire(U, U, const void *);
void capture(Q, Q);
void publish(U);
void publish_at(U, U);
void reset_ring(void);
U refuse_copies(U);
void check_released(void);
U pinned_rows(void);
static U records, changed, dynamic, expected_n;
static U launch_id, api_records, expected_stream, seen[512];
static void request(uint8_t **p, size_t *size, size_t *limit) {
    *size = 2 << 20;
    *p = malloc(*size);
    assert(*p);
    *limit = 0;
}
static U word(const void *p, U off) {
    U v;
    memcpy(&v, (const char *)p + off, 4);
    return v;
}
static U sid(Q h) {
    U id = 0;
    assert(!cuptiGetStreamId(NULL, (Handle)(uintptr_t)h, &id));
    return id;
}
static U gid(Q h) {
    U id = 0;
    assert(!cuptiGetGraphId((Handle)(uintptr_t)h, &id));
    return id;
}
static void complete(Handle ctx, U st, uint8_t *buf, size_t cap, size_t used) {
    assert(!ctx && !st && used <= cap);
    for (void *p = NULL; !cuptiActivityGetNextRecord(buf, used, &p);) {
        if (launch_id && word(p, 0) != 10) {
            assert(word(p, 0) == (launch_id >= 514 ? 4 : 5) && word(p, 4) == launch_id);
            ++api_records;
            continue;
        }
        if (expected_n == MEMORY) {
            U kind = word(p, 0);
            U i = records % MEMORY;
            U index = i == 0 || i == MEMORY - 1 ? i : MEMORY - 1 - i;
            U new_row = records >= MEMORY;
            assert(kind == 1 + (index & 1));
            assert(word(p, 40) == sid(9));
            if (kind == 1) {
                assert(word(p, 8) == (new_row && !index ? 160 : 32));
            } else {
                U updated = new_row && index == MEMORY - 1;
                assert(word(p, 4) == (updated ? 5 : 3));
                assert(word(p, 8) == (updated ? 88 : 40));
            }
            ++records;
            continue;
        }
        U id = word(p, 144), graph = word(p, 156);
        U i = expected_n ? records % expected_n : 0;
        assert(word(p, 0) == 10 && word(p, 16) && word(p, 24));
        if (!expected_n) {
            assert(!id && graph == gid(EXEC) && word(p, 48) == expected_stream);
            ++records;
            continue;
        }
        if (expected_n == 1) {
            assert(id == LEAF && graph == gid(CHILD) && word(p, 48) == sid(27));
        } else {
            assert(graph == gid(expected_n) && id >= NODE(0) && id < NODE(expected_n));
            if (expected_stream) {
                assert(word(p, 48) == expected_stream && id < NODE(512));
                assert(!seen[id - NODE(0)]++);
            } else {
                if (!i)
                    assert(id == NODE(0));
                if (i == expected_n - 1)
                    assert(id == NODE(i));
            }
            assert(word(p, 48) == sid(21 + (id & 1)));
        }
        const char *name;
        memcpy(&name, (char *)p + 104, 8);
        U updated = changed && (expected_n == 1 || id == NODE(0));
        assert(!strcmp(name, updated ? "updated" : "graph_kernel"));
        assert(word(p, 52) == (updated ? 13 : 7));
        assert(word(p, 80) == (updated ? 17 : 11));
        ++records;
    }
    free(buf);
}
static void api(U id, U exit, const void *args, int rc) {
    Q data[15] = {
        [0] = sizeof data, [5] = (Q)&rc, [7] = (Q)args, [8] = 8, [10] = id | ((Q)exit << 32)};
    fire(id == 311 || id == 312 || id == 326 ? 7 : 6, id, data);
}
static void call(U id, const void *p) {
    api(id, 0, p, 0);
    api(id, 1, p, 0);
}
static void qmd(U ver, U updated) {
    U d[64];
    memset(d, 0, sizeof d);
    U legacy = ver == 3 || (ver & 255) == 2;
    U g = legacy ? 12 : ver == 5 ? 39 : 32, b = legacy ? 18 : ver == 5 ? 34 : 36;
    U prog = legacy ? 48 : ver == 5 ? 32 : 38, rel = legacy ? (ver == 3 ? 28 : 26) : 24;
    d[legacy ? 32 : ver == 5 ? 42 : 48] = 0x1000;
    d[g] = updated ? 13 : 7;
    d[g + 1] = 2;
    d[g + 2] = 3;
    d[b] = legacy ? 32 << 16 : 4 << 16 | 32;
    d[b + 1] = legacy ? 2 << 16 | 4 : 2;
    d[prog + 1] = 0xfe000000;
    Handle pb = STREAM;
    Q event[] = {0, 8, 9, updated ? 44 : (Q)FUNC, (Q)d, 1, 0x1010000 | ver, (Q)&pb, 9};
    fire(11, 3, event);
    assert(d[prog] == (ver == 5 ? 0x1000 : 0x10000) && d[prog + 1] == 0xfe000000);
    assert((d[rel] & 31) == 16 && (d[rel + 1] & 255) == 0x21);
    if (ver == 3)
        assert(d[rel + 1] & 0x800000);
    else if (legacy)
        assert(d[4] & 0x800);
    else
        assert(d[ver == 5 ? 9 : 10] & 0x10000);
}
static void whole_case(U outer, U nested, Q stream, U api_on) {
    Handle ctx = (Handle)8;
    U def;
    Q args[] = {EXEC, stream};
    launch_id = outer;
    expected_stream = sid(stream ? stream : 2);
    assert(!cuptiGetStreamId(ctx, NULL, &def) && def && def != expected_stream);
    api_records = records = 0;
    api(outer, 0, args, 0);
    if (nested)
        call(nested, args);
    api(outer, 1, args, 0);
    assert(!cuptiActivityFlush(ctx, def, 0) && !api_records && !records);
    assert(!cuptiActivityFlush(ctx, expected_stream, 0));
    assert(api_records == api_on && records == 1);
    assert(!cuptiActivityFlushAll(1) && api_records == api_on && records == 1);
}

static void whole_scope(void) {
    const struct { U outer, nested; } cases[] = {
        {514, 0}, {515, 0}, {311, 0}, {312, 0}, {311, 514}, {312, 515}};
    // Exercise both nested dispatch paths, with and without API activity.
    for (U api_on = 0; api_on <= 1; ++api_on) {
        for (U i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
            U outer = cases[i].outer;
            if (api_on) {
                if (outer >= 514)
                    assert(!cuptiActivityEnableDriverApi(outer, 1));
                else
                    assert(!cuptiActivityEnableRuntimeApi(outer, 1));
            }
            whole_case(outer, cases[i].nested, 9, api_on);
            if (outer == 515 || outer == 312)
                whole_case(outer, cases[i].nested, 0, api_on);
        }
    }
}
static void launch_dynamic(U n) {
    Q args[] = {EXEC, 9};
    api(514, 0, args, 0);
    publish(n);
    api(514, 1, args, 0);
}
static void wrap_scope(void) {
    Handle ctx = (Handle)8;
    launch_dynamic(1);
    assert(!cuptiActivityFlush(ctx, sid(27), 0) && records == 1);
    for (U i = 1; i < 63; ++i)
        launch_dynamic(1);
    assert(!cuptiActivityFlushAll(0) && records == 63);
    launch_dynamic(1);
    launch_dynamic(1);
    assert(!cuptiActivityFlush(ctx, sid(27), 0) && records == 65);
    assert(!refuse_copies(1));
    assert(!cuptiActivityFlushAll(1) && records == 65);
    size_t drops;
    assert(!cuptiActivityGetNumDroppedRecords(NULL, 0, &drops) && !drops);
    // >128 back-to-back replays (160) without flushing or drops.
    assert(!refuse_copies(0));
    for (U i = 0; i < 160; ++i)
        launch_dynamic(1);
    assert(!cuptiActivityFlushAll(0) && records == 225);
    // All 256 banks must be reusable without an early drain on launch 256.
    assert(!refuse_copies(1));
    for (U i = 0; i < 256; ++i)
        launch_dynamic(1);
    assert(!refuse_copies(0));
    assert(!cuptiActivityFlushAll(0) && records == 481);
    assert(!cuptiActivityGetNumDroppedRecords(NULL, 0, &drops) && !drops);
    records = 0;
}
static void retry_scope(void) {
    Handle ctx = (Handle)8;
    size_t drops;
    memset(seen, 0, sizeof seen);
    launch_dynamic(512);
    expected_stream = sid(22);
    assert(!refuse_copies(1));
    assert(!cuptiActivityFlush(ctx, expected_stream, 0) && !records);
    assert(refuse_copies(0) == 1);
    assert(!cuptiActivityGetNumDroppedRecords(NULL, 0, &drops) && !drops);
    expected_stream = sid(21);
    assert(!cuptiActivityFlush(ctx, expected_stream, 0) && records == 256);
    expected_stream = sid(22);
    assert(!cuptiActivityFlush(ctx, expected_stream, 0) && records == 512);
    assert(!cuptiActivityFlushAll(1) && records == 512);
    assert(!cuptiActivityGetNumDroppedRecords(NULL, 0, &drops) && !drops);
    expected_stream = records = 0;
}
static void mixed_scope(void) {
    Handle ctx = (Handle)8;
    launch_dynamic(512);
    expected_stream = sid(22);
    assert(!refuse_copies(1));
    assert(!cuptiActivityFlush((Handle)16, expected_stream, 0) && !records);
    assert(!cuptiActivityFlush(ctx, sid(9), 0) && !records);
    assert(!refuse_copies(0));
    assert(!cuptiActivityFlush(ctx, expected_stream, 0) && records == 256);
    assert(!refuse_copies(1));
    assert(!cuptiActivityFlush(ctx, expected_stream, 0) && records == 256);
    // The retained even nodes must still use the launch-time parameters.
    Params kp = {(Handle)44, {13, 2, 3}, {32, 4, 2}, 17, NULL, NULL};
    Q update[] = {EXEC, NODE(0), (Q)&kp, 0};
    call(538, update);
    expected_stream = sid(21);
    assert(!cuptiActivityFlush(ctx, expected_stream, 0) && records == 512);
    assert(!cuptiActivityFlushAll(1) && records == 512);
    assert(!refuse_copies(0));
    kp = (Params){FUNC, {7, 2, 3}, {32, 4, 2}, 11, NULL, NULL};
    call(538, update);
    expected_stream = records = 0;
}
static void replay(U n, U ver) {
    Q args[] = {EXEC, 9};
    api(514, 0, args, 0);
    if (dynamic)
        publish(n);
    else
        for (U i = 0; i < n; ++i)
            qmd(ver, changed && !i);
    api(514, 1, args, 0);
    U before = records;
    assert(!cuptiActivityFlushAll(1) && records == before + n);
}
static void exercise(U n, U ver) {
    expected_n = n;
    changed = records = 0;
    Q graph = n == 1 ? ROOT : n;
    Q begin[] = {21, 0}, end[] = {21, (Q)&graph};
    call(539, begin);
    Q event[] = {77, 21}, wait[] = {22, 77};
    call(119, event);
    call(295, wait);
    for (U i = 0; i < n; ++i) {
        capture(n == 1 ? CHILD : graph, n == 1 ? LEAF : NODE(i));
        Q args[8] = {[5] = n == 1 ? 27 : 21 + (i & 1)};
        call(307, args);
    }
    event[1] = 22;
    wait[0] = 21;
    call(119, event);
    call(295, wait);
    call(497, end);
    Q exec = EXEC, inst[] = {(Q)&exec, graph};
    call(513, inst);
    if (dynamic && n == 1)
        wrap_scope();
    if (dynamic && n == 512) {
        mixed_scope();
        retry_scope();
    }
    replay(n, ver);
    Params kp = {(Handle)44, {13, 2, 3}, {32, 4, 2}, 17, NULL, NULL};
    Q update[] = {exec, n == 1 ? LEAF : NODE(0), (Q)&kp, 0};
    api(538, 0, update, 0);
    api(538, 1, update, 1);
    replay(n, ver);
    call(538, update);
    call(692, update);
    changed = 1;
    replay(n, ver);
    if (n == 1) {
        // Standalone runtime graph kernel update (domain 7, cbid 326 -> 538)
        Params rkp = {FUNC, {7, 2, 3}, {32, 4, 2}, 11, NULL, NULL};
        Q rt_upd[] = {exec, LEAF, (Q)&rkp};
        api(326, 0, rt_upd, 0);
        api(326, 1, rt_upd, 0);
        changed = 0;
        replay(n, ver);
        Q child[] = {exec, CHILD, CHILD};
        call(586, child);
        changed = 0;
        replay(n, ver);
        struct {
            U tag[4];
            Params params;
        } generic = {{0}, kp};
        update[2] = (Q)&generic;
        call(714, update);
        changed = 1;
        replay(n, ver);
    }
    int result = 0;
    Q full[] = {exec, graph, 0, (Q)&result};
    if (!dynamic) {
        result = 1;
        call(561, full);
        replay(n, ver);
        result = 0;
    }
    call(561, full);
    changed = 0;
    replay(n, ver);
    full[2] = (Q)&result;
    call(696, full);
    replay(n, ver);
    api(516, 0, &exec, 0);
    api(516, 1, &exec, 1);
    replay(n, ver);
    call(516, &exec);
    call(517, &graph);
    check_released();
    assert(!pinned_rows());
}
static void memory_updates(void) {
    expected_n = MEMORY;
    records = 0;
    assert(!cuptiActivityEnable(1) && !cuptiActivityEnable(2));
    Q exec = EXEC, inst[] = {(Q)&exec, MEMORY}, launch[] = {exec, 9};
    call(513, inst);
    api(514, 0, launch, 0);
    publish(MEMORY);
    api(514, 1, launch, 0);
    Copy copy = {.from = 1, .to = 2, .width = 40, .height = 2, .depth = 2};
    Fill fill = {.value = 5, .size = 4, .width = 11, .height = 2};
    Q a[] = {exec, NODE(0), (Q)&copy, 8}, b[] = {exec, NODE(MEMORY - 1), (Q)&fill, 8};
    call(562, a);
    call(563, b);
    api(514, 0, launch, 0);
    publish(MEMORY);
    api(514, 1, launch, 0);
    assert(!cuptiActivityFlushAll(1) && records == 2 * MEMORY);
    call(516, &exec);
    check_released();
    assert(!pinned_rows());
}
static pthread_barrier_t overlap;
static void *submit(void *exec) {
    Q launch[] = {(Q)exec, 9};
    api(514, 0, launch, 0);
    pthread_barrier_wait(&overlap);
    qmd(5, 0);
    api(514, 1, launch, 0);
    return NULL;
}
static void parallel_replay(void) {
    expected_n = 1;
    changed = records = 0;
    Q a = EXEC, b = EXEC + 1, inst[] = {(Q)&a, ROOT};
    call(513, inst);
    inst[0] = (Q)&b;
    call(513, inst);
    pthread_t t;
    assert(!pthread_barrier_init(&overlap, NULL, 2));
    assert(!pthread_create(&t, NULL, submit, (Handle)b));
    submit((Handle)a);
    assert(!pthread_join(t, NULL));
    pthread_barrier_destroy(&overlap);
    assert(!cuptiActivityFlushAll(1) && records == 2);
    call(516, &a);
    call(516, &b);
}
static void live_exec_scale(U ver) {
    // Issue #85: >512 simultaneous live CUgraphExec handles (600 across 10 chunks) with 0 drops.
    const U LIVE = 600;
    expected_n = 1;
    changed = records = 0;
    reset_ring();
    for (U i = 0; i < LIVE; ++i) {
        Q exec = EXEC + 1000 + i;
        Q inst[] = {(Q)&exec, ROOT};
        call(513, inst);
    }
    for (U i = 0; i < LIVE; ++i) {
        Q exec = EXEC + 1000 + i;
        Q args[] = {exec, 9};
        api(514, 0, args, 0);
        if (dynamic)
            publish_at(i, 1);
        else
            qmd(ver, 0);
        api(514, 1, args, 0);
    }
    assert(!cuptiActivityFlushAll(1) && records == LIVE);
    size_t drops = 1;
    assert(!cuptiActivityGetNumDroppedRecords(NULL, 0, &drops) && !drops);
    for (U i = 0; i < LIVE; ++i) {
        Q exec = EXEC + 1000 + i;
        call(516, &exec);
    }
    check_released();
    assert(!pinned_rows());
}
static void concurrent_capture_cached(void) {
    // Issue #85: with the PTX module already cached, instantiating a graph while another
    // stream is capturing must preserve per-node PTX attribution (no whole-graph fallback).
    expected_n = 1;
    changed = records = 0;
    reset_ring();
    Q warm = EXEC + 2000, inst_w[] = {(Q)&warm, ROOT};
    call(513, inst_w);
    // Begin capture on stream 19 (unrelated stream) before instantiating a second graph.
    Q cap_begin[] = {19, 0}, cap_graph = 77777, cap_end[] = {19, (Q)&cap_graph};
    call(539, cap_begin);
    Q live = EXEC + 2001, inst_l[] = {(Q)&live, ROOT};
    call(513, inst_l);
    call(497, cap_end);
    Q args[] = {live, 9};
    api(514, 0, args, 0);
    publish_at(1, 1);
    api(514, 1, args, 0);
    assert(!cuptiActivityFlushAll(1) && records == 1);
    call(516, &live);
    call(516, &warm);
    check_released();
    assert(!pinned_rows());
}
int main(int argc, char **argv) {
    assert(argc == 2 || (argc == 3 && !strcmp(argv[2], "high")));
    if (argc == 3)
        assert(!setenv("RUPTI_TEST_HIGH_VA", "1", 1));
    U sm = atoi(argv[1]);
    dynamic = sm == 61 || sm > 129 || argc == 3;
    assert(!cuptiActivityRegisterCallbacks(request, complete));
    assert(!cuptiActivityEnable(10));
    if (getenv("RUPTI_GRAPH_TIMING") && !strcmp(getenv("RUPTI_GRAPH_TIMING"), "whole")) {
        whole_scope();
        assert(!cuptiFinalize());
        return 0;
    }
    U ver = sm < 75 ? 514 : sm == 75 ? 2 : sm < 90 ? 3 : sm == 90 ? 4 : sm < 120 ? 260 : 5;
    exercise(1, ver);
    if (sm == 120)
        parallel_replay();
    if (sm == 75) {
        exercise(1, 770);
        exercise(1, 3);
    }
    if (sm == 120 || dynamic) {
        exercise(512, ver);
        exercise(1024, ver);
    }
    if (sm == 61 || sm == 120) {
        exercise(4096, ver);
        exercise(5000, ver);
        live_exec_scale(ver);
    }
    if (sm == 61) {
        concurrent_capture_cached();
        memory_updates();
        Q exec = EXEC, inst[] = {(Q)&exec, 513};
        call(513, inst);
        assert(!pinned_rows());
        call(516, &exec);
    }
    pid_t child = fork();
    assert(child >= 0);
    if (!child) {
        Q launch[] = {EXEC, 9};
        call(514, launch);
        _exit(cuptiActivityFlushAll(1) == 12 ? 0 : 1);
    }
    int status;
    assert(waitpid(child, &status, 0) == child && status == 0);
    size_t drops;
    assert(!cuptiActivityGetNumDroppedRecords(NULL, 0, &drops) && !drops);
    assert(!cuptiFinalize());
    printf("Graph replay sm_%u %s passed\n", sm, dynamic ? "dynamic PTX" : "QMD");
}
#endif
