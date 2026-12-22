#define NVTX_LIBRARY "libnvToolsExt.so.1"
THREAD_LOCAL uint32_t depth, ranges[64], range_generation;
static atomic_uint marker_id;

static const char *marker_name(const char *text) {
    static char names[4096][128];
    static atomic_uint used;
    if (!text)
        return NULL;
    unsigned index = LOAD(used);
    while (index < 4096) {
        if (!atomic_compare_exchange_weak(&used, &index, index + 1))
            continue;
        size_t length = strnlen(text, sizeof names[index] - 1);
        memcpy(names[index], text, length);
        return names[index];
    }
    lost();
    return "<marker>";
}

static void marker(uint32_t id, const char *name, const char *text, uint64_t range,
                   const void *result) {
    if (!begin())
        return;
    int saved = errno;
    const void *info[] = {name, id == 7 ? (const void *)&range : id == 11 ? NULL : &text, result};
    report_callback(5, id, info);
    uint64_t mask = LOAD(kinds);
    if (LOAD(scoped))
        mask = scoped_mask(current_context(), mask);
    if (mask & ACTIVITY_BIT(12)) {
        if (range_generation != LOAD(generation)) {
            range_generation = LOAD(generation);
            depth = 0;
        }
        uint32_t key = (uint32_t)range;
        if (id == 1 || id == 8)
            key = atomic_fetch_add(&marker_id, 1) + 1;
        if (id == 8) {
            if (depth < 64)
                ranges[depth] = key;
            else
                key = 0;
            if (depth != UINT32_MAX)
                ++depth;
        }
        if (id == 11 && depth && --depth < 64)
            key = ranges[depth];
        if (key) {
            Work work = {.kind = 12,
                         .detail = id == 1 ? 1u
                                   : text  ? 2u
                                           : 4u,
                         .id = key,
                         .dynamic = LOAD(owner),
                         .stream = gettid(),
                         .name = marker_name(text)};
            uint64_t now = timestamp();
            emit_work(&work, now, now, 0);
        } else
            lost();
    }
    finish();
    errno = saved;
}

void nvtxMarkA(const char *message) {
    static _Atomic(void *) cache;
    void (*real)(const char *) = load_symbol(&cache, "nvtxMarkA", NVTX_LIBRARY);
    if (real)
        real(message);
    marker(1, "nvtxMarkA", message, 0, NULL);
}

int nvtxRangePushA(const char *message) {
    static _Atomic(void *) cache;
    int (*real)(const char *) = load_symbol(&cache, "nvtxRangePushA", NVTX_LIBRARY);
    int rc = real ? real(message) : (int)depth;
    marker(8, "nvtxRangePushA", message, 0, &rc);
    return rc;
}

int nvtxRangePop(void) {
    static _Atomic(void *) cache;
    int (*real)(void) = load_symbol(&cache, "nvtxRangePop", NVTX_LIBRARY);
    int rc = real ? real() : (int)depth - 1;
    marker(11, "nvtxRangePop", NULL, 0, &rc);
    return rc;
}

uint64_t nvtxRangeStartA(const char *message) {
    static _Atomic(void *) cache;
    uint64_t (*real)(const char *) = load_symbol(&cache, "nvtxRangeStartA", NVTX_LIBRARY);
    uint64_t key = real ? real(message) : atomic_fetch_add(&marker_id, 1) + 1;
    marker(4, "nvtxRangeStartA", message, key, &key);
    return key;
}

void nvtxRangeEnd(uint64_t range) {
    static _Atomic(void *) cache;
    void (*real)(uint64_t) = load_symbol(&cache, "nvtxRangeEnd", NVTX_LIBRARY);
    if (real)
        real(range);
    marker(7, "nvtxRangeEnd", NULL, range, NULL);
}
