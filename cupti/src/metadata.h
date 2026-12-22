// Public identifiers use the same representation as the activity encoder.
int cuptiGetDeviceId(void *context, uint32_t *out) {
    if (in_fork_child() || INVALID_POINTER(out))
        return 1;
    void *current = current_context();
    if (!current || !cached_ctx || (context && context != current))
        return 3;
    *out = device;
    return 0;
}

int cuptiGetStreamIdEx(void *context, void *stream, uint8_t thread_default, uint32_t *out) {
    (void)context;
    if (in_fork_child() || INVALID_POINTER(out) || thread_default > 1)
        return 1;
    *out = stream == (void *)2 || (!stream && thread_default) ? (uint32_t)gettid() : uid(stream);
    return 0;
}

int cuptiGetStreamId(void *context, void *stream, uint32_t *out) {
    return cuptiGetStreamIdEx(context, stream, 0, out);
}

int cuptiGetGraphId(void *graph, uint32_t *out) {
    if (in_fork_child() || !graph || INVALID_POINTER(out))
        return 1;
    uint32_t id = uid(graph);
    *out = id ? id : 1;
    return 0;
}

int cuptiGetGraphExecId(void *exec, uint32_t *out) {
    return cuptiGetGraphId(exec, out);
}

int cuptiGetGraphNodeId(void *node, uint64_t *out) {
    if (in_fork_child() || !node || INVALID_POINTER(out))
        return 1;
    *out = (uintptr_t)node;
    return 0;
}

int cuptiGetTimestamp(uint64_t *out) {
    if (in_fork_child() || INVALID_POINTER(out))
        return 1;
    *out = timestamp();
    return 0;
}

typedef struct {
    size_t size;
    void *reserved;
    size_t index;
    const char *name;
} ChipParams;

int cuptiDeviceGetChipName(ChipParams *params) {
    static _Atomic(void *) attribute;
    static struct {
        atomic_uint state;
        char name[16];
    } chips[256];
    if (in_fork_child() || INVALID_POINTER(params) || params->size < sizeof *params ||
        params->reserved || params->index >= 256)
        return 1;
    size_t index = params->index;
    if (chips[index].state != 2) {
        int (*get)(int *, int, int) = load_symbol(&attribute, "cuDeviceGetAttribute", DRIVER);
        int major, minor;
        if (!get || get(&major, 75, index) || get(&minor, 76, index) || major <= 0 || major > 99 ||
            minor < 0 || minor > 9)
            return 27;
        unsigned expected = 0;
        if (atomic_compare_exchange_strong(&chips[index].state, &expected, 1)) {
            char *p = stpcpy(chips[index].name, "sm_");
            if (major >= 10)
                *p++ = '0' + major / 10;
            *p++ = '0' + major % 10;
            *p++ = '0' + minor;
            *p = 0;
            chips[index].state = 2;
        } else if (expected != 2)
            return 12;
    }
    params->name = chips[index].name;
    return 0;
}
