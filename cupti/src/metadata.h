// Public identifiers use the same representation as the activity encoder.
int cuptiGetDeviceId(void *context, uint32_t *out) {
    if (in_fork_child() || INVALID_POINTER(out))
        return 1;
    if (context && context_device(context, out, false)) return 0;
    // On late attachment a previously created context may not have fired an
    // API callback yet. Query it on this thread and restore the previous top.
    cached_ctx = NULL;
    void *current = current_context();
    if (current && cached_ctx && (!context || current == context)) {
        *out = device;
        return 0;
    }
    if (!context || inside || in_resolve) return 3;
    static _Atomic(void *) push_fn, pop_fn, device_fn;
    int (*push)(void *) = load_symbol(&push_fn, "cuCtxPushCurrent_v2", DRIVER);
    int (*pop)(void **) = load_symbol(&pop_fn, "cuCtxPopCurrent_v2", DRIVER);
    int (*get)(int *) = load_symbol(&device_fn, "cuCtxGetDevice", DRIVER);
    if (!push || !pop || !get || !begin()) return 3;
    int ordinal, rc = 3;
    if (!push(context)) {
        void *previous;
        int status = get(&ordinal);
        if (!pop(&previous) && !status && ordinal >= 0) {
            *out = ordinal;
            remember_context(context, *out);
            rc = 0;
        }
        cached_ctx = NULL;
    }
    finish();
    return rc;
}

int cuptiGetStreamIdEx(void *context, void *stream, uint8_t thread_default, uint32_t *out) {
    if (in_fork_child() || INVALID_POINTER(out) || thread_default > 1)
        return 1;
    if (stream == (void *)2 || (!stream && thread_default)) {
        *out = (uint32_t)gettid();
        return 0;
    }
    if ((uintptr_t)stream <= 1 || etbl_is_default_stream(context, stream)) {
        *out = context ? ctx_default_stream_id(context) : (uint32_t)(uintptr_t)stream;
        return 0;
    }
    *out = uid(stream);
    return !*out ? 12 : 0;
}

int cuptiGetStreamId(void *context, void *stream, uint32_t *out) {
    return cuptiGetStreamIdEx(context, stream, 0, out);
}

int cuptiGetGraphId(void *graph, uint32_t *out) {
    if (in_fork_child() || !graph || INVALID_POINTER(out))
        return 1;
    *out = uid(graph);
    return *out ? 0 : 12;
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

// NVOS21 and NVOS54 have the same 32-byte Linux ioctl envelope. Select
// by PCI address because visible CUDA ordinals can be reordered or masked.
#include <sys/stat.h>
#include <fcntl.h>
#include <sys/ioctl.h>
typedef struct {
    uint32_t client, parent, object, class_id;
    void *data;
    uint32_t size, status;
} RmPacket;
_Static_assert(sizeof(RmPacket) == 32, "RM packet");

static bool rm_control(int fd, uint32_t client, uint32_t object, uint32_t command,
                       void *data, uint32_t size) {
    RmPacket p = {client, object, command, 0, data, size, UINT32_MAX};
    return !ioctl(fd, 0xc020462aUL, &p) && !p.status;
}

static uint32_t rm_alloc(int fd, uint32_t client, uint32_t parent, uint32_t object,
                         uint32_t class_id, void *data, uint32_t size) {
    RmPacket p = {client, parent, object, class_id, data, size, UINT32_MAX};
    return !ioctl(fd, 0xc020462bUL, &p) && !p.status ? p.object : 0;
}

static uint32_t rm_chip(int fd, uint32_t client, int ordinal) {
    static _Atomic(void *) attribute;
    int (*get)(int *, int, int) = load_symbol(&attribute, "cuDeviceGetAttribute", DRIVER);
    int domain, bus, slot;
    if (!get || get(&domain, 50, ordinal) || get(&bus, 33, ordinal) || get(&slot, 34, ordinal))
        return 0;
    uint32_t ids[32];
    if (!client || !rm_control(fd, client, client, 0x201, ids, sizeof ids)) return 0;
    for (unsigned i = 0; i < 32; i++) {
        struct { uint32_t id, domain; uint16_t bus, slot; } pci = {.id = ids[i]};
        uint32_t info[8] = {ids[i]}, arch[4] = {0};
        if (ids[i] == UINT32_MAX || !rm_control(fd, client, client, 0x21b, &pci, sizeof pci) ||
            pci.domain != (uint32_t)domain || pci.bus != bus || pci.slot != slot ||
            !rm_control(fd, client, client, 0x205, info, sizeof info)) continue;
        uint32_t dev[14] = {info[2]};
        uint32_t parent = rm_alloc(fd, client, client, 0x10000001, 0x80, dev, sizeof dev);
        if (!parent) break;
        uint32_t sub = rm_alloc(fd, client, parent, 0x10000002, 0x2080, &info[3], 4);
        if (sub && rm_control(fd, client, sub, 0x20801701, arch, sizeof arch))
            return chip_id_from_rm(arch[0], arch[1]);
        break;
    }
    return 0;
}

static uint32_t query_chip(unsigned index) {
    // CUDA owns the descriptor. Allocate and release only our private RM
    // client, never close the driver's fd or change its descriptor flags.
    struct stat ctl, st;
    if (!stat("/dev/nvidiactl", &ctl) && S_ISCHR(ctl.st_mode)) {
        for (int fd = 3; fd < 4096; ++fd) {
            if (fstat(fd, &st) || !S_ISCHR(st.st_mode) || st.st_rdev != ctl.st_rdev ||
                !(fcntl(fd, F_GETFD) & FD_CLOEXEC)) continue;
            uint32_t root = 0;
            uint32_t client = rm_alloc(fd, 0, 0, 0, 0x41, &root, sizeof root);
            if (!client) client = rm_alloc(fd, 0, 0, 0, 0x41, NULL, 0);
            if (!client) continue;
            uint32_t chip = rm_chip(fd, client, index);
            uint32_t release[] = {client, 0, client, UINT32_MAX};
            ioctl(fd, 0xc0104629UL, release);
            if (chip) return chip;
            break;
        }
    }
    static _Atomic(void *) attribute;
    int (*get)(int *, int, int) = load_symbol(&attribute, "cuDeviceGetAttribute", DRIVER);
    int major, minor;
    return get && !get(&major, 75, index) && !get(&minor, 76, index)
        ? chip_id_from_cc(major, minor) : 0;
}

int cuptiDeviceGetChipName(ChipParams *params) {
    static const char *const chip_names[] = {
        NULL, "GP100","GP102","GP104","GP106","GP107","GP108","GV100","GV11B",
        "TU102","TU104","TU106","TU116","TU117","GA100","GA102","GA103","GA104",
        "GA106","GA107","GA10B","GH100","AD102","AD103","AD104","AD106","AD107",
        "GB100","GB102","GB110","GB112","GB202","GB203","GB205","GB206","GB207",
        "GB10","GB20C","GB10C","GP10B"
    };
    static atomic_uint chips[256];
    if (in_fork_child() || INVALID_POINTER(params) || params->size < sizeof *params ||
        params->reserved || params->index >= 256) return 1;
    unsigned index = params->index, id = LOAD(chips[index]);
    if (!id) {
        int saved = errno;
        id = query_chip(index);
        errno = saved;
        if (!id || id >= sizeof chip_names / sizeof *chip_names) return 27;
        chips[index] = id;
    }
    params->name = chip_names[id];
    return 0;
}
