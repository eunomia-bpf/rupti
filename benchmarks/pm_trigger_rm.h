// NVIDIA open-gpu-kernel-modules (MIT), alloc_channel.h, nvos.h,
// clc96f.h, clcdc0.h, clcec0.h, ctrlc36f.h, clc661.h and clc361.h.
// Use only objects owned by the probe's independent RM client.
#include <sys/mman.h>

typedef struct {
    uint32_t error, buffer;
    uint64_t fifo;
    uint32_t entries, flags, share, va, handle_va, userd[8];
    uint64_t userd_offset[8];
    uint32_t engine, cid, subdevice, ecc;
    uint8_t reserved[224];
} ChannelParams;
_Static_assert(sizeof(ChannelParams) == 376 && offsetof(ChannelParams, engine) == 136,
               "NV_CHANNEL_ALLOC_PARAMS");

typedef struct {
    uint32_t client, device, memory;
    uint64_t offset, length, linear;
    uint32_t status, flags;
    int fd;
} CpuMap;
typedef struct {
    uint32_t client, device, dma, memory;
    uint64_t offset, length;
    uint32_t flags, flags2, kind;
    uint64_t address;
    uint32_t status;
} DmaMap;
_Static_assert(sizeof(CpuMap) == 56 && sizeof(DmaMap) == 64, "NVOS33 and NVOS46");

enum {
    VA = 0x40000001, STORAGE, VIRTUAL, NOTIFIER, USERMODE, GROUP, SHARE, CHANNEL, COMPUTE,
    PAGE_BYTES = 65536, FIFO_ENTRIES = 256, PUSH = 4096, FENCE = 8192, USERD = 16384
};
typedef struct {
    int fd;
    uint32_t client, device, sub, instance, compute, token, put, serial;
    rupti_rm objects[9];
    unsigned count;
    rupti_mapping storage, door;
    DmaMap dma;
    bool mapped, scheduled;
    const char *stage;
} Trigger;

static uint32_t supported(const uint32_t *list, const uint32_t *order) {
    for (; *order; ++order)
        for (unsigned i = 1; i <= list[0]; ++i)
            if (list[i] == *order)
                return *order;
    return 0;
}

static int trigger_alloc(Trigger *t, uint32_t parent, uint32_t obj, uint32_t cls,
                         void *data, uint32_t bytes) {
    if (t->count == sizeof t->objects / sizeof *t->objects)
        return -ENOSPC;
    int rc = rm_alloc(t->fd, t->client, parent, obj, cls, data, bytes, NULL);
    if (!rc)
        t->objects[t->count++] = (rupti_rm){t->fd, t->client, parent, obj};
    return rc;
}

static int map_cpu(Trigger *t, rupti_mapping *map, uint32_t parent, uint32_t obj) {
    // nv-mmap.c distinguishes the device BAR from control-node system RAM.
    char path[40] = "/dev/nvidiactl";
    if (obj == USERMODE)
        snprintf(path, sizeof path, "/dev/nvidia%u", t->instance);
    int fd = open(path, O_RDWR | O_CLOEXEC);
    if (fd < 0)
        return -errno;
    int prot = obj == USERMODE ? PROT_WRITE : PROT_READ | PROT_WRITE;
    CpuMap m = {.client = t->client, .device = parent, .memory = obj, .length = PAGE_BYTES,
                .flags = obj == USERMODE ? 2u : 0u, .fd = fd};
    int rc = ioctl(t->fd, _IOWR('F', 0x4e, CpuMap), &m) < 0 ? -errno : (int)m.status;
    if (!rc) {
        *map = (rupti_mapping){parent, obj, m.length, m.linear, NULL};
        void *p = mmap(NULL, m.length, prot, MAP_SHARED, fd, 0);
        if (p == MAP_FAILED)
            rc = -errno;
        else
            map->address = p;
    }
    close(fd);
    return rc;
}

static int schedule(Trigger *t, bool enable) {
    uint8_t args[] = {enable, 0, 0};
    return rm_ctrl(t->fd, t->client, GROUP, 0xa06c0101, args, sizeof args);
}

static int close_trigger(Trigger *t) {
    rupti_rm owner = {t->fd, t->client, t->device, t->sub};
    int rc = t->scheduled ? schedule(t, false) : 0;
    while (t->count) {
        rupti_rm *r = &t->objects[--t->count];
        int status = 0;
        if (r->object == USERMODE && t->door.size)
            status = rupti_rm_unmap(&owner, &t->door);
        if (r->object == VIRTUAL && t->mapped) {
            struct {
                uint32_t client, device, dma, memory, flags;
                uint64_t address, bytes;
                uint32_t status;
            } unmap = {t->client, t->device, VIRTUAL, STORAGE, 0, t->dma.address, PAGE_BYTES, 0};
            status = ioctl(t->fd, _IOWR('F', 0x58, unmap), &unmap) < 0
                         ? -errno : (int)unmap.status;
        }
        if (r->object == STORAGE && t->storage.size)
            status = rupti_rm_unmap(&owner, &t->storage);
        int release = rupti_rm_free(r);
        if (!rc)
            rc = status ? status : release;
    }
    return rc;
}

static int open_trigger(Trigger *t, const rupti_rm *sub) {
    t->fd = sub->fd;
    t->client = sub->client;
    t->device = sub->parent;
    t->sub = sub->object;
    uint32_t classes[201] = {0};
    int rc;
#define SETUP(label, call) do { t->stage = label; if ((rc = (call))) return rc; } while (0)
    SETUP("class list", rm_ctrl(t->fd, t->client, t->device, 0x00800292, classes,
                               sizeof classes));
    if (classes[0] > 200)
        return -EPROTO;
    uint32_t fifo = supported(classes, (uint32_t[]){0xc96f, 0xc86f, 0xc56f, 0});
    uint32_t user = supported(classes, (uint32_t[]){0xc661, 0xc461, 0});
    t->compute = supported(classes, (uint32_t[]){0xcec0, 0xcdc0, 0xcbc0, 0xc9c0, 0xc7c0, 0});
    fprintf(stderr, "[trigger] gpfifo=%#x compute=%#x usermode=%#x\n", fifo, t->compute, user);
    if (!fifo || !user || !t->compute)
        return -ENOTSUP;

    // NV_VASPACE_ALLOCATION_INDEX_GPU_NEW. The pushbuffer must fit GP_ENTRY's 40 bits.
    uint64_t va[7] = {0};
    SETUP("VA space", trigger_alloc(t, t->device, VA, 0x90f1, va, sizeof va));
    nv_mem_alloc_t mem = {.owner = t->client, .size = PAGE_BYTES,
                          .attr = (1u << 25) | (1u << 27) | (1u << 29), .attr2 = 8};
    SETUP("FIFO memory", trigger_alloc(t, t->device, STORAGE, 0x3e, &mem, sizeof mem));
    SETUP("CPU map", map_cpu(t, &t->storage, t->device, STORAGE));
    memset(t->storage.address, 0, PAGE_BYTES);
    nv_mem_alloc_t v = {.owner = t->client, .size = PAGE_BYTES, .hVASpace = VA,
                        .alignment = 4096, .flags = 0x80100, .attr = 1u << 23};
    SETUP("virtual memory", trigger_alloc(t, t->device, VIRTUAL, 0x50a0, &v, sizeof v));
    t->dma = (DmaMap){.client = t->client, .device = t->device, .dma = VIRTUAL,
                      .memory = STORAGE, .length = PAGE_BYTES, .flags = 0x10};
    t->stage = "DMA map";
    if (ioctl(t->fd, _IOWR('F', 0x57, DmaMap), &t->dma) < 0)
        return -errno;
    if (t->dma.status)
        return t->dma.status;
    t->mapped = true;
    if (t->dma.address > (1ULL << 40) - PAGE_BYTES || (t->dma.address & 4095))
        return -ERANGE;
    nv_mem_alloc_t notify = {.owner = t->client, .size = PAGE_BYTES, .type = 13,
                             .attr = (1u << 25) | (2u << 27), .attr2 = 8};
    SETUP("notifier", trigger_alloc(t, t->device, NOTIFIER, 0x3e, &notify, sizeof notify));
    uint8_t bar1[] = {1, 0};
    SETUP("usermode", trigger_alloc(t, t->sub, USERMODE, user,
                                    user == 0xc661 ? bar1 : NULL, user == 0xc661 ? 2 : 0));
    SETUP("doorbell", map_cpu(t, &t->door, t->sub, USERMODE));
    nv_channel_group_t group = {.hVASpace = VA, .engineType = 1};
    SETUP("TSG", trigger_alloc(t, t->device, GROUP, 0xa06c, &group, sizeof group));
    uint32_t share[4] = {VA};
    SETUP("context share", trigger_alloc(t, GROUP, SHARE, 0x9067, share, sizeof share));
    ChannelParams ch = {.error = NOTIFIER, .buffer = STORAGE, .fifo = t->dma.address,
                        .entries = FIFO_ENTRIES, .flags = 1u << 24,
                        .share = SHARE, .engine = 1,
                        .userd = {STORAGE}, .userd_offset = {USERD}};
    SETUP("channel", trigger_alloc(t, GROUP, CHANNEL, fifo, &ch, sizeof ch));
    SETUP("compute", trigger_alloc(t, CHANNEL, COMPUTE, t->compute, NULL, 0));
    SETUP("token", rm_ctrl(t->fd, t->client, CHANNEL, 0xc36f0108, &t->token, sizeof t->token));
    SETUP("schedule", schedule(t, true));
    t->scheduled = true;
    t->stage = "pulse";
#undef SETUP
    return 0;
}

// One producer and one outstanding submission. SEM_EXECUTE releases a
// sequence after the trigger, before reusing the pushbuffer or unmapping it.
static int pulse(Trigger *t) {
    uint8_t *cpu = t->storage.address;
    uint64_t fence = t->dma.address + FENCE;
    uint32_t seq = ++t->serial;
    uint32_t words[] = {
        0x20012000, t->compute,              // SET_OBJECT, compute subchannel 1
        0x20012000 | (0x0140 >> 2), 0,       // NVC6C0_PM_TRIGGER
        0x20050000 | (0x005c >> 2), (uint32_t)fence, (uint32_t)(fence >> 32), seq, 0, 1
    };
    memcpy(cpu + PUSH, words, sizeof words);
    uint64_t entry = (t->dma.address + PUSH) | ((uint64_t)(sizeof words / 4) << 42);
    memcpy(cpu + t->put * 8, &entry, sizeof entry);
    t->put = (t->put + 1) % FIFO_ENTRIES;
    atomic_thread_fence(memory_order_seq_cst);
    *(volatile uint32_t *)(cpu + USERD + 0x8c) = t->put;
    atomic_thread_fence(memory_order_seq_cst);
    *(volatile uint32_t *)((uint8_t *)t->door.address + 0x90) = t->token;
    uint64_t start = mono_raw_ns();
    while (atomic_load_explicit((_Atomic uint32_t *)(cpu + FENCE), memory_order_acquire) != seq)
        if (mono_raw_ns() - start >= 1000000000)
            return -ETIMEDOUT;
    return 0;
}
