#define _GNU_SOURCE
#include <stdbool.h>
#include <errno.h>
#include <fcntl.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <time.h>
#include <unistd.h>
#include "rupti.h"
#include "pma_packet.h"
#include <inttypes.h>
#include <limits.h>
#include <stdatomic.h>

#define NV_ESC_RM_CONTROL 0xc020462aUL
#define NV_ESC_RM_ALLOC 0xc020462bUL

typedef struct {
    uint32_t hRoot, hObjectParent, hObjectNew, hClass;
    uint64_t pAllocParms;
    uint32_t paramsSize, status;
} nv_rm_alloc_t;

typedef struct {
    uint32_t hClient, hObject, cmd, flags;
    uint64_t params;
    uint32_t paramsSize, status;
} nv_rm_ctrl_t;

typedef struct {
    uint32_t deviceId, hClientShare, hTargetClient, hTargetDevice, flags;
    uint64_t vaSpaceSize, vaStartInternal, vaLimitInternal;
    uint32_t vaMode;
} nv0080_alloc_t;

typedef struct {
    uint32_t subDeviceId;
} nv2080_alloc_t;

typedef struct {
    uint32_t owner, type, flags, width, height;
    int32_t pitch;
    uint32_t attr, attr2, format, comprCovg, zcullCovg;
    uint64_t rangeLo, rangeHi, size, alignment, offset, limit, address;
    uint32_t ctagOffset, hVASpace, internalflags, tag;
    int32_t numaNode;
} nv_mem_alloc_t;

#include <dlfcn.h>
#include <stdarg.h>
#include <sys/syscall.h>

#include "cuda_context.h"

static _Thread_local int observing;
static CudaBinding binding;
static void *kernel;
static int (*submit)(void *, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned,
                     void *, void **, void **);
static int (*synchronize)(void);

int ioctl(int fd, unsigned long request, ...) {
    va_list args;
    va_start(args, request);
    void *payload = va_arg(args, void *);
    va_end(args);
    int rc = (int)syscall(SYS_ioctl, fd, request, payload);
    if (!rc && observing && (request & 0xffff) == 0x462b)
        allocation(&binding, fd, payload, _IOC_SIZE(request));
    return rc;
}

static int workload(void) {
    int rc = submit(kernel, 256, 1, 1, 128, 1, 1, 0, NULL, NULL, NULL);
    return rc ? rc : synchronize();
}

static int bind_cuda(void) {
    static const char program[] = ".version 6.0\n.target sm_60\n.address_size 64\n"
                                  ".visible .entry sample_work() {\n"
                                  ".reg .pred more; .reg .u32 count; .reg .u64 start, now;\n"
                                  "mov.u64 start, %clock64; mov.u32 count, 0;\n"
                                  "again: add.u32 count, count, 1; mov.u64 now, %clock64;\n"
                                  "sub.u64 now, now, start; setp.lt.u64 more, now, 50000;\n"
                                  "@more bra again; ret; }\n";
    void *lib = dlopen("libcuda.so.1", RTLD_NOW | RTLD_LOCAL);
    if (!lib)
        return -ENODEV;
    int (*init)(unsigned) = dlsym(lib, "cuInit");
    int (*retain)(void **, int) = dlsym(lib, "cuDevicePrimaryCtxRetain");
    int (*current)(void *) = dlsym(lib, "cuCtxSetCurrent");
    int (*load)(void **, const void *) = dlsym(lib, "cuModuleLoadData");
    int (*function)(void **, void *, const char *) = dlsym(lib, "cuModuleGetFunction");
    submit = dlsym(lib, "cuLaunchKernel");
    synchronize = dlsym(lib, "cuCtxSynchronize");
    if (!init || !retain || !current || !load || !function || !submit || !synchronize)
        return -ENOTSUP;
    void *context = NULL, *module = NULL;
    observing = 1;
    int rc = init(0);
    if (!rc)
        rc = retain(&context, 0);
    if (!rc)
        rc = current(context);
    if (!rc)
        rc = load(&module, program);
    if (!rc)
        rc = function(&kernel, module, "sample_work");
    if (!rc)
        rc = workload();
    observing = 0;
    if (rc)
        return rc;
    if (binding.fd < 3 || !binding.client || !binding.device || !binding.subdevice || !binding.tsg)
        return -ENODATA;
    return 0;
}

static uint64_t mono_raw_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int parse_u32(const char *s, uint32_t *out) {
    uint32_t v = 0, base = 10;
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) {
        base = 16;
        s += 2;
    }
    if (!*s)
        return 0;
    for (; *s; ++s) {
        uint32_t d;
        if (*s >= '0' && *s <= '9')
            d = *s - '0';
        else if (*s >= 'a' && *s <= 'f')
            d = *s - 'a' + 10;
        else if (*s >= 'A' && *s <= 'F')
            d = *s - 'A' + 10;
        else
            return 0;
        if (d >= base || v > (UINT32_MAX - d) / base)
            return 0;
        v = v * base + d;
    }
    *out = v;
    return 1;
}

static int rm_alloc(int fd, uint32_t root, uint32_t parent, uint32_t obj, uint32_t cls, void *p,
                    uint32_t sz, uint32_t *out_obj) {
    nv_rm_alloc_t a;
    memset(&a, 0, sizeof(a));
    a.hRoot = root;
    a.hObjectParent = parent;
    a.hObjectNew = obj;
    a.hClass = cls;
    a.pAllocParms = (uint64_t)(uintptr_t)p;
    a.paramsSize = sz;
    a.status = 0xffffffffu;
    if (ioctl(fd, NV_ESC_RM_ALLOC, &a) < 0)
        return -errno;
    if (out_obj)
        *out_obj = a.hObjectNew;
    return (int)a.status;
}

static int rm_ctrl(int fd, uint32_t client, uint32_t obj, uint32_t cmd, void *p, uint32_t sz) {
    nv_rm_ctrl_t c;
    memset(&c, 0, sizeof(c));
    c.hClient = client;
    c.hObject = obj;
    c.cmd = cmd;
    c.params = (uint64_t)(uintptr_t)p;
    c.paramsSize = sz;
    c.status = 0xffffffffu;
    if (ioctl(fd, NV_ESC_RM_CONTROL, &c) < 0)
        return -errno;
    return (int)c.status;
}

static int rm_alloc_sysmem(int fd, uint32_t client, uint32_t parent, uint32_t cls, uint32_t hmem,
                           uint64_t bytes, int contiguous, int cached, int readonly) {
    nv_mem_alloc_t m;
    memset(&m, 0, sizeof(m));
    m.owner = client;
    /* nvos.h: LOCATION_PCI=(1<<25), PHYSICALITY=(1 noncontig | 2 contig)<<27, COHERENCY=(0 uncached
     * | 1 cached)<<29 */
    m.attr = (1u << 25) | ((contiguous ? 2u : 1u) << 27) | ((cached ? 1u : 0u) << 29);
    /* NVOS32_ATTR2_GPU_CACHEABLE_NO=(2<<2), PROTECTION_USER_READ_ONLY=(1<<22) */
    m.attr2 = (2u << 2) | (readonly ? (1u << 22) : 0u);
    m.size = bytes;
    return rm_alloc(fd, client, parent, hmem, cls, &m, sizeof(m), NULL);
}

static bool legacy_memory_abi(void) {
    char version[4] = {0};
    int fd = open("/sys/module/nvidia/version", O_RDONLY | O_CLOEXEC);
    if (fd < 0)
        return false;
    ssize_t n = read(fd, version, sizeof version);
    close(fd);
    return n == 4 && version[3] == '.' && version[0] >= '0' && version[0] <= '9' &&
           version[1] >= '0' && version[1] <= '9' && version[2] >= '0' && version[2] <= '9' &&
           memcmp(version, "545", 3) < 0;
}

/* PMA DMA needs coherent write-back memory and the native RM page alignment. */
static int alloc_pma(int fd, uint32_t client, uint32_t hdev, uint32_t hmem,
                     uint64_t bytes, size_t pgsz, int available) {
    nv_mem_alloc_t m = {.owner = hdev, .flags = 0xc000, .attr = 0x2a000000u,
                        .attr2 = available ? 0x400009u : 9u,
                        .size = bytes, .alignment = pgsz};
    /* PAGE_SIZE_DEFAULT fixes R535's 0x40 on 4 KiB pages. */
    _Static_assert(sizeof m == 128 && offsetof(nv_mem_alloc_t, numaNode) == 120, "RM lengths");
    nv_mem_alloc_t legacy = m;
    int rc = rm_alloc(fd, client, hdev, hmem, 0x3e, &m, sizeof m, NULL);
    /* A length-checking pre-545 RM may accept only the prefix. */
    if ((rc == 0x40 || rc == 0x3a) && legacy_memory_abi() &&
        !rm_alloc(fd, client, hdev, hmem, 0x3e, &legacy, offsetof(nv_mem_alloc_t, numaNode), NULL))
        return 0;
    return rc;
}

static const rupti_profile register_bounds = {0, 0x2000000, 0x2000000};

static int batch_status(const char *phase, int rc, const rupti_batch *batch) {
    fprintf(stderr, "[stream] %s rc=%d (0x%x) count=%u passed=%u direct=%u\n", phase, rc,
            (unsigned)rc, batch->count, batch->passed, batch->direct);
    for (uint32_t i = 0; i < batch->count && i < 124; ++i) {
        const rupti_reg *op = &batch->ops[i];
        fprintf(stderr,
                "[stream] batch.ops[%u] status=0x%02x op=%u kind=%u "
                "offset=0x%08x value=0x%08x mask=0x%08x\n",
                i, op->status, op->op, op->kind, op->offset, op->value, op->mask);
    }
    return rc;
}

/* Called before the static probe reuses the scratch batch. */
void probe_batch(const rupti_batch *batch) { batch_status("EXEC_REG_OPS", 0, batch); }

/* A clock profile selects two or four domains. Explicit offsets always select four registers. */
static int counters(const rupti_rm *rm, const uint32_t regs[4], uint32_t prev[4],
                    unsigned clock_domains, int baseline) {
    unsigned domains = clock_domains ? clock_domains : 4;
    rupti_batch b = {.count = domains, .mode = 1};
    uint32_t words[4] = {0}, delta[4];
    const uint32_t offsets[] = {0, 4, 8, 12};
    for (unsigned i = 0; i < domains; ++i)
        b.ops[i] = (rupti_reg){.offset = regs[i], .mask = UINT32_MAX};
    int rc = rupti_pm_exec(rm, &register_bounds, &b);
    if (!rc && b.count != domains)
        rc = -EPROTO;
    batch_status("counter read", rc, &b);
    if (rc)
        return rc;
    for (unsigned i = 0; i < domains; ++i) {
        if (b.ops[i].status)
            return -EIO;
        words[i] = b.ops[i].value;
    }
    rc = rupti_counter_deltas(words, 4, prev, offsets, delta);
    if (!rc && !baseline && !clock_domains)
        printf("[stream] register_delta reg0=%u reg1=%u reg2=%u reg3=%u\n",
               delta[0], delta[1], delta[2], delta[3]);
    else if (!rc && !baseline && domains == 2)
        printf("[stream] clock_delta sm0_clk=%u sm1_clk=%u\n", delta[0], delta[1]);
    else if (!rc && !baseline)
        printf("[stream] clock_delta sm0_clk=%u sm1_clk=%u fbp_clk=%u sys_clk=%u\n", delta[0], delta[1],
               delta[2], delta[3]);
    return rc;
}

static int hotter(const void *a, const void *b) {
    const rupti_hot *x = a, *y = b;
    return (x->samples < y->samples) - (x->samples > y->samples);
}

#include "pm_trigger_rm.h"
#include "pm_counters.h"

static int stream_pma(const rupti_rm *rm, const rupti_pma *pma, const uint8_t *dma,
                      const rupti_topology *top, int seconds,
                      const uint32_t *regs, int pc, int trigger,
                      const rupti_rm *sub, uint32_t instance) {
    const uint16_t *counts = top->counts;
    size_t gpcs = top->gpcs;
    int blackwell = top->blackwell;
    int rc = 0;

    uint32_t prev[4] = {0};
    if (regs && (rc = counters(rm, regs, prev, 0, 1)))
        return rc;
    Trigger queue = {.instance = instance};
    bool active = trigger || (kernel && !(top->architecture == 0x1b0 && top->implementation == 0xb));
    if (active) {
        int status = open_trigger(&queue, sub);
        if (!status)
            status = pulse(&queue);
        fprintf(stderr, "[trigger] %s rc=%d (0x%x)\n", queue.stage, status, (unsigned)status);
        if (status) {
            int cleanup = close_trigger(&queue);
            fprintf(stderr, "[trigger] cleanup rc=%d\n", cleanup);
            if (trigger)
                return status;
            active = false;
        }
    }
    rupti_partial states[2048] = {{0}};
    rupti_hot hot[128] = {{0}};
    uint64_t get = 0, bytes = 0, packets = 0, samples = 0, drops = 0, pending = 0;
    uint64_t start = mono_raw_ns();
    while (mono_raw_ns() - start < (uint64_t)seconds * 1000000000ULL) {
        if (kernel) {
            rc = submit(kernel, 256, 1, 1, 128, 1, 1, 0, NULL, NULL, NULL);
            if (!rc && active) {
                int status = pulse(&queue);
                if (status) {
                    fprintf(stderr, "[trigger] pulse rc=%d (0x%x)\n", status, (unsigned)status);
                    active = false;
                }
            }
            if (rc || (rc = synchronize()))
                break;
        }
        rupti_cursor cur = {.channel = pma->channel, .update = 1, .wait = 1, .return_put = 1};
        rc = rupti_pm_update(rm, &cur);
        if (rc)
            break;
        uint64_t span[3];
        rc = rupti_pm_span(&cur, get, pma->size, span);
        if (rc) {
            fprintf(stderr,
                    "[stream] get=%" PRIu64 " put=%" PRIu64 " available=%" PRIu64 " overflow=%u\n",
                    get, cur.put, cur.available, cur.overflow);
            break;
        }
        /* The allocation and GET are multiples of 32. Leave the incomplete
         * suffix with the producer until the next availability snapshot. */
        pending = cur.available % 32;
        if (cur.available < 32) {
            usleep(100);
            continue;
        }
        atomic_thread_fence(memory_order_acquire);
        for (unsigned part = 0; part < 2 && !rc; ++part) {
            const uint8_t *base = dma + (part ? 0 : get);
            for (uint64_t i = 0; i + 32 <= span[part]; i += 32) {
                if (!pc) {
                    ++packets;
                    continue;
                }
                rupti_pc pc[4];
                uint32_t dropped;
                int n = sample_packet(blackwell, base + i, span[part] - i, counts, gpcs, states, pc,
                                      &dropped);
                if (n < 0) {
                    rc = n;
                    break;
                }
                ++packets;
                drops += dropped;
                for (int j = 0; j < n; ++j) {
                    rc = rupti_pc_add(hot, 128, pc[j].pc, pc[j].key, 1, 0, 0);
                    if (rc)
                        break;
                    ++samples;
                }
                if (rc)
                    break;
            }
        }
        if (rc)
            break;
        rupti_cursor ack = {.channel = pma->channel, .consumed = cur.available - pending};
        rc = rupti_pm_update(rm, &ack);
        if (rc)
            break;
        bytes += ack.consumed;
        get = span[2] - pending;
    }
    if (!rc && regs)
        rc = counters(rm, regs, prev, 0, 0);
    if (queue.count) {
        int cleanup = close_trigger(&queue);
        fprintf(stderr, "[trigger] submissions=%u cleanup rc=%d\n", queue.serial, cleanup);
        if (!rc && cleanup)
            rc = cleanup;
    }
    printf("[stream] rc=%d dma_bytes=%" PRIu64 " packets=%" PRIu64 " decoded_samples=%" PRIu64
           " drop_flags=%" PRIu64 " trailing_bytes=%" PRIu64 "\n",
           rc, bytes, packets, samples, drops, pending);
    qsort(hot, 128, sizeof(*hot), hotter);
    for (unsigned i = 0; i < 10 && hot[i].samples; ++i)
        printf("[stream] hot_pc=0x%" PRIx64 " key=%" PRIu64 " samples=%" PRIu64 " error=%" PRIu64
               "\n",
               hot[i].pc, hot[i].key, hot[i].samples, hot[i].error);
    if (!rc && pc && !samples)
        return -ENODATA;
    return rc;
}

int main(int argc, char **argv) {
    bool pm = argc > 1 && !strcmp(argv[1], "--pm-counters");
    uint32_t profile[9];
    if (pm) {
        if (argc != 2 && argc != 11) {
            fprintf(stderr, "usage: %s --pm-counters START_REG START_VALUE RELEASE_REG "
                            "RELEASE_VALUE SM TENSOR L2 HBM ELAPSED\n", argv[0]);
            return 2;
        }
        for (int i = 0; argc == 11 && i < 9; ++i) {
            if (!parse_u32(argv[i + 2], &profile[i]) ||
                ((i != 1 && i != 3) && (profile[i] % 4 || profile[i] >= register_bounds.read_end)))
                return 2;
        }
    }
    int standalone = argc == 2 && !strcmp(argv[1], "--cuda-pc-stream");
    int live = standalone || (argc > 2 && !strcmp(argv[2], "--cuda-pc-stream"));
    int pc_stream = live || (argc > 2 && !strcmp(argv[2], "--pc-stream"));
    int trigger = argc > 2 && !strcmp(argv[2], "--pm-trigger");
    int stream = pm || trigger || pc_stream ||
                 (argc > 2 && (!strcmp(argv[2], "--pma-stream") || !strcmp(argv[2], "--stream")));
    uint32_t duration = 3;
    int read_regs = argc == 8 && stream && !strcmp(argv[3], "--counters");
    if ((trigger && !read_regs) ||
        (!pm && !standalone && argc > 1 &&
         (!parse_u32(argv[1], &duration) || !duration || duration > INT_MAX)) ||
        (!pm && argc > 2 && !(argc == 3 && stream) && !read_regs)) {
        fprintf(stderr,
                "usage: %s [seconds [--pma-stream|--stream|--pc-stream|--pm-trigger|--cuda-pc-stream "
                "[--counters REG0 REG1 REG2 REG3]]]\n",
                argv[0]);
        return 2;
    }
    int seconds = (int)duration;
    uint32_t regs[4];
    for (int i = 0; read_regs && i < 4; ++i) {
        if (!parse_u32(argv[4 + i], &regs[i]) || regs[i] % 4 ||
            regs[i] >= register_bounds.read_end) {
            fprintf(stderr, "invalid counter offset: %s\n", argv[4 + i]);
            return 2;
        }
    }
    if (live || pm) {
        int status = bind_cuda();
        if (status) {
            fprintf(stderr, "CUDA context or compute channel unavailable (%d)\n", status);
            return 3;
        }
    }
    int stream_rc = stream ? -ENODEV : 0;
    int fd = open("/dev/nvidiactl", O_RDWR | O_CLOEXEC);
    printf("[1] open(/dev/nvidiactl) = %d\n", fd);
    if (fd < 0) {
        perror("open /dev/nvidiactl");
        return 1;
    }

    uint32_t client = 0, root_param = 0;
    int rc = rm_alloc(fd, 0, 0, 0, 0x41, &root_param, sizeof(root_param), &client);
    if (rc != 0)
        rc = rm_alloc(fd, 0, 0, 0, 0x41, NULL, 0, &client);
    printf("[2] NV01_ROOT_CLIENT alloc rc=0x%x client=0x%x\n", rc, client);
    if (rc != 0 || client == 0) {
        close(fd);
        return 2;
    }

    uint32_t gpu_ids[32];
    memset(gpu_ids, 0xff, sizeof(gpu_ids));
    rc = rm_ctrl(fd, client, client, 0x00000201, gpu_ids, sizeof(gpu_ids));
    typedef struct {
        uint32_t id, flags, device, subdevice, sli, board, instance;
        int32_t numa;
    } GpuInfo;
    GpuInfo selected = {0};
    int dev_fd = -1;
    bool found = false;
    for (size_t i = 0; !rc && i < sizeof gpu_ids / sizeof *gpu_ids; ++i) {
        if (gpu_ids[i] == UINT32_MAX)
            continue;
        GpuInfo info = {.id = gpu_ids[i]};
        if (rm_ctrl(fd, client, client, 0x205, &info, sizeof info))
            continue;
        if (live || pm) {
            if (info.device != binding.instance)
                continue;
        } else {
            char path[40];
            snprintf(path, sizeof path, "/dev/nvidia%u", info.instance);
            dev_fd = open(path, O_RDWR | O_CLOEXEC);
            if (dev_fd < 0)
                continue;
        }
        selected = info;
        found = true;
        break;
    }
    if (!found) {
        fprintf(stderr, "No accessible matching GPU (rc=%d)\n", rc);
        close(fd);
        return 2;
    }
    printf("[2] GPU id=%#x device=%u subdevice=%u\n", selected.id, selected.device,
           selected.subdevice);
    uint32_t hdev = 0x10000001u, hsub = 0x10000002u;
    nv0080_alloc_t devp = {.deviceId = selected.device};
    rc = rm_alloc(fd, client, client, hdev, 0x80, &devp, sizeof(devp), NULL);
    printf("[2] NV01_DEVICE_0 alloc rc=0x%x\n", rc);
    if (rc != 0) {
        if (dev_fd >= 0)
            close(dev_fd);
        close(fd);
        return 3;
    }

    nv2080_alloc_t subp = {.subDeviceId = selected.subdevice};
    rc = rm_alloc(fd, client, hdev, hsub, 0x2080, &subp, sizeof(subp), NULL);
    printf("[2] NV20_SUBDEVICE_0 alloc rc=0x%x\n", rc);
    if (rc != 0) {
        if (dev_fd >= 0)
            close(dev_fd);
        close(fd);
        return 3;
    }

    rupti_topology topology = {0};
    rupti_rm subdevice = {fd, client, hdev, hsub};
    int topology_rc = rupti_rm_topology(&subdevice, &topology);
    printf("[2] topology rc=%d arch=%#x impl=%#x gpcs=%u max_tpc=%u sms=%u\n", topology_rc,
           topology.architecture, topology.implementation, topology.gpcs, topology.max_tpc,
           topology.sms);
    if (stream && topology_rc) {
        stream_rc = topology_rc;
        goto cleanup;
    }
    if (live) {
        rupti_topology target = {0};
        rupti_rm cuda = {binding.fd, binding.client, binding.device, binding.subdevice};
        rc = rupti_rm_topology(&cuda, &target);
        if (rc || memcmp(&target, &topology, sizeof target)) {
            stream_rc = rc ? rc : -EXDEV;
            goto cleanup;
        }
    }

    /* 1. PTIMER + 128-bit affine clock correlation */
    rupti_sample s0 = {0}, s1 = {0};
    uint64_t wmin = ~0ULL, wmax = 0, wsum = 0;
    for (int i = 0; i < 10; i++) {
        rupti_sample s = {0};
        uint64_t w = 0;
        rc = rupti_rm_sample(fd, client, hsub, mono_raw_ns, &s, &w);
        if (rc != 0) {
            printf("[3] rupti_rm_sample iter %d failed rc=0x%x\n", i, rc);
            break;
        }
        if (i == 0)
            s0 = s;
        s1 = s;
        if (w < wmin)
            wmin = w;
        if (w > wmax)
            wmax = w;
        wsum += w;
        usleep(1000);
    }
    printf("[3] PTIMER sample: d_cpu=%llu ns, d_gpu=%llu ns, width min/avg/max=%llu/%llu/%llu ns\n",
           (unsigned long long)(s1.cpu - s0.cpu), (unsigned long long)(s1.gpu - s0.gpu),
           (unsigned long long)wmin, (unsigned long long)(wsum / 10), (unsigned long long)wmax);
    rupti_correlation corr;
    memset(&corr, 0, sizeof(corr));
    rc = rupti_rm_correlation(fd, client, hsub, &corr);
    printf("[3] rupti_rm_correlation rc=0x%x clock=%u count=%u\n", rc, corr.clock, corr.count);
    if (s1.gpu > s0.gpu) {
        int cal_rc = rupti_calibrate(s0.gpu, s0.cpu, s1.gpu, s1.cpu);
        uint64_t mapped = 0;
        int map_rc = rupti_gpu_to_cpu(s1.gpu, &mapped);
        printf("[3] rupti_calibrate=%d gpu_to_cpu=%d err=%lld ns\n", cal_rc, map_rc,
               (long long)(mapped - s1.cpu));
    }

    /* 2. FECS Event Buffer (0x90CD) via NV01_MEMORY_DEVICELESS (0x90ce) */
    uint32_t h_fecs_hdr = 0x20000001u, h_fecs_rec = 0x20000002u, h_fecs = 0x20000003u;
    uint32_t fecs_count = 2048;
    int f_rc1 = rm_alloc_sysmem(fd, client, client, 0x90ce, h_fecs_hdr, 4096, 0, 1, 1);
    int f_rc2 = rm_alloc_sysmem(fd, client, client, 0x90ce, h_fecs_rec,
                                (uint64_t)fecs_count * 32ULL, 0, 1, 1);
    printf("[4] FECS NV01_MEMORY_DEVICELESS(0x90ce) alloc hdr=0x%x rec=0x%x\n", f_rc1, f_rc2);
    if (f_rc1 == 0 && f_rc2 == 0) {
        int mfd1 = open("/dev/nvidiactl", O_RDWR | O_CLOEXEC);
        int mfd2 = open("/dev/nvidiactl", O_RDWR | O_CLOEXEC);
        rupti_rm rm_f = {.fd = fd, .client = client, .parent = client, .object = h_fecs};
        rupti_mapping map_hdr = {.device = client, .memory = h_fecs_hdr, .size = 4096};
        rupti_mapping map_rec = {
            .device = client, .memory = h_fecs_rec, .size = (uint64_t)fecs_count * 32ULL};
        int mr1 = rupti_rm_map(&rm_f, mfd1, &map_hdr);
        int mr2 = rupti_rm_map(&rm_f, mfd2, &map_rec);
        printf("[4] FECS rupti_rm_map hdr=%d (%p) rec=%d (%p)\n", mr1, map_hdr.address, mr2,
               map_rec.address);
        if (mr1 == 0 && mr2 == 0) {
            int forc = rupti_fecs_open(&rm_f, hsub, h_fecs_hdr, h_fecs_rec, fecs_count);
            printf("[4] rupti_fecs_open rc=0x%x\n", forc);
            if (forc == 0) {
                uint64_t t_end = mono_raw_ns() + (uint64_t)seconds * 1000000000ULL;
                uint64_t fecs_recs = 0, fecs_active_ns = 0, fecs_phase_ns = 0;
                rupti_fecs_state st;
                memset(&st, 0, sizeof(st));
                rupti_fecs_header snap;
                memset(&snap, 0, sizeof(snap));
                while (mono_raw_ns() < t_end) {
                    rupti_fecs_record rec;
                    int ready = 0;
                    int prc = rupti_fecs_pop(&rm_f, (const rupti_fecs_header *)map_hdr.address,
                                             (const rupti_fecs_record *)map_rec.address, fecs_count,
                                             &rec, &ready, &snap);
                    if (prc != 0) {
                        printf("[4] rupti_fecs_pop rc=0x%x\n", prc);
                        break;
                    }
                    if (ready) {
                        uint64_t durs[2] = {0, 0};
                        rupti_fecs_step(&st, &rec, durs);
                        fecs_recs++;
                        fecs_active_ns += durs[0];
                        fecs_phase_ns += durs[1];
                    } else {
                        usleep(200);
                    }
                }
                printf("[4] FECS %ds result: decoded_records=%llu hdr_count=%llu hdr_dropped=%llu "
                       "active_ns=%llu phase_ns=%llu resets=%llu\n",
                       seconds, (unsigned long long)fecs_recs, (unsigned long long)snap.count,
                       (unsigned long long)snap.dropped, (unsigned long long)fecs_active_ns,
                       (unsigned long long)fecs_phase_ns, (unsigned long long)st.resets);
                rupti_fecs_enable(&rm_f, 0);
                rupti_rm_free(&rm_f);
            }
            rupti_rm_unmap(&rm_f, &map_rec);
            rupti_rm_unmap(&rm_f, &map_hdr);
        }
        if (mfd1 >= 0)
            close(mfd1);
        if (mfd2 >= 0)
            close(mfd2);
        rupti_rm r1 = {fd, client, client, h_fecs_hdr}, r2 = {fd, client, client, h_fecs_rec};
        rupti_rm_free(&r1);
        rupti_rm_free(&r2);
    }

    long page_size = sysconf(_SC_PAGESIZE);
    if (page_size <= 0) {
        stream_rc = -EINVAL;
        goto cleanup;
    }
    size_t pgsz = (size_t)page_size;
    /* 4. MAXWELL_PROFILER_DEVICE (0xB2CC) + PMA Stream + SMPC + HS Credits */
    uint32_t h_pm = 0x30000001u, h_pma_buf = 0x30000002u, h_pma_avail = 0x30000003u;
    rupti_rm rm_pm = {.fd = fd, .client = client, .parent = hsub, .object = h_pm};
    uint32_t h_tsg = 0x30000004u;
    rupti_rm tsg = {fd, client, hdev, h_tsg};
    if (live) {
        rc = rupti_pm_open(&rm_pm, 0, binding.client, binding.tsg);
    } else if (pc_stream) {
        nv_channel_group_t group = {.engineType = 1};
        rc = rm_alloc(fd, client, hdev, h_tsg, 0xa06c, &group, sizeof(group), NULL);
        printf("[5] KEPLER_CHANNEL_GROUP_A (GR) rc=0x%x target=0x%x\n", rc, h_tsg);
        if (rc) {
            stream_rc = rc;
            goto cleanup;
        }
        rc = rupti_pm_open(&rm_pm, 0, client, h_tsg);
    } else {
        rc = rupti_pm_open(&rm_pm, 0, 0, 0);
    }
    printf("[5] rupti_pm_open (0xB2CC) rc=0x%x\n", rc);
    if (stream && rc)
        stream_rc = rc;
    if (rc == 0) {
        uint8_t permit[3] = {0, 0, 0};
        int prc = rupti_pm_permission(&rm_pm, permit);
        printf("[5] rupti_pm_permission rc=0x%x permit=[%u,%u,%u]\n", prc, permit[0], permit[1],
               permit[2]);

        uint64_t pma_size = (topology.architecture == 0x1a0 ? 64ULL : 32ULL) * 1024 * 1024;
        int a1 = alloc_pma(fd, client, hdev, h_pma_buf, pma_size, pgsz, 0);
        int a2 = alloc_pma(fd, client, hdev, h_pma_avail, pgsz, pgsz, 1);
        printf("[5] PMA sysmem alloc buf=0x%x avail=0x%x\n", a1, a2);
        if (stream && (a1 || a2))
            stream_rc = a1 ? a1 : a2;
        if (a1 == 0 && a2 == 0) {
            int mfd_buf = open("/dev/nvidiactl", O_RDWR | O_CLOEXEC);
            rupti_mapping map_buf = {.device = hdev, .memory = h_pma_buf, .size = pma_size};
            int mb_rc = rupti_rm_map(&rm_pm, mfd_buf, &map_buf);
            printf("[5] PMA rupti_rm_map rc=%d addr=%p\n", mb_rc, map_buf.address);

            rupti_pma pma;
            memset(&pma, 0, sizeof(pma));
            pma.memory = h_pma_buf;
            pma.size = pma_size;
            pma.available = h_pma_avail;
            pma.ctxsw = pc_stream && !live;
            int src = rupti_pm_start(&rm_pm, &pma, pc_stream);
            printf("[5] rupti_pm_start(pc=%d, %s) rc=0x%x channel=%u va=0x%llx\n", pc_stream,
                   pc_stream ? "PC_SAMPLER" : "SMPC", src, pma.channel, (unsigned long long)pma.va);
            if (src == 0) {
                int crc = 0;
                bool is_gb100 = topology.architecture == 0x1a0;
                bool is_gb20b = topology.architecture == 0x1b0 && topology.implementation == 0xb;
                if (pc_stream && (is_gb100 || is_gb20b)) {
                    rupti_batch disable = {.count = 1, .mode = 1};
                    disable.ops[0] = (rupti_reg){.op = 1, .kind = 1, .offset = 0x4243dc,
                                               .mask = UINT32_MAX};
                    crc = rupti_pm_exec(&rm_pm, &register_bounds, &disable);
                    if (!crc && (disable.count != 1 || disable.ops[0].status))
                        crc = -EIO;
                }
                // Query chiplet credit pools and their logical GPC mapping after bind.
                if (!crc)
                    crc = pc_stream ? rupti_pm_topology_credits(&rm_pm, pma.channel, &topology)
                                    : rupti_pm_stream_credits(&rm_pm, pma.channel, &topology);
                if (crc) {
                    stream_rc = crc;
                } else if (pm || stream) {
                    bool program = !pc_stream && (!pm || argc == 2);
                    stream_rc = program ? rupti_pm_program(&rm_pm, &register_bounds, &topology, profile) : 0;
                    if (!stream_rc) {
                        if (pm) {
                            stream_rc = pm_counters(&rm_pm, hsub, profile,
                                                    program ? pm_domain_count(&topology) : 0);
                        } else if (mb_rc || !map_buf.address) {
                            stream_rc = mb_rc ? mb_rc : -EFAULT;
                        } else if (pma.size != pma_size) {
                            stream_rc = -EPROTO;
                        } else {
                            stream_rc = pc_stream
                                ? rupti_pc_program_topology(&rm_pm, &register_bounds, &topology)
                                : rupti_pm_stream_enable(&rm_pm, &register_bounds, &topology);
                            if (!stream_rc)
                                stream_rc = stream_pma(&rm_pm, &pma, map_buf.address, &topology,
                                                       seconds, read_regs ? regs : NULL,
                                                       pc_stream, trigger, &subdevice,
                                                       selected.instance);
                        }
                        if (program) {
                            int cleanup = stop_programmed(&rm_pm, profile, &topology);
                            if (!stream_rc)
                                stream_rc = cleanup;
                        }
                    }
                } else {
                    rupti_cursor cur;
                    memset(&cur, 0, sizeof(cur));
                    cur.channel = pma.channel;
                    cur.update = 1;
                    cur.return_put = 1;
                    int urc = rupti_pm_update(&rm_pm, &cur);
                    printf("[5] rupti_pm_credits rc=0x%x rupti_pm_update rc=0x%x avail=%llu "
                           "put=%llu overflow=%u\n",
                           crc, urc, (unsigned long long)cur.available, (unsigned long long)cur.put,
                           cur.overflow);
                }
                int stop_rc = rupti_pm_stop(&rm_pm, pma.channel, pc_stream);
                printf("[5] rupti_pm_stop(pc=%d) rc=0x%x\n", pc_stream, stop_rc);
                if (stream && !stream_rc)
                    stream_rc = stop_rc;
            } else if (stream)
                stream_rc = src;
            if (mb_rc == 0)
                rupti_rm_unmap(&rm_pm, &map_buf);
            if (mfd_buf >= 0)
                close(mfd_buf);
        }
        rupti_rm_free(&rm_pm);
        if (!a2)
            rupti_rm_free(&(rupti_rm){fd, client, hdev, h_pma_avail});
        if (!a1)
            rupti_rm_free(&(rupti_rm){fd, client, hdev, h_pma_buf});
    }
    if (pc_stream && !live)
        rupti_rm_free(&tsg);

cleanup:;
    rupti_rm r_sub = {fd, client, hdev, hsub};
    rupti_rm r_dev = {fd, client, client, hdev};
    rupti_rm r_cli = {fd, client, client, client};
    rupti_rm_free(&r_sub);
    rupti_rm_free(&r_dev);
    rupti_rm_free(&r_cli);
    if (dev_fd >= 0)
        close(dev_fd);
    close(fd);
    if (stream_rc) {
        fprintf(stderr, "[stream] collection failed rc=%d (0x%x)\n", stream_rc,
                (unsigned)stream_rc);
        return 4;
    }
    printf("[DONE] openrm_probe completed cleanly\n");
    return 0;
}
