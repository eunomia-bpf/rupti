#include <dlfcn.h>
#include <stdarg.h>
#include <sys/syscall.h>

// Only the probe executable interposes ioctl. Keep ownership in CUDA.
typedef struct {
    int fd;
    uint32_t client, device, subdevice, tsg, instance;
} CudaBinding;
static _Thread_local int observing;
static CudaBinding binding;
static void *kernel;
static int (*submit)(void *, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned,
                     void *, void **, void **);
static int (*synchronize)(void);

static void allocation(CudaBinding *ctx, int fd, const void *data, size_t size) {
    if (!data || (size != 32 && size != 48))
        return;
    uint32_t status, fields[4];
    memcpy(&status, (const uint8_t *)data + (size == 32 ? 28 : 40), sizeof status);
    if (status)
        return;
    memcpy(fields, data, sizeof fields);
    if (!fields[0] || !fields[2])
        return;
    uint32_t len;
    uintptr_t params;
    memcpy(&len, (const uint8_t *)data + (size == 32 ? 24 : 32), sizeof len);
    memcpy(&params, (const uint8_t *)data + 16, sizeof params);
    if (fields[3] == 0x80 && params && (!len || len >= sizeof(uint32_t))) {
        *ctx = (CudaBinding){.fd = fd, .client = fields[0], .device = fields[2]};
        memcpy(&ctx->instance, (const void *)params, sizeof ctx->instance);
    } else if (ctx->client == fields[0] && ctx->device == fields[1]) {
        if (fields[3] == 0x2080)
            ctx->subdevice = fields[2];
        if (fields[3] == 0xa06c && !ctx->tsg) {
            if (!params || (len && len < sizeof(nv_channel_group_t)))
                return;
            nv_channel_group_t group;
            memcpy(&group, (const void *)params, sizeof group);
            if (group.engineType == 1)
                ctx->tsg = fields[2];
        }
    }
}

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
    static const char program[] = ".version 7.0\n.target sm_80\n.address_size 64\n"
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
