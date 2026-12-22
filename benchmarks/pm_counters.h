// Command offsets, values and five configured global counters come from
// the target's PMM profile. They are not part of the PMA packet format.
#include "../cupti/src/profiler_params.h"

static int pmm_command(const rupti_rm *rm, const char *name, const uint32_t *pair) {
    rupti_batch b = {.count = 1, .mode = 1};
    b.ops[0] = (rupti_reg){.op = 1, .offset = pair[0], .value = pair[1], .mask = UINT32_MAX};
    int rc = rupti_pm_exec(rm, &register_bounds, &b);
    if (!rc && (b.count != 1 || b.ops[0].status))
        rc = -EIO;
    return batch_status(name, rc, &b);
}

static int sample_counters(void *lib, const rupti_rm *rm, const uint32_t *profile) {
    bool started = false;
    int rc = 0;
#define PM(Type, var, ...)                                                                         \
    Type var = {sizeof(Type), NULL, __VA_ARGS__};                                                  \
    int (*call_##var)(Type *) = dlsym(lib, "cupti" #Type);                                         \
    rc = call_##var ? call_##var(&var) : -ENOSYS;                                                  \
    if (rc) {                                                                                      \
        fprintf(stderr, "[PM] cupti" #Type " rc=%d\n", rc);                                        \
        goto done;                                                                                 \
    }
    PM(ProfilerInitialize, init);
    PM(ProfilerHostInitialize, host, 1, "OpenRM", NULL, NULL);
    const char *names[] = {"sm__cycles_active.sum", "sm__pipe_tensor_cycles_active.sum",
                           "lts__t_sectors.sum", "dram__bytes.sum", "sm__cycles_elapsed.sum"};
    void *h = host.pHostObject;
    PM(ProfilerHostConfigAddMetrics, metrics, h, names, 5);
    PM(ProfilerHostGetConfigImageSize, size, h, 0);
    uint8_t config[32], data[512];
    if (size.configImageSize > sizeof config)
        return -EOVERFLOW;
    PM(ProfilerHostGetConfigImage, image, h, size.configImageSize, config);
    PM(PmSamplingEnable, enable, 0, NULL);
    void *obj = enable.pPmSamplingObject;
    PM(PmSamplingSetConfig, setup, obj, image.configImageSize, config, 4096, 1, 1, 0);
    PM(PmSamplingGetCounterDataSize, required, obj, names, 5, 1, 0);
    size_t n = required.counterDataSize;
    if (n > sizeof data)
        return -EOVERFLOW;
    PM(PmSamplingCounterDataImageInitialize, buffer, obj, n, data);
    rc = pmm_command(rm, "STARTEXPERIMENT", profile);
    if (rc)
        goto done;
    started = true;
    PM(PmSamplingStart, start, obj);
    rc = workload();
    if (rc)
        goto done;
    rc = pmm_command(rm, "RELEASE", profile + 2);
    started = false;
    if (rc)
        goto done;
    PM(PmSamplingStop, stop, obj);
    PM(PmSamplingDecodeData, decode, obj, data, n, 0, 0);
    PM(PmSamplingGetCounterDataInfo, info, data, n, 0, 0, 0);
    if (decode.overflow || info.numCompletedSamples != 1) {
        rc = -ENODATA;
        goto done;
    }
    PM(PmSamplingCounterDataGetSampleInfo, sample, obj, data, n, 0, 0, 0);
    double values[5] = {0};
    PM(ProfilerHostEvaluateToGpuValues, evaluate, h, data, n, 0, names, 5, values);
    printf("[PM] ns=%" PRIu64 " sm=%.0f tensor=%.0f l2=%.0f dram=%.0f elapsed=%.0f\n",
           sample.endTimestamp - sample.startTimestamp, values[0], values[1], values[2],
           values[3], values[4]);
    PM(PmSamplingDisable, disable, obj);
    PM(ProfilerHostDeinitialize, release, h);
#undef PM
done:
    if (started)
        pmm_command(rm, "RELEASE", profile + 2);
    return rc;
}

static int pm_counters(const rupti_rm *rm, uint32_t sub, const uint32_t *profile) {
    // Use the same shared collector instance that the CUPTI shim resolves.
    void *lib = dlopen("librupti_cupti.so", RTLD_NOW | RTLD_GLOBAL);
    void *host = dlopen("librupti.so", RTLD_NOW | RTLD_GLOBAL);
    int (*attach)(const rupti_counter_source *) = host ? dlsym(host, "rupti_pm_attach") : NULL;
    int (*finish)(ProfilerDeInitialize *) = lib ? dlsym(lib, "cuptiProfilerDeInitialize") : NULL;
    int rc = -ENOSYS;
    if (attach && finish) {
        rupti_counter_source source = {.profiler = *rm, .subdevice = sub,
                                        .read_end = register_bounds.read_end};
        memcpy(source.registers, profile + 4, sizeof source.registers);
        rc = attach(&source);
        if (!rc) {
            rc = sample_counters(lib, rm, profile);
            ProfilerDeInitialize end = {sizeof end, NULL};
            int status = finish(&end);
            int detach = attach(NULL);
            if (!rc)
                rc = status ? status : detach;
        }
    } else {
        fprintf(stderr, "[PM] missing librupti.so or librupti_cupti.so in loader path\n");
    }
    if (host)
        dlclose(host);
    if (lib)
        dlclose(lib);
    return rc;
}
