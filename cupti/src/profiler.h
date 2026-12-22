#include "profiler_params.h"

typedef struct {
    uint32_t signature, mask;
} MetricPlan;
typedef struct {
    uint64_t start, end;
    uint32_t delta[5], reserved;
} CounterSample;
typedef struct {
    MetricPlan plan;
    size_t count;
} ImageHeader;

enum { PLAN_SIGNATURE = 0x52555031, MAX_SAMPLES = 65536 };
static const char *const metrics[] = {
    "sm__cycles_active.sum",  "sm__pipe_tensor_cycles_active.sum",
    "lts__t_sectors.sum",     "dram__bytes.sum",
    "sm__cycles_elapsed.sum",
};

typedef struct {
    bool initialized, running, stopped;
    void *host, *sampler;
    MetricPlan plan, config;
    uint32_t device;
    uint64_t interval;
    rupti_counter_snapshot previous, final;
} Profiler;

static Profiler profiler;
static atomic_bool profiler_busy;
extern void counter_delta(const uint32_t *, const uint32_t *, uint32_t *);

static bool region_ok(const void *data, size_t bytes) {
    return data && bytes <= INTPTR_MAX && (uintptr_t)data <= UINTPTR_MAX - bytes;
}

static int select_metrics(const char **names, size_t count, uint32_t *mask,
                          const CounterSample *sample, double *values) {
    if (!count || count > 5 || !region_ok(names, count * sizeof *names) ||
        (uintptr_t)names % _Alignof(char *))
        return 1;
    if (sample &&
        (!region_ok(values, count * sizeof *values) || (uintptr_t)values % _Alignof(double)))
        return 1;
    uint32_t selected = 0;
    double result[5];
    for (size_t i = 0; i < count; ++i) {
        if (!names[i])
            return 1;
        unsigned index = 0;
        while (index < 5 && strcmp(names[i], metrics[index]))
            ++index;
        if (index == 5)
            return 27;
        selected |= 1u << index;
        if (sample)
            result[i] = sample->delta[index];
    }
    if (sample) {
        if (selected & ~*mask)
            return 27;
        memcpy(values, result, count * sizeof *values);
    }
    *mask = selected;
    return 0;
}

static int snapshot(uint32_t ordinal, rupti_counter_snapshot *out) {
    static _Atomic(void *) cache;
    int (*read)(uint32_t, uint64_t (*)(void), rupti_counter_snapshot *) =
        load_symbol(&cache, "rupti_pm_snapshot", "librupti.so");
    if (!read)
        return access("/dev/nvidiactl", R_OK | W_OK) && errno == EACCES ? 35 : 27;
    int rc = read(ordinal, timestamp, out);
    if (rc == -EACCES || rc == -EPERM || rc == 0x56)
        return 35;
    return rc == 0 ? 0 : rc == -EBUSY ? 12 : 27;
}

static int capacity_of(const void *image, size_t bytes, size_t *capacity) {
    if (!region_ok(image, bytes) || bytes < sizeof(ImageHeader))
        return 1;
    size_t payload = bytes - sizeof(ImageHeader);
    *capacity = payload / sizeof(CounterSample);
    return !*capacity || *capacity > MAX_SAMPLES || payload % sizeof(CounterSample);
}

static bool valid_plan(MetricPlan plan) {
    return plan.signature == PLAN_SIGNATURE && plan.mask > 0 && plan.mask < 32;
}

static int image_info(const uint8_t *data, size_t bytes, ImageHeader *header, size_t *capacity) {
    if (capacity_of(data, bytes, capacity))
        return 1;
    memcpy(header, data, sizeof *header);
    return !valid_plan(header->plan) || header->count > *capacity;
}

static int read_sample(const uint8_t *data, size_t bytes, size_t index, CounterSample *sample,
                       uint32_t *mask) {
    ImageHeader header;
    size_t capacity;
    if (image_info(data, bytes, &header, &capacity) || index >= header.count)
        return 1;
    memcpy(sample, data + sizeof header + index * sizeof *sample, sizeof *sample);
    *mask = header.plan.mask;
    return 0;
}

static int initialize(ProfilerInitialize *params) {
    (void)params;
    profiler.initialized = true;
    return 0;
}

static int deinitialize(ProfilerDeInitialize *params) {
    (void)params;
    profiler = (Profiler){0};
    return 0;
}

static int host_init(ProfilerHostInitialize *params) {
    if (params->profilerType != 1)
        return 27;
    if (!params->pChipName || !*params->pChipName)
        return 1;
    if (profiler.host)
        return 12;
    profiler.host = (void *)(atomic_fetch_add(&serial, 1) + 1);
    params->pHostObject = profiler.host;
    profiler.plan = (MetricPlan){PLAN_SIGNATURE, 0};
    return 0;
}

static int host_release(ProfilerHostDeinitialize *params) {
    if (!profiler.host || params->pHostObject != profiler.host)
        return 19;
    profiler.host = NULL;
    return 0;
}

static int add_metrics(ProfilerHostConfigAddMetrics *params) {
    if (!profiler.host || params->pHostObject != profiler.host)
        return 19;
    uint32_t mask;
    int rc = select_metrics(params->ppMetricNames, params->numMetrics, &mask, NULL, NULL);
    if (!rc)
        profiler.plan.mask |= mask;
    return rc;
}

static int config_size(ProfilerHostGetConfigImageSize *params) {
    if (!profiler.host || params->pHostObject != profiler.host)
        return 19;
    if (!profiler.plan.mask)
        return 1;
    params->configImageSize = sizeof(MetricPlan);
    return 0;
}

static int config_image(ProfilerHostGetConfigImage *params) {
    if (!profiler.host || params->pHostObject != profiler.host)
        return 19;
    if (!profiler.plan.mask || params->configImageSize < sizeof(MetricPlan) ||
        !region_ok(params->pConfigImage, sizeof(MetricPlan)))
        return 1;
    memcpy(params->pConfigImage, &profiler.plan, sizeof(MetricPlan));
    return 0;
}

static int passes(ProfilerHostGetNumOfPasses *params) {
    MetricPlan plan;
    if (params->configImageSize != sizeof plan || !region_ok(params->pConfigImage, sizeof plan))
        return 1;
    memcpy(&plan, params->pConfigImage, sizeof plan);
    if (!valid_plan(plan))
        return 27;
    params->numOfPasses = 1;
    return 0;
}

static int evaluate(ProfilerHostEvaluateToGpuValues *params) {
    if (!profiler.host || params->pHostObject != profiler.host)
        return 19;
    CounterSample sample;
    uint32_t mask;
    if (read_sample(params->pCounterDataImage, params->counterDataImageSize, params->rangeIndex,
                    &sample, &mask))
        return 1;
    return select_metrics(params->ppMetricNames, params->numMetrics, &mask, &sample,
                          params->pMetricValues);
}

static int availability(PmSamplingGetCounterAvailability *params) {
    if (params->deviceIndex > UINT32_MAX)
        return 1;
    rupti_counter_snapshot reading;
    int rc = snapshot(params->deviceIndex, &reading);
    if (rc)
        return rc;
    MetricPlan available = {PLAN_SIGNATURE, 31};
    if (params->pCounterAvailabilityImage) {
        if (params->counterAvailabilityImageSize < sizeof available ||
            !region_ok(params->pCounterAvailabilityImage, sizeof available))
            return 1;
        memcpy(params->pCounterAvailabilityImage, &available, sizeof available);
    }
    params->counterAvailabilityImageSize = sizeof available;
    return 0;
}

static int enable_pm(PmSamplingEnable *params) {
    if (!profiler.initialized || params->deviceIndex > UINT32_MAX)
        return 1;
    if (profiler.sampler)
        return 12;
    rupti_counter_snapshot reading;
    int rc = snapshot(params->deviceIndex, &reading);
    if (rc)
        return rc;
    profiler.device = params->deviceIndex;
    profiler.sampler = (void *)(atomic_fetch_add(&serial, 1) + 1);
    params->pPmSamplingObject = profiler.sampler;
    return 0;
}

static int disable_pm(PmSamplingDisable *params) {
    if (!profiler.sampler || params->pPmSamplingObject != profiler.sampler)
        return 19;
    profiler.sampler = NULL;
    profiler.running = profiler.stopped = false;
    profiler.config = (MetricPlan){0};
    return 0;
}

static int configure_pm(PmSamplingSetConfig *params) {
    if (!profiler.sampler || params->pPmSamplingObject != profiler.sampler)
        return 19;
    MetricPlan plan;
    if (profiler.running || !params->samplingInterval || !params->hardwareBufferSize ||
        params->configSize != sizeof plan || !region_ok(params->pConfig, sizeof plan))
        return 1;
    memcpy(&plan, params->pConfig, sizeof plan);
    if (!valid_plan(plan) || params->triggerMode != 1)
        return 27;
    profiler.config = plan;
    profiler.interval = params->samplingInterval;
    return 0;
}

static int start_pm(PmSamplingStart *params) {
    if (!profiler.sampler || params->pPmSamplingObject != profiler.sampler)
        return 19;
    if (profiler.running || profiler.stopped || !valid_plan(profiler.config))
        return 1;
    int rc = snapshot(profiler.device, &profiler.previous);
    if (!rc)
        profiler.running = true;
    return rc;
}

static int stop_pm(PmSamplingStop *params) {
    if (!profiler.sampler || params->pPmSamplingObject != profiler.sampler)
        return 19;
    if (!profiler.running)
        return 1;
    int rc = snapshot(profiler.device, &profiler.final);
    if (!rc) {
        profiler.running = false;
        profiler.stopped = true;
    }
    return rc;
}

static int data_size(PmSamplingGetCounterDataSize *params) {
    if (!profiler.sampler || params->pPmSamplingObject != profiler.sampler)
        return 19;
    if (!params->maxSamples || params->maxSamples > MAX_SAMPLES)
        return 1;
    uint32_t mask;
    int rc = select_metrics(params->pMetricNames, params->numMetrics, &mask, NULL, NULL);
    if (rc)
        return rc;
    params->counterDataSize = sizeof(ImageHeader) + params->maxSamples * sizeof(CounterSample);
    return 0;
}

static int init_data(PmSamplingCounterDataImageInitialize *params) {
    if (!profiler.sampler || params->pPmSamplingObject != profiler.sampler)
        return 19;
    size_t capacity;
    if (!valid_plan(profiler.config) ||
        capacity_of(params->pCounterData, params->counterDataSize, &capacity))
        return 1;
    ImageHeader header = {profiler.config, 0};
    memcpy(params->pCounterData, &header, sizeof header);
    return 0;
}

static int data_info(PmSamplingGetCounterDataInfo *params) {
    ImageHeader header;
    size_t capacity;
    if (image_info(params->pCounterDataImage, params->counterDataImageSize, &header, &capacity))
        return 1;
    params->numTotalSamples = capacity;
    params->numPopulatedSamples = params->numCompletedSamples = header.count;
    return 0;
}

static int sample_info(PmSamplingCounterDataGetSampleInfo *params) {
    if (!profiler.sampler || params->pPmSamplingObject != profiler.sampler)
        return 19;
    CounterSample sample;
    uint32_t mask;
    if (read_sample(params->pCounterDataImage, params->counterDataImageSize, params->sampleIndex,
                    &sample, &mask))
        return 1;
    params->startTimestamp = sample.start;
    params->endTimestamp = sample.end;
    return 0;
}

static int decode(PmSamplingDecodeData *params) {
    if (!profiler.sampler || params->pPmSamplingObject != profiler.sampler)
        return 19;
    ImageHeader header;
    size_t capacity;
    uint8_t *data = params->pCounterDataImage;
    if (image_info(data, params->counterDataImageSize, &header, &capacity) ||
        header.plan.mask != profiler.config.mask)
        return 1;
    params->overflow = 0;
    params->decodeStopReason = header.count == capacity ? 1 : 2;
    if (header.count == capacity || (!profiler.running && !profiler.stopped))
        return 0;
    rupti_counter_snapshot current = profiler.final;
    if (profiler.running) {
        int rc = snapshot(profiler.device, &current);
        if (rc)
            return rc;
    }
    if (current.time < profiler.previous.time)
        return 27;
    uint64_t duration = current.time - profiler.previous.time;
    if (profiler.running && duration < profiler.interval)
        return 0;
    if (duration) {
        CounterSample sample = {.start = profiler.previous.time, .end = current.time};
        counter_delta(profiler.previous.words, current.words, sample.delta);
        memcpy(data + sizeof header + header.count * sizeof sample, &sample, sizeof sample);
        ++header.count;
        memcpy(data, &header, sizeof header);
        profiler.previous = current;
    }
    profiler.stopped = false;
    return 0;
}

// structSize ends at the final field. Some versions omit new trailing fields.
#define PROFILER_ENTRY(Type, last, operation)                                                      \
    int cupti##Type(Type *params) {                                                                \
        if (in_fork_child() || INVALID_POINTER(params) ||                                          \
            params->structSize < offsetof(Type, last) + sizeof(params->last) || params->pPriv)     \
            return 1;                                                                              \
        if (!begin())                                                                              \
            return 12;                                                                             \
        if (atomic_exchange(&profiler_busy, true)) {                                               \
            finish();                                                                              \
            return 12;                                                                             \
        }                                                                                          \
        int saved = errno;                                                                         \
        int rc = operation(params);                                                                \
        profiler_busy = false;                                                                     \
        finish();                                                                                  \
        errno = saved;                                                                             \
        return rc;                                                                                 \
    }

PROFILER_ENTRY(ProfilerInitialize, pPriv, initialize)
PROFILER_ENTRY(ProfilerDeInitialize, pPriv, deinitialize)
PROFILER_ENTRY(ProfilerHostInitialize, pHostObject, host_init)
PROFILER_ENTRY(ProfilerHostDeinitialize, pHostObject, host_release)
PROFILER_ENTRY(ProfilerHostConfigAddMetrics, numMetrics, add_metrics)
PROFILER_ENTRY(ProfilerHostGetConfigImageSize, configImageSize, config_size)
PROFILER_ENTRY(ProfilerHostGetConfigImage, pConfigImage, config_image)
PROFILER_ENTRY(ProfilerHostGetNumOfPasses, numOfPasses, passes)
PROFILER_ENTRY(ProfilerHostEvaluateToGpuValues, pMetricValues, evaluate)
PROFILER_ENTRY(PmSamplingGetCounterAvailability, pCounterAvailabilityImage, availability)
PROFILER_ENTRY(PmSamplingEnable, pPmSamplingObject, enable_pm)
PROFILER_ENTRY(PmSamplingDisable, pPmSamplingObject, disable_pm)
PROFILER_ENTRY(PmSamplingSetConfig, triggerMode, configure_pm)
PROFILER_ENTRY(PmSamplingStart, pPmSamplingObject, start_pm)
PROFILER_ENTRY(PmSamplingStop, pPmSamplingObject, stop_pm)
PROFILER_ENTRY(PmSamplingGetCounterDataSize, counterDataSize, data_size)
PROFILER_ENTRY(PmSamplingCounterDataImageInitialize, pCounterData, init_data)
PROFILER_ENTRY(PmSamplingGetCounterDataInfo, numCompletedSamples, data_info)
PROFILER_ENTRY(PmSamplingCounterDataGetSampleInfo, endTimestamp, sample_info)
PROFILER_ENTRY(PmSamplingDecodeData, overflow, decode)
#undef PROFILER_ENTRY
