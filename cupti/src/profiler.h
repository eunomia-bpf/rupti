#include "profiler_params.h"

enum { PLAN_SIGNATURE = 0x52555032, MAX_SAMPLES = 65536, MAX_GPUS = 16, METRIC_COUNT = 21,
       DMA_DRAIN_BATCH = 256, DMA_DRAIN_ROUNDS = 16 };
enum { ALL_METRICS = (1u << METRIC_COUNT) - 1, BASIC_METRICS = 0x2b3 };
static const char *const metrics[METRIC_COUNT] = {
    "sm__cycles_active.sum",
    "sm__cycles_elapsed.sum",
    "sm__inst_issued.sum",
    "sm__warps_active.avg.pct_of_peak_sustained_active",
    "sm__pipe_tensor_cycles_active.sum",
    "sm__pipe_tensor_cycles_active.avg.pct_of_peak_sustained_elapsed",
    "l1tex__t_sectors.sum",
    "lts__t_sectors.sum",
    "lts__t_sector_hit_rate.pct",
    "dram__bytes.sum",
    "dram__bytes_read.sum",
    "dram__bytes_write.sum",
    "nvlrx__bytes.sum",
    "nvltx__bytes.sum",
    "pcie__read_bytes.sum",
    "pcie__write_bytes.sum",
    "smsp__warp_issue_stalled_long_scoreboard_per_warp_active.pct",
    "smsp__warp_issue_stalled_wait_per_warp_active.pct",
    "smsp__warp_issue_stalled_barrier_per_warp_active.pct",
    "smsp__warp_issue_stalled_short_scoreboard_per_warp_active.pct",
    "smsp__warp_issue_stalled_math_pipe_throttle_per_warp_active.pct",
};

__asm__(".hidden pm_metric\n.hidden pm_interval\n.hidden pm_index\n.hidden pm_catch_up");
extern double pm_metric(uint32_t, const uint32_t *, uint32_t);
extern bool pm_interval(uint64_t);
extern uint64_t pm_index(uint64_t, uint64_t);
extern bool pm_catch_up(uint64_t *, uint64_t, uint64_t, bool);
extern void counter_delta(const uint32_t *, const uint32_t *, uint32_t *);

enum { SAMPLE_WORDS = sizeof(CounterSample) / 8 };
_Static_assert(sizeof(CounterSample) == SAMPLE_WORDS * 8 && ATOMIC_LLONG_LOCK_FREE == 2,
               "atomic sample words");
typedef struct {
    _Atomic uint64_t sequence, words[SAMPLE_WORDS];
} SampleCell;
typedef struct {
    int (*full)(uint32_t, uint64_t (*)(void), rupti_full_snapshot *);
    int (*basic)(uint32_t, uint64_t (*)(void), rupti_counter_snapshot *);
    int (*close)(uint32_t);
    int (*stream_start)(uint32_t, uint64_t);
    int (*stream_stop)(uint32_t);
    int (*stream_drain)(uint32_t, rupti_full_snapshot *, size_t, size_t *, int *);
} Reader;
typedef struct {
    atomic_bool busy;
    _Atomic(void *) object;
    MetricPlan plan, config;
    bool running, stopped, continuous, dma_stream, dma_primed, dma_overflow;
    uint32_t device, available;
    uint64_t interval, capacity, consumed;
    Reader reader;
    rupti_full_snapshot previous;
    pthread_t worker;
    atomic_bool quit;
    atomic_int error;
    _Atomic uint64_t published;
    SampleCell *ring;
    rupti_full_snapshot *dma_batch;
} Profiler;

static Profiler profilers[MAX_GPUS], hosts[MAX_GPUS];
static atomic_bool profiler_initialized;

static bool region_ok(const void *data, size_t bytes) {
    return data && bytes <= INTPTR_MAX && (uintptr_t)data <= UINTPTR_MAX - bytes;
}

static int select_metrics(const char **names, size_t count, uint32_t *mask,
                          const CounterSample *sample, double *values) {
    if (!count || count > METRIC_COUNT || !region_ok(names, count * sizeof *names) ||
        (uintptr_t)names % _Alignof(char *))
        return 1;
    if (sample &&
        (!region_ok(values, count * sizeof *values) || (uintptr_t)values % _Alignof(double)))
        return 1;
    uint32_t selected = 0;
    double result[METRIC_COUNT];
    for (size_t i = 0; i < count; ++i) {
        if (!names[i])
            return 1;
        unsigned index = 0;
        while (index < METRIC_COUNT && strcmp(names[i], metrics[index]))
            ++index;
        if (index == METRIC_COUNT)
            return 27;
        selected |= 1u << index;
        if (sample)
            result[i] = pm_metric(index, sample->delta, sample->peak_warps);
    }
    if (sample) {
        if (selected & ~*mask)
            return 27;
        memcpy(values, result, count * sizeof *values);
    }
    *mask = selected;
    return 0;
}

static int capacity_of(const void *image, size_t bytes, size_t *capacity) {
    if (!region_ok(image, bytes) || bytes < sizeof(ImageHeader))
        return 1;
    size_t payload = bytes - sizeof(ImageHeader);
    *capacity = payload / sizeof(CounterSample);
    return !*capacity || *capacity > MAX_SAMPLES || payload % sizeof(CounterSample);
}

static bool valid_plan(MetricPlan plan) {
    return plan.signature == PLAN_SIGNATURE && plan.mask > 0 && plan.mask <= ALL_METRICS;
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

static int host_init(Profiler *p, ProfilerHostInitialize *params) {
    if (params->profilerType != 1)
        return 27;
    if (!params->pChipName || !*params->pChipName)
        return 1;
    if (p->object)
        return 12;
    p->object = (void *)(atomic_fetch_add(&serial, 1) + 1);
    params->pHostObject = p->object;
    p->plan = (MetricPlan){PLAN_SIGNATURE, 0};
    return 0;
}

static int host_release(Profiler *p, ProfilerHostDeinitialize *params) {
    (void)params;
    p->object = NULL;
    return 0;
}

static int add_metrics(Profiler *p, ProfilerHostConfigAddMetrics *params) {
    uint32_t mask;
    int rc = select_metrics(params->ppMetricNames, params->numMetrics, &mask, NULL, NULL);
    if (!rc)
        p->plan.mask |= mask;
    return rc;
}

static int config_size(Profiler *p, ProfilerHostGetConfigImageSize *params) {
    if (!p->plan.mask)
        return 1;
    params->configImageSize = sizeof(MetricPlan);
    return 0;
}

static int config_image(Profiler *p, ProfilerHostGetConfigImage *params) {
    if (!p->plan.mask || params->configImageSize < sizeof(MetricPlan) ||
        !region_ok(params->pConfigImage, sizeof(MetricPlan)))
        return 1;
    memcpy(params->pConfigImage, &p->plan, sizeof(MetricPlan));
    return 0;
}

static int passes(Profiler *p, ProfilerHostGetNumOfPasses *params) {
    (void)p;
    MetricPlan plan;
    if (params->configImageSize != sizeof plan || !region_ok(params->pConfigImage, sizeof plan))
        return 1;
    memcpy(&plan, params->pConfigImage, sizeof plan);
    if (!valid_plan(plan))
        return 27;
    params->numOfPasses = 1;
    return 0;
}

static int evaluate(Profiler *p, ProfilerHostEvaluateToGpuValues *params) {
    (void)p;
    CounterSample sample;
    uint32_t mask;
    if (read_sample(params->pCounterDataImage, params->counterDataImageSize, params->rangeIndex,
                    &sample, &mask))
        return 1;
    return select_metrics(params->ppMetricNames, params->numMetrics, &mask, &sample,
                          params->pMetricValues);
}

static int data_size(Profiler *p, PmSamplingGetCounterDataSize *params) {
    if (!params->maxSamples || params->maxSamples > MAX_SAMPLES)
        return 1;
    uint32_t mask;
    int rc = select_metrics(params->pMetricNames, params->numMetrics, &mask, NULL, NULL);
    if (rc)
        return rc;
    if (mask & ~p->available)
        return 27;
    params->counterDataSize = sizeof(ImageHeader) + params->maxSamples * sizeof(CounterSample);
    return 0;
}

static int init_data(Profiler *p, PmSamplingCounterDataImageInitialize *params) {
    size_t capacity;
    if (!valid_plan(p->config) ||
        capacity_of(params->pCounterData, params->counterDataSize, &capacity))
        return 1;
    ImageHeader header = {p->config, 0};
    memcpy(params->pCounterData, &header, sizeof header);
    return 0;
}

static int data_info(Profiler *p, PmSamplingGetCounterDataInfo *params) {
    (void)p;
    ImageHeader header;
    size_t capacity;
    if (image_info(params->pCounterDataImage, params->counterDataImageSize, &header, &capacity))
        return 1;
    params->numTotalSamples = capacity;
    params->numPopulatedSamples = params->numCompletedSamples = header.count;
    return 0;
}

static int sample_info(Profiler *p, PmSamplingCounterDataGetSampleInfo *params) {
    (void)p;
    CounterSample sample;
    uint32_t mask;
    if (read_sample(params->pCounterDataImage, params->counterDataImageSize, params->sampleIndex,
                    &sample, &mask))
        return 1;
    params->startTimestamp = sample.start;
    params->endTimestamp = sample.end;
    return 0;
}



static int pm_status(int rc) {
    if (rc == -EACCES || rc == -EPERM || rc == 0x1b || rc == 0x6b)
        return 35;
    return rc == 0 ? 0 : rc == -EBUSY ? 12 : 27;
}

static uint64_t pm_clock(void) {
    return clock_ns(CLOCK_MONOTONIC_RAW);
}

static int snapshot(Reader *reader, uint32_t ordinal, rupti_full_snapshot *out) {
    if (reader->full)
        return reader->full(ordinal, pm_clock, out);
    rupti_counter_snapshot basic;
    int rc = reader->basic(ordinal, pm_clock, &basic);
    if (!rc) {
        *out = (rupti_full_snapshot){.time = basic.time};
        memcpy(out->words, basic.words, sizeof basic.words);
    }
    return rc;
}

static int close_reader(Reader *r, uint32_t ordinal) {
    return r->close ? pm_status(r->close(ordinal)) : 0;
}

// Resolve only during Enable or an availability query. Pin the provider while
// a worker can call it. An already attached provider has first refusal.
static int open_reader(uint32_t ordinal, Reader *r, uint32_t *available) {
    static _Atomic(void *) full, basic, auto_open, auto_close, s_start, s_stop, s_drain;
    void *lib = NULL;
    *r = (Reader){0};
    r->full = load_symbol(&full, "rupti_pm_snapshot_full", "librupti.so");
    r->basic = load_symbol(&basic, "rupti_pm_snapshot", "librupti.so");
    if (!r->full && !r->basic) {
        lib = dlopen("librupti.so", RTLD_NOW | RTLD_LOCAL | RTLD_NODELETE);
        if (!lib)
            return access("/dev/nvidiactl", R_OK | W_OK) && errno == EACCES ? 35 : 27;
        r->full = load_symbol(&full, "rupti_pm_snapshot_full", "librupti.so");
        r->basic = load_symbol(&basic, "rupti_pm_snapshot", "librupti.so");
        dlclose(lib);
        if (!r->full && !r->basic)
            return 27;
    }
    r->stream_start = load_symbol(&s_start, "rupti_pm_stream_start", "librupti.so");
    r->stream_stop = load_symbol(&s_stop, "rupti_pm_stream_stop", "librupti.so");
    r->stream_drain = load_symbol(&s_drain, "rupti_pm_stream_drain", "librupti.so");
    rupti_full_snapshot reading = {0};
    int rc = snapshot(r, ordinal, &reading);
    if (rc == -ENODEV) {
        int (*start)(uint32_t) = load_symbol(&auto_open, "rupti_pm_auto_open", "librupti.so");
        int (*stop)(uint32_t) = load_symbol(&auto_close, "rupti_pm_auto_close", "librupti.so");
        if (!start || !stop)
            return 27;
        rc = start(ordinal);
        if (!rc) {
            r->close = stop;
            rc = snapshot(r, ordinal, &reading);
            if (rc)
                close_reader(r, ordinal);
        }
    }
    *available = reading.peak_warps ? ALL_METRICS : BASIC_METRICS;
    return pm_status(rc);
}

static int availability(Profiler *p, PmSamplingGetCounterAvailability *params) {
    MetricPlan available = {PLAN_SIGNATURE, p->available};
    if (!p->object) {
        Reader temporary;
        int rc = open_reader(params->deviceIndex, &temporary, &available.mask);
        if (!rc)
            rc = close_reader(&temporary, params->deviceIndex);
        if (rc)
            return rc;
    }
    if (params->pCounterAvailabilityImage) {
        if (params->counterAvailabilityImageSize < sizeof available ||
            !region_ok(params->pCounterAvailabilityImage, sizeof available))
            return 1;
        memcpy(params->pCounterAvailabilityImage, &available, sizeof available);
    }
    params->counterAvailabilityImageSize = sizeof available;
    return 0;
}

static int enable_pm(Profiler *p, PmSamplingEnable *params) {
    if (!profiler_initialized)
        return 1;
    if (p->object)
        return 12;
    int rc = open_reader(params->deviceIndex, &p->reader, &p->available);
    if (rc)
        return rc;
    p->device = params->deviceIndex;
    p->object = (void *)(atomic_fetch_add(&serial, 1) + 1);
    params->pPmSamplingObject = p->object;
    return 0;
}

static int configure_pm(Profiler *p, PmSamplingSetConfig *params) {
    MetricPlan plan;
    if (p->running || p->stopped || !params->samplingInterval || !params->hardwareBufferSize ||
        params->configSize != sizeof plan || !region_ok(params->pConfig, sizeof plan))
        return 1;
    memcpy(&plan, params->pConfig, sizeof plan);
    if (!valid_plan(plan) || params->triggerMode > 1 || (plan.mask & ~p->available))
        return 27;
    bool continuous = params->triggerMode == 0;
    if (continuous && !pm_interval(params->samplingInterval))
        return 1;
    size_t cap = continuous ? params->hardwareBufferSize / sizeof(CounterSample) : 1;
    if (!cap)
        return 1;
    p->capacity = cap > MAX_SAMPLES ? MAX_SAMPLES : cap;
    p->continuous = continuous;
    p->config = plan;
    p->interval = params->samplingInterval;
    return 0;
}

// A single producer marks the cell invalid before overwriting its atomic
// payload. A reader accepts it only if the sequence matches on both sides.
// Sequential consistency also orders invalidation against payload accesses.
static void publish_sample(Profiler *p, const CounterSample *sample) {
    uint64_t n = p->published, words[SAMPLE_WORDS];
    SampleCell *c = &p->ring[pm_index(n, p->capacity)];
    memcpy(words, sample, sizeof words);
    c->sequence = 0;
    for (unsigned i = 0; i < SAMPLE_WORDS; ++i)
        c->words[i] = words[i];
    c->sequence = n + 1;
    p->published = n + 1;
}

static bool copy_sample(Profiler *p, uint8_t *out) {
    uint64_t seq = p->consumed, words[SAMPLE_WORDS];
    SampleCell *c = &p->ring[pm_index(seq, p->capacity)];
    if (c->sequence != seq + 1)
        return false;
    for (unsigned i = 0; i < SAMPLE_WORDS; ++i)
        words[i] = c->words[i];
    if (c->sequence != seq + 1)
        return false;
    memcpy(out, words, sizeof words);
    ++p->consumed;
    return true;
}

static int collect_sample(Profiler *p, bool partial) {
    rupti_full_snapshot current;
    int rc = snapshot(&p->reader, p->device, &current);
    if (rc)
        return pm_status(rc);
    if (current.time < p->previous.time || current.peak_warps != p->previous.peak_warps)
        return 27;
    uint64_t duration = current.time - p->previous.time;
    if (!duration || (!partial && duration < p->interval))
        return 0;
    CounterSample sample = {.start = p->previous.time, .end = current.time,
                            .peak_warps = current.peak_warps};
    counter_delta(p->previous.words, current.words, sample.delta);
    for (unsigned i = 5; i < 20; ++i)
        sample.delta[i] = current.words[i] - p->previous.words[i];
    publish_sample(p, &sample);
    p->previous = current;
    return 0;
}

static void *sample_worker(void *arg) {
    Profiler *p = arg;
    uint64_t deadline = clock_ns(CLOCK_MONOTONIC);
    while (!p->quit && !in_fork_child()) {
        deadline += p->interval;
        struct timespec wake = {deadline / 1000000000, deadline % 1000000000};
        int rc;
        do {
            rc = clock_nanosleep(CLOCK_MONOTONIC, TIMER_ABSTIME, &wake, NULL);
        } while (rc == EINTR && !p->quit);
        if (p->quit || in_fork_child())
            break;
        rc = rc ? 27 : collect_sample(p, true);
        if (rc) {
            p->error = rc;
            break;
        }
        uint64_t now = clock_ns(CLOCK_MONOTONIC);
        if (now > deadline)
            deadline += (now - deadline) / p->interval * p->interval;
    }
    return NULL;
}

static void release_ring(Profiler *p) {
    if (p->ring)
        munmap(p->ring, p->capacity * sizeof(SampleCell));
    p->ring = NULL;
    if (p->dma_batch)
        munmap(p->dma_batch, DMA_DRAIN_BATCH * sizeof(rupti_full_snapshot));
    p->dma_batch = NULL;
    p->stopped = false;
}

static int drain_dma_samples(Profiler *p, bool *overflow_out) {
    if (!p->dma_stream || !p->reader.stream_drain || !p->dma_batch)
        return 0;
    rupti_full_snapshot *batch = p->dma_batch;
    for (unsigned round = 0; round < DMA_DRAIN_ROUNDS; ++round) {
        size_t count = 0;
        int ov = 0;
        int rc = p->reader.stream_drain(p->device, batch, DMA_DRAIN_BATCH, &count, &ov);
        if (rc)
            return pm_status(rc);
        if (ov) {
            *overflow_out = true;
            p->dma_primed = false;
        }
        for (size_t i = 0; i < count; ++i) {
            if (!p->dma_primed) {
                p->previous = batch[i];
                p->dma_primed = true;
                continue;
            }
            if (batch[i].time <= p->previous.time)
                continue;
            CounterSample sample = {
                .start = p->previous.time,
                .end = batch[i].time,
                .peak_warps = batch[i].peak_warps,
            };
            counter_delta(p->previous.words, batch[i].words, sample.delta);
            for (unsigned w = 5; w < 20; ++w)
                sample.delta[w] = batch[i].words[w] - p->previous.words[w];
            publish_sample(p, &sample);
            p->previous = batch[i];
        }
        if (count < DMA_DRAIN_BATCH)
            break;
    }
    return 0;
}

static int start_pm(Profiler *p, PmSamplingStart *params) {
    (void)params;
    if (p->running || p->stopped || !valid_plan(p->config))
        return 1;
    int rc = snapshot(&p->reader, p->device, &p->previous);
    if (rc)
        return pm_status(rc);
    if (!p->previous.peak_warps && (p->config.mask & ~BASIC_METRICS))
        return 27;
    size_t bytes = p->capacity * sizeof(SampleCell);
    SampleCell *ring = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (ring == MAP_FAILED)
        return 2;
    for (size_t i = 0; i < p->capacity; ++i) {
        atomic_init(&ring[i].sequence, 0);
        for (unsigned j = 0; j < SAMPLE_WORDS; ++j)
            atomic_init(&ring[i].words[j], 0);
    }
    p->ring = ring;
    p->consumed = p->published = 0;
    p->quit = false;
    p->error = 0;
    p->dma_stream = false;
    p->dma_primed = false;
    p->dma_overflow = false;
    p->dma_overflow = false;
    if (p->continuous) {
        bool hw_ok = p->reader.stream_start && p->reader.stream_stop && p->reader.stream_drain &&
                     p->reader.stream_start(p->device, p->interval) == 0;
        if (hw_ok) {
            rupti_full_snapshot *batch =
                mmap(NULL, DMA_DRAIN_BATCH * sizeof(rupti_full_snapshot), PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (batch == MAP_FAILED) {
                p->reader.stream_stop(p->device);
                release_ring(p);
                return 2;
            }
            p->dma_batch = batch;
            p->dma_stream = true;
        } else if (pthread_create(&p->worker, NULL, sample_worker, p)) {
            release_ring(p);
            return 2;
        }
    }
    p->running = true;
    return 0;
}

static int stop_worker(Profiler *p) {
    if (p->running && p->continuous) {
        if (p->dma_stream) {
            if (p->reader.stream_stop)
                p->reader.stream_stop(p->device);
        } else {
            p->quit = true;
            if (pthread_join(p->worker, NULL))
                return 12;
        }
    }
    p->running = false;
    return 0;
}

static int stop_pm(Profiler *p, PmSamplingStop *params) {
    (void)params;
    if (!p->running)
        return 1;
    int rc = stop_worker(p);
    if (rc)
        return rc;
    p->stopped = true;
    if (p->dma_stream) {
        bool dma_ov = false;
        int drc = drain_dma_samples(p, &dma_ov);
        p->dma_overflow |= dma_ov;
        if (drc && !p->error)
            p->error = drc;
    }
    if (p->error)
        return p->error;
    return !p->continuous || !p->published ? collect_sample(p, true) : 0;
}

static int disable_pm(Profiler *p, PmSamplingDisable *params) {
    (void)params;
    int rc = stop_worker(p);
    if (rc)
        return rc;
    p->dma_stream = false;
    p->dma_primed = false;
    release_ring(p);
    rc = close_reader(&p->reader, p->device);
    p->object = NULL;
    p->config = (MetricPlan){0};
    return rc;
}

static int decode(Profiler *p, PmSamplingDecodeData *params) {
    ImageHeader header;
    size_t capacity;
    uint8_t *data = params->pCounterDataImage;
    if (image_info(data, params->counterDataImageSize, &header, &capacity) ||
        header.plan.mask != p->config.mask)
        return 1;
    params->overflow = 0;
    params->decodeStopReason = header.count == capacity ? 1 : 2;
    if (!p->running && !p->stopped)
        return 0;
    bool dma_ov = false;
    if (p->dma_stream) {
        int drc = drain_dma_samples(p, &dma_ov);
        if (drc)
            return drc;
    } else if (p->running && !p->continuous && header.count < capacity) {
        int rc = collect_sample(p, false);
        if (rc)
            return rc;
    }
    uint64_t end = p->published;
    bool latched_ov = p->dma_overflow;
    p->dma_overflow = false;
    params->overflow = pm_catch_up(&p->consumed, end, p->capacity, false) || dma_ov || latched_ov;
    while (p->consumed < end && header.count < capacity) {
        if (!copy_sample(p, data + sizeof header + header.count * sizeof(CounterSample))) {
            params->overflow = 1;
            break;
        }
        ++header.count;
    }
    memcpy(data, &header, sizeof header);
    params->decodeStopReason = header.count == capacity ? 1 : 2;
    if (p->stopped && p->consumed == end)
        release_ring(p);
    return p->error;
}

static int initialize(Profiler *p, ProfilerInitialize *params) {
    (void)p;
    (void)params;
    profiler_initialized = true;
    return 0;
}

static int profiler_cleanup(void) {
    int rc = 0;
    profiler_initialized = false;
    for (unsigned i = 0; i < MAX_GPUS; ++i) {
        if (profilers[i].object) {
            int status = disable_pm(&profilers[i], NULL);
            if (!rc)
                rc = status;
        }
        hosts[i].object = NULL;
    }
    return rc;
}

__attribute__((destructor)) static void pm_unload(void) {
    if (!in_fork_child())
        profiler_cleanup();
}

static int deinitialize(Profiler *p, ProfilerDeInitialize *params) {
    (void)p;
    (void)params;
    unsigned n = 0;
    Profiler *held[2 * MAX_GPUS];
    for (unsigned i = 0; i < MAX_GPUS; ++i) {
        if (atomic_exchange(&hosts[i].busy, true))
            break;
        held[n++] = &hosts[i];
        if (atomic_exchange(&profilers[i].busy, true))
            break;
        held[n++] = &profilers[i];
    }
    int rc = n == 2 * MAX_GPUS ? profiler_cleanup() : 12;
    while (n)
        held[--n]->busy = false;
    return rc;
}

static int claim_device(Profiler **slot, size_t ordinal) {
    if (ordinal >= MAX_GPUS)
        return 1;
    *slot = &profilers[ordinal];
    return atomic_exchange(&(*slot)->busy, true) ? 12 : 0;
}

static int claim_object(Profiler **slot, Profiler *table, void *object) {
    if (!object)
        return 19;
    for (unsigned i = 0; i < MAX_GPUS; ++i) {
        Profiler *p = &table[i];
        if (p->object != object)
            continue;
        if (atomic_exchange(&p->busy, true))
            return 12;
        // A concurrent release can invalidate the handle during lookup.
        if (p->object != object) {
            p->busy = false;
            return 19;
        }
        *slot = p;
        return 0;
    }
    return 19;
}

static int reserve_host(Profiler **slot) {
    for (unsigned i = 0; i < MAX_GPUS; ++i) {
        Profiler *p = &hosts[i];
        if (!p->object && !atomic_exchange(&p->busy, true)) {
            if (!p->object) {
                *slot = p;
                return 0;
            }
            p->busy = false;
        }
    }
    return 12;
}

// structSize ends at the final field, including for older toolkit versions.
#define PROFILER_ENTRY(Type, last, operation, claim)                                           \
    int cupti##Type(Type *params) {                                                            \
        if (in_fork_child() || INVALID_POINTER(params) ||                                      \
            params->structSize < offsetof(Type, last) + sizeof(params->last) || params->pPriv) \
            return 1;                                                                          \
        if (!begin())                                                                          \
            return 12;                                                                         \
        Profiler *slot = NULL;                                                                 \
        int saved = errno;                                                                     \
        int rc = claim;                                                                        \
        if (!rc) {                                                                             \
            rc = operation(slot, params);                                                      \
            if (slot)                                                                          \
                slot->busy = false;                                                            \
        }                                                                                      \
        finish();                                                                              \
        errno = saved;                                                                         \
        return rc;                                                                             \
    }

#define HOST_SLOT claim_object(&slot, hosts, params->pHostObject)
#define SAMPLER_SLOT claim_object(&slot, profilers, params->pPmSamplingObject)
#define DEVICE_SLOT claim_device(&slot, params->deviceIndex)
PROFILER_ENTRY(ProfilerInitialize, pPriv, initialize, 0)
PROFILER_ENTRY(ProfilerDeInitialize, pPriv, deinitialize, 0)
PROFILER_ENTRY(ProfilerHostInitialize, pHostObject, host_init, reserve_host(&slot))
PROFILER_ENTRY(ProfilerHostDeinitialize, pHostObject, host_release, HOST_SLOT)
PROFILER_ENTRY(ProfilerHostConfigAddMetrics, numMetrics, add_metrics, HOST_SLOT)
PROFILER_ENTRY(ProfilerHostGetConfigImageSize, configImageSize, config_size, HOST_SLOT)
PROFILER_ENTRY(ProfilerHostGetConfigImage, pConfigImage, config_image, HOST_SLOT)
PROFILER_ENTRY(ProfilerHostGetNumOfPasses, numOfPasses, passes, 0)
PROFILER_ENTRY(ProfilerHostEvaluateToGpuValues, pMetricValues, evaluate, HOST_SLOT)
PROFILER_ENTRY(PmSamplingGetCounterAvailability, pCounterAvailabilityImage, availability, DEVICE_SLOT)
PROFILER_ENTRY(PmSamplingEnable, pPmSamplingObject, enable_pm, DEVICE_SLOT)
PROFILER_ENTRY(PmSamplingDisable, pPmSamplingObject, disable_pm, SAMPLER_SLOT)
PROFILER_ENTRY(PmSamplingSetConfig, triggerMode, configure_pm, SAMPLER_SLOT)
PROFILER_ENTRY(PmSamplingStart, pPmSamplingObject, start_pm, SAMPLER_SLOT)
PROFILER_ENTRY(PmSamplingStop, pPmSamplingObject, stop_pm, SAMPLER_SLOT)
PROFILER_ENTRY(PmSamplingGetCounterDataSize, counterDataSize, data_size, SAMPLER_SLOT)
PROFILER_ENTRY(PmSamplingCounterDataImageInitialize, pCounterData, init_data, SAMPLER_SLOT)
PROFILER_ENTRY(PmSamplingGetCounterDataInfo, numCompletedSamples, data_info, 0)
PROFILER_ENTRY(PmSamplingCounterDataGetSampleInfo, endTimestamp, sample_info, SAMPLER_SLOT)
PROFILER_ENTRY(PmSamplingDecodeData, overflow, decode, SAMPLER_SLOT)
#undef DEVICE_SLOT
#undef SAMPLER_SLOT
#undef HOST_SLOT
#undef PROFILER_ENTRY
