#include "cupti_test.h"
#include "profiler_params.h"
#include <stdatomic.h>
#include <pthread.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifdef PM_PROVIDER
// GPUs 0 and 1 have borrowed collectors. Higher ordinals require automatic setup.
static atomic_uint ticks[16];
static atomic_int opened[16];

int rupti_pm_auto_open(uint32_t ordinal) {
    assert(ordinal >= 2 && ordinal < 16);
    if (ordinal == 2)
        return -EACCES;
    if (ordinal == 3)
        return -ENOTSUP;
    assert(!atomic_exchange(&opened[ordinal], 1));
    return 0;
}
int rupti_pm_auto_close(uint32_t ordinal) {
    assert(ordinal && atomic_exchange(&opened[ordinal], 0));
    return 0;
}
int rupti_pm_snapshot_full(uint32_t ordinal, Q (*now)(void), rupti_full_snapshot *out) {
    if (ordinal >= 2) {
        assert(!opened[ordinal]); // Never read domain clocks after auto-open.
        return -ENODEV;
    }
    assert(now());
    static const U increments[20] = {10, 5, 80, 90, 20, 15, 100, 50, 60, 40,
                                     50, 11, 12, 13, 14, 15, 16, 17, 18, 19};
    U tick = ++ticks[ordinal];
    out->time = (Q)tick * 100000 + ordinal;
    out->peak_warps = 20;
    for (U i = 0; i < 20; ++i)
        out->words[i] = (tick - 4) * increments[i] * (ordinal + 1);
    return 0;
}

// GPU 4 exercises autonomous hardware PMA DMA streaming: 256-snapshot batch
// drain verification + hardware overflow latching across stop_pm() -> decode().
static atomic_uint dma_pending;
static atomic_uint dma_seq;
static atomic_uint dma_drain_calls;
static atomic_int dma_overflow_on_stop;
static atomic_int dma_started;

int rupti_pm_stream_start(uint32_t ordinal, uint64_t interval_ns) {
    if (ordinal == 5 || ordinal == 6) {
        assert(opened[ordinal]);
        assert(interval_ns == 100000000);
        ++ticks[ordinal];
        return ordinal == 5 ? -ENOTSUP : 0;
    }
    if (ordinal != 4)
        return -ENOTSUP;
    assert(interval_ns == 100000);
    atomic_store(&dma_started, 1);
    atomic_store(&dma_seq, 0);
    atomic_store(&dma_drain_calls, 0);
    // Queue 300 snapshots so a 256-sample batch drains them in 2 calls (256 + 44)!
    atomic_store(&dma_pending, 300);
    atomic_store(&dma_overflow_on_stop, 0);
    return 0;
}
int rupti_pm_stream_stop(uint32_t ordinal) {
    if (ordinal == 6) {
        assert(opened[ordinal]);
        return 0;
    }
    if (ordinal != 4)
        return -ENOTSUP;
    // 300 queued snapshots must have drained in exactly 2 calls (256 + 44), not 38 calls at batch=8!
    assert(atomic_load(&dma_drain_calls) == 2);
    atomic_store(&dma_started, 0);
    // Trigger a hardware PMA overflow right as stop_pm() drains!
    atomic_store(&dma_overflow_on_stop, 1);
    return 0;
}
int rupti_pm_stream_drain(uint32_t ordinal, rupti_full_snapshot *out, size_t max_out,
                          size_t *count_out, int *overflow_out) {
    if (ordinal == 6) {
        assert(opened[ordinal]);
        *count_out = 0;
        *overflow_out = 0;
        return 0;
    }
    if (ordinal != 4)
        return -ENOTSUP;
    // Verify drain batch size was increased to 256 (not 8)!
    assert(max_out == 256);
    atomic_fetch_add(&dma_drain_calls, 1);
    if (atomic_exchange(&dma_overflow_on_stop, 0)) {
        *count_out = 0;
        *overflow_out = 1;
        return 0;
    }
    *overflow_out = 0;
    static const U inc[20] = {10, 5, 80, 90, 20, 15, 100, 50, 60, 40,
                              50, 11, 12, 13, 14, 15, 16, 17, 18, 19};
    size_t n = 0;
    while (n < max_out) {
        U rem = atomic_load(&dma_pending);
        if (!rem)
            break;
        if (!atomic_compare_exchange_weak(&dma_pending, &rem, rem - 1))
            continue;
        U seq = atomic_fetch_add(&dma_seq, 1) + 1;
        out[n].time = (Q)seq * 100000;
        out[n].peak_warps = 20;
        // Simulate 2 PMA_TAG_SM0 partitions aggregated into words[4] (Issue #72).
        out[n].reserved = 2;
        for (U w = 0; w < 20; ++w)
            out[n].words[w] = seq * inc[w];
        ++n;
    }
    *count_out = n;
    return 0;
}

int cuDeviceGetAttribute(int *out, int attr, int device) {
    if (attr != 13 || device == 7)
        return 1;
    *out = device == 8 ? 0 : device == 9 ? -1 : 2000000;
    return 0;
}

int pm_state(U device, U starts) {
    assert(ticks[device] == starts);
    return opened[device];
}
#else
static const char *names[] = {
    "sm__cycles_active.sum", "sm__cycles_elapsed.sum", "sm__inst_issued.sum",
    "sm__warps_active.avg.pct_of_peak_sustained_active",
    "sm__pipe_tensor_cycles_active.sum",
    "sm__pipe_tensor_cycles_active.avg.pct_of_peak_sustained_elapsed",
    "l1tex__t_sectors.sum", "lts__t_sectors.sum", "lts__t_sector_hit_rate.pct",
    "dram__bytes.sum", "dram__bytes_read.sum", "dram__bytes_write.sum",
    "nvlrx__bytes.sum", "nvltx__bytes.sum", "pcie__read_bytes.sum", "pcie__write_bytes.sum",
    "smsp__warp_issue_stalled_long_scoreboard_per_warp_active.pct",
    "smsp__warp_issue_stalled_wait_per_warp_active.pct",
    "smsp__warp_issue_stalled_barrier_per_warp_active.pct",
    "smsp__warp_issue_stalled_short_scoreboard_per_warp_active.pct",
    "smsp__warp_issue_stalled_math_pipe_throttle_per_warp_active.pct",
};

static pthread_barrier_t barrier;

static void *stream(void *arg) {
    uintptr_t gpu = (uintptr_t)arg;
    ProfilerHostInitialize host = {sizeof host, NULL, 1, "GB100", NULL, NULL};
    assert(!cuptiProfilerHostInitialize(&host));
    void *h = host.pHostObject;
    ProfilerHostConfigAddMetrics metrics = {sizeof metrics, NULL, h, names, 21};
    assert(!cuptiProfilerHostConfigAddMetrics(&metrics));
    uint8_t config[sizeof(MetricPlan)];
    ProfilerHostGetConfigImage image = {sizeof image, NULL, h, sizeof config, config};
    assert(!cuptiProfilerHostGetConfigImage(&image));
    PmSamplingEnable enable = {sizeof enable, NULL, gpu, NULL};
    assert(!cuptiPmSamplingEnable(&enable));
    void *obj = enable.pPmSamplingObject;
    assert(cuptiPmSamplingEnable(&enable) == 12);
    PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof config, config,
                               2 * sizeof(CounterSample), 49999, 1, 0};
    assert(cuptiPmSamplingSetConfig(&set) == 1);
    set.samplingInterval = 100000001;
    assert(cuptiPmSamplingSetConfig(&set) == 1);
    set.samplingInterval = gpu ? 50000 : 1000000;
    assert(!cuptiPmSamplingSetConfig(&set));
    PmSamplingGetCounterDataSize size = {sizeof size, NULL, obj, names, 21, 2, 0};
    assert(!cuptiPmSamplingGetCounterDataSize(&size));
    uint8_t data[sizeof(ImageHeader) + 2 * sizeof(CounterSample)];
    assert(size.counterDataSize == sizeof data);
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof data, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingStart start = {sizeof start, NULL, obj};
    assert(!cuptiPmSamplingStart(&start));
    pthread_barrier_wait(&barrier);
    if (!gpu) {
        pid_t pid = fork();
        assert(pid >= 0);
        if (!pid)
            _exit(cuptiPmSamplingStart(&start) == 1 ? 0 : 1);
        int status;
        assert(waitpid(pid, &status, 0) == pid && WIFEXITED(status) && !WEXITSTATUS(status));
    }
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof data, 0, 0};
    // Wait for the producer to wrap at least once, even on a loaded host.
    for (int i = 0; i < 50 && !decode.overflow; i++) {
        usleep(10000);
        assert(!cuptiPmSamplingDecodeData(&decode));
    }
    assert(decode.overflow);
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    assert(!cuptiPmSamplingStop(&stop));
    assert(!cuptiPmSamplingDecodeData(&decode));
    PmSamplingGetCounterDataInfo info = {sizeof info, NULL, data, sizeof data, 0, 0, 0};
    assert(!cuptiPmSamplingGetCounterDataInfo(&info));
    assert(info.numCompletedSamples == 2);
    uint64_t last = 0;
    for (unsigned i = 0; i < 2; ++i) {
        PmSamplingCounterDataGetSampleInfo sample = {sizeof sample, NULL, obj, data,
                                                     sizeof data, i, 0, 0};
        assert(!cuptiPmSamplingCounterDataGetSampleInfo(&sample));
        assert(sample.startTimestamp >= last && sample.startTimestamp % 100000 == gpu);
        assert(sample.endTimestamp - sample.startTimestamp == 100000);
        last = sample.endTimestamp;
    }
    double x = gpu + 1, expected[] = {10*x, 20*x, 15*x, 50, 5*x, 25, 50*x, 80*x, 75, 90*x,
                                     40*x, 50*x, 11*x, 12*x, 13*x, 14*x, 15, 16, 17, 18, 19};
    double result[21] = {0};
    ProfilerHostEvaluateToGpuValues eval = {sizeof eval, NULL, h, data, sizeof data,
                                           0, names, 21, result};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&eval));
    for (unsigned i = 0; i < 21; ++i)
        assert(result[i] == expected[i]);
    // Disable must join a live producer even without Stop.
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(!cuptiPmSamplingEnable(&enable));
    obj = enable.pPmSamplingObject;
    set.pPmSamplingObject = start.pPmSamplingObject = obj;
    assert(!cuptiPmSamplingSetConfig(&set));
    assert(!cuptiPmSamplingStart(&start));
    // Reconfiguring or double-starting while sample_worker is live must return 1 without aliasing.
    assert(cuptiPmSamplingSetConfig(&set) == 1);
    assert(cuptiPmSamplingStart(&start) == 1);
    PmSamplingDisable disable = {sizeof disable, NULL, obj};
    assert(!cuptiPmSamplingDisable(&disable));
    assert(cuptiPmSamplingStart(&start) == 19);
    ProfilerHostDeinitialize release = {sizeof release, NULL, h};
    assert(!cuptiProfilerHostDeinitialize(&release));
    return NULL;
}

static uint64_t monotonic_ns(void) {
    struct timespec t;
    assert(!clock_gettime(CLOCK_MONOTONIC, &t));
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void check_missing_clock(U gpu) {
    PmSamplingEnable enable = {sizeof enable, NULL, gpu, NULL};
    assert(!cuptiPmSamplingEnable(&enable));
    void *obj = enable.pPmSamplingObject;
    MetricPlan plan = {0x52555032, 1};
    PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                               4096, 100000000, 0, 0};
    assert(cuptiPmSamplingSetConfig(&set) == 27);
    set.triggerMode = 1;
    assert(!cuptiPmSamplingSetConfig(&set));
    if (gpu == 0) {
        // A borrowed collector sleeps in the polling worker until Stop.
        PmSamplingStart start = {sizeof start, NULL, obj};
        PmSamplingStop stop = {sizeof stop, NULL, obj};
        assert(!cuptiPmSamplingStart(&start));
        usleep(10000);
        uint64_t before = monotonic_ns();
        assert(!cuptiPmSamplingStop(&stop));
        assert(monotonic_ns() - before < 50000000);
        uint8_t data[sizeof(ImageHeader) + sizeof(CounterSample)];
        PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof data, data};
        assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
        PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof data, 0, 0};
        assert(!cuptiPmSamplingDecodeData(&decode));
        PmSamplingGetCounterDataInfo info = {sizeof info, NULL, data, sizeof data, 0, 0, 0};
        assert(!cuptiPmSamplingGetCounterDataInfo(&info));
        assert(!decode.overflow && info.numCompletedSamples == 1);
    }
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_auto_dma(void) {
    void *provider = dlopen("librupti.so", RTLD_NOW | RTLD_GLOBAL);
    assert(provider);
    int (*state)(U, U) = dlsym(provider, "pm_state");
    assert(state);
    // Attribute query failure, zero rate and negative rate.
    for (U gpu = 7; gpu <= 9; ++gpu)
        check_missing_clock(gpu);
    for (U gpu = 5; gpu <= 6; ++gpu) {
        U starts = 0;
        for (U mode = 0; mode <= 1; ++mode) {
            PmSamplingEnable enable = {sizeof enable, NULL, gpu, NULL};
            assert(!cuptiPmSamplingEnable(&enable));
            void *obj = enable.pPmSamplingObject;
            MetricPlan plan = {0x52555032, 1};
            PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                                       4096, 100000, 2, 0};
            assert(cuptiPmSamplingSetConfig(&set) == 1);
            set.triggerMode = mode;
            set.samplingInterval = mode ? 100000001 : 200000002;
            assert(cuptiPmSamplingSetConfig(&set) == 1);
            // 100 ms in nanoseconds or cycles at 2 GHz.
            set.samplingInterval = mode ? 100000000 : 200000000;
            assert(!cuptiPmSamplingSetConfig(&set));
            PmSamplingStart start = {sizeof start, NULL, obj};
            PmSamplingStop stop = {sizeof stop, NULL, obj};
            if (gpu == 5) {
                assert(cuptiPmSamplingStart(&start) == 27);
                assert(state(gpu, ++starts));
                assert(cuptiPmSamplingStop(&stop) == 1);
                assert(cuptiPmSamplingStart(&start) == 27);
                assert(state(gpu, ++starts));
            } else {
                assert(!cuptiPmSamplingStart(&start));
                assert(state(gpu, ++starts));
                assert(!cuptiPmSamplingStop(&stop));
                uint8_t data[sizeof(ImageHeader) + sizeof(CounterSample)];
                PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof data, data};
                assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
                PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof data, 0, 0};
                assert(!cuptiPmSamplingDecodeData(&decode));
                PmSamplingGetCounterDataInfo info = {sizeof info, NULL, data, sizeof data, 0, 0, 0};
                assert(!cuptiPmSamplingGetCounterDataInfo(&info));
                assert(info.numCompletedSamples == 0);
            }
            PmSamplingDisable disable = {sizeof disable, NULL, obj};
            assert(!cuptiPmSamplingDisable(&disable));
            assert(!state(gpu, starts));
        }
    }
    assert(!dlclose(provider));
}

static void check_minimal_driver(void) {
    int supported = 0;
    U mode = 1;
    assert(!cuptiDeviceSupported(2, &supported) && supported);
    Handle driver = dlopen("libcuda.so.1", RTLD_NOW | RTLD_LOCAL);
    assert(driver && !dlsym(driver, "cuDeviceGetAttribute"));
    assert(!cuptiDeviceSupported(1, &supported) && supported);
    assert(cuptiDeviceSupported(2, &supported) == 2);
    assert(!cuptiDeviceVirtualizationMode(1, &mode) && !mode);
    assert(cuptiDeviceVirtualizationMode(2, &mode) == 2);
    assert(!dlclose(driver));
}

static void check_discovery(void) {
    static const char *const expected[] = {
        "GA100", "AD102", "GH100", "GB100", "GB103", "GB202", "GB20B", "GB10"
    };
    ProfilerHostGetSupportedChips chips = {.structSize = sizeof chips};
    assert(!cuptiProfilerHostGetSupportedChips(&chips));
    assert(chips.numChips == sizeof expected / sizeof *expected);
    ProfilerHostGetMaxNumHardwareMetricsPerPass max = {.structSize = sizeof max, .profilerType = 2};
    assert(cuptiProfilerHostGetMaxNumHardwareMetricsPerPass(&max) == 1);
    max.profilerType = 0;
    assert(cuptiProfilerHostGetMaxNumHardwareMetricsPerPass(&max) == 27);
    max.profilerType = 1;
    assert(!cuptiProfilerHostGetMaxNumHardwareMetricsPerPass(&max) && max.maxMetricsPerPass == 20);
    for (size_t i = 0; i < chips.numChips; ++i) {
        max.pChipName = chips.ppChipNames[i];
        assert(!strcmp(max.pChipName, expected[i]));
        max.maxMetricsPerPass = 0;
        assert(!cuptiProfilerHostGetMaxNumHardwareMetricsPerPass(&max) && max.maxMetricsPerPass == 20);
    }
    max.pChipName = "unsupported";
    assert(cuptiProfilerHostGetMaxNumHardwareMetricsPerPass(&max) == 46);
    assert(cuptiGetLastError() == 46 && !cuptiGetLastError());
    max.profilerType = 3;
    assert(cuptiProfilerHostGetMaxNumHardwareMetricsPerPass(&max) == 1);

    ProfilerHostInitialize host = {sizeof host, NULL, 1, "GB100", NULL, NULL};
    assert(!cuptiProfilerHostInitialize(&host));
    void *h = host.pHostObject;
    ProfilerHostGetBaseMetrics bases = {.structSize = sizeof bases, .pHostObject = h};
    ProfilerHostGetSubMetrics sub = {.structSize = sizeof sub, .pHostObject = h};
    ProfilerHostGetMetricProperties prop = {
        .structSize = 59, .pHostObject = h, .pMetricName = "lts__t_sector_hit_rate.pct"
    };
    assert(cuptiProfilerHostGetMetricProperties(&prop) == 1);
    prop.structSize = 60; // CUDA 12.9 STRUCT_SIZE through metricType
    assert(!cuptiProfilerHostGetMetricProperties(&prop) && prop.metricType == 1);
    assert(*prop.pDescription && *prop.pHwUnit && *prop.pDimUnit);
    prop.structSize = sizeof prop;
    size_t total = 0;
    for (U type = 0; type <= 2; ++type) {
        bases.metricType = sub.metricType = type;
        assert(!cuptiProfilerHostGetBaseMetrics(&bases) && bases.numMetrics);
        for (size_t i = 0; i < bases.numMetrics; ++i) {
            prop.pMetricName = sub.pMetricName = bases.ppMetricNames[i];
            assert(!cuptiProfilerHostGetMetricProperties(&prop) && prop.metricType == type);
            assert(*prop.pDescription && *prop.pHwUnit && *prop.pDimUnit);
            assert(!cuptiProfilerHostGetSubMetrics(&sub) && sub.numOfSubmetrics);
            for (size_t j = 0; j < sub.numOfSubmetrics; ++j) {
                char full[128];
                const char *suffix = sub.ppSubMetrics[j];
                assert(*suffix == '.' && strlen(sub.pMetricName) + strlen(suffix) < sizeof full);
                strcpy(full, sub.pMetricName);
                strcat(full, suffix);
                prop.pMetricName = full;
                assert(!cuptiProfilerHostGetMetricProperties(&prop) && prop.metricType == type);
                assert(*prop.pDescription && *prop.pHwUnit && *prop.pDimUnit);
                ProfilerHostConfigAddMetrics add = {sizeof add, NULL, h, &prop.pMetricName, 1};
                assert(!cuptiProfilerHostConfigAddMetrics(&add));
                ++total;
            }
        }
    }
    assert(total == 44);
    sub.pMetricName = prop.pMetricName = NULL;
    assert(cuptiProfilerHostGetSubMetrics(&sub) == 1);
    assert(cuptiProfilerHostGetMetricProperties(&prop) == 1);
    sub.pMetricName = prop.pMetricName = "sm__cycles_active.invalid";
    assert(cuptiProfilerHostGetSubMetrics(&sub) == 17);
    assert(cuptiProfilerHostGetMetricProperties(&prop) == 17);
    sub.metricType = 1;
    sub.pMetricName = "sm__cycles_active";
    assert(cuptiProfilerHostGetSubMetrics(&sub) == 17);
    bases.metricType = sub.metricType = 3;
    assert(cuptiProfilerHostGetBaseMetrics(&bases) == 1);
    assert(cuptiProfilerHostGetSubMetrics(&sub) == 1);
    assert(!cuptiProfilerHostDeinitialize(&(ProfilerHostDeinitialize){sizeof(ProfilerHostDeinitialize), NULL, h}));
    assert(cuptiProfilerHostGetBaseMetrics(&bases) == 19);
    assert(cuptiProfilerHostGetSubMetrics(&sub) == 19);
    assert(cuptiProfilerHostGetMetricProperties(&prop) == 19);

    uint8_t image = 0;
    ProfilerHostGetRangeName range = {sizeof range, NULL, NULL, 1, 0, "/", "untouched"};
    assert(cuptiProfilerHostGetRangeName(&range) == 1);
    range.pCounterDataImage = &image;
    range.counterDataImageSize = 0;
    assert(cuptiProfilerHostGetRangeName(&range) == 1);
    range.counterDataImageSize = 1;
    assert(cuptiProfilerHostGetRangeName(&range) == 27 && !range.pRangeName);
}

int main(void) {
    ProfilerInitialize init = {sizeof init, NULL};
    assert(!cuptiProfilerInitialize(&init));
    check_minimal_driver();
    check_discovery();
    PmSamplingEnable enable = {sizeof enable, NULL, 16, NULL};
    assert(cuptiPmSamplingEnable(&enable) == 1);
    enable.deviceIndex = 2;
    assert(cuptiPmSamplingEnable(&enable) == 35);
    enable.deviceIndex = 3;
    assert(cuptiPmSamplingEnable(&enable) == 27);
    assert(!pthread_barrier_init(&barrier, NULL, 2));
    pthread_t thread;
    assert(!pthread_create(&thread, NULL, stream, (void *)1));
    stream(NULL);
    assert(!pthread_join(thread, NULL));
    pthread_barrier_destroy(&barrier);
    // The provider's clock symbol is still local until check_auto_dma opens it globally.
    check_missing_clock(0);
    check_auto_dma();
    ProfilerDeInitialize end = {sizeof end, NULL};
    enable.deviceIndex = 1;
    for (int round = 0; round < 2; ++round) {
        assert(!cuptiProfilerInitialize(&init));
        assert(!cuptiPmSamplingEnable(&enable));
        void *obj = enable.pPmSamplingObject;
        MetricPlan plan = {0x52555032, 1};
        PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                                   4096, 100000, 0, 0};
        assert(!cuptiPmSamplingSetConfig(&set));
        PmSamplingStart start = {sizeof start, NULL, obj};
        assert(!cuptiPmSamplingStart(&start));
        assert(!(round ? cuptiFinalize() : cuptiProfilerDeInitialize(&end)));
        assert(cuptiPmSamplingStart(&start) == 19);
    }

    // DMA mode test on GPU 4: 256-sample batching + stop_pm() overflow latch + all 21 metrics!
    assert(!cuptiProfilerInitialize(&init));
    ProfilerHostInitialize host4 = {sizeof host4, NULL, 1, "GH100", NULL, NULL};
    assert(!cuptiProfilerHostInitialize(&host4));
    void *h4 = host4.pHostObject;
    ProfilerHostConfigAddMetrics m4 = {sizeof m4, NULL, h4, names, 21};
    assert(!cuptiProfilerHostConfigAddMetrics(&m4));
    uint8_t cfg4[sizeof(MetricPlan)];
    ProfilerHostGetConfigImage img4 = {sizeof img4, NULL, h4, sizeof cfg4, cfg4};
    assert(!cuptiProfilerHostGetConfigImage(&img4));
    enable.deviceIndex = 4;
    assert(!cuptiPmSamplingEnable(&enable));
    void *obj4 = enable.pPmSamplingObject;
    PmSamplingSetConfig set4 = {sizeof set4, NULL, obj4, sizeof cfg4, cfg4,
                                512 * sizeof(CounterSample), 200000, 0, 0};
    assert(!cuptiPmSamplingSetConfig(&set4));
    PmSamplingStart start4 = {sizeof start4, NULL, obj4};
    assert(!cuptiPmSamplingStart(&start4));
    uint8_t data4[sizeof(ImageHeader) + 512 * sizeof(CounterSample)];
    PmSamplingCounterDataImageInitialize init4 = {sizeof init4, NULL, obj4, sizeof data4, data4};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init4));
    PmSamplingDecodeData dec4 = {sizeof dec4, NULL, obj4, data4, sizeof data4, 0, 0};
    assert(!cuptiPmSamplingDecodeData(&dec4));
    assert(!dec4.overflow);
    // 300 snapshots (1 priming + 299 intervals) must drain in exactly 2 calls (256 + 44)!
    PmSamplingGetCounterDataInfo info4 = {sizeof info4, NULL, data4, sizeof data4, 0, 0, 0};
    assert(!cuptiPmSamplingGetCounterDataInfo(&info4));
    assert(info4.numCompletedSamples == 299);
    // Verify all 21 original metrics evaluate cleanly from the DMA samples.
    double res4[21] = {0};
    double exp4[21] = {10, 20, 15, 50, 5, 25, 50, 80, 75, 90, 40,
                       50, 11, 12, 13, 14, 15, 16, 17, 18, 19};
    ProfilerHostEvaluateToGpuValues ev4 = {sizeof ev4, NULL, h4, data4, sizeof data4,
                                           0, names, 21, res4};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&ev4));
    for (unsigned i = 0; i < 21; ++i)
        assert(res4[i] == exp4[i]);

    // Verify all 23 derived spellings, aliases, and >=65-byte names (Issues #70, #72).
    // CounterSample delta = {10, 5, 80, 90, 20, 15, 100, 50, 60, 40, 50, 11, 12, 13, 14, ...},
    // elapsed_ns = 100_000 (1e-4 s -> sum rate = delta * 1e4), reserved = 2 SM0 partitions
    // (so {gpc,sm}__cycles_elapsed.avg.per_second = 20 / 2 / 1e-4 = 100_000 Hz, NOT 200_000 Hz).
    static const char *derived_names[23] = {
        "sm__cycles_active.avg.pct_of_peak_sustained_elapsed",
        "sm__pipe_tensor_cycles_active_realtime.sum",
        "sm__pipe_tensor_cycles_active_realtime.avg.pct_of_peak_sustained_elapsed",
        "sm__issue_active.avg.pct_of_peak_sustained_elapsed",
        "dramc__bytes.sum",
        "dramc__bytes_read.sum",
        "dramc__bytes_write.sum",
        "gpc__cycles_elapsed.avg.per_second",
        "sm__cycles_elapsed.avg.per_second",
        "dram__bytes.sum.per_second",
        "dramc__bytes.sum.per_second",
        "dram__bytes_read.sum.per_second",
        "dramc__bytes_read.sum.per_second",
        "dram__bytes_write.sum.per_second",
        "dramc__bytes_write.sum.per_second",
        "nvlrx__bytes.sum.per_second",
        "nvltx__bytes.sum.per_second",
        "pcie__read_bytes.sum.per_second",
        "PCI.TriageCompute.pcie__read_bytes.sum",
        "PCI.TriageCompute.pcie__read_bytes.sum.per_second",
        "pcie__write_bytes.sum.per_second",
        "PCI.TriageCompute.pcie__write_bytes.sum",
        "PCI.TriageCompute.pcie__write_bytes.sum.per_second",
    };
    double derived_exp[23] = {
        50.0, 5.0, 25.0, 18.75, 90.0, 40.0, 50.0, 100000.0, 100000.0, 900000.0,
        900000.0, 400000.0, 400000.0, 500000.0, 500000.0, 110000.0, 120000.0,
        130000.0, 13.0, 130000.0, 140000.0, 14.0, 140000.0,
    };
    double derived_res[23] = {0};
    ProfilerHostConfigAddMetrics md = {sizeof md, NULL, h4, derived_names, 23};
    assert(!cuptiProfilerHostConfigAddMetrics(&md));
    PmSamplingGetCounterDataSize szd = {sizeof szd, NULL, obj4, derived_names, 23, 2, 0};
    assert(!cuptiPmSamplingGetCounterDataSize(&szd));
    ProfilerHostEvaluateToGpuValues evd = {sizeof evd, NULL, h4, data4, sizeof data4,
                                           0, derived_names, 23, derived_res};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&evd));
    for (unsigned i = 0; i < 23; ++i)
        assert(derived_res[i] == derived_exp[i]);

    // Verify reserved == 0 (legacy/polled single-partition sample) defaults to 1 partition (200_000 Hz).
    uint8_t single_part[sizeof(ImageHeader) + sizeof(CounterSample)];
    memcpy(single_part, data4, sizeof single_part);
    ((ImageHeader *)single_part)->count = 1;
    ((CounterSample *)(single_part + sizeof(ImageHeader)))->reserved = 0;
    const char *clk_only[2] = {
        "gpc__cycles_elapsed.avg.per_second",
        "sm__cycles_elapsed.avg.per_second",
    };
    double clk_vals[2] = {0};
    ProfilerHostEvaluateToGpuValues ev_clk = {sizeof ev_clk, NULL, h4, single_part,
                                              sizeof single_part, 0, clk_only, 2, clk_vals};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&ev_clk));
    assert(clk_vals[0] == 200000.0 && clk_vals[1] == 200000.0);

    // Verify dimensionally-unsupported DRAM/L2 throughput % metrics cleanly return
    // CUPTI_ERROR_NOT_SUPPORTED (27) so clients fall back to exact .sum.per_second rates (Issue #72).
    static const char *unsupported_pct[9] = {
        "lts__t_sectors.avg.pct_of_peak_sustained_elapsed",
        "lts__throughput.avg.pct_of_peak_sustained_elapsed",
        "lts__t_sector_throughput.avg.pct_of_peak_sustained_elapsed",
        "dram__read_throughput.avg.pct_of_peak_sustained_elapsed",
        "dram__write_throughput.avg.pct_of_peak_sustained_elapsed",
        "dram__throughput.avg.pct_of_peak_sustained_elapsed",
        "dramc__read_throughput.avg.pct_of_peak_sustained_elapsed",
        "dramc__write_throughput.avg.pct_of_peak_sustained_elapsed",
        "dramc__throughput.avg.pct_of_peak_sustained_elapsed",
    };
    for (unsigned i = 0; i < 9; ++i) {
        const char *one[1] = {unsupported_pct[i]};
        ProfilerHostConfigAddMetrics bad_add = {sizeof bad_add, NULL, h4, one, 1};
        assert(cuptiProfilerHostConfigAddMetrics(&bad_add) == 27);
        double bad_out = -3.0;
        ProfilerHostEvaluateToGpuValues bad_ev = {sizeof bad_ev, NULL, h4, data4,
                                                  sizeof data4, 0, one, 1, &bad_out};
        assert(cuptiProfilerHostEvaluateToGpuValues(&bad_ev) == 27);
        assert(bad_out == -3.0);
    }

    // Verify all 44 spellings can be requested together in a single batch (decoupled from 20-bit slot mask).
    const char *all44[44];
    double all44_res[44] = {0};
    for (unsigned i = 0; i < 21; ++i)
        all44[i] = names[i];
    for (unsigned i = 0; i < 23; ++i)
        all44[21 + i] = derived_names[i];
    ProfilerHostEvaluateToGpuValues ev44 = {sizeof ev44, NULL, h4, data4, sizeof data4,
                                            0, all44, 44, all44_res};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&ev44));
    for (unsigned i = 0; i < 21; ++i)
        assert(all44_res[i] == exp4[i]);
    for (unsigned i = 0; i < 23; ++i)
        assert(all44_res[21 + i] == derived_exp[i]);

    // Overlong (>=128 byte) metric name must fail cleanly with CUPTI_ERROR_NOT_SUPPORTED (27).
    const char *overlong[1] = {
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
        "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
    };
    double sentinel = -1.0;
    ProfilerHostEvaluateToGpuValues ev_bad = {sizeof ev_bad, NULL, h4, data4, sizeof data4,
                                              0, overlong, 1, &sentinel};
    assert(cuptiProfilerHostEvaluateToGpuValues(&ev_bad) == 27);
    assert(sentinel == -1.0);

    // Narrow slot-mask enforcement: plan with only slot 0 rejects evaluating slot 1 (tensor) cleanly.
    uint8_t narrow_data[sizeof(ImageHeader) + sizeof(CounterSample)];
    memcpy(narrow_data, data4, sizeof narrow_data);
    ((ImageHeader *)narrow_data)->plan.mask = 1u;
    ((ImageHeader *)narrow_data)->count = 1;
    const char *only_active[1] = {"sm__cycles_active.sum"};
    double active_val = 0.0;
    ProfilerHostEvaluateToGpuValues ev_ok = {sizeof ev_ok, NULL, h4, narrow_data,
                                             sizeof narrow_data, 0, only_active, 1, &active_val};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&ev_ok));
    assert(active_val == 10.0);
    const char *need_tensor[1] = {
        "sm__pipe_tensor_cycles_active_realtime.avg.pct_of_peak_sustained_elapsed"
    };
    double untouched = -2.0;
    ProfilerHostEvaluateToGpuValues ev_deny = {sizeof ev_deny, NULL, h4, narrow_data,
                                               sizeof narrow_data, 0, need_tensor, 1, &untouched};
    assert(cuptiProfilerHostEvaluateToGpuValues(&ev_deny) == 27);
    assert(untouched == -2.0);
    // Stop triggers a hardware PMA overflow during stop_pm(); the next decode() MUST report it!
    PmSamplingStop stop4 = {sizeof stop4, NULL, obj4};
    assert(!cuptiPmSamplingStop(&stop4));
    assert(!cuptiPmSamplingDecodeData(&dec4));
    assert(dec4.overflow == 1);
    // Subsequent decode() clears the latched overflow.
    assert(!cuptiPmSamplingDecodeData(&dec4));
    assert(dec4.overflow == 0);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj4}));
    assert(!cuptiProfilerHostDeinitialize(&(ProfilerHostDeinitialize){sizeof(ProfilerHostDeinitialize), NULL, h4}));
    assert(!cuptiProfilerDeInitialize(&end));
    return 0;
}
#endif
