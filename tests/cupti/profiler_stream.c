#include "cupti_test.h"
#include "profiler_params.h"
#include <stdatomic.h>
#include <pthread.h>
#include <sys/wait.h>
#include <unistd.h>

#ifdef PM_PROVIDER
// GPU 0 already has a collector, GPU 1 needs automatic setup.
static atomic_uint ticks[16];
static atomic_int opened[16];

int rupti_pm_auto_open(uint32_t ordinal) {
    assert(ordinal != 0 && ordinal < 16);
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
    if (ordinal && !opened[ordinal])
        return -ENODEV;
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
    (void)interval_ns;
    if (ordinal != 4)
        return -ENOTSUP;
    atomic_store(&dma_started, 1);
    atomic_store(&dma_seq, 0);
    atomic_store(&dma_drain_calls, 0);
    // Queue 300 snapshots so a 256-sample batch drains them in 2 calls (256 + 44)!
    atomic_store(&dma_pending, 300);
    atomic_store(&dma_overflow_on_stop, 0);
    return 0;
}
int rupti_pm_stream_stop(uint32_t ordinal) {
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
        out[n].reserved = 0;
        for (U w = 0; w < 20; ++w)
            out[n].words[w] = seq * inc[w];
        ++n;
    }
    *count_out = n;
    return 0;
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
                               2 * sizeof(CounterSample), 49999, 0, 0};
    assert(cuptiPmSamplingSetConfig(&set) == 1);
    set.samplingInterval = 1000001;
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

int main(void) {
    ProfilerInitialize init = {sizeof init, NULL};
    assert(!cuptiProfilerInitialize(&init));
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
                                512 * sizeof(CounterSample), 100000, 0, 0};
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
    // Verify all 21 metrics evaluate cleanly from the DMA samples.
    double res4[21] = {0};
    double exp4[21] = {10, 20, 15, 50, 5, 25, 50, 80, 75, 90, 40,
                       50, 11, 12, 13, 14, 15, 16, 17, 18, 19};
    ProfilerHostEvaluateToGpuValues ev4 = {sizeof ev4, NULL, h4, data4, sizeof data4,
                                           0, names, 21, res4};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&ev4));
    for (unsigned i = 0; i < 21; ++i)
        assert(res4[i] == exp4[i]);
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
