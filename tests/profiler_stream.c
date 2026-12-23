#include "cupti_test.h"
#include "../cupti/src/profiler_params.h"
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
    return 0;
}
#endif
