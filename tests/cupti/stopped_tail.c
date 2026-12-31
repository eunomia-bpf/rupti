#include "cupti_test.h"
#include "profiler_params.h"
#include <stdbool.h>

#ifdef PM_STATUS
const unsigned *pm_terminal_batch(unsigned snapshots);

static void check_terminal_batch(unsigned snapshots) {
    const unsigned *reads = pm_terminal_batch(snapshots);
    PmSamplingEnable enable = {sizeof enable, NULL, 9, NULL};
    assert(!cuptiPmSamplingEnable(&enable));
    void *obj = enable.pPmSamplingObject;
    MetricPlan plan = {0x52555032, 1};
    // Leave room for another read even after a full 256-snapshot batch.
    PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                               512 * sizeof(CounterSample), 100000, 1, 0};
    assert(!cuptiPmSamplingSetConfig(&set));
    assert(!cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, obj}));
    struct { ImageHeader header; CounterSample samples[256]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    assert(*reads == 1);
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 0};
    for (unsigned pass = 0; pass < 2; ++pass) {
        assert(!cuptiPmSamplingDecodeData(&decode) && *reads == 1);
        assert(decode.overflow == (pass == 0) && decode.decodeStopReason == 2);
        // The first committed snapshot primes the interval after the gap.
        assert(image.header.count == snapshots - 1);
        for (unsigned i = 1; i < snapshots; ++i) {
            CounterSample *sample = &image.samples[i - 1];
            assert(sample->start == i * 100000 && sample->end == (i + 1) * 100000);
            assert(sample->delta[0] == 10);
        }
    }
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(*reads == 1);
}

int main(void) {
    assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
    check_terminal_batch(3);
    check_terminal_batch(256);
    assert(!cuptiProfilerDeInitialize(&(ProfilerDeInitialize){sizeof(ProfilerDeInitialize), NULL}));
    return 0;
}
#else
void hopper_tail_setup(void);
void hopper_tail_publish(bool replacement);

int main(void) {
    hopper_tail_setup();
    assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
    PmSamplingEnable enable = {sizeof enable, NULL, 0, NULL};
    assert(!cuptiPmSamplingEnable(&enable));
    void *obj = enable.pPmSamplingObject;
    uint64_t peaks[3];
    assert(!rupti_pm_peaks(0, peaks));
    MetricPlan plan = {0x52555032, 1};
    PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                               4 * sizeof(CounterSample), 100000, 1, 0};
    assert(!cuptiPmSamplingSetConfig(&set));
    assert(!cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, obj}));
    struct { ImageHeader header; CounterSample samples[2]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    hopper_tail_publish(false);
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    assert(!rupti_pm_stream_start_gen(0, 100000, peaks[2], 1));
    hopper_tail_publish(true);
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 0};
    for (int i = 0; i < 2; ++i) {
        assert(!cuptiPmSamplingDecodeData(&decode));
        assert(decode.overflow == (i == 0) && decode.decodeStopReason == 2);
        assert(!image.header.count && !image.header.peak_lts_sps);
    }
    // Both complete snapshots must still be available to the new session.
    rupti_full_snapshot samples[2];
    size_t count;
    int overflow;
    assert(!rupti_pm_stream_drain_gen(0, peaks[2], samples, 2, &count, &overflow, NULL));
    assert(count == 2 && !overflow && samples[1].words[0] - samples[0].words[0] == 10);
    assert(!rupti_pm_stream_stop_gen(0, peaks[2]));
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(!cuptiProfilerDeInitialize(&(ProfilerDeInitialize){sizeof(ProfilerDeInitialize), NULL}));
    return 0;
}
#endif
