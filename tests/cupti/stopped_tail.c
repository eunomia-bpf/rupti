#include "cupti_test.h"
#include "profiler_params.h"
#include <stdbool.h>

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
