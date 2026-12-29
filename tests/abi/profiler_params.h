#include <stdint.h>
#include <stddef.h>

typedef struct {
    size_t structSize;
    void *pPriv;
} ProfilerInitialize;

typedef struct {
    size_t structSize;
    void *pPriv;
} ProfilerDeInitialize;

typedef struct {
    size_t structSize;
    void *pPriv;
    size_t deviceIndex;
    void *pPmSamplingObject;
} PmSamplingEnable;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pPmSamplingObject;
} PmSamplingDisable;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pPmSamplingObject;
    size_t configSize;
    const uint8_t *pConfig;
    size_t hardwareBufferSize;
    uint64_t samplingInterval;
    uint32_t triggerMode;
    uint32_t hwBufferAppendMode;
} PmSamplingSetConfig;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pPmSamplingObject;
} PmSamplingStart;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pPmSamplingObject;
} PmSamplingStop;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pPmSamplingObject;
    uint8_t *pCounterDataImage;
    size_t counterDataImageSize;
    uint32_t decodeStopReason;
    uint8_t overflow;
} PmSamplingDecodeData;

typedef struct {
    size_t structSize;
    void *pPriv;
    size_t deviceIndex;
    size_t counterAvailabilityImageSize;
    uint8_t *pCounterAvailabilityImage;
} PmSamplingGetCounterAvailability;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pPmSamplingObject;
    const char **pMetricNames;
    size_t numMetrics;
    uint32_t maxSamples;
    size_t counterDataSize;
} PmSamplingGetCounterDataSize;

typedef struct {
    size_t structSize;
    void *pPriv;
    const uint8_t *pCounterDataImage;
    size_t counterDataImageSize;
    size_t numTotalSamples;
    size_t numPopulatedSamples;
    size_t numCompletedSamples;
} PmSamplingGetCounterDataInfo;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pPmSamplingObject;
    size_t counterDataSize;
    uint8_t *pCounterData;
} PmSamplingCounterDataImageInitialize;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pPmSamplingObject;
    const uint8_t *pCounterDataImage;
    size_t counterDataImageSize;
    size_t sampleIndex;
    uint64_t startTimestamp;
    uint64_t endTimestamp;
} PmSamplingCounterDataGetSampleInfo;

typedef struct {
    size_t structSize;
    void *pPriv;
    uint32_t profilerType;
    const char *pChipName;
    const uint8_t *pCounterAvailabilityImage;
    void *pHostObject;
} ProfilerHostInitialize;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pHostObject;
} ProfilerHostDeinitialize;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pHostObject;
    const char **ppMetricNames;
    size_t numMetrics;
} ProfilerHostConfigAddMetrics;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pHostObject;
    size_t configImageSize;
} ProfilerHostGetConfigImageSize;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pHostObject;
    size_t configImageSize;
    uint8_t *pConfigImage;
} ProfilerHostGetConfigImage;

typedef struct {
    size_t structSize;
    void *pPriv;
    size_t configImageSize;
    uint8_t *pConfigImage;
    size_t numOfPasses;
} ProfilerHostGetNumOfPasses;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pHostObject;
    const uint8_t *pCounterDataImage;
    size_t counterDataImageSize;
    size_t rangeIndex;
    const char **ppMetricNames;
    size_t numMetrics;
    double *pMetricValues;
} ProfilerHostEvaluateToGpuValues;

typedef struct {
    size_t structSize;
    void *pPriv;
    size_t numChips;
    const char *const *ppChipNames;
} ProfilerHostGetSupportedChips;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pHostObject;
    uint32_t metricType;
    const char *const *ppMetricNames;
    size_t numMetrics;
} ProfilerHostGetBaseMetrics;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pHostObject;
    uint32_t metricType;
    const char *pMetricName;
    size_t numOfSubmetrics;
    const char *const *ppSubMetrics;
} ProfilerHostGetSubMetrics;

typedef struct {
    size_t structSize;
    void *pPriv;
    void *pHostObject;
    const char *pMetricName;
    const char *pDescription;
    const char *pHwUnit;
    const char *pDimUnit;
    uint32_t metricType;
} ProfilerHostGetMetricProperties;

typedef struct {
    size_t structSize;
    void *pPriv;
    uint32_t profilerType;
    const char *pChipName;
    uint8_t *pCounterAvailabilityImage;
    size_t maxMetricsPerPass;
} ProfilerHostGetMaxNumHardwareMetricsPerPass;

typedef struct {
    size_t structSize;
    void *pPriv;
    const uint8_t *pCounterDataImage;
    size_t counterDataImageSize;
    size_t rangeIndex;
    const char *delimiter;
    const char *pRangeName;
} ProfilerHostGetRangeName;

// Opaque, versioned configuration and counter data images.
typedef struct {
    uint32_t signature, mask;
} MetricPlan;
typedef struct {
    uint64_t start, end;
    uint32_t delta[20], peak_warps, reserved;
} CounterSample;
typedef struct {
    MetricPlan plan;
    uint32_t count, session;
    uint64_t peak_dram_bps, peak_lts_sps;
} ImageHeader;
