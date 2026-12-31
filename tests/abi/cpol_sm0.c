// Optional CUDA 13.0 Update 1 host check. Write the single-pass CPOL image to stdout.
#include <cupti_version.h>
#include <nvperf_cuda_host.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CALL(api, name, ...)                                                       \
    api##_Params name = {.structSize = api##_Params_STRUCT_SIZE, __VA_ARGS__};      \
    do {                                                                           \
        NVPA_Status status = api(&name);                                           \
        if (status != NVPA_STATUS_SUCCESS) {                                       \
            fprintf(stderr, "%s returned %d\n", #api, status);                     \
            return 1;                                                              \
        }                                                                          \
    } while (0)

int main(int argc, char **argv) {
    if (argc != 2 && !(argc == 3 && !strcmp(argv[2], "tensor")))
        return 2;
    uint32_t version;
    if (cuptiGetVersion(&version) != CUPTI_SUCCESS || version != 130001)
        return 1;
    const char *chip = argv[1];
    CALL(NVPW_InitializeHost, init, .pPriv = NULL);
    CALL(NVPW_CUDA_MetricsEvaluator_CalculateScratchBufferSize, size, .pChipName = chip);
    uint8_t *scratch = calloc(1, size.scratchBufferSize);
    if (!scratch)
        return 1;
    CALL(NVPW_CUDA_MetricsEvaluator_Initialize, eval, .pChipName = chip,
         .pScratchBuffer = scratch, .scratchBufferSize = size.scratchBufferSize);
    CALL(NVPW_CUDA_RawCounterConfig_Create, create, .pChipName = chip,
         .activityKind = NVPA_ACTIVITY_KIND_REALTIME_SAMPLED);
    NVPW_RawCounterConfig *cfg = create.pRawCounterConfig;
    // GB202 and GB20B put elapsed cycles in domain 33.
    const NVPW_RawCounterDomain domains[] = {32, 33};
    size_t count = (!strcmp(chip, "gb202") || !strcmp(chip, "gb20b")) ? 2 : 1;
    CALL(NVPW_RawCounterConfig_BeginPassGroup, begin, .pRawCounterConfig = cfg,
         .numDomains = count, .pDomains = domains);
    const char *sm[] = {"sm__warps_active.sum", "sm__cycles_active.sum", "sm__cycles_elapsed.sum"};
    const char *tensor[] = {"sm__pipe_tensor_cycles_active.sum", "sm__cycles_elapsed.sum"};
    size_t metrics = argc == 3 ? 2 : 3;
    for (size_t i = 0; i < metrics; ++i) {
        NVPW_MetricEvalRequest req;
        CALL(NVPW_MetricsEvaluator_ConvertMetricNameToMetricEvalRequest, convert,
             .pMetricsEvaluator = eval.pMetricsEvaluator, .pMetricName = argc == 3 ? tensor[i] : sm[i],
             .pMetricEvalRequest = &req, .metricEvalRequestStructSize = NVPW_MetricEvalRequest_STRUCT_SIZE);
        const char *raw[8];
        CALL(NVPW_MetricsEvaluator_GetMetricRawDependencies, deps,
             .pMetricsEvaluator = eval.pMetricsEvaluator, .pMetricEvalRequests = &req,
             .numMetricEvalRequests = 1, .metricEvalRequestStructSize = NVPW_MetricEvalRequest_STRUCT_SIZE,
             .metricEvalRequestStrideSize = sizeof req, .ppRawDependencies = raw, .numRawDependencies = 8);
        if (deps.numRawDependencies != 1)
            return 1;
        NVPW_RawCounterRequest request = {.pRawCounterName = raw[0], .keepInstances = 1,
            .domain = i + 1 == metrics ? domains[count - 1] : domains[0]};
        CALL(NVPW_RawCounterConfig_AddRawCounters, add, .pRawCounterConfig = cfg,
             .rawCounterRequestStructSize = NVPW_RAW_COUNTER_REQUEST_STRUCT_SIZE,
             .numRawCounterRequests = 1, .pRawCounterRequests = &request);
    }
    CALL(NVPW_RawCounterConfig_EndPassGroup, end, .pRawCounterConfig = cfg,
         .numDomains = count, .pDomains = domains);
    CALL(NVPW_RawCounterConfig_GenerateConfigImage, gen, .pRawCounterConfig = cfg);
    CALL(NVPW_RawCounterConfig_GetNumPasses, passes, .pRawCounterConfig = cfg);
    if (passes.numPasses != 1)
        return 1;
    uint8_t image[65536];
    CALL(NVPW_RawCounterConfig_GetConfigImage, read, .pRawCounterConfig = cfg,
         .bytesAllocated = sizeof image, .pBuffer = image);
    CALL(NVPW_RawCounterConfig_Destroy, release, .pRawCounterConfig = cfg);
    CALL(NVPW_MetricsEvaluator_Destroy, destroy, .pMetricsEvaluator = eval.pMetricsEvaluator);
    free(scratch);
    return !read.bytesCopied || read.bytesCopied > sizeof image ||
           fwrite(image, 1, read.bytesCopied, stdout) != read.bytesCopied;
}
