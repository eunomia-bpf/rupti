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
    if (argc < 2 || argc > 3)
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
    const char *profile = argc == 3 ? argv[2] : "cpol";
    const struct {
        const char *name;
        NVPW_RawCounterDomain domain;
        const char *metrics[3];
    } groups[] = {
        {"cpol", 32, {"sm__warps_active.sum", "sm__cycles_active.sum", "sm__cycles_elapsed.sum"}},
        {"tensor", 32, {"sm__pipe_tensor_cycles_active.sum", "sm__cycles_elapsed.sum"}},
        {"sectors", 9, {"dram__sectors_read.sum", "dram__sectors_write.sum"}},
        {"split", 23, {"lts__t_sectors_op_read.sum", "lts__t_sectors_op_write.sum"}},
        {"inst", 32, {"sm__inst_issued.sum"}},
        {"l1tex", 32, {"l1tex__t_sectors.sum"}},
        {"dram", 9, {"dram__bytes.sum"}},
        {"lts", 23, {"lts__t_sectors.sum"}},
        {"pcie", 29, {"pcie__read_bytes.sum", "pcie__write_bytes.sum"}},
    };
    size_t group = 0;
    while (strcmp(profile, groups[group].name))
        if (++group == sizeof groups / sizeof groups[0])
            return 2;
    // GB202 and GB20B put elapsed cycles in domain 33.
    const NVPW_RawCounterDomain domains[] = {groups[group].domain, 33};
    size_t count = group < 2 && (!strcmp(chip, "gb202") || !strcmp(chip, "gb20b")) ? 2 : 1;
    CALL(NVPW_RawCounterConfig_BeginPassGroup, begin, .pRawCounterConfig = cfg,
         .numDomains = count, .pDomains = domains);
    size_t metrics = 0;
    while (metrics < 3 && groups[group].metrics[metrics])
        ++metrics;
    for (size_t i = 0; i < metrics; ++i) {
        NVPW_MetricEvalRequest req;
        CALL(NVPW_MetricsEvaluator_ConvertMetricNameToMetricEvalRequest, convert,
             .pMetricsEvaluator = eval.pMetricsEvaluator, .pMetricName = groups[group].metrics[i],
             .pMetricEvalRequest = &req, .metricEvalRequestStructSize = NVPW_MetricEvalRequest_STRUCT_SIZE);
        const char *raw[2];
        CALL(NVPW_MetricsEvaluator_GetMetricRawDependencies, deps,
             .pMetricsEvaluator = eval.pMetricsEvaluator, .pMetricEvalRequests = &req,
             .numMetricEvalRequests = 1, .metricEvalRequestStructSize = NVPW_MetricEvalRequest_STRUCT_SIZE,
             .metricEvalRequestStrideSize = sizeof req, .ppRawDependencies = raw, .numRawDependencies = 2);
        if (deps.numRawDependencies != (!strcmp(profile, "l1tex") || !strcmp(profile, "dram") ? 2u : 1u))
            return 1;
        // The two operation-specific dependencies must remain distinguishable.
        static const char *const sectors[] = {"0xe42e76f09e2bbb05", "0x7171b3448135ef04"};
        static const char *const split[] = {"0xb028eda14ac130e6", "0x85eee319237489af"};
        if ((!strcmp(profile, "split") && (i >= 2 || strcmp(raw[0], split[i]))) ||
            (!strcmp(profile, "sectors") && (i >= 2 || strcmp(raw[0], sectors[i]))))
            return 1;
        for (size_t j = 0; j < deps.numRawDependencies; ++j) {
            NVPW_RawCounterRequest request = {.pRawCounterName = raw[j], .keepInstances = 1,
                .domain = i + 1 == metrics ? domains[count - 1] : domains[0]};
            CALL(NVPW_RawCounterConfig_AddRawCounters, add, .pRawCounterConfig = cfg,
                 .rawCounterRequestStructSize = NVPW_RAW_COUNTER_REQUEST_STRUCT_SIZE,
                 .numRawCounterRequests = 1, .pRawCounterRequests = &request);
        }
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
