#include <cupti_profiler_target.h>
#include <cupti_profiler_host.h>
#include <cupti_pmsampling.h>
#include "profiler_params.h"
static_assert(offsetof(CUpti_Profiler_Initialize_Params, structSize) ==
              offsetof(ProfilerInitialize, structSize));
static_assert(offsetof(CUpti_Profiler_Initialize_Params, pPriv) ==
              offsetof(ProfilerInitialize, pPriv));
static_assert(sizeof(CUpti_Profiler_Initialize_Params) == sizeof(ProfilerInitialize));
static_assert(offsetof(CUpti_Profiler_DeInitialize_Params, structSize) ==
              offsetof(ProfilerDeInitialize, structSize));
static_assert(offsetof(CUpti_Profiler_DeInitialize_Params, pPriv) ==
              offsetof(ProfilerDeInitialize, pPriv));
static_assert(sizeof(CUpti_Profiler_DeInitialize_Params) == sizeof(ProfilerDeInitialize));
static_assert(offsetof(CUpti_PmSampling_Enable_Params, structSize) ==
              offsetof(PmSamplingEnable, structSize));
static_assert(offsetof(CUpti_PmSampling_Enable_Params, pPriv) == offsetof(PmSamplingEnable, pPriv));
static_assert(offsetof(CUpti_PmSampling_Enable_Params, deviceIndex) ==
              offsetof(PmSamplingEnable, deviceIndex));
static_assert(offsetof(CUpti_PmSampling_Enable_Params, pPmSamplingObject) ==
              offsetof(PmSamplingEnable, pPmSamplingObject));
static_assert(sizeof(CUpti_PmSampling_Enable_Params) == sizeof(PmSamplingEnable));
static_assert(offsetof(CUpti_PmSampling_Disable_Params, structSize) ==
              offsetof(PmSamplingDisable, structSize));
static_assert(offsetof(CUpti_PmSampling_Disable_Params, pPriv) ==
              offsetof(PmSamplingDisable, pPriv));
static_assert(offsetof(CUpti_PmSampling_Disable_Params, pPmSamplingObject) ==
              offsetof(PmSamplingDisable, pPmSamplingObject));
static_assert(sizeof(CUpti_PmSampling_Disable_Params) == sizeof(PmSamplingDisable));
static_assert(offsetof(CUpti_PmSampling_SetConfig_Params, structSize) ==
              offsetof(PmSamplingSetConfig, structSize));
static_assert(offsetof(CUpti_PmSampling_SetConfig_Params, pPriv) ==
              offsetof(PmSamplingSetConfig, pPriv));
static_assert(offsetof(CUpti_PmSampling_SetConfig_Params, pPmSamplingObject) ==
              offsetof(PmSamplingSetConfig, pPmSamplingObject));
static_assert(offsetof(CUpti_PmSampling_SetConfig_Params, configSize) ==
              offsetof(PmSamplingSetConfig, configSize));
static_assert(offsetof(CUpti_PmSampling_SetConfig_Params, pConfig) ==
              offsetof(PmSamplingSetConfig, pConfig));
static_assert(offsetof(CUpti_PmSampling_SetConfig_Params, hardwareBufferSize) ==
              offsetof(PmSamplingSetConfig, hardwareBufferSize));
static_assert(offsetof(CUpti_PmSampling_SetConfig_Params, samplingInterval) ==
              offsetof(PmSamplingSetConfig, samplingInterval));
static_assert(offsetof(CUpti_PmSampling_SetConfig_Params, triggerMode) ==
              offsetof(PmSamplingSetConfig, triggerMode));
static_assert(offsetof(CUpti_PmSampling_SetConfig_Params, hwBufferAppendMode) ==
              offsetof(PmSamplingSetConfig, hwBufferAppendMode));
static_assert(sizeof(CUpti_PmSampling_SetConfig_Params) == sizeof(PmSamplingSetConfig));
static_assert(offsetof(CUpti_PmSampling_Start_Params, structSize) ==
              offsetof(PmSamplingStart, structSize));
static_assert(offsetof(CUpti_PmSampling_Start_Params, pPriv) == offsetof(PmSamplingStart, pPriv));
static_assert(offsetof(CUpti_PmSampling_Start_Params, pPmSamplingObject) ==
              offsetof(PmSamplingStart, pPmSamplingObject));
static_assert(sizeof(CUpti_PmSampling_Start_Params) == sizeof(PmSamplingStart));
static_assert(offsetof(CUpti_PmSampling_Stop_Params, structSize) ==
              offsetof(PmSamplingStop, structSize));
static_assert(offsetof(CUpti_PmSampling_Stop_Params, pPriv) == offsetof(PmSamplingStop, pPriv));
static_assert(offsetof(CUpti_PmSampling_Stop_Params, pPmSamplingObject) ==
              offsetof(PmSamplingStop, pPmSamplingObject));
static_assert(sizeof(CUpti_PmSampling_Stop_Params) == sizeof(PmSamplingStop));
static_assert(offsetof(CUpti_PmSampling_DecodeData_Params, structSize) ==
              offsetof(PmSamplingDecodeData, structSize));
static_assert(offsetof(CUpti_PmSampling_DecodeData_Params, pPriv) ==
              offsetof(PmSamplingDecodeData, pPriv));
static_assert(offsetof(CUpti_PmSampling_DecodeData_Params, pPmSamplingObject) ==
              offsetof(PmSamplingDecodeData, pPmSamplingObject));
static_assert(offsetof(CUpti_PmSampling_DecodeData_Params, pCounterDataImage) ==
              offsetof(PmSamplingDecodeData, pCounterDataImage));
static_assert(offsetof(CUpti_PmSampling_DecodeData_Params, counterDataImageSize) ==
              offsetof(PmSamplingDecodeData, counterDataImageSize));
static_assert(offsetof(CUpti_PmSampling_DecodeData_Params, decodeStopReason) ==
              offsetof(PmSamplingDecodeData, decodeStopReason));
static_assert(offsetof(CUpti_PmSampling_DecodeData_Params, overflow) ==
              offsetof(PmSamplingDecodeData, overflow));
static_assert(sizeof(CUpti_PmSampling_DecodeData_Params) == sizeof(PmSamplingDecodeData));
static_assert(offsetof(CUpti_PmSampling_GetCounterAvailability_Params, structSize) ==
              offsetof(PmSamplingGetCounterAvailability, structSize));
static_assert(offsetof(CUpti_PmSampling_GetCounterAvailability_Params, pPriv) ==
              offsetof(PmSamplingGetCounterAvailability, pPriv));
static_assert(offsetof(CUpti_PmSampling_GetCounterAvailability_Params, deviceIndex) ==
              offsetof(PmSamplingGetCounterAvailability, deviceIndex));
static_assert(offsetof(CUpti_PmSampling_GetCounterAvailability_Params,
                       counterAvailabilityImageSize) ==
              offsetof(PmSamplingGetCounterAvailability, counterAvailabilityImageSize));
static_assert(offsetof(CUpti_PmSampling_GetCounterAvailability_Params, pCounterAvailabilityImage) ==
              offsetof(PmSamplingGetCounterAvailability, pCounterAvailabilityImage));
static_assert(sizeof(CUpti_PmSampling_GetCounterAvailability_Params) ==
              sizeof(PmSamplingGetCounterAvailability));
static_assert(offsetof(CUpti_PmSampling_GetCounterDataSize_Params, structSize) ==
              offsetof(PmSamplingGetCounterDataSize, structSize));
static_assert(offsetof(CUpti_PmSampling_GetCounterDataSize_Params, pPriv) ==
              offsetof(PmSamplingGetCounterDataSize, pPriv));
static_assert(offsetof(CUpti_PmSampling_GetCounterDataSize_Params, pPmSamplingObject) ==
              offsetof(PmSamplingGetCounterDataSize, pPmSamplingObject));
static_assert(offsetof(CUpti_PmSampling_GetCounterDataSize_Params, pMetricNames) ==
              offsetof(PmSamplingGetCounterDataSize, pMetricNames));
static_assert(offsetof(CUpti_PmSampling_GetCounterDataSize_Params, numMetrics) ==
              offsetof(PmSamplingGetCounterDataSize, numMetrics));
static_assert(offsetof(CUpti_PmSampling_GetCounterDataSize_Params, maxSamples) ==
              offsetof(PmSamplingGetCounterDataSize, maxSamples));
static_assert(offsetof(CUpti_PmSampling_GetCounterDataSize_Params, counterDataSize) ==
              offsetof(PmSamplingGetCounterDataSize, counterDataSize));
static_assert(sizeof(CUpti_PmSampling_GetCounterDataSize_Params) ==
              sizeof(PmSamplingGetCounterDataSize));
static_assert(offsetof(CUpti_PmSampling_GetCounterDataInfo_Params, structSize) ==
              offsetof(PmSamplingGetCounterDataInfo, structSize));
static_assert(offsetof(CUpti_PmSampling_GetCounterDataInfo_Params, pPriv) ==
              offsetof(PmSamplingGetCounterDataInfo, pPriv));
static_assert(offsetof(CUpti_PmSampling_GetCounterDataInfo_Params, pCounterDataImage) ==
              offsetof(PmSamplingGetCounterDataInfo, pCounterDataImage));
static_assert(offsetof(CUpti_PmSampling_GetCounterDataInfo_Params, counterDataImageSize) ==
              offsetof(PmSamplingGetCounterDataInfo, counterDataImageSize));
static_assert(offsetof(CUpti_PmSampling_GetCounterDataInfo_Params, numTotalSamples) ==
              offsetof(PmSamplingGetCounterDataInfo, numTotalSamples));
static_assert(offsetof(CUpti_PmSampling_GetCounterDataInfo_Params, numPopulatedSamples) ==
              offsetof(PmSamplingGetCounterDataInfo, numPopulatedSamples));
static_assert(offsetof(CUpti_PmSampling_GetCounterDataInfo_Params, numCompletedSamples) ==
              offsetof(PmSamplingGetCounterDataInfo, numCompletedSamples));
static_assert(sizeof(CUpti_PmSampling_GetCounterDataInfo_Params) ==
              sizeof(PmSamplingGetCounterDataInfo));
static_assert(offsetof(CUpti_PmSampling_CounterDataImage_Initialize_Params, structSize) ==
              offsetof(PmSamplingCounterDataImageInitialize, structSize));
static_assert(offsetof(CUpti_PmSampling_CounterDataImage_Initialize_Params, pPriv) ==
              offsetof(PmSamplingCounterDataImageInitialize, pPriv));
static_assert(offsetof(CUpti_PmSampling_CounterDataImage_Initialize_Params, pPmSamplingObject) ==
              offsetof(PmSamplingCounterDataImageInitialize, pPmSamplingObject));
static_assert(offsetof(CUpti_PmSampling_CounterDataImage_Initialize_Params, counterDataSize) ==
              offsetof(PmSamplingCounterDataImageInitialize, counterDataSize));
static_assert(offsetof(CUpti_PmSampling_CounterDataImage_Initialize_Params, pCounterData) ==
              offsetof(PmSamplingCounterDataImageInitialize, pCounterData));
static_assert(sizeof(CUpti_PmSampling_CounterDataImage_Initialize_Params) ==
              sizeof(PmSamplingCounterDataImageInitialize));
static_assert(offsetof(CUpti_PmSampling_CounterData_GetSampleInfo_Params, structSize) ==
              offsetof(PmSamplingCounterDataGetSampleInfo, structSize));
static_assert(offsetof(CUpti_PmSampling_CounterData_GetSampleInfo_Params, pPriv) ==
              offsetof(PmSamplingCounterDataGetSampleInfo, pPriv));
static_assert(offsetof(CUpti_PmSampling_CounterData_GetSampleInfo_Params, pPmSamplingObject) ==
              offsetof(PmSamplingCounterDataGetSampleInfo, pPmSamplingObject));
static_assert(offsetof(CUpti_PmSampling_CounterData_GetSampleInfo_Params, pCounterDataImage) ==
              offsetof(PmSamplingCounterDataGetSampleInfo, pCounterDataImage));
static_assert(offsetof(CUpti_PmSampling_CounterData_GetSampleInfo_Params, counterDataImageSize) ==
              offsetof(PmSamplingCounterDataGetSampleInfo, counterDataImageSize));
static_assert(offsetof(CUpti_PmSampling_CounterData_GetSampleInfo_Params, sampleIndex) ==
              offsetof(PmSamplingCounterDataGetSampleInfo, sampleIndex));
static_assert(offsetof(CUpti_PmSampling_CounterData_GetSampleInfo_Params, startTimestamp) ==
              offsetof(PmSamplingCounterDataGetSampleInfo, startTimestamp));
static_assert(offsetof(CUpti_PmSampling_CounterData_GetSampleInfo_Params, endTimestamp) ==
              offsetof(PmSamplingCounterDataGetSampleInfo, endTimestamp));
static_assert(sizeof(CUpti_PmSampling_CounterData_GetSampleInfo_Params) ==
              sizeof(PmSamplingCounterDataGetSampleInfo));
static_assert(offsetof(CUpti_Profiler_Host_Initialize_Params, structSize) ==
              offsetof(ProfilerHostInitialize, structSize));
static_assert(offsetof(CUpti_Profiler_Host_Initialize_Params, pPriv) ==
              offsetof(ProfilerHostInitialize, pPriv));
static_assert(offsetof(CUpti_Profiler_Host_Initialize_Params, profilerType) ==
              offsetof(ProfilerHostInitialize, profilerType));
static_assert(offsetof(CUpti_Profiler_Host_Initialize_Params, pChipName) ==
              offsetof(ProfilerHostInitialize, pChipName));
static_assert(offsetof(CUpti_Profiler_Host_Initialize_Params, pCounterAvailabilityImage) ==
              offsetof(ProfilerHostInitialize, pCounterAvailabilityImage));
static_assert(offsetof(CUpti_Profiler_Host_Initialize_Params, pHostObject) ==
              offsetof(ProfilerHostInitialize, pHostObject));
static_assert(offsetof(CUpti_Profiler_Host_Deinitialize_Params, structSize) ==
              offsetof(ProfilerHostDeinitialize, structSize));
static_assert(offsetof(CUpti_Profiler_Host_Deinitialize_Params, pPriv) ==
              offsetof(ProfilerHostDeinitialize, pPriv));
static_assert(offsetof(CUpti_Profiler_Host_Deinitialize_Params, pHostObject) ==
              offsetof(ProfilerHostDeinitialize, pHostObject));
static_assert(sizeof(CUpti_Profiler_Host_Deinitialize_Params) == sizeof(ProfilerHostDeinitialize));
static_assert(offsetof(CUpti_Profiler_Host_ConfigAddMetrics_Params, structSize) ==
              offsetof(ProfilerHostConfigAddMetrics, structSize));
static_assert(offsetof(CUpti_Profiler_Host_ConfigAddMetrics_Params, pPriv) ==
              offsetof(ProfilerHostConfigAddMetrics, pPriv));
static_assert(offsetof(CUpti_Profiler_Host_ConfigAddMetrics_Params, pHostObject) ==
              offsetof(ProfilerHostConfigAddMetrics, pHostObject));
static_assert(offsetof(CUpti_Profiler_Host_ConfigAddMetrics_Params, ppMetricNames) ==
              offsetof(ProfilerHostConfigAddMetrics, ppMetricNames));
static_assert(offsetof(CUpti_Profiler_Host_ConfigAddMetrics_Params, numMetrics) ==
              offsetof(ProfilerHostConfigAddMetrics, numMetrics));
static_assert(sizeof(CUpti_Profiler_Host_ConfigAddMetrics_Params) ==
              sizeof(ProfilerHostConfigAddMetrics));
static_assert(offsetof(CUpti_Profiler_Host_GetConfigImageSize_Params, structSize) ==
              offsetof(ProfilerHostGetConfigImageSize, structSize));
static_assert(offsetof(CUpti_Profiler_Host_GetConfigImageSize_Params, pPriv) ==
              offsetof(ProfilerHostGetConfigImageSize, pPriv));
static_assert(offsetof(CUpti_Profiler_Host_GetConfigImageSize_Params, pHostObject) ==
              offsetof(ProfilerHostGetConfigImageSize, pHostObject));
static_assert(offsetof(CUpti_Profiler_Host_GetConfigImageSize_Params, configImageSize) ==
              offsetof(ProfilerHostGetConfigImageSize, configImageSize));
static_assert(sizeof(CUpti_Profiler_Host_GetConfigImageSize_Params) ==
              sizeof(ProfilerHostGetConfigImageSize));
static_assert(offsetof(CUpti_Profiler_Host_GetConfigImage_Params, structSize) ==
              offsetof(ProfilerHostGetConfigImage, structSize));
static_assert(offsetof(CUpti_Profiler_Host_GetConfigImage_Params, pPriv) ==
              offsetof(ProfilerHostGetConfigImage, pPriv));
static_assert(offsetof(CUpti_Profiler_Host_GetConfigImage_Params, pHostObject) ==
              offsetof(ProfilerHostGetConfigImage, pHostObject));
static_assert(offsetof(CUpti_Profiler_Host_GetConfigImage_Params, configImageSize) ==
              offsetof(ProfilerHostGetConfigImage, configImageSize));
static_assert(offsetof(CUpti_Profiler_Host_GetConfigImage_Params, pConfigImage) ==
              offsetof(ProfilerHostGetConfigImage, pConfigImage));
static_assert(sizeof(CUpti_Profiler_Host_GetConfigImage_Params) ==
              sizeof(ProfilerHostGetConfigImage));
static_assert(offsetof(CUpti_Profiler_Host_GetNumOfPasses_Params, structSize) ==
              offsetof(ProfilerHostGetNumOfPasses, structSize));
static_assert(offsetof(CUpti_Profiler_Host_GetNumOfPasses_Params, pPriv) ==
              offsetof(ProfilerHostGetNumOfPasses, pPriv));
static_assert(offsetof(CUpti_Profiler_Host_GetNumOfPasses_Params, configImageSize) ==
              offsetof(ProfilerHostGetNumOfPasses, configImageSize));
static_assert(offsetof(CUpti_Profiler_Host_GetNumOfPasses_Params, pConfigImage) ==
              offsetof(ProfilerHostGetNumOfPasses, pConfigImage));
static_assert(offsetof(CUpti_Profiler_Host_GetNumOfPasses_Params, numOfPasses) ==
              offsetof(ProfilerHostGetNumOfPasses, numOfPasses));
static_assert(sizeof(CUpti_Profiler_Host_GetNumOfPasses_Params) ==
              sizeof(ProfilerHostGetNumOfPasses));
static_assert(offsetof(CUpti_Profiler_Host_EvaluateToGpuValues_Params, structSize) ==
              offsetof(ProfilerHostEvaluateToGpuValues, structSize));
static_assert(offsetof(CUpti_Profiler_Host_EvaluateToGpuValues_Params, pPriv) ==
              offsetof(ProfilerHostEvaluateToGpuValues, pPriv));
static_assert(offsetof(CUpti_Profiler_Host_EvaluateToGpuValues_Params, pHostObject) ==
              offsetof(ProfilerHostEvaluateToGpuValues, pHostObject));
static_assert(offsetof(CUpti_Profiler_Host_EvaluateToGpuValues_Params, pCounterDataImage) ==
              offsetof(ProfilerHostEvaluateToGpuValues, pCounterDataImage));
static_assert(offsetof(CUpti_Profiler_Host_EvaluateToGpuValues_Params, counterDataImageSize) ==
              offsetof(ProfilerHostEvaluateToGpuValues, counterDataImageSize));
static_assert(offsetof(CUpti_Profiler_Host_EvaluateToGpuValues_Params, rangeIndex) ==
              offsetof(ProfilerHostEvaluateToGpuValues, rangeIndex));
static_assert(offsetof(CUpti_Profiler_Host_EvaluateToGpuValues_Params, ppMetricNames) ==
              offsetof(ProfilerHostEvaluateToGpuValues, ppMetricNames));
static_assert(offsetof(CUpti_Profiler_Host_EvaluateToGpuValues_Params, numMetrics) ==
              offsetof(ProfilerHostEvaluateToGpuValues, numMetrics));
static_assert(offsetof(CUpti_Profiler_Host_EvaluateToGpuValues_Params, pMetricValues) ==
              offsetof(ProfilerHostEvaluateToGpuValues, pMetricValues));
static_assert(sizeof(CUpti_Profiler_Host_EvaluateToGpuValues_Params) ==
              sizeof(ProfilerHostEvaluateToGpuValues));

static_assert(sizeof(MetricPlan) == 8);
static_assert(sizeof(ImageHeader) == 32);
static_assert(offsetof(ImageHeader, count) == 8);
static_assert(offsetof(ImageHeader, session) == 12);
static_assert(offsetof(ImageHeader, peak_dram_bps) == 16);
static_assert(offsetof(ImageHeader, peak_lts_sps) == 24);
static_assert(sizeof(CounterSample) == 104);
static_assert(offsetof(CounterSample, delta) == 16);
static_assert(offsetof(CounterSample, peak_warps) == 96);
