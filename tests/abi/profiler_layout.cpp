#include <cupti_profiler_target.h>
#include <cupti_profiler_host.h>
#include <cupti_pmsampling.h>
#include <cupti_pcsampling.h>
#include <cupti_activity.h>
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

static_assert(offsetof(CUpti_Profiler_Host_GetSupportedChips_Params, structSize) ==
              offsetof(ProfilerHostGetSupportedChips, structSize));
static_assert(offsetof(CUpti_Profiler_Host_GetSupportedChips_Params, pPriv) ==
              offsetof(ProfilerHostGetSupportedChips, pPriv));
static_assert(offsetof(CUpti_Profiler_Host_GetSupportedChips_Params, numChips) ==
              offsetof(ProfilerHostGetSupportedChips, numChips));
static_assert(offsetof(CUpti_Profiler_Host_GetSupportedChips_Params, ppChipNames) ==
              offsetof(ProfilerHostGetSupportedChips, ppChipNames));
static_assert(sizeof(CUpti_Profiler_Host_GetSupportedChips_Params) == sizeof(ProfilerHostGetSupportedChips));
static_assert(sizeof(ProfilerHostGetSupportedChips) == 32);
static_assert(offsetof(CUpti_Profiler_Host_GetBaseMetrics_Params, structSize) ==
              offsetof(ProfilerHostGetBaseMetrics, structSize));
static_assert(offsetof(CUpti_Profiler_Host_GetBaseMetrics_Params, pPriv) ==
              offsetof(ProfilerHostGetBaseMetrics, pPriv));
static_assert(offsetof(CUpti_Profiler_Host_GetBaseMetrics_Params, pHostObject) ==
              offsetof(ProfilerHostGetBaseMetrics, pHostObject));
static_assert(offsetof(CUpti_Profiler_Host_GetBaseMetrics_Params, metricType) ==
              offsetof(ProfilerHostGetBaseMetrics, metricType));
static_assert(offsetof(CUpti_Profiler_Host_GetBaseMetrics_Params, ppMetricNames) ==
              offsetof(ProfilerHostGetBaseMetrics, ppMetricNames));
static_assert(offsetof(CUpti_Profiler_Host_GetBaseMetrics_Params, numMetrics) ==
              offsetof(ProfilerHostGetBaseMetrics, numMetrics));
static_assert(sizeof(CUpti_Profiler_Host_GetBaseMetrics_Params) == sizeof(ProfilerHostGetBaseMetrics));
static_assert(sizeof(ProfilerHostGetBaseMetrics) == 48);
static_assert(offsetof(CUpti_Profiler_Host_GetSubMetrics_Params, structSize) ==
              offsetof(ProfilerHostGetSubMetrics, structSize));
static_assert(offsetof(CUpti_Profiler_Host_GetSubMetrics_Params, pPriv) ==
              offsetof(ProfilerHostGetSubMetrics, pPriv));
static_assert(offsetof(CUpti_Profiler_Host_GetSubMetrics_Params, pHostObject) ==
              offsetof(ProfilerHostGetSubMetrics, pHostObject));
static_assert(offsetof(CUpti_Profiler_Host_GetSubMetrics_Params, metricType) ==
              offsetof(ProfilerHostGetSubMetrics, metricType));
static_assert(offsetof(CUpti_Profiler_Host_GetSubMetrics_Params, pMetricName) ==
              offsetof(ProfilerHostGetSubMetrics, pMetricName));
static_assert(offsetof(CUpti_Profiler_Host_GetSubMetrics_Params, numOfSubmetrics) ==
              offsetof(ProfilerHostGetSubMetrics, numOfSubmetrics));
static_assert(offsetof(CUpti_Profiler_Host_GetSubMetrics_Params, ppSubMetrics) ==
              offsetof(ProfilerHostGetSubMetrics, ppSubMetrics));
static_assert(sizeof(CUpti_Profiler_Host_GetSubMetrics_Params) == sizeof(ProfilerHostGetSubMetrics));
static_assert(sizeof(ProfilerHostGetSubMetrics) == 56);
static_assert(offsetof(CUpti_Profiler_Host_GetMetricProperties_Params, structSize) ==
              offsetof(ProfilerHostGetMetricProperties, structSize));
static_assert(offsetof(CUpti_Profiler_Host_GetMetricProperties_Params, pPriv) ==
              offsetof(ProfilerHostGetMetricProperties, pPriv));
static_assert(offsetof(CUpti_Profiler_Host_GetMetricProperties_Params, pHostObject) ==
              offsetof(ProfilerHostGetMetricProperties, pHostObject));
static_assert(offsetof(CUpti_Profiler_Host_GetMetricProperties_Params, pMetricName) ==
              offsetof(ProfilerHostGetMetricProperties, pMetricName));
static_assert(offsetof(CUpti_Profiler_Host_GetMetricProperties_Params, pDescription) ==
              offsetof(ProfilerHostGetMetricProperties, pDescription));
static_assert(offsetof(CUpti_Profiler_Host_GetMetricProperties_Params, pHwUnit) ==
              offsetof(ProfilerHostGetMetricProperties, pHwUnit));
static_assert(offsetof(CUpti_Profiler_Host_GetMetricProperties_Params, pDimUnit) ==
              offsetof(ProfilerHostGetMetricProperties, pDimUnit));
static_assert(offsetof(CUpti_Profiler_Host_GetMetricProperties_Params, metricType) ==
              offsetof(ProfilerHostGetMetricProperties, metricType));
static_assert(sizeof(CUpti_Profiler_Host_GetMetricProperties_Params) == sizeof(ProfilerHostGetMetricProperties));
static_assert(sizeof(ProfilerHostGetMetricProperties) == 64);
#if CUDA_VERSION < 13000
static_assert(CUpti_Profiler_Host_GetMetricProperties_Params_STRUCT_SIZE == 60);
#else
// The pinned CUDA 13.5 header adds metricCollectionScope in the former padding.
static_assert(CUpti_Profiler_Host_GetMetricProperties_Params_STRUCT_SIZE == 64);
#endif
static_assert(CUPTI_PROFILER_TYPE_RANGE_PROFILER == 0);
static_assert(CUPTI_PROFILER_TYPE_PM_SAMPLING == 1);
static_assert(CUPTI_PROFILER_TYPE_PROFILER_INVALID == 2);
static_assert(offsetof(CUpti_Profiler_Host_GetMaxNumHardwareMetricsPerPass_Params, structSize) ==
              offsetof(ProfilerHostGetMaxNumHardwareMetricsPerPass, structSize));
static_assert(offsetof(CUpti_Profiler_Host_GetMaxNumHardwareMetricsPerPass_Params, pPriv) ==
              offsetof(ProfilerHostGetMaxNumHardwareMetricsPerPass, pPriv));
static_assert(offsetof(CUpti_Profiler_Host_GetMaxNumHardwareMetricsPerPass_Params, profilerType) ==
              offsetof(ProfilerHostGetMaxNumHardwareMetricsPerPass, profilerType));
static_assert(offsetof(CUpti_Profiler_Host_GetMaxNumHardwareMetricsPerPass_Params, pChipName) ==
              offsetof(ProfilerHostGetMaxNumHardwareMetricsPerPass, pChipName));
static_assert(offsetof(CUpti_Profiler_Host_GetMaxNumHardwareMetricsPerPass_Params, pCounterAvailabilityImage) ==
              offsetof(ProfilerHostGetMaxNumHardwareMetricsPerPass, pCounterAvailabilityImage));
static_assert(offsetof(CUpti_Profiler_Host_GetMaxNumHardwareMetricsPerPass_Params, maxMetricsPerPass) ==
              offsetof(ProfilerHostGetMaxNumHardwareMetricsPerPass, maxMetricsPerPass));
static_assert(sizeof(CUpti_Profiler_Host_GetMaxNumHardwareMetricsPerPass_Params) == sizeof(ProfilerHostGetMaxNumHardwareMetricsPerPass));
static_assert(sizeof(ProfilerHostGetMaxNumHardwareMetricsPerPass) == 48);
static_assert(offsetof(CUpti_Profiler_Host_GetRangeName_Params, structSize) ==
              offsetof(ProfilerHostGetRangeName, structSize));
static_assert(offsetof(CUpti_Profiler_Host_GetRangeName_Params, pPriv) ==
              offsetof(ProfilerHostGetRangeName, pPriv));
static_assert(offsetof(CUpti_Profiler_Host_GetRangeName_Params, pCounterDataImage) ==
              offsetof(ProfilerHostGetRangeName, pCounterDataImage));
static_assert(offsetof(CUpti_Profiler_Host_GetRangeName_Params, counterDataImageSize) ==
              offsetof(ProfilerHostGetRangeName, counterDataImageSize));
static_assert(offsetof(CUpti_Profiler_Host_GetRangeName_Params, rangeIndex) ==
              offsetof(ProfilerHostGetRangeName, rangeIndex));
static_assert(offsetof(CUpti_Profiler_Host_GetRangeName_Params, delimiter) ==
              offsetof(ProfilerHostGetRangeName, delimiter));
static_assert(offsetof(CUpti_Profiler_Host_GetRangeName_Params, pRangeName) ==
              offsetof(ProfilerHostGetRangeName, pRangeName));
static_assert(sizeof(CUpti_Profiler_Host_GetRangeName_Params) == sizeof(ProfilerHostGetRangeName));
static_assert(sizeof(ProfilerHostGetRangeName) == 56);

static_assert(sizeof(MetricPlan) == 8);
static_assert(sizeof(ImageHeader) == 32);
static_assert(offsetof(ImageHeader, count) == 8);
static_assert(offsetof(ImageHeader, session) == 12);
static_assert(offsetof(ImageHeader, peak_dram_bps) == 16);
static_assert(offsetof(ImageHeader, peak_lts_sps) == 24);
static_assert(sizeof(CounterSample) == 104);
static_assert(offsetof(CounterSample, delta) == 16);
static_assert(offsetof(CounterSample, peak_warps) == 96);

static_assert(sizeof(CUpti_PCSamplingStallReason) == sizeof(PcSamplingStallReason));
static_assert(offsetof(CUpti_PCSamplingStallReason, pcSamplingStallReasonIndex) ==
              offsetof(PcSamplingStallReason, pcSamplingStallReasonIndex));
static_assert(offsetof(CUpti_PCSamplingStallReason, samples) ==
              offsetof(PcSamplingStallReason, samples));
static_assert(sizeof(CUpti_PCSamplingPCData) == sizeof(PcSamplingPCData));
static_assert(offsetof(CUpti_PCSamplingPCData, cubinCrc) == offsetof(PcSamplingPCData, cubinCrc));
static_assert(offsetof(CUpti_PCSamplingPCData, pcOffset) == offsetof(PcSamplingPCData, pcOffset));
static_assert(offsetof(CUpti_PCSamplingPCData, functionIndex) ==
              offsetof(PcSamplingPCData, functionIndex));
static_assert(offsetof(CUpti_PCSamplingPCData, functionName) ==
              offsetof(PcSamplingPCData, functionName));
static_assert(offsetof(CUpti_PCSamplingPCData, stallReasonCount) ==
              offsetof(PcSamplingPCData, stallReasonCount));
static_assert(offsetof(CUpti_PCSamplingPCData, stallReason) ==
              offsetof(PcSamplingPCData, stallReason));
static_assert(offsetof(CUpti_PCSamplingPCData, correlationId) ==
              offsetof(PcSamplingPCData, correlationId));
static_assert(sizeof(CUpti_PCSamplingData) == sizeof(PcSamplingData));
static_assert(offsetof(CUpti_PCSamplingData, collectNumPcs) ==
              offsetof(PcSamplingData, collectNumPcs));
static_assert(offsetof(CUpti_PCSamplingData, totalSamples) ==
              offsetof(PcSamplingData, totalSamples));
static_assert(offsetof(CUpti_PCSamplingData, droppedSamples) ==
              offsetof(PcSamplingData, droppedSamples));
static_assert(offsetof(CUpti_PCSamplingData, totalNumPcs) == offsetof(PcSamplingData, totalNumPcs));
static_assert(offsetof(CUpti_PCSamplingData, remainingNumPcs) ==
              offsetof(PcSamplingData, remainingNumPcs));
static_assert(offsetof(CUpti_PCSamplingData, rangeId) == offsetof(PcSamplingData, rangeId));
static_assert(offsetof(CUpti_PCSamplingData, pPcData) == offsetof(PcSamplingData, pPcData));
static_assert(offsetof(CUpti_PCSamplingData, nonUsrKernelsTotalSamples) ==
              offsetof(PcSamplingData, nonUsrKernelsTotalSamples));
static_assert(offsetof(CUpti_PCSamplingData, hardwareBufferFull) ==
              offsetof(PcSamplingData, hardwareBufferFull));
static_assert(sizeof(CUpti_PCSamplingConfigurationInfo) == sizeof(PcSamplingConfigInfo));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeType) ==
              offsetof(PcSamplingConfigInfo, attributeType));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeStatus) ==
              offsetof(PcSamplingConfigInfo, attributeStatus));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(sizeof(decltype(CUpti_PCSamplingConfigurationInfo::attributeData)) ==
              sizeof(PcSamplingConfigInfo::data));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.invalidData) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(sizeof(decltype(CUpti_PCSamplingConfigurationInfo::attributeData.invalidData)) ==
              sizeof(PcSamplingConfigInfo::data));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.samplingPeriodData) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.samplingPeriodData.samplingPeriod) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(sizeof(decltype(CUpti_PCSamplingConfigurationInfo::attributeData.samplingPeriodData)) ==
              sizeof(uint32_t));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.stallReasonData) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.stallReasonData.stallReasonCount) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.stallReasonData.pStallReasonIndex) ==
              offsetof(PcSamplingConfigInfo, data) + sizeof(size_t));
static_assert(sizeof(decltype(CUpti_PCSamplingConfigurationInfo::attributeData.stallReasonData)) ==
              2 * sizeof(size_t));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.scratchBufferSizeData) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.scratchBufferSizeData.scratchBufferSize) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(sizeof(decltype(CUpti_PCSamplingConfigurationInfo::attributeData.scratchBufferSizeData)) ==
              sizeof(size_t));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.hardwareBufferSizeData) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.hardwareBufferSizeData.hardwareBufferSize) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(sizeof(decltype(CUpti_PCSamplingConfigurationInfo::attributeData.hardwareBufferSizeData)) ==
              sizeof(size_t));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.collectionModeData) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.collectionModeData.collectionMode) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(sizeof(decltype(CUpti_PCSamplingConfigurationInfo::attributeData.collectionModeData)) ==
              sizeof(uint32_t));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.enableStartStopControlData) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.enableStartStopControlData.enableStartStopControl) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(sizeof(decltype(CUpti_PCSamplingConfigurationInfo::attributeData.enableStartStopControlData)) ==
              sizeof(uint32_t));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.outputDataFormatData) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.outputDataFormatData.outputDataFormat) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(sizeof(decltype(CUpti_PCSamplingConfigurationInfo::attributeData.outputDataFormatData)) ==
              sizeof(uint32_t));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.samplingDataBufferData) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.samplingDataBufferData.samplingDataBuffer) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(sizeof(decltype(CUpti_PCSamplingConfigurationInfo::attributeData.samplingDataBufferData)) ==
              sizeof(void *));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.workerThreadPeriodicSleepSpanData) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfo, attributeData.workerThreadPeriodicSleepSpanData.workerThreadPeriodicSleepSpan) ==
              offsetof(PcSamplingConfigInfo, data));
static_assert(sizeof(decltype(CUpti_PCSamplingConfigurationInfo::attributeData.workerThreadPeriodicSleepSpanData)) ==
              sizeof(uint32_t));
static_assert(sizeof(CUpti_PCSamplingEnableParams) == sizeof(PcSamplingCtxParams));
static_assert(sizeof(CUpti_PCSamplingDisableParams) == sizeof(PcSamplingCtxParams));
static_assert(sizeof(CUpti_PCSamplingStartParams) == sizeof(PcSamplingCtxParams));
static_assert(sizeof(CUpti_PCSamplingStopParams) == sizeof(PcSamplingCtxParams));
static_assert(sizeof(CUpti_PCSamplingConfigurationInfoParams) == sizeof(PcSamplingConfigParams));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfoParams, numAttributes) ==
              offsetof(PcSamplingConfigParams, numAttributes));
static_assert(offsetof(CUpti_PCSamplingConfigurationInfoParams, pPCSamplingConfigurationInfo) ==
              offsetof(PcSamplingConfigParams, pPCSamplingConfigurationInfo));
static_assert(sizeof(CUpti_PCSamplingGetDataParams) == sizeof(PcSamplingGetDataParams));
static_assert(offsetof(CUpti_PCSamplingGetDataParams, pcSamplingData) ==
              offsetof(PcSamplingGetDataParams, pcSamplingData));
static_assert(sizeof(CUpti_PCSamplingGetNumStallReasonsParams) ==
              sizeof(PcSamplingGetNumStallReasonsParams));
static_assert(offsetof(CUpti_PCSamplingGetNumStallReasonsParams, numStallReasons) ==
              offsetof(PcSamplingGetNumStallReasonsParams, numStallReasons));
static_assert(sizeof(CUpti_PCSamplingGetStallReasonsParams) ==
              sizeof(PcSamplingGetStallReasonsParams));
static_assert(offsetof(CUpti_PCSamplingGetStallReasonsParams, numStallReasons) ==
              offsetof(PcSamplingGetStallReasonsParams, numStallReasons));
static_assert(offsetof(CUpti_PCSamplingGetStallReasonsParams, stallReasonIndex) ==
              offsetof(PcSamplingGetStallReasonsParams, stallReasonIndex));
static_assert(offsetof(CUpti_PCSamplingGetStallReasonsParams, stallReasons) ==
              offsetof(PcSamplingGetStallReasonsParams, stallReasons));
static_assert(sizeof(CUpti_GetCubinCrcParams) == sizeof(GetCubinCrcParams));
static_assert(offsetof(CUpti_GetCubinCrcParams, cubinSize) == offsetof(GetCubinCrcParams, cubinSize));
static_assert(offsetof(CUpti_GetCubinCrcParams, cubin) == offsetof(GetCubinCrcParams, cubin));
static_assert(offsetof(CUpti_GetCubinCrcParams, cubinCrc) == offsetof(GetCubinCrcParams, cubinCrc));
static_assert(sizeof(CUpti_ActivityPCSamplingConfig) == sizeof(ActivityPcSamplingConfig));
static_assert(offsetof(CUpti_ActivityPCSamplingConfig, samplingPeriod) ==
              offsetof(ActivityPcSamplingConfig, samplingPeriod));
static_assert(offsetof(CUpti_ActivityPCSamplingConfig, samplingPeriod2) ==
              offsetof(ActivityPcSamplingConfig, samplingPeriod2));
