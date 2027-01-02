#include "rupti.h"
#include <assert.h>
#include <dlfcn.h>
#include <errno.h>
#include <stdlib.h>
#include <string.h>
typedef void *Handle;
typedef unsigned U;
typedef uint64_t Q;
typedef struct { U x,y,z; } Dim;
typedef Dim rupti_dim3;
typedef struct { Dim grid,block; size_t smem; Handle stream,attrs; U count; } rupti_runtime_config;
typedef struct { U grid[3],block[3],smem; Handle stream,attrs; U count; } rupti_launch_config;
typedef int (*rupti_launch_ex_fn)(const rupti_launch_config *, Handle, Handle *, Handle *);
typedef struct {
  U site;
  const char *name;
  const void *params;
  const int *result;
  const char *symbol;
  Handle context;
  U uid;
  Q *data;
  U id;
} Info;
int cuptiSubscribe(Handle *, void (*)(Handle, U, U, const Info *), Handle);
int cuptiEnableCallback(U, Handle, U, U);
int cuptiEnableDomain(U, Handle, U);
int cuptiUnsubscribe(Handle);
int cuptiGetVersion(U *);
int cuptiGetResultString(int, const char **);
int cuptiGetCallbackName(U, U, const char **);
int cuptiActivityRegisterCallbacks(void (*)(uint8_t **, size_t *, size_t *),
                                   void (*)(Handle, U, uint8_t *, size_t,
                                            size_t));
int cuptiActivityRegisterTimestampCallback(Q (*)(void));
int cuptiActivityEnable(U);
int cuptiActivityDisable(U);
int cuptiActivityEnableRuntimeApi(U, uint8_t);
int cuptiActivityEnableDriverApi(U, uint8_t);
int cuptiActivityEnableCudaEventDeviceTimestamps(uint8_t);
int cuptiActivitySetAttribute(U, size_t *, void *);
int cuptiActivityPushExternalCorrelationId(U, Q);
int cuptiActivityPopExternalCorrelationId(U, Q *);
int cuptiActivityFlushAll(U);
int cuptiActivityGetNumDroppedRecords(Handle, U, size_t *);
int cuptiActivityGetNextRecord(uint8_t *, size_t, void **);
int cuptiFinalize(void);

int cudaLaunchKernel(Handle, Dim, Dim, Handle *, size_t, Handle);
int __cudaLaunchKernel(Handle, Dim, Dim, Handle *, size_t, Handle);
int cudaLaunchKernelExC(const rupti_runtime_config *, Handle, Handle *);
int cudaMemcpyAsync(Handle, const void *, size_t, U, Handle);
int cudaMemsetAsync(Handle, int, size_t, Handle);
int cudaEventRecord(Handle, Handle);
int cudaStreamSynchronize(Handle);
int cudaStreamWaitEvent(Handle, Handle, U);
int cuCtxSynchronize(void);
int cuGetProcAddress(const char *, Handle *, int, Q);
int cuGetProcAddress_v2(const char *, Handle *, int, Q, int *);
int cudaGetDriverEntryPoint(const char *, Handle *, Q, int *);
int cudaGetDriverEntryPointByVersion(const char *, Handle *, U, Q, int *);
int cuModuleGetFunction(Handle *, Handle, const char *);
int cuLaunchKernel(Handle, U, U, U, U, U, U, U, Handle, Handle *, Handle *);
int cuStreamBeginCapture_v2(Handle, U);
int cuStreamEndCapture(Handle, Handle *);
int cudaStreamBeginCapture(Handle, U);
int cudaStreamEndCapture(Handle, Handle *);
int cuGraphInstantiate(Handle *, Handle, Handle *, char *, size_t);
int cuGraphInstantiateWithFlags(Handle *, Handle, Q);
int cuGraphInstantiateWithParams(Handle *, Handle, Handle);
int cudaGraphInstantiate(Handle *, Handle, Q);
int cudaGraphInstantiateWithFlags(Handle *, Handle, Q);
int cudaGraphInstantiateWithParams(Handle *, Handle, Handle);
int cudaGraphLaunch(Handle, Handle);
int cudaGraphExecDestroy(Handle);
int cuGraphLaunch(Handle, Handle);
int cuGraphExecDestroy(Handle);
#define GRID ((Dim){7, 2, 3})
#define BLOCK ((Dim){32, 4, 1})
// Legacy packets encode handle 9, which must stay distinct from the default for context 8.
#define STREAM ((Handle)9)
#define QUERY_STREAM ((Handle)0x7777)
#define FUNC ((Handle)43)
#define LAUNCH() cudaLaunchKernel(FUNC, GRID, BLOCK, NULL, 16, STREAM)
int cuptiActivityEnableContext(Handle, U);
int cuptiActivityDisableContext(Handle, U);
int cuptiGetDeviceId(Handle, U *);
int cuptiGetStreamId(Handle, Handle, U *);
int cuptiGetStreamIdEx(Handle, Handle, uint8_t, U *);
int cuptiGetGraphId(Handle, U *);
int cuptiGetGraphExecId(Handle, U *);
int cuptiGetGraphNodeId(Handle, Q *);
int cuptiDeviceGetChipName(void *);
int cuptiGetTimestamp(Q *);
int cudaMalloc(Handle *, size_t);
int cudaFree(Handle);
int cudaStreamCreate(Handle *);
int cudaStreamDestroy(Handle);
int cudaMemcpyPeerAsync(Handle, int, Handle, int, size_t, Handle);
void nvtxMarkA(const char *);
int nvtxRangePushA(const char *);
int nvtxRangePop(void);
Q nvtxRangeStartA(const char *);
void nvtxRangeEnd(Q);
int cuptiProfilerInitialize(void *);
int cuptiProfilerDeInitialize(void *);
int cuptiPmSamplingEnable(void *);
int cuptiPmSamplingDisable(void *);
int cuptiPmSamplingSetConfig(void *);
int cuptiPmSamplingStart(void *);
int cuptiPmSamplingStop(void *);
int cuptiPmSamplingDecodeData(void *);
int cuptiPmSamplingGetCounterAvailability(void *);
int cuptiPmSamplingGetCounterDataSize(void *);
int cuptiPmSamplingGetCounterDataInfo(void *);
int cuptiPmSamplingCounterDataImageInitialize(void *);
int cuptiPmSamplingCounterDataGetSampleInfo(void *);
int cuptiProfilerHostInitialize(void *);
int cuptiProfilerHostDeinitialize(void *);
int cuptiProfilerHostConfigAddMetrics(void *);
int cuptiProfilerHostGetConfigImageSize(void *);
int cuptiProfilerHostGetConfigImage(void *);
int cuptiProfilerHostGetNumOfPasses(void *);
int cuptiProfilerHostEvaluateToGpuValues(void *);

int cuGraphAddEmptyNode(Handle *, Handle, const Handle *, size_t);
int cuGraphAddDependencies(Handle, const Handle *, const Handle *, size_t);
int cuGraphClone(Handle *, Handle);
int cuGraphDestroy(Handle);

typedef struct {
  size_t structSize;
  const char *subscriberName;
  char *oldSubscriberName;
  size_t oldSubscriberSize;
} SubscriberParams;
_Static_assert(sizeof(SubscriberParams) == 32, "subscriber ABI");
int cuptiSubscribe_v2(Handle *, void (*)(Handle, U, U, const Info *), Handle, SubscriberParams *);
int cuptiGetErrorMessage(int, const char **);
int cuptiGetLastError(void);
int cuptiSupportedDomains(size_t *, const U **);
int cuptiEnableAllDomains(U, Handle);
int cuptiGetCallbackState(U *, Handle, U, U);
int cuptiGetContextId(Handle, U *);
int cuptiActivityFlush(Handle, U, U);
int cuptiActivityGetAttribute(U, size_t *, void *);
int cuptiActivityFlushPeriod(U);
int cuptiSetThreadIdType(U);
int cuptiGetThreadIdType(U *);
int cuptiComputeCapabilitySupported(int, int, int *);
int cuptiDeviceSupported(int, int *);
int cuptiDeviceVirtualizationMode(int, U *);
int cuptiActivityEnableLatencyTimestamps(uint8_t);
int cuptiActivityEnableLaunchAttributes(uint8_t);
int cuptiActivityEnableAllSyncRecords(uint8_t);
int cuptiProfilerHostGetSupportedChips(void *);
int cuptiProfilerHostGetBaseMetrics(void *);
int cuptiProfilerHostGetSubMetrics(void *);
int cuptiProfilerHostGetMetricProperties(void *);
int cuptiProfilerHostGetMaxNumHardwareMetricsPerPass(void *);
int cuptiProfilerHostGetRangeName(void *);
int cuptiActivityConfigurePCSampling(Handle, void *);
int cuptiGetCubinCrc(void *);
int cuptiPCSamplingDisable(void *);
int cuptiPCSamplingEnable(void *);
int cuptiPCSamplingGetConfigurationAttribute(void *);
int cuptiPCSamplingGetData(void *);
int cuptiPCSamplingGetNumStallReasons(void *);
int cuptiPCSamplingGetStallReasons(void *);
int cuptiPCSamplingSetConfigurationAttribute(void *);
int cuptiPCSamplingStart(void *);
int cuptiPCSamplingStop(void *);
int cuptiRegisterComputeCrcCallback(void (*)(const void *, size_t, uint64_t *));
