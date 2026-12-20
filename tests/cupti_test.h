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
#define STREAM ((Handle)9)
#define FUNC ((Handle)43)
#define LAUNCH() cudaLaunchKernel(FUNC, GRID, BLOCK, NULL, 16, STREAM)
