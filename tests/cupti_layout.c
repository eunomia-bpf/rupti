#include <cupti_activity.h>
#include <cupti_activity_deprecated.h>
#include <stddef.h>
#define SIZE(t,n) _Static_assert(sizeof(CUpti_Activity##t)==n,#t)
#define FIELD(t,f,n) _Static_assert(offsetof(CUpti_Activity##t,f)==n,#t "." #f)
#define COMMON(t) FIELD(t,kind,0)
#define KERNEL(t,n) SIZE(t,n); COMMON(t); FIELD(t,start,16); FIELD(t,end,24); \
 FIELD(t,completed,32); FIELD(t,deviceId,40); FIELD(t,contextId,44); \
 FIELD(t,streamId,48); FIELD(t,gridX,52); FIELD(t,gridY,56); FIELD(t,gridZ,60); \
 FIELD(t,blockX,64); FIELD(t,blockY,68); FIELD(t,blockZ,72); FIELD(t,dynamicSharedMemory,80); \
 FIELD(t,correlationId,92); FIELD(t,name,104); FIELD(t,graphNodeId,144); FIELD(t,graphId,156)
#define MEMORY(t,n) SIZE(t,n); COMMON(t); FIELD(t,bytes,8); FIELD(t,start,16); FIELD(t,end,24); \
 FIELD(t,deviceId,32); FIELD(t,contextId,36); FIELD(t,streamId,40); FIELD(t,correlationId,44)
#define COPY(t,n) MEMORY(t,n); FIELD(t,copyKind,4); FIELD(t,srcKind,5); FIELD(t,dstKind,6); \
 FIELD(t,flags,7); FIELD(t,runtimeCorrelationId,48)
#define SYNC(t,n) SIZE(t,n); COMMON(t); FIELD(t,type,4); FIELD(t,start,8); FIELD(t,end,16); \
 FIELD(t,correlationId,24); FIELD(t,contextId,28); FIELD(t,streamId,32); FIELD(t,cudaEventId,36)

SIZE(API,40); COMMON(API); FIELD(API,cbid,4); FIELD(API,start,8); FIELD(API,end,16);
FIELD(API,processId,24); FIELD(API,threadId,28); FIELD(API,correlationId,32); FIELD(API,returnValue,36);
SIZE(ExternalCorrelation,24); COMMON(ExternalCorrelation); FIELD(ExternalCorrelation,externalKind,4);
FIELD(ExternalCorrelation,externalId,8); FIELD(ExternalCorrelation,correlationId,16);
MEMORY(Memset4,88); FIELD(Memset4,value,4); FIELD(Memset4,flags,48); FIELD(Memset4,memoryKind,50);
KERNEL(Kernel9,208);
COPY(Memcpy5,88);
SYNC(Synchronization,40);
#if PROFILE == 13
KERNEL(Kernel10,216); FIELD(Kernel10,isDeviceLaunched,208);
COPY(Memcpy6,96); FIELD(Memcpy6,copyCount,88);
SYNC(Synchronization2,56); FIELD(Synchronization2,cudaEventSyncId,40);
SIZE(CudaEvent2,56); COMMON(CudaEvent2); FIELD(CudaEvent2,correlationId,4);
FIELD(CudaEvent2,contextId,8); FIELD(CudaEvent2,streamId,12); FIELD(CudaEvent2,eventId,16);
FIELD(CudaEvent2,deviceId,24); FIELD(CudaEvent2,deviceTimestamp,40); FIELD(CudaEvent2,cudaEventSyncId,48);
#else
FIELD(CudaEvent,eventId,16); FIELD(CudaEvent,contextId,8); FIELD(CudaEvent,streamId,12);
#endif
#ifdef CHECK_KERNEL11
KERNEL(Kernel11,224); FIELD(Kernel11,priority,216);
#endif
_Static_assert(sizeof(CUpti_CallbackData)==72 && offsetof(CUpti_CallbackData,correlationId)==64,"callback");
