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
 FIELD(t,correlationId,92); FIELD(t,gridId,96); FIELD(t,name,104); FIELD(t,graphNodeId,144); FIELD(t,graphId,156)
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
SYNC(Synchronization2,56); FIELD(Synchronization2,cudaEventSyncId,40); FIELD(Synchronization2,returnValue,48);
KERNEL(Kernel11,224); FIELD(Kernel11,priority,216);
#endif
SIZE(CudaEvent2,56); COMMON(CudaEvent2); FIELD(CudaEvent2,correlationId,4);
FIELD(CudaEvent2,contextId,8); FIELD(CudaEvent2,streamId,12); FIELD(CudaEvent2,eventId,16);
FIELD(CudaEvent2,deviceId,24); FIELD(CudaEvent2,deviceTimestamp,40); FIELD(CudaEvent2,cudaEventSyncId,48);
_Static_assert(sizeof(CUpti_CallbackData)==72 && offsetof(CUpti_CallbackData,correlationId)==64,"callback");

#ifdef CHECK_RECORDS
#include <assert.h>
#include <stdio.h>

#if PROFILE == 12
typedef CUpti_ActivityMemcpy5 Copy;
typedef CUpti_ActivityKernel9 Kernel;
typedef CUpti_ActivitySynchronization Sync;
#else
typedef CUpti_ActivityMemcpy6 Copy;
typedef CUpti_ActivityKernel10 Kernel;
typedef CUpti_ActivitySynchronization2 Sync;
#endif

#define READ(r) assert(fread(&(r), sizeof(r), 1, stdin) == 1)
#define CHECK_MEMORY(r) do { \
  assert((r).bytes == 19 && (r).start == 100 && (r).end == 200); \
  assert((r).deviceId == 13 && (r).contextId == 14 && (r).streamId == 15 && (r).correlationId == 12); \
} while (0)

// Interpret the Rust encoder output directly with the vendor declarations.
int main(void) {
  Copy c;
  READ(c);
  CHECK_MEMORY(c);
  assert(c.kind == 1 && c.copyKind == 1 && c.srcKind == 1 && c.dstKind == 3);
  assert(c.flags == 1 && c.runtimeCorrelationId == 12);
#if PROFILE == 13
  assert(c.copyCount == 32);
#endif
  CUpti_ActivityMemset4 m;
  READ(m);
  CHECK_MEMORY(m);
  assert(m.kind == 2 && m.value == 17 && m.flags == 1 && m.memoryKind == 3);
  for (unsigned i = 0; i < 2; ++i) {
    Kernel k;
    READ(k);
    assert(k.kind == (i ? 10 : 3) && k.start == 100 && k.end == 200 && k.completed == 200);
    assert(k.deviceId == 13 && k.contextId == 14 && k.streamId == 15);
    assert(k.gridX == 21 && k.gridY == 22 && k.gridZ == 23);
    assert(k.blockX == 24 && k.blockY == 25 && k.blockZ == 26);
    assert(k.dynamicSharedMemory == 27 && k.correlationId == 12 && k.gridId == 12);
    assert((uintptr_t)k.name == 20 && k.graphId == 28 && k.graphNodeId == 29);
  }
  CUpti_ActivityCudaEvent2 e;
  READ(e);
  assert(e.kind == 36 && e.correlationId == 12 && e.contextId == 14 && e.streamId == 15);
  assert(e.eventId == 30 && e.deviceId == 13 && e.deviceTimestamp == 200 && e.cudaEventSyncId == 32);
  Sync s;
  READ(s);
  assert(s.kind == 38 && s.type == 17 && s.start == 100 && s.end == 200);
  assert(s.correlationId == 12 && s.contextId == 14 && s.streamId == 15 && s.cudaEventId == 30);
#if PROFILE == 13
  assert(s.cudaEventSyncId == 32 && s.returnValue == 33);
#endif
  CUpti_ActivityExternalCorrelation x;
  READ(x);
  assert(x.kind == 39 && x.externalKind == 2 && x.externalId == 34 && x.correlationId == 12);
  assert(getchar() == EOF);
  return 0;
}
#endif
