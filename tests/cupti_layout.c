// Optional compile-only comparison with an installed toolkit.
#include <cupti_activity.h>
#include <cupti_activity_deprecated.h>
#include <stddef.h>
#define SIZE(t, n) _Static_assert(sizeof(CUpti_Activity##t) == n, #t)
#define FIELD(t, f, n)                                                         \
  _Static_assert(offsetof(CUpti_Activity##t, f) == n, #t "." #f)
SIZE(API, 40);
FIELD(API, correlationId, 32);
SIZE(ExternalCorrelation, 24);
FIELD(ExternalCorrelation, correlationId, 16);
SIZE(Kernel9, 208);
SIZE(Kernel10, 216);
FIELD(Kernel10, start, 16);
FIELD(Kernel10, gridX, 52);
FIELD(Kernel10, blockX, 64);
FIELD(Kernel10, dynamicSharedMemory, 80);
FIELD(Kernel10, correlationId, 92);
FIELD(Kernel10, name, 104);
FIELD(Kernel10, graphNodeId, 144);
FIELD(Kernel10, graphId, 156);
FIELD(Kernel10, isDeviceLaunched, 208);
#ifdef CHECK_KERNEL11
SIZE(Kernel11, 224);
FIELD(Kernel11, priority, 216);
#endif
SIZE(Memcpy5, 88);
SIZE(Memcpy6, 96);
FIELD(Memcpy6, correlationId, 44);
FIELD(Memcpy6, copyCount, 88);
SIZE(Memset4, 88);
FIELD(Memset4, flags, 48);
SIZE(Synchronization, 40);
SIZE(Synchronization2, 56);
FIELD(Synchronization2, cudaEventSyncId, 40);
SIZE(CudaEvent2, 56);
FIELD(CudaEvent2, deviceTimestamp, 40);
_Static_assert(sizeof(CUpti_CallbackData) == 72 &&
                   offsetof(CUpti_CallbackData, correlationId) == 64,
               "callback");
