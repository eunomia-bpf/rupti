#include <cupti_activity.h>
#include <cupti_activity_deprecated.h>
#include <stddef.h>
#include <cupti_runtime_cbid.h>
_Static_assert(CUPTI_ACTIVITY_ATTR_DEVICE_BUFFER_SIZE == 0 &&
               CUPTI_ACTIVITY_ATTR_DEVICE_BUFFER_POOL_LIMIT == 2 &&
               CUPTI_ACTIVITY_ATTR_ZEROED_OUT_ACTIVITY_BUFFER == 5 &&
               CUPTI_ACTIVITY_ATTR_PER_THREAD_ACTIVITY_BUFFER == 9, "activity buffers");
_Static_assert(CU_LAUNCH_ATTRIBUTE_PRIORITY == 8 && CUPTI_ACTIVITY_FLAG_FLUSH_FORCED == 1,
               "launch and flush");
_Static_assert(CUPTI_ERROR_INVALID_PARAMETER == 1 && CUPTI_ERROR_INVALID_OPERATION == 7 &&
               CUPTI_ERROR_PARAMETER_SIZE_NOT_SUFFICIENT == 10, "activity errors");
#if PROFILE == 13
#include <cupti_callbacks.h>
_Static_assert(CUPTI_ACTIVITY_ATTR_ENABLE_KERNEL_LATENCY_TIMESTAMPS == 15 &&
               CUPTI_ACTIVITY_ATTR_ENABLE_ALL_SYNC_RECORDS == 16 &&
               CUPTI_ACTIVITY_ATTR_ENABLE_CUDA_EVENT_DEVICE_TIMESTAMPS == 17 &&
               CUPTI_ACTIVITY_ATTR_ENABLE_KERNEL_LAUNCH_ATTRIBUTES == 18 &&
               CUPTI_ACTIVITY_ATTR_THREAD_ID_TYPE == 21, "extended activity attributes");
_Static_assert(offsetof(CUpti_SubscriberParams, structSize) == 0 &&
               offsetof(CUpti_SubscriberParams, subscriberName) == 8 &&
               offsetof(CUpti_SubscriberParams, oldSubscriberName) == 16 &&
               offsetof(CUpti_SubscriberParams, oldSubscriberSize) == 24 &&
               CUPTI_SUBSCRIBER_NAME_MAX_LEN == 53, "CUDA 13.0 subscriber prefix");
#endif
_Static_assert(CUPTI_RUNTIME_TRACE_CBID_cudaThreadSynchronize_v3020 == 126 &&
               CUPTI_RUNTIME_TRACE_CBID_cudaDeviceGetLimit_v3020 == 166, "runtime CBIDs");
_Static_assert(CUPTI_ACTIVITY_SYNCHRONIZATION_TYPE_EVENT_SYNCHRONIZE == 1 &&
               CUPTI_ACTIVITY_SYNCHRONIZATION_TYPE_STREAM_WAIT_EVENT == 2 &&
               CUPTI_ACTIVITY_SYNCHRONIZATION_TYPE_STREAM_SYNCHRONIZE == 3 &&
               CUPTI_ACTIVITY_SYNCHRONIZATION_TYPE_CONTEXT_SYNCHRONIZE == 4, "sync types");
#define SIZE(t, n) _Static_assert(sizeof(CUpti_Activity##t) == n, #t)
#define FIELD(t, f, n) _Static_assert(offsetof(CUpti_Activity##t, f) == n, #t "." #f)
#define COMMON(t) FIELD(t, kind, 0)
#define KERNEL(t, n)                                                                               \
  SIZE(t, n);                                                                                      \
  COMMON(t);                                                                                       \
  FIELD(t, start, 16);                                                                             \
  FIELD(t, end, 24);                                                                               \
  FIELD(t, completed, 32);                                                                         \
  FIELD(t, deviceId, 40);                                                                          \
  FIELD(t, contextId, 44);                                                                         \
  FIELD(t, streamId, 48);                                                                          \
  FIELD(t, cacheConfig, 4);                                                                        \
  FIELD(t, sharedMemoryConfig, 5);                                                                 \
  FIELD(t, registersPerThread, 6);                                                                 \
  FIELD(t, localMemoryPerThread, 84);                                                              \
  FIELD(t, localMemoryTotal, 88);                                                                  \
  FIELD(t, sharedMemoryExecuted, 140);                                                             \
  FIELD(t, clusterX, 176);                                                                         \
  FIELD(t, clusterY, 180);                                                                         \
  FIELD(t, clusterZ, 184);                                                                         \
  FIELD(t, localMemoryTotal_v2, 192);                                                              \
  FIELD(t, gridX, 52);                                                                             \
  FIELD(t, gridY, 56);                                                                             \
  FIELD(t, gridZ, 60);                                                                             \
  FIELD(t, blockX, 64);                                                                            \
  FIELD(t, blockY, 68);                                                                            \
  FIELD(t, blockZ, 72);                                                                            \
  FIELD(t, staticSharedMemory, 76);                                                                \
  FIELD(t, dynamicSharedMemory, 80);                                                               \
  FIELD(t, correlationId, 92);                                                                     \
  FIELD(t, gridId, 96);                                                                            \
  FIELD(t, name, 104);                                                                             \
  FIELD(t, queued, 120);                                                                           \
  FIELD(t, submitted, 128);                                                                        \
  FIELD(t, launchType, 136);                                                                       \
  FIELD(t, clusterSchedulingPolicy, 188);                                                          \
  FIELD(t, graphNodeId, 144);                                                                      \
  FIELD(t, graphId, 156)
#define MEMORY(t, n)                                                                               \
  SIZE(t, n);                                                                                      \
  COMMON(t);                                                                                       \
  FIELD(t, bytes, 8);                                                                              \
  FIELD(t, start, 16);                                                                             \
  FIELD(t, end, 24);                                                                               \
  FIELD(t, deviceId, 32);                                                                          \
  FIELD(t, contextId, 36);                                                                         \
  FIELD(t, streamId, 40);                                                                          \
  FIELD(t, correlationId, 44)
#define COPY(t, n)                                                                                 \
  MEMORY(t, n);                                                                                    \
  FIELD(t, copyKind, 4);                                                                           \
  FIELD(t, srcKind, 5);                                                                            \
  FIELD(t, dstKind, 6);                                                                            \
  FIELD(t, flags, 7);                                                                              \
  FIELD(t, runtimeCorrelationId, 48)
#define SYNC(t, n)                                                                                 \
  SIZE(t, n);                                                                                      \
  COMMON(t);                                                                                       \
  FIELD(t, type, 4);                                                                               \
  FIELD(t, start, 8);                                                                              \
  FIELD(t, end, 16);                                                                               \
  FIELD(t, correlationId, 24);                                                                     \
  FIELD(t, contextId, 28);                                                                         \
  FIELD(t, streamId, 32);                                                                          \
  FIELD(t, cudaEventId, 36)

SIZE(API, 40);
COMMON(API);
FIELD(API, cbid, 4);
FIELD(API, start, 8);
FIELD(API, end, 16);
FIELD(API, processId, 24);
FIELD(API, threadId, 28);
FIELD(API, correlationId, 32);
FIELD(API, returnValue, 36);
SIZE(ExternalCorrelation, 24);
COMMON(ExternalCorrelation);
FIELD(ExternalCorrelation, externalKind, 4);
FIELD(ExternalCorrelation, externalId, 8);
FIELD(ExternalCorrelation, correlationId, 16);
MEMORY(Memset4, 88);
FIELD(Memset4, value, 4);
FIELD(Memset4, flags, 48);
FIELD(Memset4, memoryKind, 50);
KERNEL(Kernel9, 208);
FIELD(Kernel9, shmemLimitConfig, 152);
_Static_assert(CUPTI_FUNC_SHMEM_LIMIT_DEFAULT == 0 && CUPTI_FUNC_SHMEM_LIMIT_OPTIN == 1, "shmem limit config");
_Static_assert(CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK == 8 &&
               CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES == 8, "shmem attrs");
_Static_assert(sizeof(CUlaunchAttribute) == 72 && offsetof(CUlaunchAttribute, value) == 8 &&
               sizeof(cudaLaunchAttribute) == 72 && offsetof(cudaLaunchAttribute, val) == 8 &&
               CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION == 4 && cudaLaunchAttributeClusterDimension == 4,
               "cluster launch attributes");
COPY(Memcpy5, 88);
SYNC(Synchronization, 40);
#if PROFILE == 13
KERNEL(Kernel10, 216);
FIELD(Kernel10, shmemLimitConfig, 152);
FIELD(Kernel10, isDeviceLaunched, 208);
COPY(Memcpy6, 96);
FIELD(Memcpy6, copyCount, 88);
SYNC(Synchronization2, 56);
FIELD(Synchronization2, cudaEventSyncId, 40);
FIELD(Synchronization2, returnValue, 48);
KERNEL(Kernel11, 224);
FIELD(Kernel11, isSharedMemoryCarveoutRequested, 137);
FIELD(Kernel11, sharedMemoryCarveoutRequested, 138);
FIELD(Kernel11, shmemLimitConfig, 152);
FIELD(Kernel11, channelID, 168);
FIELD(Kernel11, channelType, 172);
FIELD(Kernel11, maxPotentialClusterSize, 200);
FIELD(Kernel11, maxActiveClusters, 204);
FIELD(Kernel11, priority, 216);
FIELD(Memcpy6, graphNodeId, 64);
FIELD(Memcpy6, graphId, 72);
FIELD(Memcpy6, channelID, 76);
FIELD(Memcpy6, channelType, 80);
FIELD(Memset4, graphNodeId, 64);
FIELD(Memset4, graphId, 72);
FIELD(Memset4, channelID, 76);
FIELD(Memset4, channelType, 80);
_Static_assert(CUPTI_CHANNEL_TYPE_COMPUTE == 1 && CUPTI_CHANNEL_TYPE_ASYNC_MEMCPY == 2, "channel types");
_Static_assert(CUPTI_ACTIVITY_MEMORY_KIND_PAGEABLE == 1 && CUPTI_ACTIVITY_MEMORY_KIND_PINNED == 2 &&
               CUPTI_ACTIVITY_MEMORY_KIND_DEVICE == 3 && CUPTI_ACTIVITY_MEMORY_KIND_ARRAY == 4 &&
               CUPTI_ACTIVITY_MEMORY_KIND_MANAGED == 5, "memory kinds");
_Static_assert(CUPTI_ACTIVITY_MEMCPY_KIND_HTOD == 1 && CUPTI_ACTIVITY_MEMCPY_KIND_DTOH == 2 &&
               CUPTI_ACTIVITY_MEMCPY_KIND_DTOD == 8 && CUPTI_ACTIVITY_MEMCPY_KIND_HTOH == 9, "memcpy kinds");
#endif
SIZE(CudaEvent2, 56);
COMMON(CudaEvent2);
FIELD(CudaEvent2, correlationId, 4);
FIELD(CudaEvent2, contextId, 8);
FIELD(CudaEvent2, streamId, 12);
FIELD(CudaEvent2, eventId, 16);
FIELD(CudaEvent2, deviceId, 24);
FIELD(CudaEvent2, deviceTimestamp, 40);
FIELD(CudaEvent2, cudaEventSyncId, 48);
_Static_assert(sizeof(CUpti_CallbackData) == 72 &&
                   offsetof(CUpti_CallbackData, correlationId) == 64,
               "callback");

#include <cupti_profiler_target.h>
#include <cupti_pmsampling.h>
#include <cupti_target.h>
_Static_assert(CUPTI_ACTIVITY_KIND_MARKER == 12 && CUPTI_ACTIVITY_KIND_OVERHEAD == 17 &&
                   CUPTI_ACTIVITY_KIND_MEMCPY2 == 22 && CUPTI_ACTIVITY_KIND_STREAM == 37 &&
                   CUPTI_ACTIVITY_KIND_MEMORY == 45 && CUPTI_ACTIVITY_KIND_MEMORY2 == 49,
               "activity kinds");
SIZE(Marker2, 56);
FIELD(Marker2, name, 40);
SIZE(Overhead3, 56);
FIELD(Overhead3, start, 24);
SIZE(Stream, 24);
FIELD(Stream, correlationId, 20);
SIZE(Memory, 80);
FIELD(Memory, start, 24);
FIELD(Memory, processId, 56);
SIZE(Memory4, 128);
FIELD(Memory4, correlationId, 12);
FIELD(Memory4, address, 16);
FIELD(Memory4, streamId, 60);
FIELD(Memory4, isAsync, 72);
#if PROFILE == 12
SIZE(MemcpyPtoP4, 96);
typedef CUpti_ActivityMemcpyPtoP4 Peer;
#else
SIZE(MemcpyPtoP5, 112);
typedef CUpti_ActivityMemcpyPtoP5 Peer;
#endif
_Static_assert(offsetof(Peer, correlationId) == 60, "peer");
_Static_assert(sizeof(CUpti_ResourceData) == 24 && sizeof(CUpti_SynchronizeData) == 16 &&
                   sizeof(CUpti_NvtxData) == 24 && sizeof(CUpti_GraphData) == 56 &&
                   offsetof(CUpti_GraphData, graphExec) == 48,
               "callbacks");
_Static_assert(offsetof(CUpti_Device_GetChipName_Params, pChipName) == 24, "chip");
#ifdef CHECK_RECORDS
#include <assert.h>
#include <stdio.h>

#if PROFILE == 12
typedef CUpti_ActivityMemcpy5 Copy;
typedef CUpti_ActivityKernel9 Kernel;
typedef CUpti_ActivitySynchronization Sync;
#else
typedef CUpti_ActivityMemcpy6 Copy;
#ifdef KERNEL11
typedef CUpti_ActivityKernel11 Kernel;
#else
typedef CUpti_ActivityKernel10 Kernel;
#endif
typedef CUpti_ActivitySynchronization2 Sync;
#endif

#define READ(r) assert(fread(&(r), sizeof(r), 1, stdin) == 1)
#define CHECK_MEMORY(r)                                                                            \
  do {                                                                                             \
    assert((r).bytes == 19 && (r).start == 100 && (r).end == 200);                                 \
    assert((r).deviceId == 13 && (r).contextId == 14 && (r).streamId == 15 &&                      \
           (r).correlationId == 12);                                                               \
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
    assert(k.staticSharedMemory == 17 && k.dynamicSharedMemory == 27 && k.correlationId == 12 && k.gridId == 12);
    assert(k.cacheConfig.config.requested == 1 && k.cacheConfig.config.executed == 2);
    assert(k.sharedMemoryConfig == 75 && k.registersPerThread == 301);
    assert(k.sharedMemoryExecuted == 98304 && k.localMemoryPerThread == 64);
    uint64_t total = 64ULL * 21 * 22 * 23 * 24 * 25 * 26;
    assert(k.localMemoryTotal == (uint32_t)total && k.localMemoryTotal_v2 == total);
    assert(k.clusterX == 4 && k.clusterY == 2 && k.clusterZ == 1);
    assert((uintptr_t)k.name == 20 && k.graphId == 28 && k.graphNodeId == 29);
  }
  CUpti_ActivityCudaEvent2 e;
  READ(e);
  assert(e.kind == 36 && e.correlationId == 12 && e.contextId == 14 && e.streamId == 15);
  assert(e.eventId == 30 && e.deviceId == 13 && e.deviceTimestamp == 200 &&
         e.cudaEventSyncId == 32);
  Sync s;
  READ(s);
  assert(s.kind == 38 && s.type == 17 && s.start == 100 && s.end == 200);
  assert(s.correlationId == 12 && s.contextId == 14 && s.streamId == 15 && s.cudaEventId == 30);
#if PROFILE == 13
  assert(s.cudaEventSyncId == 32 && s.returnValue == 33);
#endif
  CUpti_ActivityMarker2 marker;
  READ(marker);
  assert(marker.id == 12 && marker.timestamp == 100 && (uintptr_t)marker.name == 20);
  CUpti_ActivityOverhead3 overhead;
  READ(overhead);
  assert(overhead.overheadKind == CUPTI_ACTIVITY_OVERHEAD_CUPTI_BUFFER_FLUSH);
  assert(overhead.start == 100 && overhead.end == 200);
  Peer peer;
  READ(peer);
  CHECK_MEMORY(peer);
  assert(peer.srcDeviceId == 21 && peer.srcContextId == 22);
  assert(peer.dstDeviceId == 24 && peer.dstContextId == 25);
  CUpti_ActivityStream stream;
  READ(stream);
  assert(stream.contextId == 14 && stream.streamId == 15 && stream.priority == 27);
  assert(stream.correlationId == 12 && stream.flag == 17);
  CUpti_ActivityMemory lifetime;
  READ(lifetime);
  assert(lifetime.address == 29 && lifetime.bytes == 19 && lifetime.processId == 27);
  assert(lifetime.start == 100 && lifetime.end == 200 && lifetime.contextId == 14);
  CUpti_ActivityMemory4 memory;
  READ(memory);
  assert(memory.memoryOperationType == 30 && memory.memoryKind == 17);
  assert(memory.address == 29 && memory.timestamp == 100 && memory.bytes == 19);
  assert(memory.isAsync == 1 && memory.processId == 27 && memory.deviceId == 13 && memory.correlationId == 12);
  CUpti_ActivityExternalCorrelation x;
  READ(x);
  assert(x.kind == 39 && x.externalKind == 2 && x.externalId == 34 && x.correlationId == 12);
#if PROFILE == 13 && defined(KERNEL11)
  CUpti_ActivityKernel11 k11;
  READ(k11);
  assert(k11.kind == 10 && k11.channelID == 7 && k11.channelType == 1);
  assert(k11.isSharedMemoryCarveoutRequested == 1 && k11.sharedMemoryCarveoutRequested == 100);
  assert(k11.sharedMemoryConfig == 2 && k11.sharedMemoryExecuted == 233472);
  assert(k11.maxPotentialClusterSize == 8 && k11.maxActiveClusters == 4);
  assert(k11.localMemoryTotal == (uint32_t)270336000ULL && k11.localMemoryTotal_v2 == 270336000ULL);
  assert(k11.shmemLimitConfig == CUPTI_FUNC_SHMEM_LIMIT_OPTIN && k11.graphId == 28);
  assert(k11.priority == -3);
  CUpti_ActivityMemcpy6 c6;
  READ(c6);
  assert(c6.kind == 1 && c6.copyKind == 8 && c6.srcKind == 3 && c6.dstKind == 3);
  assert(c6.graphNodeId == 99 && c6.graphId == 77 && c6.channelID == 5 && c6.channelType == 1);
#endif
  assert(getchar() == EOF);
  return 0;
}
#endif
