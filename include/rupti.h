#ifndef RUPTI_H
#define RUPTI_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
typedef struct {
  uint64_t kind, time, object, stream, a, b, c, d;
} rupti_record;
typedef struct {
  uint64_t hash, ns;
} rupti_slow;
typedef struct {
  uint64_t live, high, lost, dropped, dropped_events, pid, histogram[65];
  rupti_slow top[8];
} rupti_stats;
typedef struct {
  uint64_t (*now)(void);
  int (*create)(uint64_t *);
  int (*destroy)(uint64_t);
  int (*record)(uint64_t, uint64_t);
  int (*query)(uint64_t);
  int (*elapsed)(float *, uint64_t, uint64_t);
} rupti_callbacks;
/* Public Driver API adapters. Pass handles through uintptr_t wrappers.
 * params extracts CUfunction with cuGraphKernelNodeGetParams. */
typedef struct {
  rupti_callbacks events;
  int (*nodes)(uint64_t, uint64_t *, size_t *);
  int (*type)(uint64_t, int *);
  int (*params)(uint64_t, uint64_t *);
  int (*edges)(uint64_t, uint64_t *, uint64_t *, size_t *);
  int (*event_node)(uint64_t *, uint64_t, const uint64_t *, size_t, uint64_t);
  int (*depend)(uint64_t, const uint64_t *, const uint64_t *, size_t);
  int (*destroy_node)(uint64_t);
} rupti_graph_api;
typedef struct { uint64_t node, function, start, end; } rupti_graph_slot;
/* Zero before use. One per executable, externally serialized. */
typedef struct {
  rupti_graph_api api;
  uint64_t owner, exec, completion, stream, correlation, pending, lost, epoch, ptimer, pending_time, reference;
  rupti_graph_slot slots[32];
  uint64_t nodes[32], from[128], to[128], plan[96];
  uint32_t incoming[32];
} rupti_graph;
typedef int (*rupti_instantiate_fn)(void **,void *,void **,char *,size_t);
int rupti_cuGraphInstantiate(rupti_graph *,size_t,rupti_instantiate_fn,void **,void *,void **,char *,size_t);
int rupti_cuGraphAddKernelNode(int (*)(void **,void *,void *const *,size_t,const void *),
                                void **,void *,void *const *,size_t,const void *);
int rupti_graph_launch(rupti_graph *,uint64_t,int (*)(void *,void *),void *,void *);
int rupti_graph_poll(rupti_graph *);
int rupti_cuGraphExecDestroy(rupti_graph *,int (*)(void *),void *);
int rupti_graph_release(rupti_graph *);
/* Setup requires exclusive access; callbacks remain valid through cold
 * teardown. CUDA callbacks use uintptr_t adapters: do not cast incompatible
 * function types. Host hot callbacks must be nonblocking and preserve errno. */
int rupti_init(uint64_t pid, const rupti_callbacks *, uint64_t every);
int rupti_child_init(uint64_t, const rupti_callbacks *, uint64_t);
void rupti_after_fork(uint64_t pid);
void rupti_quiesce(void);
void rupti_window(int);
uint64_t rupti_prepare_events(void);
int rupti_release_events(void);
uint64_t rupti_begin(uint64_t stream);
uint64_t rupti_begin_launch(uint64_t stream, uint64_t object,
                            uint64_t cpu_time);
void rupti_end(uint64_t ticket);
int rupti_observe(rupti_record);
size_t rupti_ring_bytes(void);
int rupti_ring_attach(void *, size_t, int initialize);
int rupti_ring_pop(rupti_record *);
int rupti_snapshot_stats(rupti_stats *);
int rupti_calibrate(uint64_t, uint64_t, uint64_t, uint64_t);
int rupti_gpu_to_cpu(uint64_t, uint64_t *);
typedef struct {
  uint64_t cpu, gpu;
} rupti_sample;
typedef struct {
  uint8_t clock, count, pad[6];
  rupti_sample samples[16];
} rupti_correlation;
int rupti_rm_sample(int, uint32_t, uint32_t, uint64_t (*)(void), rupti_sample *,
                    uint64_t *);
int rupti_rm_probe(void);
typedef struct { int fd; uint32_t client, parent, object; } rupti_rm;
typedef struct {
  uint32_t memory, pad;
  uint64_t offset, size;
  uint32_t available, reserved;
  uint64_t available_offset;
  uint8_t ctxsw, padding[3];
  uint32_t channel;
  uint64_t va;
} rupti_pma;
typedef struct {
  uint64_t consumed;
  uint8_t update, wait, pad[6];
  uint64_t available;
  uint8_t return_put, reserved[7];
  uint64_t put;
  uint32_t channel;
  uint8_t overflow, padding[3];
} rupti_cursor;
typedef struct { uint32_t first,read_end,write_end; } rupti_profile;
typedef struct {
  uint8_t op,kind,status,quad;
  uint32_t group,subgroup,offset,hi,value,mask_hi,mask;
} rupti_reg;
typedef struct { uint32_t count,mode; uint8_t passed,direct,pad[2]; rupti_reg ops[124]; } rupti_batch;
/* Supply fresh object handles, a subdevice parent for device mode or a
 * channel/group parent for context mode. Zero-initialize request structs. */
int rupti_pm_open(const rupti_rm *,uint32_t context_subdevice,uint32_t target_client,uint32_t target_context);
int rupti_rm_free(const rupti_rm *);
int rupti_pm_permission(const rupti_rm *,uint8_t out[3]);
int rupti_pm_start(const rupti_rm *,rupti_pma *,int pc_window);
int rupti_pm_stop(const rupti_rm *,uint32_t channel,int pc_window);
int rupti_pm_update(const rupti_rm *,rupti_cursor *);
int rupti_pm_credits(const rupti_rm *,uint32_t channel,const uint16_t *,size_t);
int rupti_pm_exec(const rupti_rm *,const rupti_profile *,rupti_batch *);
int rupti_pc_program(const rupti_rm *,const rupti_profile *,rupti_batch *,uint32_t channel,int blackwell,
                     uint32_t max_tpc,const uint16_t *tpc_counts,size_t gpcs);
int rupti_pm_span(const rupti_cursor *,uint64_t get,uint64_t size,uint64_t out[3]);
int rupti_counter_deltas(const uint32_t *,size_t,uint32_t previous[4],const uint32_t offsets[4],uint32_t out[4]);
typedef struct { uint64_t bits; uint8_t used,pad[7]; } rupti_partial;
typedef struct { uint64_t pc; uint8_t key,wave,active,reason,pad[4]; } rupti_pc;
typedef struct { uint64_t pc,key,samples,error,active_lanes,issued_lanes; } rupti_hot;
int rupti_pc_packet(const uint8_t data[32],rupti_partial states[2048],int blackwell,
                    rupti_pc out[4],uint32_t *tpc,uint32_t *dropped);
/* Optional host-supplied classifications, distinct from raw stall keys. */
typedef enum { RUPTI_OTHER=256, RUPTI_LONG_SCOREBOARD, RUPTI_SHORT_SCOREBOARD,
  RUPTI_BARRIER, RUPTI_WAIT, RUPTI_MATH_PIPE_THROTTLE, RUPTI_NOT_SELECTED,
  RUPTI_IMC_MISS, RUPTI_DRAIN, RUPTI_SELECTED } rupti_stall;
int rupti_pc_add(rupti_hot *,size_t,uint64_t pc,uint64_t key,uint64_t samples,uint64_t active,uint64_t issued);
typedef struct {
  uint32_t get,put;
  uint64_t count,dropped,var_dropped;
} rupti_fecs_header;
typedef struct {
  uint16_t kind,subtype;
  uint32_t var_data;
  uint8_t tag,vm;
  uint16_t seq;
  uint32_t context;
  uint64_t pid_mig,timestamp;
} rupti_fecs_record;
typedef struct { uint64_t active,request,save,restore,resets; uint32_t flags,pad; } rupti_fecs_state;
int rupti_fecs_open(const rupti_rm *,uint32_t subdevice,uint32_t header_mem,uint32_t records_mem,uint32_t count);
int rupti_fecs_enable(const rupti_rm *,int);
int rupti_fecs_pop(const rupti_rm *,const rupti_fecs_header *,const rupti_fecs_record *,uint32_t,
                   rupti_fecs_record *,int *ready,rupti_fecs_header *snapshot);
void rupti_fecs_step(rupti_fecs_state *,const rupti_fecs_record *,uint64_t durations[2]);
typedef struct { uint32_t device,memory; uint64_t size,linear; void *address; } rupti_mapping;
int rupti_rm_map(const rupti_rm *,int map_fd,rupti_mapping *);
int rupti_rm_unmap(const rupti_rm *,rupti_mapping *);
int rupti_report_pop(const uint64_t (*)[2],uint32_t,uint32_t *,uint32_t,uint32_t,uint64_t,rupti_record *);
int rupti_rm_correlation(int, uint32_t, uint32_t, rupti_correlation *);
/* GOT hook adapters accept original functions as their first argument.
 * CUDA Driver ABI uses int results, pointer handles and 64-bit device
 * addresses. Runtime launch dimensions pass by value. */
typedef int (*rupti_launch_fn)(void *, unsigned, unsigned, unsigned, unsigned,
                               unsigned, unsigned, unsigned, void *, void **,
                               void **);
int rupti_cuLaunchKernel(rupti_launch_fn, void *, unsigned, unsigned, unsigned,
                         unsigned, unsigned, unsigned, unsigned, void *,
                         void **, void **);
typedef struct {
  unsigned grid[3], block[3], smem;
  void *stream, *attrs;
  unsigned count;
} rupti_launch_config;
typedef int (*rupti_launch_ex_fn)(const rupti_launch_config *, void *, void **,
                                  void **);
int rupti_cuLaunchKernelEx(rupti_launch_ex_fn, const rupti_launch_config *,
                           void *, void **, void **);
int rupti_cuGraphLaunch(int (*)(void *, void *), void *, void *);
int rupti_cuMemcpyAsync(int (*)(uint64_t, uint64_t, size_t, void *), uint64_t,
                        uint64_t, size_t, void *);
int rupti_cuMemcpyHtoDAsync(int (*)(uint64_t, const void *, size_t, void *),
                            uint64_t, const void *, size_t, void *);
int rupti_cuMemcpyDtoHAsync(int (*)(void *, uint64_t, size_t, void *), void *,
                            uint64_t, size_t, void *);
int rupti_cuMemAlloc(int (*)(uint64_t *, size_t), uint64_t *, size_t);
int rupti_cuMemAllocAsync(int (*)(uint64_t *, size_t, void *), uint64_t *,
                          size_t, void *);
int rupti_cuMemFree(int (*)(uint64_t), uint64_t);
int rupti_cuMemFreeAsync(int (*)(uint64_t, void *), uint64_t, void *);
int rupti_cuStreamSynchronize(int (*)(void *), void *);
int rupti_cuCtxSynchronize(int (*)(void));
int rupti_cuModuleGetFunction(int (*)(void **, void *, const char *), void **,
                              void *, const char *);

typedef struct {
  unsigned x, y, z;
} rupti_dim3;
typedef struct {
  rupti_dim3 grid, block;
  size_t smem;
  void *stream, *attrs;
  unsigned count;
} rupti_runtime_config;
int rupti_cudaLaunchKernel(int (*)(const void *, rupti_dim3, rupti_dim3,
                                   void **, size_t, void *),
                           const void *, rupti_dim3, rupti_dim3, void **,
                           size_t, void *);
int rupti_cudaLaunchCooperativeKernel(
    int (*)(const void *, rupti_dim3, rupti_dim3, void **, size_t, void *),
    const void *, rupti_dim3, rupti_dim3, void **, size_t, void *);
int rupti_cudaLaunchKernelExC(int (*)(const rupti_runtime_config *,
                                      const void *, void **),
                              const rupti_runtime_config *, const void *,
                              void **);
int rupti_cuLaunchCooperativeKernel(
    int (*)(void *, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned,
            unsigned, void *, void **),
    void *, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned,
    unsigned, void *, void **);
int rupti_cudaGraphLaunch(int (*)(void *, void *), void *, void *);
int rupti_cuMemcpy(int (*)(uint64_t, uint64_t, size_t), uint64_t, uint64_t,
                   size_t);
int rupti_cuMemcpyHtoD(int (*)(uint64_t, const void *, size_t), uint64_t,
                       const void *, size_t);
int rupti_cuMemcpyDtoH(int (*)(void *, uint64_t, size_t), void *, uint64_t,
                       size_t);
int rupti_cuMemcpyDtoD(int (*)(uint64_t, uint64_t, size_t), uint64_t, uint64_t,
                       size_t);
int rupti_cuMemcpy2D(int (*)(const void *), const void *);
int rupti_cuMemcpy3D(int (*)(const void *), const void *);
int rupti_cuMemcpyDtoDAsync(int (*)(uint64_t, uint64_t, size_t, void *),
                            uint64_t, uint64_t, size_t, void *);
int rupti_cuMemcpy2DAsync(int (*)(const void *, void *), const void *, void *);
int rupti_cuMemcpy3DAsync(int (*)(const void *, void *), const void *, void *);
int rupti_cuMemAllocManaged(int (*)(uint64_t *, size_t, unsigned), uint64_t *,
                            size_t, unsigned);
int rupti_cuMemAllocFromPoolAsync(int (*)(uint64_t *, size_t, void *, void *),
                                  uint64_t *, size_t, void *, void *);
int rupti_cuMemAllocPitch(int (*)(uint64_t *, size_t *, size_t, size_t,
                                  unsigned),
                          uint64_t *, size_t *, size_t, size_t, unsigned);
int rupti_cuEventSynchronize(int (*)(void *), void *);
int rupti_cuStreamWaitEvent(int (*)(void *, void *, unsigned), void *, void *,
                            unsigned);
int rupti_cudaMalloc(int (*)(void **, size_t), void **, size_t);
int rupti_cudaFree(int (*)(void *), void *);
int rupti_cudaMemcpy(int (*)(void *, const void *, size_t, int), void *,
                     const void *, size_t, int);
int rupti_cudaMemcpy2D(int (*)(void *, size_t, const void *, size_t, size_t,
                               size_t, int),
                       void *, size_t, const void *, size_t, size_t, size_t,
                       int);
int rupti_cudaMemcpy3D(int (*)(const void *), const void *);
int rupti_cudaMallocAsync(int (*)(void **, size_t, void *), void **, size_t,
                          void *);
int rupti_cudaFreeAsync(int (*)(void *, void *), void *, void *);
int rupti_cudaMemcpyAsync(int (*)(void *, const void *, size_t, int, void *),
                          void *, const void *, size_t, int, void *);
int rupti_cudaMemcpy2DAsync(int (*)(void *, size_t, const void *, size_t,
                                    size_t, size_t, int, void *),
                            void *, size_t, const void *, size_t, size_t,
                            size_t, int, void *);
int rupti_cudaMemcpy3DAsync(int (*)(const void *, void *), const void *,
                            void *);
int rupti_cudaMallocManaged(int (*)(void **, size_t, unsigned), void **, size_t,
                            unsigned);
int rupti_cudaMallocFromPoolAsync(int (*)(void **, size_t, void *, void *),
                                  void **, size_t, void *, void *);
int rupti_cudaMallocPitch(int (*)(void **, size_t *, size_t, size_t), void **,
                          size_t *, size_t, size_t);
int rupti_cudaEventSynchronize(int (*)(void *), void *);
int rupti_cudaStreamWaitEvent(int (*)(void *, void *, unsigned), void *, void *,
                              unsigned);
int rupti_cudaDeviceSynchronize(int (*)(void));
int rupti_cudaStreamSynchronize(int (*)(void *), void *);
#ifdef __cplusplus
}
#endif
#endif
