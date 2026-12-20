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
int rupti_rm_correlation(int, uint32_t, uint32_t, rupti_correlation *);
int rupti_rm_power_source(int, uint32_t, uint32_t, uint32_t *);
/* GOT hook adapters accept original functions as their first argument.
 * CUDA Driver ABI uses int results, pointer handles and 64-bit device
 * addresses. Runtime functions can use the generic observe/begin/end callback
 * interface. */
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
#ifdef __cplusplus
}
#endif
#endif
