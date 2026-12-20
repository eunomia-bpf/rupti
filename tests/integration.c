#define _GNU_SOURCE
#include "rupti.h"
#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
extern uint64_t mock_now(void);
extern int mock_create(uint64_t *), mock_destroy(uint64_t),
    mock_record(uint64_t, uint64_t), mock_query(uint64_t),
    mock_elapsed(float *, uint64_t, uint64_t);
extern void mock_ready(int);
extern void mock_fail_destroy(void);
extern unsigned mock_count(unsigned);
extern int cuLaunchKernel(void *, unsigned, unsigned, unsigned, unsigned,
                          unsigned, unsigned, unsigned, void *, void **,
                          void **);
extern int cuLaunchKernelEx(const rupti_launch_config *, void *, void **,
                            void **);
extern int cuGraphLaunch(void *, void *),
    cuMemcpyAsync(uint64_t, uint64_t, size_t, void *),
    cuMemAlloc(uint64_t *, size_t), cuMemFree(uint64_t),
    cuStreamSynchronize(void *), cuCtxSynchronize(void),
    cuModuleGetFunction(void **, void *, const char *);
extern int cuMemcpyHtoDAsync(uint64_t, const void *, size_t, void *),
    cuMemcpyDtoHAsync(void *, uint64_t, size_t, void *),
    cuMemAllocAsync(uint64_t *, size_t, void *),
    cuMemFreeAsync(uint64_t, void *);
static int launch(void) {
  return rupti_cuLaunchKernel(cuLaunchKernel, (void *)42, 2, 3, 4, 5, 6, 7, 8,
                              (void *)9, 0, 0);
}
static void *worker(void *p) {
  (void)p;
  for (unsigned i = 0; i < 20000; i++)
    assert(launch() == 0);
  return 0;
}
static volatile sig_atomic_t signals;
static void handler(int sig) {
  (void)sig;
  signals++;
  assert(launch() == 0);
}
static int reentry(void *f, unsigned a, unsigned b, unsigned c, unsigned d,
                   unsigned e, unsigned g, unsigned m, void *s, void **p,
                   void **x) {
  (void)f;
  (void)a;
  (void)b;
  (void)c;
  (void)d;
  (void)e;
  (void)g;
  (void)m;
  (void)s;
  (void)p;
  (void)x;
  raise(SIGUSR1);
  return 0;
}
_Static_assert(sizeof(rupti_record) == 64, "record ABI");
_Static_assert(sizeof(rupti_stats) == 696, "stats ABI");
_Static_assert(sizeof(rupti_correlation) == 264, "RM ABI");
_Static_assert(sizeof(rupti_launch_config) == 56, "launch ABI");
int main(void) {
  rupti_callbacks cb = {mock_now,    mock_create, mock_destroy,
                        mock_record, mock_query,  mock_elapsed};
  assert(rupti_init(getpid(), &cb, 1) == 0);
  assert(rupti_prepare_events() == 16);
  assert(mock_count(0) == 32);
  void *shm = mmap(0, rupti_ring_bytes(), PROT_READ | PROT_WRITE,
                   MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  assert(shm != MAP_FAILED);
  assert(!rupti_ring_attach(shm, rupti_ring_bytes(), 1));
  errno = 171;
  assert(launch() == 0);
  assert(errno == 171);
  assert(mock_count(3) == 2);
  for (int i = 0; i < 40; i++) {
    launch();
  }
  rupti_stats st;
  assert(!rupti_snapshot_stats(&st));
  assert(st.dropped_events > 0);
  assert(mock_count(2) > 0);
  mock_ready(1);
  assert(launch() == 0);
  assert(mock_count(3) > 32);
  uint64_t ptr = 0;
  assert(!rupti_cuMemAlloc(cuMemAlloc, &ptr, 1024));
  assert(!rupti_snapshot_stats(&st));
  assert(st.live == 1024 && st.high == 1024);
  assert(!rupti_cuMemFree(cuMemFree, ptr));
  assert(!rupti_snapshot_stats(&st));
  assert(st.live == 0);
  assert(!rupti_cuMemcpyAsync(cuMemcpyAsync, 1, 2, 4096, (void *)9));
  assert(!rupti_cuMemcpyHtoDAsync(cuMemcpyHtoDAsync, 1, (void *)2, 4096, 0));
  assert(!rupti_cuMemcpyDtoHAsync(cuMemcpyDtoHAsync, (void *)1, 2, 4096, 0));
  assert(!rupti_cuMemAllocAsync(cuMemAllocAsync, &ptr, 77, 0));
  assert(!rupti_cuMemFreeAsync(cuMemFreeAsync, ptr, 0));
  rupti_window(0);
  unsigned old = mock_count(3);
  assert(!launch());
  assert(mock_count(3) == old);
  rupti_window(1);
  assert(!rupti_cuStreamSynchronize(cuStreamSynchronize, (void *)9));
  assert(!rupti_cuCtxSynchronize(cuCtxSynchronize));
  void *f;
  assert(!rupti_cuModuleGetFunction(cuModuleGetFunction, &f, 0, "vector_add"));
  rupti_launch_config cfg = {{1, 2, 3}, {4, 5, 6}, 7, (void *)9, 0, 0};
  assert(!rupti_cuLaunchKernelEx(cuLaunchKernelEx, &cfg, f, 0, 0));
  assert(!rupti_cuGraphLaunch(cuGraphLaunch, 0, (void *)9));
  struct sigaction sa = {0};
  sa.sa_handler = handler;
  sigaction(SIGUSR1, &sa, 0);
  assert(!rupti_cuLaunchKernel(reentry, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0));
  assert(signals == 1);
  pthread_t ts[4];
  for (int i = 0; i < 4; i++)
    assert(!pthread_create(ts + i, 0, worker, 0));
  for (int i = 0; i < 4; i++)
    pthread_join(ts[i], 0);
  assert(!rupti_snapshot_stats(&st));
  assert(st.dropped > 0);
  unsigned n = 0;
  rupti_record r;
  while (rupti_ring_pop(&r) == 1)
    n++;
  assert(n == 1024);
  assert(rupti_observe((rupti_record){.kind = 99, .a = 12345}));
  pid_t reader = fork();
  assert(reader >= 0);
  if (!reader) {
    assert(!rupti_child_init(getpid(), 0, 0));
    assert(!rupti_ring_attach(shm, rupti_ring_bytes(), 0));
    assert(rupti_ring_pop(&r) == 1 && r.kind == 99 && r.a == 12345);
    _exit(0);
  }
  int rs;
  waitpid(reader, &rs, 0);
  assert(WIFEXITED(rs) && WEXITSTATUS(rs) == 0);
  assert(rupti_ring_pop(&r) == 0);
  assert(!rupti_release_events());
  assert(rupti_prepare_events() == 16);
  uint64_t stale = rupti_begin(123);
  assert(stale);
  pid_t pid = fork();
  assert(pid >= 0);
  if (pid == 0) {
    assert(rupti_snapshot_stats(&st) == -1);
    assert(!rupti_child_init(getpid(), &cb, 1));
    assert(rupti_prepare_events() == 16);
    uint64_t fresh = rupti_begin(123);
    assert(fresh && fresh != stale);
    unsigned before = mock_count(3);
    rupti_end(stale);
    assert(mock_count(3) == before);
    rupti_end(fresh);
    assert(mock_count(3) == before + 1);
    rupti_end(fresh);
    assert(mock_count(3) == before + 1);
    assert(!rupti_snapshot_stats(&st));
    assert(st.live == 0 && st.pid == (uint64_t)getpid());
    assert(!launch());
    _exit(0);
  }
  rupti_end(stale);
  int status;
  waitpid(pid, &status, 0);
  assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
  assert(rupti_calibrate(0, 100, 1000, 1100) == 1);
  uint64_t cpu;
  assert(rupti_gpu_to_cpu(500, &cpu) == 1 && cpu == 600);
  errno = 171;
  int probe = rupti_rm_probe();
  assert(errno == 171);
  printf("rm_probe=%d\n", probe);
  mock_fail_destroy();
  assert(rupti_release_events() == -1);
  assert(!rupti_release_events());
  assert(mock_count(0) == mock_count(1));
  rupti_quiesce();
  assert(!rupti_observe((rupti_record){0}));
  printf("integration passed: records=%u drops=%llu aggregate_skips=%llu "
         "events_created=%u destroyed=%u\n",
         n, (unsigned long long)st.dropped, (unsigned long long)st.lost,
         mock_count(0), mock_count(1));
  return 0;
}
