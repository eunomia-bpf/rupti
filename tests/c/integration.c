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
_Static_assert(sizeof(rupti_record) == 64, "record ABI");
_Static_assert(sizeof(rupti_correlation) == 264, "RM ABI");
static void *worker(void *p) {
  for (unsigned i=0; i<20000; ++i)
    rupti_observe((rupti_record){.kind=9,.time=i,.object=(uintptr_t)p});
  return NULL;
}
int main(void) {
  assert(rupti_ring_bytes() == 24 + 1024 * 72);
  // Exercise all cold local slots, then reuse each after a complete lap.
  rupti_record local;
  for (unsigned lap = 0; lap < 2; ++lap) {
    assert(!rupti_ring_pop(&local));
    for (unsigned i = 0; i < 1024; ++i)
      assert(rupti_observe((rupti_record){.kind = lap, .a = i}));
    assert(!rupti_observe((rupti_record){0}));
    for (unsigned i = 0; i < 1024; ++i)
      assert(rupti_ring_pop(&local) && local.kind == lap && local.a == i);
  }
  assert(!rupti_ring_pop(&local));
  _Alignas(8) unsigned char bad[sizeof(rupti_record) + 1] = {0};
  assert(rupti_ring_pop((void *)(bad + 1)) == -1);
  assert(rupti_ring_attach((void *)(UINTPTR_MAX - 7), rupti_ring_bytes(), 1) == -1);
  assert(rupti_ring_attach(bad, sizeof bad, 1) == -1);
  uint64_t result;
  assert(!rupti_gpu_to_cpu(200,&result));
  assert(rupti_calibrate(10,30,20,50));
  assert(rupti_gpu_to_cpu(30,&result) && result==70);
  assert(rupti_ring_attach(NULL,0,1)==-1);
  void *shm = mmap(0, rupti_ring_bytes(), PROT_READ | PROT_WRITE,
                   MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  assert(shm != MAP_FAILED);
  assert(!rupti_ring_attach(shm, rupti_ring_bytes(), 1));
  pthread_t ts[4];
  for (int i = 0; i < 4; i++)
    assert(!pthread_create(ts + i, 0, worker, 0));
  for (int i = 0; i < 4; i++)
    pthread_join(ts[i], 0);
  unsigned n = 0;
  rupti_record r;
  while (rupti_ring_pop(&r) == 1)
    n++;
  assert(n == 1024);
  assert(rupti_observe((rupti_record){.kind = 99, .a = 12345}));
  pid_t reader = fork();
  assert(reader >= 0);
  if (!reader) {
    assert(!rupti_ring_attach(shm, rupti_ring_bytes(), 0));
    assert(rupti_ring_pop(&r) == 1 && r.kind == 99 && r.a == 12345);
    _exit(0);
  }
  int rs;
  waitpid(reader, &rs, 0);
  assert(WIFEXITED(rs) && WEXITSTATUS(rs) == 0);
  assert(rupti_ring_pop(&r) == 0);
}
