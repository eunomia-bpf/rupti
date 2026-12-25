#define _POSIX_C_SOURCE 200809L
#include "rupti.h"
#include <assert.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

int main(int argc, char **argv) {
  assert(argc == 2);
  char name[64];
  snprintf(name, sizeof name, "/rupti-%ld", (long)getpid());
  int fd = shm_open(name, O_RDWR | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
  size_t n = rupti_ring_bytes();
  assert(fd >= 0 && ftruncate(fd, n) == 0);
  void *p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
  close(fd);
  assert(p != MAP_FAILED && !rupti_ring_attach(p, n, 1));
  assert(rupti_observe((rupti_record){.kind = 99, .a = 321}));
  pid_t child = fork();
  if (!child) {
    execl(argv[1], argv[1], name, (char *)0);
    _exit(127);
  }
  int status;
  assert(child > 0 && waitpid(child, &status, 0) == child);
  assert(!shm_unlink(name));
  assert(WIFEXITED(status) && !WEXITSTATUS(status));
  rupti_record r;
  assert(rupti_ring_pop(&r) == 0);
}
