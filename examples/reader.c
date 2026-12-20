#define _POSIX_C_SOURCE 200809L
#include "rupti.h"
#include <fcntl.h>
#include <inttypes.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

/* Attach only after the producer has initialized the mapping. Draining
 * consumes records and therefore requires write access. */
int main(int argc, char **argv) {
  if (argc != 2)
    return 1;
  size_t n = rupti_ring_bytes();
  int fd = shm_open(argv[1], O_RDWR | O_CLOEXEC, 0);
  if (fd < 0)
    return 2;
  struct stat st;
  if (fstat(fd, &st) || st.st_size != (off_t)n) {
    close(fd);
    return 3;
  }
  void *p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
  close(fd);
  if (p == MAP_FAILED || rupti_ring_attach(p, n, 0))
    return 4;
  rupti_record r;
  while (rupti_ring_pop(&r) == 1)
    printf("kind=%" PRIu64 " time=%" PRIu64 " object=%" PRIu64
           " stream=%" PRIu64 " a=%" PRIu64 "\n",
           r.kind, r.time, r.object, r.stream, r.a);
  return 0;
}
