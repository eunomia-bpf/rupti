/* Read time-ordered binary rupti_record entries from stdin.
 * Arguments are two PTIMER / CLOCK_MONOTONIC_RAW pairs, in ns. */
#include "rupti.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
  if (argc != 5)
    return 2;
  uint64_t p[4];
  for (int i = 0; i < 4; i++)
    p[i] = strtoull(argv[1 + i], NULL, 0);
  if (rupti_init(1, NULL, 0) || rupti_calibrate(p[0], p[1], p[2], p[3]) != 1)
    return 2;
  rupti_record r;
  const char *sep = "";
  puts("{\"traceEvents\":[");
  while (fread(&r, sizeof r, 1, stdin) == 1) {
    const char *name;
    int gpu = 0;
    switch (r.kind) {
    case 1:
      name = "kernel submit";
      break;
    case 2:
      name = "copy submit";
      break;
    case 7:
      name = "graph submit";
      break;
    case 8:
      name = "stream duration";
      break;
    case 9:
      name = "graph kernel";
      gpu = r.d != 0;
      break;
    case 11:
      name = "PTIMER report";
      gpu = 1;
      break;
    case 12:
      name = "FECS";
      gpu = 1;
      break;
    default:
      continue;
    }
    uint64_t ts = r.time;
    if (gpu && rupti_gpu_to_cpu(r.time, &ts) != 1)
      continue;
    printf("%s{\"name\":\"%s\",\"pid\":%" PRIu64 ",\"tid\":%" PRIu64
           ",\"ts\":%.3f,",
           sep, name, r.kind, r.stream, (double)ts / 1000);
    if (r.kind == 8 || r.kind == 9)
      printf("\"ph\":\"X\",\"dur\":%.3f,", (double)r.a / 1000);
    else
      printf("\"ph\":\"i\",\"s\":\"t\",");
    printf("\"args\":{\"object\":\"%" PRIu64 "\",\"correlationId\":\"%" PRIu64
           "\",\"tag\":%" PRIu64 "}}",
           r.object, (r.kind == 9 || r.kind == 11) ? r.b : 0,
           r.kind == 12 ? r.a : 0);
    sep = ",\n";
  }
  puts("]}");
  return ferror(stdin) || ferror(stdout);
}
