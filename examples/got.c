#include "inline_hook.h"
#include "rupti.h"
#include <unistd.h>

/* Link to the test driver or to an ABI-compatible CUDA driver. */
extern int cuCtxSynchronize(void);
static int (*original)(void);
static int wrapped(void) { return rupti_cuCtxSynchronize(original); }

int main(void) {
  void **slot = 0;
  if (rupti_init(getpid(), 0, 0) ||
      ih_got_find("", "cuCtxSynchronize", &slot))
    return 1;
  void *saved = *slot;
  original = (int (*)(void))(uintptr_t)saved;
  void *replacement = (void *)(uintptr_t)wrapped;
  if (ih_pointer_replace(slot, saved, replacement))
    return 2;
  int rc = cuCtxSynchronize();
  if (ih_pointer_replace(slot, replacement, saved))
    return 3;
  rupti_record r;
  return rupti_ring_pop(&r) != 1 || r.kind != 5 || r.c != (uint64_t)rc;
}
