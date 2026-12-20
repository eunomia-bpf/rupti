#include "rupti.h"
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <unistd.h>
/* Initial-exec TLS remains allocation-free during signal reentry. */
static __thread _Atomic unsigned nested
    __attribute__((tls_model("initial-exec")));
typedef uint64_t (*clock_fn)(void);
static _Atomic(clock_fn) stamp;
void hook_leave(void) {
  atomic_store_explicit(&nested, 0, memory_order_relaxed);
}
static void child(void) {
  hook_leave();
  rupti_after_fork((uint64_t)getpid());
}
int rupti_register_fork(void) { return pthread_atfork(0, 0, child); }
/* Keep wrappers in the Rust static archive, and export them through Rust shims.
 */
void rupti_set_stamp(uint64_t (*f)(void)) { stamp = f; }
uint64_t hook_now(void) {
  int saved = errno;
  clock_fn now = atomic_load_explicit(&stamp, memory_order_relaxed);
  uint64_t t = now ? now() : 0;
  errno = saved;
  return t;
}

void rupti_clear_stamp(void) { stamp = 0; }

int hook_enter(void) {
  if (nested)
    return 0;
  atomic_store_explicit(&nested, 1, memory_order_relaxed);
  return 1;
}
/* Some prebuilt integer helpers reference a personality even with panic=abort.
 * There are no cleanup pads here. Foreign exceptions must not cross the ABI. */
#include <unwind.h>
__attribute__((weak)) _Unwind_Reason_Code rust_eh_personality(
    int version, _Unwind_Action actions, _Unwind_Exception_Class cls,
    struct _Unwind_Exception *exception, struct _Unwind_Context *context) {
  (void)version;
  (void)actions;
  (void)cls;
  (void)exception;
  (void)context;
  return _URC_CONTINUE_UNWIND;
}
