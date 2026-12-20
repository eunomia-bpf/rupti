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
static void emit(uint64_t kind, uint64_t object, uint64_t stream, uint64_t a,
                 uint64_t b, uint64_t c, uint64_t d) {
  rupti_record r = {kind, hook_now(), object, stream, a, b, c, d};
  rupti_observe(r);
}
int hook_launch(rupti_launch_fn fn, void *f, unsigned gx, unsigned gy,
                unsigned gz, unsigned bx, unsigned by, unsigned bz, unsigned sm,
                void *s, void **p, void **e) {
  if (!hook_enter())
    return fn(f, gx, gy, gz, bx, by, bz, sm, s, p, e);
  uint64_t start = hook_now(),
           t = rupti_begin_launch((uintptr_t)s, (uintptr_t)f, start);
  int rc = fn(f, gx, gy, gz, bx, by, bz, sm, s, p, e);
  rupti_end(t);
  if (!rc) {
    emit(1, (uintptr_t)f, (uintptr_t)s, ((uint64_t)gx << 32) | gy,
         ((uint64_t)gz << 32) | bx, ((uint64_t)by << 32) | bz, sm);
    emit(5, (uintptr_t)f, (uintptr_t)s, hook_now() - start, 0, 0, 0);
  }
  hook_leave();
  return rc;
}
int hook_ex(rupti_launch_ex_fn fn, const rupti_launch_config *c, void *f,
            void **p, void **e) {
  if (!hook_enter())
    return fn(c, f, p, e);
  uint64_t t =
      c ? rupti_begin_launch((uintptr_t)c->stream, (uintptr_t)f, hook_now())
        : 0;
  int rc = fn(c, f, p, e);
  rupti_end(t);
  if (!rc && c)
    emit(1, (uintptr_t)f, (uintptr_t)c->stream,
         ((uint64_t)c->grid[0] << 32) | c->grid[1],
         ((uint64_t)c->grid[2] << 32) | c->block[0],
         ((uint64_t)c->block[1] << 32) | c->block[2], c->smem);
  hook_leave();
  return rc;
}
int hook_graph(int (*fn)(void *, void *), void *g, void *s) {
  if (!hook_enter())
    return fn(g, s);
  uint64_t t = rupti_begin_launch((uintptr_t)s, (uintptr_t)g, hook_now());
  int rc = fn(g, s);
  rupti_end(t);
  if (!rc)
    emit(7, (uintptr_t)g, (uintptr_t)s, 0, 0, 0, 0);
  hook_leave();
  return rc;
}
int hook_copy(int (*fn)(uint64_t, uint64_t, size_t, void *), uint64_t d,
              uint64_t s, size_t n, void *st) {
  if (!hook_enter())
    return fn(d, s, n, st);
  uint64_t ticket = rupti_begin_launch((uintptr_t)st, (uintptr_t)d, hook_now());
  int rc = fn(d, s, n, st);
  rupti_end(ticket);
  if (!rc)
    emit(2, d, (uintptr_t)st, n, s, 0, 0);
  hook_leave();
  return rc;
}
int hook_htod(int (*fn)(uint64_t, const void *, size_t, void *), uint64_t d,
              const void *s, size_t n, void *st) {
  if (!hook_enter())
    return fn(d, s, n, st);
  uint64_t ticket = rupti_begin_launch((uintptr_t)st, (uintptr_t)d, hook_now());
  int rc = fn(d, s, n, st);
  rupti_end(ticket);
  if (!rc)
    emit(2, d, (uintptr_t)st, n, (uintptr_t)s, 1, 0);
  hook_leave();
  return rc;
}
int hook_dtoh(int (*fn)(void *, uint64_t, size_t, void *), void *d, uint64_t s,
              size_t n, void *st) {
  if (!hook_enter())
    return fn(d, s, n, st);
  uint64_t ticket = rupti_begin_launch((uintptr_t)st, (uintptr_t)d, hook_now());
  int rc = fn(d, s, n, st);
  rupti_end(ticket);
  if (!rc)
    emit(2, (uintptr_t)d, (uintptr_t)st, n, s, 2, 0);
  hook_leave();
  return rc;
}
int hook_alloc(int (*fn)(uint64_t *, size_t), uint64_t *p, size_t n) {
  if (!hook_enter())
    return fn(p, n);
  int rc = fn(p, n);
  if (!rc && p)
    emit(3, *p, 0, n, 0, 0, 0);
  hook_leave();
  return rc;
}
int hook_alloc_async(int (*fn)(uint64_t *, size_t, void *), uint64_t *p,
                     size_t n, void *s) {
  if (!hook_enter())
    return fn(p, n, s);
  int rc = fn(p, n, s);
  if (!rc && p)
    emit(3, *p, (uintptr_t)s, n, 0, 0, 0);
  hook_leave();
  return rc;
}
int hook_free(int (*fn)(uint64_t), uint64_t p) {
  if (!hook_enter())
    return fn(p);
  int rc = fn(p);
  if (!rc)
    emit(4, p, 0, 0, 0, 0, 0);
  hook_leave();
  return rc;
}
int hook_free_async(int (*fn)(uint64_t, void *), uint64_t p, void *s) {
  if (!hook_enter())
    return fn(p, s);
  int rc = fn(p, s);
  if (!rc)
    emit(4, p, (uintptr_t)s, 0, 0, 0, 0);
  hook_leave();
  return rc;
}
int hook_sync(int (*fn)(void *), void *s) {
  if (!hook_enter())
    return fn(s);
  uint64_t t = hook_now();
  int rc = fn(s);
  emit(5, 0, (uintptr_t)s, hook_now() - t, 1, rc, 0);
  hook_leave();
  return rc;
}
int hook_ctx(int (*fn)(void)) {
  if (!hook_enter())
    return fn();
  uint64_t t = hook_now();
  int rc = fn();
  emit(5, 0, 0, hook_now() - t, 1, rc, 0);
  hook_leave();
  return rc;
}
int hook_function(int (*fn)(void **, void *, const char *), void **f, void *m,
                  const char *n) {
  if (!hook_enter())
    return fn(f, m, n);
  int rc = fn(f, m, n);
  uint64_t h = 14695981039346656037ull;
  if (!rc && f && n) {
    for (unsigned i = 0; i < 128 && n[i]; i++)
      h = (h ^ (unsigned char)n[i]) * 1099511628211ull;
    emit(6, (uintptr_t)*f, 0, h, 0, 0, 0);
  }
  hook_leave();
  return rc;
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
