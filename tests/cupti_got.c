#include "cupti_test.h"
#include "inline_hook.h"

// Compose the public lookup and attachment operations for a named import.
static int ih_got_attach_symbol(const char *module, const char *name,
                                const ih_options *options, ih_site **site) {
  void **slot = NULL;
  int rc = ih_got_find(module, name, &slot);
  return rc ? rc : ih_got_attach(slot, options, site);
}
static int (*trace_sync)(void);
static U observed;
static void replace(ih_context *ctx, void *user) {
  (void)user;
  ctx->override_value = trace_sync();
  ctx->overridden = 1;
}
static void observe(Handle data, U domain, U cbid, const Info *info) {
  (void)data;
  assert(domain == 1 && cbid == 17 && info->site == observed);
  observed++;
}
int main(void) {
  Handle so = dlopen("libcupti.so.13", RTLD_NOW | RTLD_LOCAL);
  assert(so);
  trace_sync = dlsym(so, "cuCtxSynchronize");
  assert(trace_sync);
  Handle sub;
  assert(!cuptiSubscribe(&sub, observe, NULL));
  assert(!cuptiEnableCallback(1, sub, 1, 17));
  assert(!cuCtxSynchronize() && !observed);
  ih_site *site = NULL;
  ih_options options = {.replace = replace, .flags = IH_LIVE};
  assert(!ih_got_attach_symbol("", "cuCtxSynchronize", &options, &site));
  assert(!cuCtxSynchronize() && observed == 2);
  assert(!ih_detach(site));
  assert(!ih_reclaim_quiescent(site));
  assert(!cuCtxSynchronize() && observed == 2);
  assert(!cuptiUnsubscribe(sub) && !cuptiFinalize());
  dlclose(so);
}
