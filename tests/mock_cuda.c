#include "rupti.h"
#include <errno.h>
#include <stdatomic.h>
static _Atomic unsigned creates, destroys, queries, records;
static _Atomic int ready, fail_destroy;
void mock_fail_destroy(void) { fail_destroy = 1; }
uint64_t mock_now(void) {
  errno = 19;
  static _Atomic uint64_t t;
  return atomic_fetch_add(&t, 10);
}
int mock_create(uint64_t *p) {
  *p = atomic_fetch_add(&creates, 1) + 1;
  return 0;
}
int mock_destroy(uint64_t p) {
  if (atomic_exchange(&fail_destroy, 0))
    return 1;
  (void)p;
  atomic_fetch_add(&destroys, 1);
  return 0;
}
int mock_record(uint64_t p, uint64_t s) {
  errno = 21;
  (void)p;
  (void)s;
  atomic_fetch_add(&records, 1);
  return 0;
}
int mock_query(uint64_t p) {
  (void)p;
  atomic_fetch_add(&queries, 1);
  return ready ? 0 : 600;
}
int mock_elapsed(float *p, uint64_t a, uint64_t b) {
  (void)a;
  (void)b;
  *p = 0.1f;
  return 0;
}
void mock_ready(int r) { ready = r; }
unsigned mock_count(unsigned n) {
  return n == 0 ? creates : n == 1 ? destroys : n == 2 ? queries : records;
}
int cuLaunchKernel(void *f, unsigned a, unsigned b, unsigned c, unsigned d,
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
  return 0;
}
int cuLaunchKernelEx(const rupti_launch_config *c, void *f, void **p,
                     void **e) {
  (void)c;
  (void)f;
  (void)p;
  (void)e;
  return 0;
}
int cuGraphLaunch(void *g, void *s) {
  (void)g;
  (void)s;
  return 0;
}
int cuMemcpyAsync(uint64_t d, uint64_t s, size_t n, void *t) {
  (void)d;
  (void)s;
  (void)n;
  (void)t;
  return 0;
}
int cuMemAlloc(uint64_t *p, size_t n) {
  (void)n;
  *p = 123;
  return 0;
}
int cuMemFree(uint64_t p) {
  (void)p;
  return 0;
}
int cuStreamSynchronize(void *s) {
  (void)s;
  return 0;
}
int cuCtxSynchronize(void) { return 0; }
int cuModuleGetFunction(void **f, void *m, const char *n) {
  (void)m;
  (void)n;
  *f = (void *)42;
  return 0;
}
int cuMemcpyHtoDAsync(uint64_t d, const void *s, size_t n, void *t) {
  return cuMemcpyAsync(d, (uintptr_t)s, n, t);
}
int cuMemcpyDtoHAsync(void *d, uint64_t s, size_t n, void *t) {
  return cuMemcpyAsync((uintptr_t)d, s, n, t);
}
int cuMemAllocAsync(uint64_t *p, size_t n, void *s) {
  (void)s;
  return cuMemAlloc(p, n);
}
int cuMemFreeAsync(uint64_t p, void *s) {
  (void)s;
  return cuMemFree(p);
}

#include <assert.h>
#include <string.h>
/* Diamond, deliberately enumerated in reverse order. */
static unsigned char edge[16][16];
static uint64_t last_node;
static int graph_fail;
static int cuGraphGetNodes(uint64_t g, uint64_t *nodes, size_t *n) {
  assert(g == 71);
  if (nodes)
    for (size_t i = 0; i < 4; i++)
      nodes[i] = 4 - i;
  *n = 4;
  return 0;
}
static int cuGraphNodeGetType(uint64_t node, int *type) {
  assert(node >= 1 && node <= 4);
  *type = 0;
  return 0;
}
static int cuGraphKernelNodeGetParams(uint64_t node, uint64_t *function) {
  *function = 1000 + node;
  return 0;
}
static int cuGraphGetEdges(uint64_t g, uint64_t *a, uint64_t *b, size_t *n) {
  assert(g == 71);
  *n = 0;
  for (unsigned i = 1; i <= 4; i++)
    for (unsigned j = 1; j <= 4; j++)
      if (edge[i][j]) {
        if (a) {
          a[*n] = i;
          b[*n] = j;
        }
        (*n)++;
      }
  return 0;
}
static int cuGraphAddDependencies(uint64_t g, const uint64_t *a,
                                  const uint64_t *b, size_t count) {
  assert(g == 71 && count == 1 && *a != *b && *a < 16 && *b < 16 &&
         !edge[*a][*b]);
  edge[*a][*b] = 1;
  return 0;
}
static int cuGraphAddEventRecordNode(uint64_t *o, uint64_t g,
                                     const uint64_t *deps, size_t n,
                                     uint64_t ev) {
  assert(ev && last_node < 15);
  *o = ++last_node;
  return n ? cuGraphAddDependencies(g, deps, o, n) : 0;
}
static int cuGraphDestroyNode(uint64_t x) {
  assert(x > 4 && x <= last_node);
  for (int i = 0; i < 16; i++)
    edge[i][x] = edge[x][i] = 0;
  return 0;
}
int cuGraphInstantiate(void **out, void *g, void **err, char *log, size_t n) {
  (void)g;
  (void)err;
  (void)log;
  (void)n;
  unsigned char path[16][16];
  memcpy(path, edge, sizeof path);
  for (int k = 1; k < 16; k++)
    for (int i = 1; i < 16; i++)
      for (int j = 1; j < 16; j++)
        path[i][j] |= path[i][k] & path[k][j];
  for (int i = 1; i < 16; i++)
    assert(!path[i][i]);
  assert(!path[2][3] && !path[3][2]);
  assert(edge[1][2] && edge[1][3] && edge[2][4] && edge[3][4]);
  if (last_node == 12) {
    assert(edge[5][1] && edge[1][6] && edge[6][7] && edge[6][9]);
    assert(edge[7][3] && edge[3][8] && edge[9][2] && edge[2][10]);
    assert(edge[8][11] && edge[10][11] && edge[11][4] && edge[4][12]);
  }
  if (graph_fail)
    return 42;
  *out = (void *)72;
  return 0;
}
int cuGraphExecDestroy(void *exec) {
  assert(exec == (void *)72);
  return 0;
}
void mock_graph(rupti_graph *s, int fail) {
  for (int i = 1; i < 16; i++)
    for (int j = 1; j < 16; j++)
      if (i > 4 || j > 4)
        assert(!edge[i][j]);
  last_node = 4;
  edge[1][2] = edge[1][3] = edge[2][4] = edge[3][4] = 1;
  graph_fail = fail;
  s->api = (rupti_graph_api){{mock_now, mock_create, mock_destroy, mock_record,
                              mock_query, mock_elapsed},
                             cuGraphGetNodes,
                             cuGraphNodeGetType,
                             cuGraphKernelNodeGetParams,
                             cuGraphGetEdges,
                             cuGraphAddEventRecordNode,
                             cuGraphAddDependencies,
                             cuGraphDestroyNode};
}
