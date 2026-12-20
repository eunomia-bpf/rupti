// The driver and runtime share graph handles. Use the original driver
// enumeration ABI and bridge the newer instantiation flags at the call site.
typedef struct {
  H f;
  Dim grid, block;
  U shared;
  H *args, *extra;
} Params;
typedef struct {
  rupti_graph graph;
  Work nodes[32];
  U count, device, context, kind;
} Graph;
static Graph graphs[32];
static atomic_bool graph_busy;
TLS Graph *building;
TLS int (*instantiate_flags)(H *, H, Q);
TLS Q flags_arg;

static int nodes(Q g, Q *n, size_t *count) {
  return CALL(cuGraphGetNodes, (H, H *, size_t *), ((H)g, (H *)n, count));
}
static int node_type(Q n, int *type) {
  return CALL(cuGraphNodeGetType, (H, int *), ((H)n, type));
}
static int params(Q node, Q *f) {
  Params p = {0};
  if (CALL(cuGraphKernelNodeGetParams, (H, Params *), ((H)node, &p)) ||
      !building || building->count >= 32)
    return 1;
  *f = (Q)p.f;
  Work *w = &building->nodes[building->count++];
  *w = kernel(p.f, p.grid, p.block, p.shared, NULL).w;
  w->node = node;
  w->name = symbol(p.f, 1, NULL);
  return 0;
}
static int edges(Q g, Q *a, Q *b, size_t *n) {
  return CALL(cuGraphGetEdges, (H, H *, H *, size_t *),
              ((H)g, (H *)a, (H *)b, n));
}
static int add_event(Q *node, Q g, const Q *deps, size_t n, Q e) {
  return CALL(cuGraphAddEventRecordNode, (H *, H, H const *, size_t, H),
              ((H *)node, (H)g, (H const *)deps, n, (H)e));
}
static int link_nodes(Q g, const Q *a, const Q *b, size_t n) {
  return CALL(cuGraphAddDependencies, (H, H const *, H const *, size_t),
              ((H)g, (H const *)a, (H const *)b, n));
}
static int remove_node(Q node) {
  return CALL(cuGraphDestroyNode, (H), ((H)node));
}
static void drain(Graph *s) {
  rupti_record r;
  while (rupti_ring_pop(&r) == 1) {
    if (r.kind != 9)
      continue;
    for (U i = 0; i < s->count; i++) {
      Work w = s->nodes[i];
      if (w.node != r.object)
        continue;
      w.kind = s->kind;
      w.id = r.b;
      w.stream = uid((H)r.stream);
      w.device = s->device;
      w.context = s->context;
      w.graph = uid((H)s->graph.exec);
      emit_work(&w, r.time, r.time + r.a, 0);
      break;
    }
  }
  atomic_fetch_add_explicit(&drops, s->graph.lost, memory_order_relaxed);
  s->graph.lost = 0;
}
static void poll_graphs(void) {
  if (!live_graphs || atomic_exchange(&graph_busy, true))
    return;
  for (U i = 0; i < 32; i++) {
    Graph *s = &graphs[i];
    if (s->graph.pending) {
      rupti_graph_poll(&s->graph);
      drain(s);
    }
  }
  graph_busy = false;
}
static int via_flags(H *out, H g, H *error, char *log, size_t n) {
  (void)error;
  (void)log;
  (void)n;
  return instantiate_flags(out, g, flags_arg);
}
static int instantiate(Call *call, rupti_instantiate_fn real, H *out, H g,
                       H *error, char *log, size_t n) {
  if (!(call->mask & (BIT(10) | BIT(3))) || atomic_exchange(&graph_busy, true))
    return real(out, g, error, log, n);
  Graph *s = NULL;
  for (U i = 0; i < 32; i++)
    if (!graphs[i].graph.owner) {
      s = &graphs[i];
      break;
    }
  if (!s || !NEXT(cuGraphDestroyNode, DRIVER)) {
    graph_busy = false;
    return real(out, g, error, log, n);
  }
  memset(s, 0, sizeof *s);
  s->graph.api = (rupti_graph_api){
      {timestamp, make_event, drop_event, put_event, ready_event, elapsed},
      nodes,
      node_type,
      params,
      edges,
      add_event,
      link_nodes,
      remove_node};
  building = s;
  int rc = rupti_cuGraphInstantiate(&s->graph, 32, real, out, g, error, log, n);
  building = NULL;
  if (s->graph.exec && !atomic_exchange(&live_graphs, true))
    refresh();
  graph_busy = false;
  return rc;
}
static int with_flags(Call *call, int (*real)(H *, H, Q), H *out, H g,
                      Q flags) {
  instantiate_flags = real;
  flags_arg = flags;
  return instantiate(call, via_flags, out, g, NULL, NULL, 0);
}
static Op graph_op(H exec, H stream) {
  U id = uid(exec);
  return (Op){.w = {.kind = 10, .graph = id ? id : 1}, .stream = stream};
}
static int replay(Call *call, int (*real)(H, H), H exec, H stream) {
  if (!live_graphs || atomic_exchange(&graph_busy, true))
    return real(exec, stream);
  for (U i = 0; i < 32; i++) {
    Graph *s = &graphs[i];
    if (!exec || s->graph.exec != (Q)exec)
      continue;
    rupti_graph_poll(&s->graph);
    drain(s);
    if (!(call->mask & (BIT(10) | BIT(3)))) {
      s->graph.pending = 0;
      break;
    }
    s->device = call->w.device;
    s->context = call->w.context;
    s->kind = call->mask & BIT(10) ? 10 : 3;
    int rc = rupti_graph_launch(&s->graph, call->api.id, real, exec, stream);
    drain(s);
    graph_busy = false;
    return rc;
  }
  graph_busy = false;
  return real(exec, stream);
}
static int destroy_exec(int (*real)(H), H exec) {
  if (!live_graphs || atomic_exchange(&graph_busy, true))
    return real(exec);
  for (U i = 0; i < 32; i++) {
    Graph *s = &graphs[i];
    if (!exec || s->graph.exec != (Q)exec)
      continue;
    rupti_graph_poll(&s->graph);
    drain(s);
    int rc = rupti_cuGraphExecDestroy(&s->graph, real, exec);
    drain(s);
    bool any = false;
    for (U j = 0; j < 32; j++)
      any |= graphs[j].graph.exec != 0;
    live_graphs = any;
    if (!any)
      refresh();
    graph_busy = false;
    return rc;
  }
  graph_busy = false;
  return real(exec);
}
