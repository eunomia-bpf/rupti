typedef struct { H f; Dim grid, block; U shared; H *args, *extra; } Params;
typedef struct { H exec; size_t sources, kernels; const char *label; rupti_graph graph; Work nodes[32];
    Work launch; U count; } Graph;
static Graph graphs[32]; static atomic_bool graph_busy; TLS Graph *building; TLS int (*instantiate_flags)(H *, H, Q);
TLS Q flags_arg; TLS int (*instantiate_params)(H *, H, H); TLS H params_arg;
static int nodes(Q g, Q *n, size_t *count) {
  int rc = CALL(cuGraphGetNodes, (H, H *, size_t *), ((H)g, (H *)n, count));
  if (!rc && !n && building) building->sources = *count;
  return rc;
}
static int node_type(Q n, int *type) { return CALL(cuGraphNodeGetType, (H, int *), ((H)n, type)); }
static int params(Q node, Q *f) {
  Params p = {0};
  if (CALL(cuGraphKernelNodeGetParams, (H, Params *), ((H)node, &p)) || !building || building->count >= 32) return 1;
  *f = (Q)p.f; Work *w = &building->nodes[building->count++];
  *w = kernel(p.f, p.grid, p.block, p.shared, NULL).w; w->node = node; w->name = symbol(p.f, 1, NULL); return 0;
}
static int edges(Q g, Q *a, Q *b, size_t *n) { return CALL(cuGraphGetEdges, (H, H *, H *, size_t *), ((H)g, (H *)a, (H *)b, n)); }
static int add_event(Q *node, Q g, const Q *deps, size_t n, Q e) {
  return CALL(cuGraphAddEventRecordNode, (H *, H, H const *, size_t, H), ((H *)node, (H)g, (H const *)deps, n, (H)e));
}
static int link_nodes(Q g, const Q *a, const Q *b, size_t n) {
  return CALL(cuGraphAddDependencies, (H, H const *, H const *, size_t), ((H)g, (H const *)a, (H const *)b, n));
}
static int remove_node(Q node) { return CALL(cuGraphDestroyNode, (H), ((H)node)); }
static void drain(Graph *s) {
  rupti_record r;
  while (rupti_ring_pop(&r) == 1) {
    if (r.kind != 9) continue;
    for (U i = 0; i < s->count; i++) {
      Work w = s->nodes[i]; if (w.node != r.object) continue;
      graph_work(&w,&s->launch,r.b,uid((H)r.stream)); emit_work(&w,r.time,r.time+r.a,0); break;
    }
  }
  lose(s->graph.lost); s->graph.lost = 0;
}
static void poll_graphs(void) {
  if (!live_graphs || atomic_exchange(&graph_busy, true)) return;
  for (U i = 0; i < 32; i++) {
    Graph *s = &graphs[i]; if (s->graph.pending) { rupti_graph_poll(&s->graph); drain(s); }
  }
  graph_busy = false;
}
static int via_flags(H *out, H g, H *error, char *log, size_t n) {
  (void)error; (void)log; (void)n; return instantiate_flags(out, g, flags_arg);
}
static int via_params(H *out, H g, H *error, char *log, size_t n) {
  (void)error; (void)log; (void)n; return instantiate_params(out, g, params_arg);
}
static char *decimal(char *p, size_t n) {
  size_t scale=1000; while (scale>1 && scale>n) scale/=10;
  do { *p++='0'+n/scale; n%=scale; scale/=10; } while (scale); return p;
}
static void describe(Graph *s, H g) {
  if (!s->sources && nodes((Q)g, NULL, &s->sources)) return;
  static Q list[4096]; size_t n = s->sources; if (!n || n > 4096) return;
  bool known = !nodes((Q)g, list, &n) && n == s->sources;
  for (size_t i = 0; known && i < n; i++) {
    int type; known = !node_type(list[i], &type);
    if (known && !type) s->kernels++;
  }
  if (!known) return;
  static struct { size_t sources, kernels; char text[80]; } labels[128];
  for (size_t i = 0; i < 128; i++) {
    if (!labels[i].sources) {
      labels[i].sources = n; labels[i].kernels = s->kernels;
      char *p=decimal(stpcpy(labels[i].text,"<graph:"),n);
      strcpy(decimal(stpcpy(p,"_nodes,"),s->kernels),"_kernels>");
    }
    if (labels[i].sources == n && labels[i].kernels == s->kernels) { s->label = labels[i].text; break; }
  }
}
static int instantiate(Call *call, rupti_instantiate_fn real, H *out, H g, H *error, char *log, size_t n) {
  if (!(call->mask & (BIT(10) | BIT(3))) || atomic_exchange(&graph_busy, true)) return real(out, g, error, log, n);
  Graph *s = NULL; for (U i = 0; i < 32; i++) if (!graphs[i].exec && !graphs[i].graph.owner) { s = &graphs[i]; break; }
  if (!s) { graph_busy = false; return real(out, g, error, log, n); }
  memset(s, 0, sizeof *s);
  s->graph.api = (rupti_graph_api){
      {timestamp, make_event, drop_event, put_event, ready_event, elapsed}, nodes, node_type, params,
      edges, add_event, link_nodes, remove_node};
  building = s;
  int rc = NEXT(cuGraphDestroyNode, DRIVER) ? rupti_graph_instantiate(&s->graph, 32, real, out, g, error, log, n)
          : real(out, g, error, log, n);
  building = NULL;
  if (!rc && out && *out) {
    int saved = errno; s->exec = *out;
    if (s->graph.exec) s->kernels = s->count;
    else describe(s, g);
    if (!atomic_exchange(&live_graphs, true)) refresh();
    errno = saved;
  }
  graph_busy = false; return rc;
}
static int with_flags(Call *call, int (*real)(H *, H, Q), H *out, H g, Q flags) {
  instantiate_flags = real; flags_arg = flags; return instantiate(call, via_flags, out, g, NULL, NULL, 0);
}
static int with_params(Call *call, int (*real)(H *, H, H), H *out, H g, H params) {
  instantiate_params = real; params_arg = params; return instantiate(call, via_params, out, g, NULL, NULL, 0);
}
static Op graph_op(H exec, H stream) {
  U id = uid(exec);
  Op op = kernel(NULL, (Dim){1, 1, 1}, (Dim){1, 1, 1}, 0, stream); op.w.graph = id ? id : 1; return op;
}
static int replay(Call *call, int (*real)(H, H), H exec, H stream) {
  H queue = !stream && call->site->ptsz ? (H)2 : stream;
  Graph *s = NULL; bool locked = live_graphs && !atomic_exchange(&graph_busy,true);
  if (locked) for (U i=0;i<32;i++) if (exec && graphs[i].exec==exec) { s=&graphs[i]; break; }
  int saved=errno; U mode = route((Q)exec,s?s->graph.owner:0,pid,s?s->graph.exec:0,call->w.kind!=0,capturing(queue));
  if (mode==1) {
    rupti_graph_poll(&s->graph); drain(s); s->launch=call->w; errno=saved;
    int rc=rupti_graph_launch(&s->graph,call->api.id,real,exec,stream);
    saved=errno; drain(s); graph_busy=false; errno=saved; return rc;
  }
  call->w.name = s && s->label ? s->label : call->site->name;
  if (locked) graph_busy=false;
  if (!mode) { errno=saved; return real(exec,stream); }
  call->ticket = gpu_begin((uintptr_t)call->ctx, (Q)queue, &call->w);
  if (!call->ticket) lost();
  errno=saved; return real(exec, stream);
}
static int destroy_exec(int (*real)(H), H exec) {
  if (!live_graphs || atomic_exchange(&graph_busy, true)) return real(exec);
  for (U i = 0; i < 32; i++) {
    Graph *s = &graphs[i]; if (!exec || s->exec != exec) continue;
    int rc, saved=errno; if (s->graph.exec) { rupti_graph_poll(&s->graph); drain(s); errno=saved;
      rc=rupti_graph_destroy(&s->graph,real,exec); saved=errno; drain(s); errno=saved; } else rc=real(exec);
    if (!rc) s->exec = NULL;
    bool any = false; for (U j = 0; j < 32; j++) any |= graphs[j].exec != NULL;
    live_graphs = any; if (!any) refresh();
    graph_busy = false; return rc;
  }
  graph_busy = false; return real(exec);
}
