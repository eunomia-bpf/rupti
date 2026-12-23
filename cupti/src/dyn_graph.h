#include <sys/mman.h>
// Dynamic 64-bank HBM shadow-marker PTX backend for general CUDA Graphs (1..=4096 nodes,
// covering kernel, memcpy, and memset nodes). Coalesced fan-out and fan-in markers stay
// strictly off the critical path; bank/slot bounds are verified in core/src/hw_stamp.rs.
static const char dyn_stamp_ptx[] =
    ".version 6.0\n.target sm_60\n.address_size 64\n"
    ".visible .entry rupti_dyn_probe(.param .u64 dst) {\n"
    ".reg .b64 i,t; mov.u64 t,%globaltimer; ld.param.u64 i,[dst];\n"
    "st.global.u64 [i],t; ret; }\n"
    ".visible .entry rupti_dyn_begin(.param .u64 base, .param .u32 rs, .param .u32 slot) {\n"
    ".reg .b64 b,q,o,a,t; .reg .b32 r,s;\n"
    "mov.u64 t,%globaltimer;\n"
    "ld.param.u64 b,[base]; ld.param.u32 r,[rs]; ld.param.u32 s,[slot];\n"
    "atom.global.add.u64 q,[b],1; and.b64 q,q,63;\n"
    "cvt.u64.u32 o,r; mul.lo.u64 o,q,o; cvt.u64.u32 a,s; add.u64 o,o,a;\n"
    "mul.lo.u64 o,o,8; add.u64 a,b,8; add.u64 a,a,o;\n"
    "st.global.u64 [a],t; ret; }\n"
    ".visible .entry rupti_dyn_mark(.param .u64 base, .param .u32 rs, .param .u32 slot) {\n"
    ".reg .b64 b,q,o,a,t; .reg .b32 r,s;\n"
    "mov.u64 t,%globaltimer;\n"
    "ld.param.u64 b,[base]; ld.param.u32 r,[rs]; ld.param.u32 s,[slot];\n"
    "ld.global.u64 q,[b]; sub.u64 q,q,1; and.b64 q,q,63;\n"
    "cvt.u64.u32 o,r; mul.lo.u64 o,q,o; cvt.u64.u32 a,s; add.u64 o,o,a;\n"
    "mul.lo.u64 o,o,8; add.u64 a,b,8; add.u64 a,a,o;\n"
    "st.global.u64 [a],t; ret; }\n"
    ".visible .entry rupti_dyn_end(.param .u64 base, .param .u32 rs, .param .u32 slot, "
    ".param .u64 completed) {\n"
    ".reg .b64 b,q,k,o,a,t,d; .reg .b32 r,s; .reg .pred skip;\n"
    "mov.u64 t,%globaltimer;\n"
    "ld.param.u64 b,[base]; ld.param.u32 r,[rs]; ld.param.u32 s,[slot]; "
    "ld.param.u64 d,[completed];\n"
    "ld.global.u64 q,[b]; sub.u64 q,q,1; and.b64 k,q,63;\n"
    "setp.ge.u32 skip,s,r; @skip bra pub;\n"
    "cvt.u64.u32 o,r; mul.lo.u64 o,k,o; cvt.u64.u32 a,s; add.u64 o,o,a;\n"
    "mul.lo.u64 o,o,8; add.u64 a,b,8; add.u64 a,a,o;\n"
    "st.global.u64 [a],t;\n"
    "pub: mul.lo.u64 o,k,8; add.u64 d,d,o;\n"
    "add.u64 q,q,1; membar.sys; st.global.u64 [d],q; ret; }\n";

enum {
    DYN_MAX_NODES = GRAPH_MAX_NODES,
    DYN_MAX_INJECTED = 2 * DYN_MAX_NODES + 2,
    DYN_BANKS = 64,
    DYN_MAX_FANIN = 4,
};

extern size_t hw_graph_offset(size_t, size_t, size_t);
extern bool hw_emit_raw(size_t, uint64_t, uint64_t, const Work *);

typedef struct {
    uint64_t dst;
    size_t pitch;
    unsigned int value;
    unsigned int element_size;
    size_t width;
    size_t height;
} DynMemsetParams;

typedef struct {
    size_t src_x, src_y, src_z, src_lod;
    unsigned int src_type;
    const void *src_host;
    uint64_t src_dev;
    void *src_arr;
    void *res0;
    size_t src_pitch, src_height;
    size_t dst_x, dst_y, dst_z, dst_lod;
    unsigned int dst_type;
    void *dst_host;
    uint64_t dst_dev;
    void *dst_arr;
    void *res1;
    size_t dst_pitch, dst_height;
    size_t width_in_bytes, height, depth;
} DynMemcpy3D;

_Static_assert(sizeof(DynMemsetParams) == 40 && offsetof(DynMemsetParams, width) == 24,
               "CUDA_MEMSET_NODE_PARAMS layout");
_Static_assert(sizeof(DynMemcpy3D) == 200 && offsetof(DynMemcpy3D, width_in_bytes) == 176,
               "CUDA_MEMCPY3D layout");

typedef struct {
    Work work;
    uint64_t source;
    uint16_t start_slots[DYN_MAX_FANIN];
    uint16_t end_slot;
    uint8_t n_start;
} DynKernel;

typedef struct {
    void *ctx, *module, *begin, *mark, *end;
    int64_t offset;
    uint64_t anchor;
    double rate;
    TimestampCallback clock;
    int ordinal;
    unsigned refs;
    bool retired;
} DynModule;

struct DynStamps {
    DynModule *module;
    _Atomic uint64_t *done;
    uint64_t gpu, gpu_done;
    uint32_t row_slots;
    uint32_t kcount;
    DynKernel *kernels;
    uint64_t *raw;
    StampRing ring;
    Work work[DYN_BANKS];
    Work *history[DYN_BANKS];
    uint64_t launch_mask[DYN_BANKS];
    int hw_ring_idx;
};

static DynModule dyn_modules[16];
static DynStamps dyn_stamps[256];

// Static scratch arrays serialized by graph_busy (keeps stack frames < 1536 bytes).
static uint64_t dyn_nodes[DYN_MAX_NODES];
static uint64_t dyn_children[DYN_MAX_NODES][DYN_MAX_NODES / 64];
static uint32_t dyn_pending[DYN_MAX_NODES];
static uint16_t dyn_order[DYN_MAX_NODES], dyn_rank[DYN_MAX_NODES];
static uint16_t dyn_index[2 * DYN_MAX_NODES];
__asm__(".hidden graph_ready");
__asm__(".hidden graph_forward");
extern size_t graph_ready(const uint32_t *, size_t, size_t, size_t);
extern bool graph_forward(size_t, size_t, size_t);
static uint8_t dyn_node_kind[DYN_MAX_NODES]; // 0=other, 1=kernel, 2=memcpy, 3=memset, 4=child
static uint16_t dyn_in_deg[DYN_MAX_NODES];
static uint16_t dyn_par_idx[DYN_MAX_NODES][DYN_MAX_FANIN];
static uint8_t dyn_par_cnt[DYN_MAX_NODES];
static uint8_t dyn_all_work_par[DYN_MAX_NODES];
static uint16_t dyn_start_s[DYN_MAX_NODES][DYN_MAX_FANIN];
static uint8_t dyn_start_n[DYN_MAX_NODES];
static uint16_t dyn_end_s[DYN_MAX_NODES];
static uint64_t dyn_end_node[DYN_MAX_NODES];
static uint64_t dyn_injected[DYN_MAX_INJECTED];
static uint32_t dyn_n_injected;


static uint16_t *dyn_bucket(uint64_t handle) {
    size_t i = (handle ^ (handle >> 8) ^ (handle >> 17)) % (2 * DYN_MAX_NODES);
    while (dyn_index[i] && dyn_nodes[dyn_index[i] - 1] != handle)
        i = (i + 1) % (2 * DYN_MAX_NODES);
    return &dyn_index[i];
}

// Keep one bit per distinct edge. Validate both enumeration snapshots before
// inserting anything into the source. Duplicate edges consume one indegree.
static bool dyn_edges(void *graph, size_t n) {
    size_t e = 0;
    if (edges((uintptr_t)graph, NULL, NULL, &e) || e > n * n)
        return false;
    if (!e)
        return true;
    uint64_t *from = graph_map(2 * e * sizeof(*from));
    if (!from)
        return false;
    uint64_t *to = from + e;
    size_t actual = e;
    bool ok = !edges((uintptr_t)graph, from, to, &actual) && actual == e;
    for (size_t j = 0; ok && j < e; ++j) {
        int u = *dyn_bucket(from[j]) - 1, v = *dyn_bucket(to[j]) - 1;
        if (u < 0 || v < 0 || u == v) {
            ok = false;
            break;
        }
        uint64_t bit = UINT64_C(1) << (v % 64);
        uint64_t *word = &dyn_children[u][v / 64];
        if (*word & bit)
            continue;
        *word |= bit;
        ++dyn_in_deg[v];
        if (!dyn_node_kind[u] || dyn_par_cnt[v] == DYN_MAX_FANIN)
            dyn_all_work_par[v] = 0;
        else
            dyn_par_idx[v][dyn_par_cnt[v]++] = (uint16_t)u;
    }
    munmap(from, 2 * e * sizeof *from);
    return ok;
}

static bool dyn_sort(size_t n, size_t budget) {
    for (size_t i = 0; i < n; ++i)
        dyn_pending[i] = dyn_in_deg[i];
    for (size_t rank = 0; rank < n; ++rank) {
        size_t i = graph_ready(dyn_pending, n, rank, budget);
        if (i >= n)
            return false;
        dyn_order[rank] = (uint16_t)i;
        dyn_rank[i] = (uint16_t)rank;
        dyn_pending[i] = UINT32_MAX;
        for (size_t w = 0; w < (n + 63) / 64; ++w)
            for (uint64_t bits = dyn_children[i][w]; bits; bits &= bits - 1)
                --dyn_pending[64 * w + __builtin_ctzll(bits)];
    }
    return true;
}

static bool dyn_enter_ctx(DynModule *m, bool *pushed) {
    if (current_context() == m->ctx) {
        return true;
    }
    *pushed = push_context && pop_context && !push_context(m->ctx);
    return *pushed;
}

static void dyn_leave_ctx(bool pushed) {
    void *old;
    if (pushed) {
        pop_context(&old);
    }
}

static DynModule *dyn_get_module(DynStamps *ds, void *ctx) {
    DynModule *m = NULL;
    for (size_t i = 0; i < 16; ++i) {
        if (dyn_modules[i].ctx == ctx && dyn_modules[i].clock == clock_fn &&
            !dyn_modules[i].retired) {
            return &dyn_modules[i];
        }
        if (!dyn_modules[i].ctx) {
            m = &dyn_modules[i];
        }
    }
    if (!m) {
        return NULL;
    }
    static _Atomic(void *) ld, fn, launch, sync;
    int (*load)(void **, const void *) = load_symbol(&ld, "cuModuleLoadData", DRIVER);
    int (*get)(void **, void *, const char *) = load_symbol(&fn, "cuModuleGetFunction", DRIVER);
    int (*run)(void *, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned,
               void *, void **, void **) = load_symbol(&launch, "cuLaunchKernel", DRIVER);
    int (*wait)(void *) = load_symbol(&sync, "cuStreamSynchronize", DRIVER);
    if (!load || !get || !run || !wait || load(&m->module, dyn_stamp_ptx)) {
        return NULL;
    }
    void *probe = NULL;
    if (get(&m->begin, m->module, "rupti_dyn_begin") ||
        get(&m->mark, m->module, "rupti_dyn_mark") ||
        get(&m->end, m->module, "rupti_dyn_end") ||
        get(&probe, m->module, "rupti_dyn_probe")) {
        unload_module(m->module);
        *m = (DynModule){0};
        return NULL;
    }
    if (ds->hw_ring_idx < 0) {
        uint64_t probe_gpu = ds->gpu_done;
        void *args[] = {&probe_gpu};
        uint64_t t0 = timestamp();
        if (run(probe, 1, 1, 1, 1, 1, 1, 0, NULL, args, NULL) || wait(NULL)) {
            unload_module(m->module);
            *m = (DynModule){0};
            return NULL;
        }
        uint64_t t1 = timestamp();
        uint64_t gpu = atomic_load_explicit(ds->done, memory_order_acquire);
        atomic_store_explicit(ds->done, 0, memory_order_relaxed);
        if (!gpu || t1 < t0 || t1 > INT64_MAX || gpu > INT64_MAX) {
            unload_module(m->module);
            *m = (DynModule){0};
            return NULL;
        }
        m->anchor = t0 + (t1 - t0) / 2;
        m->offset = (int64_t)m->anchor - (int64_t)gpu;
    }
    m->clock = clock_fn;
    m->rate = ticks_per_ns;
    m->ctx = ctx;
    m->ordinal = device;
    return m;
}

static bool dyn_add_node(void *graph_h, DynStamps *ds, uint64_t *out, void *fn, uint32_t slot,
                         const uint64_t *deps, size_t n_deps) {
    if (dyn_n_injected >= DYN_MAX_INJECTED) {
        return false;
    }
    static _Atomic(void *) cache;
    int (*add)(void **, void *, void *const *, size_t, const KernelParams *) =
        load_symbol(&cache, "cuGraphAddKernelNode", DRIVER);
    uint32_t rs = ds->row_slots;
    void *args[] = {&ds->gpu, &rs, &slot, &ds->gpu_done};
    KernelParams k = {fn, {1, 1, 1}, {1, 1, 1}, 0, args, NULL};
    if (!add || add((void **)out, graph_h, (void *const *)deps, n_deps, &k) != 0) {
        return false;
    }
    dyn_injected[dyn_n_injected++] = *out;
    return true;
}

static void dyn_strip_injected(void) {
    static _Atomic(void *) cache;
    int (*destroy_n)(void *) = load_symbol(&cache, "cuGraphDestroyNode", DRIVER);
    if (destroy_n) {
        for (uint32_t i = dyn_n_injected; i > 0; --i) {
            destroy_n((void *)dyn_injected[i - 1]);
        }
    }
    dyn_n_injected = 0;
}

static bool dyn_load_funcs(void) {
    static _Atomic(void *) rel, unl, syn, psh, pop, da, df, dc, dz;
    if (!free_host) {
        free_host = load_symbol(&rel, "cuMemFreeHost", DRIVER);
    }
    if (!unload_module) {
        unload_module = load_symbol(&unl, "cuModuleUnload", DRIVER);
    }
    if (!sync_context) {
        sync_context = load_symbol(&syn, "cuCtxSynchronize", DRIVER);
    }
    if (!push_context) {
        push_context = load_symbol(&psh, "cuCtxPushCurrent_v2", DRIVER);
    }
    if (!pop_context) {
        pop_context = load_symbol(&pop, "cuCtxPopCurrent_v2", DRIVER);
    }
    if (!alloc_device) {
        alloc_device = load_symbol(&da, "cuMemAlloc_v2", DRIVER);
    }
    if (!free_device) {
        free_device = load_symbol(&df, "cuMemFree_v2", DRIVER);
    }
    if (!copy_stamps) {
        copy_stamps = load_symbol(&dc, "cuMemcpyDtoH_v2", DRIVER);
    }
    if (!zero_device) {
        zero_device = load_symbol(&dz, "cuMemsetD8_v2", DRIVER);
    }
    return free_host && unload_module && sync_context && alloc_device && free_device &&
           copy_stamps && zero_device;
}

static uint32_t dyn_memcpy_dir(unsigned int src_type, unsigned int dst_type) {
    if (src_type == 1 && dst_type == 2) {
        return 1; // HtoD
    }
    if (src_type == 2 && dst_type == 1) {
        return 2; // DtoH
    }
    if (src_type == 1 && dst_type == 1) {
        return 9; // HtoH
    }
    return 8; // DtoD / unified
}

static bool dyn_collect_topology(void *target_graph, size_t budget, bool has_mc, bool has_ms,
                                 size_t *out_n, uint32_t *out_wcount) {
    size_t n = 0;
    if (nodes((uintptr_t)target_graph, NULL, &n) != 0 || n == 0 || n > budget ||
        n > DYN_MAX_NODES)
        return false;
    size_t actual = n;
    if (nodes((uintptr_t)target_graph, dyn_nodes, &actual) || actual != n)
        return false;
    memset(dyn_index, 0, sizeof dyn_index);
    uint32_t wcount = 0;
    for (size_t i = 0; i < n; ++i) {
        uint16_t *bucket = dyn_bucket(dyn_nodes[i]);
        if (!dyn_nodes[i] || *bucket)
            return false;
        *bucket = i + 1;
        memset(dyn_children[i], 0, ((n + 63) / 64) * sizeof(uint64_t));
        int ty = -1;
        if (node_type(dyn_nodes[i], &ty) != 0) {
            return false;
        }
        uint8_t kind = 0;
        if (ty == 0) {
            kind = 1;
        } else if (ty == 1 && has_mc) {
            kind = 2;
        } else if (ty == 2 && has_ms) {
            kind = 3;
        }
        if (ty == 4)
            kind = 4;
        dyn_node_kind[i] = kind;
        dyn_in_deg[i] = 0;
        dyn_par_cnt[i] = 0;
        dyn_all_work_par[i] = 1;
        dyn_end_node[i] = 0;
        wcount += (uint32_t)(kind != 0);
    }
    if (!dyn_edges(target_graph, n) || !dyn_sort(n, budget))
        return false;
    for (size_t i = 0; i < n; ++i) {
        if (!dyn_node_kind[i] || dyn_in_deg[i] == 0 || dyn_in_deg[i] > DYN_MAX_FANIN) {
            dyn_all_work_par[i] = 0;
        }
    }
    *out_n = n;
    *out_wcount = wcount;
    return true;
}

static bool dyn_assign_slots(size_t n, uint32_t *out_first_fresh, uint32_t *out_row_slots) {
    uint32_t next_slot = 1;
    for (size_t i = 0; i < n; ++i) {
        if (dyn_node_kind[i]) {
            dyn_end_s[i] = (uint16_t)(next_slot++);
        }
    }
    uint32_t first_fresh = next_slot;
    for (size_t i = 0; i < n; ++i) {
        if (!dyn_node_kind[i]) {
            continue;
        }
        if (dyn_in_deg[i] == 0) {
            dyn_start_n[i] = 1;
            dyn_start_s[i][0] = 0;
        } else if (dyn_all_work_par[i]) {
            dyn_start_n[i] = dyn_par_cnt[i];
            for (uint8_t k = 0; k < dyn_par_cnt[i]; ++k) {
                dyn_start_s[i][k] = dyn_end_s[dyn_par_idx[i][k]];
            }
        } else {
            dyn_start_n[i] = 1;
            dyn_start_s[i][0] = (uint16_t)(next_slot++);
        }
    }
    if (next_slot > 2 * DYN_MAX_NODES + 1) {
        return false;
    }
    *out_first_fresh = first_fresh;
    *out_row_slots = next_slot;
    return true;
}

static void dyn_free_partial(DynStamps *ds) {
    if (ds->gpu) {
        free_device(ds->gpu);
    }
    if (ds->done) {
        free_host((void *)ds->done);
    }
    if (ds->kernels) {
        munmap(ds->kernels, ds->kcount * sizeof(DynKernel) + ds->row_slots * sizeof(uint64_t));
    }
    memset(ds, 0, sizeof *ds);
}

// Child graph handles are read-only. Bracket the parent node. A single
// kernel has an unambiguous identity. Report multi-node children as one span.
static Work dyn_child_work(void *child, uint64_t parent) {
    Work w = {.kind = 10, .name = "<child graph>", .node = parent, .graph = uid(child)};
    for (unsigned depth = 0; child && depth < 64; ++depth) {
        uint64_t leaf;
        int type;
        size_t n = 0;
        if (nodes((uintptr_t)child, NULL, &n) || n != 1 ||
            nodes((uintptr_t)child, &leaf, &n) || n != 1 || node_type(leaf, &type))
            break;
        if (type == 4) {
            child = graph_child(leaf);
            continue;
        }
        static _Atomic(void *) key;
        int (*get)(void *, KernelParams *) =
            load_symbol(&key, "cuGraphKernelNodeGetParams", DRIVER);
        KernelParams kp = {0};
        if (type == 0 && get && !get((void *)leaf, &kp)) {
            w = kernel(kp.function, kp.grid, kp.block, kp.shared, NULL).work;
            w.kind = 10;
            w.name = kernel_name(kp.function, 1, NULL);
            w.node = leaf;
            w.graph = uid(child);
            w.stream = capture_stream(child, leaf, NULL);
        }
        break;
    }
    return w;
}

static bool dyn_fill_work(size_t i, int (*get_kp)(void *, KernelParams *),
                          int (*get_mc)(void *, DynMemcpy3D *),
                          int (*get_ms)(void *, DynMemsetParams *), Work *out) {
    if (dyn_node_kind[i] == 4) {
        *out = dyn_child_work(graph_child(dyn_nodes[i]), dyn_nodes[i]);
        return true;
    }
    if (dyn_node_kind[i] == 1) {
        KernelParams kp = {0};
        if (get_kp((void *)dyn_nodes[i], &kp) != 0) {
            return false;
        }
        Work w = kernel(kp.function, kp.grid, kp.block, kp.shared, NULL).work;
        w.kind = 10;
        w.node = dyn_nodes[i];
        w.name = kernel_name(kp.function, 1, NULL);
        *out = w;
        return true;
    }
    if (dyn_node_kind[i] == 2) {
        DynMemcpy3D mc = {0};
        if (!get_mc || get_mc((void *)dyn_nodes[i], &mc) != 0) {
            return false;
        }
        uint64_t h = mc.height ? (uint64_t)mc.height : 1;
        uint64_t d = mc.depth ? (uint64_t)mc.depth : 1;
        *out = (Work){
            .kind = 1,
            .node = dyn_nodes[i],
            .detail = copy_detail(dyn_memcpy_dir(mc.src_type, mc.dst_type)),
            .bytes = (uint64_t)mc.width_in_bytes * h * d,
        };
        return true;
    }
    DynMemsetParams ms = {0};
    if (!get_ms || get_ms((void *)dyn_nodes[i], &ms) != 0) {
        return false;
    }
    uint64_t h = ms.height ? (uint64_t)ms.height : 1;
    *out = (Work){
        .kind = 2,
        .node = dyn_nodes[i],
        .detail = ms.value,
        .bytes = (uint64_t)ms.element_size * (uint64_t)ms.width * h,
    };
    return true;
}

static DynStamps *dyn_alloc_stamps(void *graph, void *ctx, int hw_ring_idx, size_t n, uint32_t wcount,
                                   uint32_t row_slots,
                                   int (*pin)(void **, size_t, unsigned),
                                   int (*gpu_ptr)(uint64_t *, void *, unsigned),
                                   int (*get_kp)(void *, KernelParams *),
                                   int (*get_mc)(void *, DynMemcpy3D *),
                                   int (*get_ms)(void *, DynMemsetParams *)) {
    DynStamps *ds = NULL;
    for (size_t i = 0; i < 256; ++i) {
        if (!dyn_stamps[i].row_slots) {
            ds = &dyn_stamps[i];
            break;
        }
    }
    if (!ds) {
        return NULL;
    }
    memset(ds, 0, sizeof *ds);
    ds->row_slots = row_slots;
    ds->kcount = wcount;
    ds->hw_ring_idx = hw_ring_idx;
    void *km = mmap(NULL, wcount * sizeof(DynKernel) + row_slots * sizeof(uint64_t), PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (!km || km == MAP_FAILED) {
        memset(ds, 0, sizeof *ds);
        return NULL;
    }
    ds->kernels = (DynKernel *)km;
    ds->raw = (uint64_t *)(ds->kernels + wcount);
    uint32_t ki = 0;
    for (size_t rank = 0; rank < n; ++rank) {
        size_t i = dyn_order[rank];
        if (!dyn_node_kind[i]) {
            continue;
        }
        Work w = {0};
        if (!dyn_fill_work(i, get_kp, get_mc, get_ms, &w)) {
            dyn_free_partial(ds);
            return NULL;
        }
        if (!w.stream)
            w.stream = capture_stream(graph, dyn_nodes[i], NULL);
        if (!w.graph)
            w.graph = uid(graph);
        DynKernel dk = {.work = w, .source = dyn_nodes[i], .end_slot = dyn_end_s[i],
                        .n_start = dyn_start_n[i]};
        for (uint8_t m = 0; m < dk.n_start; ++m) {
            dk.start_slots[m] = dyn_start_s[i][m];
        }
        ds->kernels[ki++] = dk;
    }
    size_t dev_bytes = sizeof(uint64_t) + (size_t)DYN_BANKS * ds->row_slots * sizeof(uint64_t);
    if (pin((void **)&ds->done, DYN_BANKS * sizeof(uint64_t), 2) != 0) {
        dyn_free_partial(ds);
        return NULL;
    }
    memset((void *)ds->done, 0, DYN_BANKS * sizeof(uint64_t));
    if (gpu_ptr(&ds->gpu_done, (void *)ds->done, 0) != 0 ||
        alloc_device(&ds->gpu, dev_bytes) != 0 || zero_device(ds->gpu, 0, dev_bytes) != 0) {
        dyn_free_partial(ds);
        return NULL;
    }
    ds->module = dyn_get_module(ds, ctx);
    if (!ds->module) {
        dyn_free_partial(ds);
        return NULL;
    }
    return ds;
}

static bool dyn_wire_markers(void *target_graph, DynStamps *ds, size_t n,
                             uint32_t first_fresh_start) {
    uint64_t begin_node = 0;
    bool ok = dyn_add_node(target_graph, ds, &begin_node, ds->module->begin, 0, NULL, 0);
    for (size_t i = 0; ok && i < n; ++i) {
        if (dyn_in_deg[i] == 0) {
            ok = (link_nodes((uintptr_t)target_graph, &begin_node, &dyn_nodes[i], 1) == 0);
        }
    }
    static uint64_t dep_buf[DYN_MAX_NODES];
    for (size_t i = 0; ok && i < n; ++i) {
        if (!dyn_node_kind[i] || dyn_start_n[i] != 1 || dyn_start_s[i][0] < first_fresh_start) {
            continue;
        }
        size_t nd = 0;
        for (size_t j = 0; j < n; ++j) {
            if (dyn_children[j][i / 64] & (UINT64_C(1) << (i % 64))) {
                dep_buf[nd++] = dyn_nodes[j];
            }
        }
        uint64_t mnode = 0;
        ok = dyn_add_node(target_graph, ds, &mnode, ds->module->mark, dyn_start_s[i][0], dep_buf,
                          nd);
        if (ok) {
            ok = (link_nodes((uintptr_t)target_graph, &mnode, &dyn_nodes[i], 1) == 0);
        }
    }
    // Every timed work node i with all-work parents inherits start = max(end[p]). Chaining
    // dyn_end_node[p] -> dyn_end_node[i] keeps all work edges off the marker path while
    // guaranteeing end[i] >= max(end[p]) and ensuring the terminal marker waits for all leaves.
    static uint64_t sink_buf[DYN_MAX_NODES];
    static uint8_t has_end_child[DYN_MAX_NODES];
    memset(has_end_child, 0, n);
    for (size_t i = 0; i < n; ++i) {
        if (!dyn_all_work_par[i]) {
            continue;
        }
        for (uint8_t k = 0; k < dyn_par_cnt[i]; ++k) {
            has_end_child[dyn_par_idx[i][k]] = 1;
        }
    }
    size_t total_leaves = 0;
    for (size_t i = 0; i < n; ++i) {
        if (dyn_node_kind[i] && !has_end_child[i]) {
            ++total_leaves;
        }
    }
    size_t n_sinks = 0;
    bool fused_end = (total_leaves == 1);
    for (size_t i = 0; ok && i < n; ++i) {
        if (!dyn_node_kind[i]) {
            continue;
        }
        uint64_t kdep = dyn_nodes[i];
        void *fn = (fused_end && !has_end_child[i]) ? ds->module->end : ds->module->mark;
        ok = dyn_add_node(target_graph, ds, &dyn_end_node[i], fn, dyn_end_s[i], &kdep, 1);
        if (ok && !fused_end && !has_end_child[i] && n_sinks < DYN_MAX_NODES) {
            sink_buf[n_sinks++] = dyn_end_node[i];
        }
    }
    for (size_t i = 0; ok && i < n; ++i) {
        if (!dyn_all_work_par[i] || !dyn_end_node[i]) {
            continue;
        }
        for (uint8_t k = 0; ok && k < dyn_par_cnt[i]; ++k) {
            uint16_t pidx = dyn_par_idx[i][k];
            uint64_t p_end = dyn_end_node[pidx];
            if (!p_end || !graph_forward(dyn_rank[pidx], dyn_rank[i], n)) {
                return false;
            }
            if (dyn_node_kind[pidx] >= 2 && dyn_node_kind[i] == 1) {
                ok = (link_nodes((uintptr_t)target_graph, &p_end, &dyn_nodes[i], 1) == 0);
            } else {
                ok = (link_nodes((uintptr_t)target_graph, &p_end, &dyn_end_node[i], 1) == 0);
            }
        }
    }
    if (ok && !fused_end) {
        uint64_t join = 0;
        ok = dyn_add_node(target_graph, ds, &join, ds->module->end, ds->row_slots, sink_buf,
                          n_sinks);
    }
    return ok;
}

// Splice off-critical-path HBM shadow-marker PTX nodes directly into `target_graph`.
// Caller MUST invoke dyn_strip_injected() right after cuGraphInstantiate returns.
static DynStamps *dyn_splice_graph(void *target_graph, void *ctx, int hw_ring_idx, size_t budget) {
    dyn_n_injected = 0;
    static _Atomic(void *) remove;
    if (!target_graph || !ctx || !budget || capturing(NULL) || !dyn_load_funcs() ||
        !load_symbol(&remove, "cuGraphDestroyNode", DRIVER)) {
        return NULL;
    }
    static _Atomic(void *) fn_pin, fn_gpu, fn_kp, fn_mc, fn_ms;
    int (*pin)(void **, size_t, unsigned) = load_symbol(&fn_pin, "cuMemHostAlloc", DRIVER);
    int (*gpu_ptr)(uint64_t *, void *, unsigned) =
        load_symbol(&fn_gpu, "cuMemHostGetDevicePointer_v2", DRIVER);
    int (*get_kp)(void *, KernelParams *) =
        load_symbol(&fn_kp, "cuGraphKernelNodeGetParams", DRIVER);
    int (*get_mc)(void *, DynMemcpy3D *) =
        load_symbol(&fn_mc, "cuGraphMemcpyNodeGetParams", DRIVER);
    int (*get_ms)(void *, DynMemsetParams *) =
        load_symbol(&fn_ms, "cuGraphMemsetNodeGetParams", DRIVER);
    if (!pin || !gpu_ptr || !get_kp) {
        return NULL;
    }
    size_t n = 0;
    uint32_t wcount = 0, first_fresh = 0, row_slots = 0;
    if (!dyn_collect_topology(target_graph, budget, get_mc != NULL, get_ms != NULL, &n,
                              &wcount) || !wcount ||
        !dyn_assign_slots(n, &first_fresh, &row_slots)) {
        return NULL;
    }
    DynStamps *ds = dyn_alloc_stamps(target_graph, ctx, hw_ring_idx, n, wcount, row_slots, pin, gpu_ptr, get_kp,
                                     get_mc, get_ms);
    if (!ds) {
        return NULL;
    }
    if (!dyn_wire_markers(target_graph, ds, n, first_fresh)) {
        dyn_strip_injected();
        dyn_free_partial(ds);
        return NULL;
    }
    ++ds->module->refs;
    return ds;
}

static bool dyn_kind_enabled(uint32_t work_kind, uint32_t launch_kind, uint64_t mask) {
    if (work_kind == 1) {
        return (mask & (ACTIVITY_BIT(1) | ACTIVITY_BIT(22))) != 0;
    }
    if (work_kind == 2) {
        return (mask & ACTIVITY_BIT(2)) != 0;
    }
    return launch_kind != 0;
}

static void dyn_forget(DynStamps *ds, size_t bank) {
    if (ds->history[bank]) {
        munmap(ds->history[bank], ds->kcount * sizeof(Work));
        ds->history[bank] = NULL;
    }
}

static void dyn_drain(DynStamps *ds) {
    if (!ds) {
        return;
    }
    StampRing *q = &ds->ring;
    uint64_t expected = q->submitted - q->pending + 1;
    size_t count = 0;
    while (count < q->pending) {
        size_t bank = (q->head + count) & (DYN_BANKS - 1);
        if (atomic_load_explicit(&ds->done[bank], memory_order_acquire) != expected + count) {
            break;
        }
        ++count;
    }
    if (!count) {
        return;
    }
    bool pushed = false;
    bool entered = dyn_enter_ctx(ds->module, &pushed);
    for (size_t j = 0; j < count; ++j) {
        size_t bank = q->head & (DYN_BANKS - 1);
        size_t off0 = hw_graph_offset(bank, 0, ds->row_slots);
        int rc = 201;
        if (entered && off0 != SIZE_MAX) {
            uint64_t src = ds->gpu + sizeof(uint64_t) + off0 * sizeof(uint64_t);
            rc = copy_stamps(ds->raw, src, (size_t)ds->row_slots * sizeof(uint64_t));
        }
        Work *launch = &ds->work[bank];
        uint64_t lmask = ds->launch_mask[bank];
        if (!rc && lmask) {
            for (uint32_t k = 0; k < ds->kcount; ++k) {
                DynKernel *dk = &ds->kernels[k];
                Work w = ds->history[bank] ? ds->history[bank][k] : dk->work;
                uint32_t orig_kind = w.kind;
                if (!dyn_kind_enabled(orig_kind, launch->kind, lmask)) {
                    continue;
                }
                uint64_t s_raw = 0;
                for (uint8_t m = 0; m < dk->n_start; ++m) {
                    uint64_t v = ds->raw[dk->start_slots[m]];
                    if (v > s_raw) {
                        s_raw = v;
                    }
                }
                uint64_t e_raw = ds->raw[dk->end_slot];
                uint32_t graph = w.graph;
                graph_work(&w, launch, launch->id, w.stream ? w.stream : launch->stream);
                if (graph) w.graph = graph;
                if (orig_kind == 1 || orig_kind == 2) {
                    w.kind = orig_kind;
                }
                if (ds->hw_ring_idx >= 0) {
                    if (!hw_emit_raw((size_t)ds->hw_ring_idx, s_raw, e_raw, &w)) {
                        lost_graph();
                    }
                } else if (s_raw && e_raw) {
                    if (e_raw < s_raw) {
                        e_raw = s_raw;
                    }
                    int64_t sa = (int64_t)s_raw + ds->module->offset;
                    int64_t ea = (int64_t)e_raw + ds->module->offset;
                    if (sa > 0 && ea >= sa) {
                        emit_work(&w, (uint64_t)sa, (uint64_t)ea, 0);
                    }
                }
            }
        } else if (rc) {
            lost_graph();
        }
        dyn_forget(ds, bank);
        stamp_shift(q, false);
    }
    if (entered) {
        dyn_leave_ctx(pushed);
    }
}

static void dyn_release(DynStamps *ds, bool dead) {
    if (!ds) {
        return;
    }
    DynModule *m = ds->module;
    bool pushed = false;
    bool current = !dead && dyn_enter_ctx(m, &pushed);
    if (current && ds->ring.pending) {
        sync_context();
        dyn_drain(ds);
    }
    count_drops(ds->ring.pending);
    for (unsigned i = 0; i < DYN_BANKS; ++i)
        dyn_forget(ds, i);
    if (current && ds->gpu) {
        free_device(ds->gpu);
    }
    if (ds->done) {
        free_host((void *)ds->done);
    }
    if (m && m->refs) {
        --m->refs;
        if (current && !m->refs && m->retired) {
            unload_module(m->module);
            *m = (DynModule){0};
        }
    }
    if (current) {
        dyn_leave_ctx(pushed);
    }
    if (ds->kernels) {
        munmap(ds->kernels, ds->kcount * sizeof(DynKernel) + ds->row_slots * sizeof(uint64_t));
    }
    memset(ds, 0, sizeof *ds);
}

static void dyn_retire_modules(void) {
    for (DynModule *m = dyn_modules; m < dyn_modules + 16; ++m) {
        if (!m->ctx) {
            continue;
        }
        m->retired = true;
        bool pushed = false;
        if (!m->refs && dyn_enter_ctx(m, &pushed)) {
            unload_module(m->module);
            *m = (DynModule){0};
            dyn_leave_ctx(pushed);
        }
    }
}


// Freeze metadata for in-flight rows before a successful node setter takes
// effect. Updating one executable never synchronizes unrelated streams.
static void dyn_update_node(DynStamps *ds, uint32_t cbid, uint64_t node, const void *params) {
    if (!params)
        return;
    for (size_t i = 0; i < ds->ring.pending; ++i) {
        size_t b = (ds->ring.head + i) % DYN_BANKS;
        if (ds->history[b] || !ds->launch_mask[b])
            continue;
        Work *old = graph_map(ds->kcount * sizeof *old);
        if (!old) {
            ds->launch_mask[b] = 0;
            lost_graph();
            continue;
        }
        for (unsigned k = 0; k < ds->kcount; ++k)
            old[k] = ds->kernels[k].work;
        ds->history[b] = old;
    }
    for (unsigned k = 0; k < ds->kcount; ++k) {
        Work *w = &ds->kernels[k].work;
        if (w->node != node && ds->kernels[k].source != node)
            continue;
        if (cbid == 586) {
            *w = dyn_child_work((void *)params, node);
        } else if (cbid == 538 || cbid == 692) {
            const KernelParams *kp = params;
            w->grid = kp->grid;
            w->block = kp->block;
            w->dynamic = kp->shared;
            w->name = kernel_name(kp->function, 1, NULL);
        } else if (cbid == 562) {
            const DynMemcpy3D *mc = params;
            w->detail = copy_detail(dyn_memcpy_dir(mc->src_type, mc->dst_type));
            w->bytes = mc->width_in_bytes * (mc->height ? mc->height : 1) *
                       (mc->depth ? mc->depth : 1);
        } else if (cbid == 563) {
            const DynMemsetParams *ms = params;
            w->detail = ms->value;
            w->bytes = ms->element_size * ms->width * (ms->height ? ms->height : 1);
        }
        break;
    }
}
