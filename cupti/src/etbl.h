// CUPTI-identical NVIDIA driver export-table & hardware pushbuffer timestamp backend.
// Uses ToolsCallback (2c8e0ad8), PushbufTs (a6b1ff99), and DevPtimer (b10541e1) via
// cuGetExportTable with lock-free, allocation-free, per-context pinned ring buffers.
#include <sys/mman.h>

typedef struct {
    uint8_t bytes[16];
} EtblUuid;

typedef struct {
    _Atomic uint32_t payload;
    uint32_t pad;
    _Atomic uint64_t timestamp;
} HwGpuReport;

typedef struct {
    HwGpuReport begin;
    HwGpuReport end;
} HwStampSlot;

_Static_assert(sizeof(HwStampSlot) == 32 && offsetof(HwStampSlot, end) == 16, "hw stamp slot");

// Verified against NVIDIA driver ToolsCallback dom 6 (size=0x68) and dom 7 (size=0x78).
typedef struct {
    uint32_t size;
    uint32_t _pad0;
    uint64_t contextUid;
    uint64_t _res0;
    uint64_t _res1;
    uint64_t *correlationData;
    void *functionReturnValue;
    const char *functionName;
    const void *functionParams;
    void *context;
    uint64_t _res2;
    uint32_t cbid;
    uint32_t callbackSite;
    const char *symbolName;
    uint64_t _res3;
} EtblApiCbData;

_Static_assert(offsetof(EtblApiCbData, contextUid) == 0x08 &&
                   offsetof(EtblApiCbData, correlationData) == 0x20 &&
                   offsetof(EtblApiCbData, functionReturnValue) == 0x28 &&
                   offsetof(EtblApiCbData, functionName) == 0x30 &&
                   offsetof(EtblApiCbData, functionParams) == 0x38 &&
                   offsetof(EtblApiCbData, context) == 0x40 &&
                   offsetof(EtblApiCbData, cbid) == 0x50 &&
                   offsetof(EtblApiCbData, callbackSite) == 0x54 &&
                   offsetof(EtblApiCbData, symbolName) == 0x58 &&
                   sizeof(EtblApiCbData) == 0x68,
               "EtblApiCbData layout");

enum {
    HW_RING_CAP = 65536,
    HW_MAX_CTXS = 16,
    HW_ST_FREE = 0,
    HW_ST_LIVE = 1,
    HW_ST_ABORT = 2,
    HW_ST_DONE = 3,
    HW_ST_QMD = 4,
};

// Verified Rust helpers backed by src/hw_stamp.rs & src/clock.rs.
_Static_assert((HW_RING_CAP & (HW_RING_CAP - 1)) == 0, "hardware ring mask");
extern uint64_t hw_slot_va(uint64_t, size_t, bool);
extern uint32_t hw_normalize_cbid(uint32_t);
extern uint32_t hw_pushbuf_engine(uint32_t, uint32_t);
extern uint32_t hw_map_domain(uint32_t);
extern uint32_t hw_sync_action(uint32_t, uint32_t);
extern bool hw_clock_calibrate(size_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern bool hw_emit_pair(size_t, uint32_t, uint64_t, uint32_t, uint64_t, const Work *);
extern bool hw_emit_qmd_pair(size_t, uint64_t, uint64_t, const Work *);
extern size_t hw_scan_limit(uint64_t, uint64_t, bool);
extern uint8_t hw_dom3_calibrate(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern void hw_dom3_decode_dims(uint8_t, uint64_t, uint64_t, uint64_t, uint32_t[6]);
extern bool capture_should_remove_stream(int);
extern int etbl_stream_arg_slot(uint32_t, uint32_t);
static atomic_uchar etbl_dom3_layout;

typedef struct {
    atomic_uintptr_t ctx;
    atomic_uint active;
    int dev;
    uint32_t ctx_uid;
    atomic_uintptr_t default_stream_ptr;
    HwStampSlot *host;
    uint64_t gpu_va;
    Work *meta;
    _Atomic uint8_t *state;
    atomic_uint_fast64_t head;
    atomic_uint_fast64_t tail;
    atomic_uint_fast64_t cached_head;
    atomic_bool drain_busy;
    _Atomic(TimestampCallback) cal_clock;
    uint64_t last_cal_ns;
} HwCtxRing;

typedef int (*EtblT304InitFn)(uint32_t);
typedef struct {
    bool in_graph_replay;
    bool in_graph_qmd;
    int g_qmd_ring;
    uint32_t g_qmd_kind;
    uint32_t depth;
    uint32_t corr_id;
    uint32_t g_launch_stream;
    uint32_t g_launch_graph;
    uint32_t *g_node_seq;
    void **qmd_cache;
} QmdTlsArgs;

extern void qmd_configure_tables(const void **, const void **, const void **);
extern void qmd_set_ready(bool);
extern bool qmd_is_ready(void);
extern uint32_t qmd_patched_live_count(void);
extern void qmd_bump_cache_gen(void);
extern bool qmd_has_tramp(int);
extern void qmd_init_ring(int, void *, int, uint64_t);
extern void *qmd_teardown_ring(int);
extern void qmd_reset_cache(void *);
extern void qmd_on_graph_kernel(const uint64_t *, QmdTlsArgs *);

static HwCtxRing hw_rings[HW_MAX_CTXS];

typedef void (*EtblCbFn)(void *, uint32_t, uint32_t, const void *);
typedef int (*EtblSubscribeFn)(uint32_t *, EtblCbFn, void *);
typedef int (*EtblUnsubscribeFn)(uint32_t);
typedef int (*EtblEnableCbFn)(uint32_t, uint32_t, uint32_t, uint32_t);
typedef int (*EtblEnableDomFn)(uint32_t, uint32_t, uint32_t);
typedef int (*EtblEnableAllFn)(uint32_t, uint32_t);
typedef int (*EtblEnableFeatFn)(uint32_t, uint32_t, uint32_t);
typedef int (*EtblPbWfiFn)(void **, void *);
typedef int (*EtblPbRelTsFn)(void *, uint32_t, void **, uint64_t);
typedef int (*EtblPtimerFn)(int, uint64_t *);

static bool graph_whole;
static atomic_int etbl_state; // 0=uninit, 1=initing, 2=active, -1=unavailable
static const void **etbl_tc;
static const void **etbl_pb;
static const void **etbl_pt;
static uint32_t etbl_handle;
static atomic_uint_fast64_t etbl_sig_a, etbl_sig_b, etbl_bits_gen;
static atomic_bool etbl_sync_lock;
// Per-CBID O(1) bitsets for all 1024 Driver (idx 0) and Runtime (idx 1) APIs.
static atomic_uint_fast64_t etbl_api_bits[2][16];
static atomic_uint_fast64_t etbl_cb_bits[2][16];

static inline bool etbl_test_bit(atomic_uint_fast64_t bits[2][16], uint32_t pub_dom, uint32_t id) {
    if (pub_dom < 1 || pub_dom > 2 || id >= 1024) {
        return false;
    }
    return (LOAD(bits[pub_dom - 1][id >> 6]) & (UINT64_C(1) << (id & 63))) != 0;
}

static void etbl_set_bit_raw(atomic_uint_fast64_t bits[2][16], uint32_t pub_dom, uint32_t id,
                             bool on) {
    if (pub_dom < 1 || pub_dom > 2 || id >= 1024) {
        return;
    }
    uint64_t mask = UINT64_C(1) << (id & 63);
    if (on) {
        atomic_fetch_or(&bits[pub_dom - 1][id >> 6], mask);
    } else {
        atomic_fetch_and(&bits[pub_dom - 1][id >> 6], ~mask);
    }
}

static void etbl_set_api_bit(uint32_t pub_dom, uint32_t id, bool on) {
    etbl_set_bit_raw(etbl_api_bits, pub_dom, id, on);
    if (pub_dom == 2 && id == 211) {
        etbl_set_bit_raw(etbl_api_bits, 2, 505, on);
    } else if (pub_dom == 2 && id == 214) {
        etbl_set_bit_raw(etbl_api_bits, 2, 506, on);
    }
    atomic_fetch_add_explicit(&etbl_bits_gen, 1, memory_order_release);
}

static void etbl_set_api_all(uint32_t pub_dom, bool on) {
    if (pub_dom < 1 || pub_dom > 2) {
        return;
    }
    uint64_t val = on ? UINT64_MAX : 0;
    for (size_t i = 0; i < 16; ++i) {
        atomic_store_explicit(&etbl_api_bits[pub_dom - 1][i], val, memory_order_release);
    }
    atomic_fetch_add_explicit(&etbl_bits_gen, 1, memory_order_release);
}

static void etbl_set_cb_bit(uint32_t pub_dom, uint32_t id, bool on) {
    etbl_set_bit_raw(etbl_cb_bits, pub_dom, id, on);
    if (pub_dom == 2 && id == 211) {
        etbl_set_bit_raw(etbl_cb_bits, 2, 505, on);
    } else if (pub_dom == 2 && id == 214) {
        etbl_set_bit_raw(etbl_cb_bits, 2, 506, on);
    }
    atomic_fetch_add_explicit(&etbl_bits_gen, 1, memory_order_release);
}

static void etbl_set_cb_all(uint32_t pub_dom, bool on) {
    uint64_t val = on ? UINT64_MAX : 0;
    for (uint32_t d = 1; d <= 2; ++d) {
        if (pub_dom && pub_dom != d) {
            continue;
        }
        for (size_t i = 0; i < 16; ++i) {
            atomic_store_explicit(&etbl_cb_bits[d - 1][i], val, memory_order_release);
        }
    }
    atomic_fetch_add_explicit(&etbl_bits_gen, 1, memory_order_release);
}

static void etbl_reset_bits(void) {
    etbl_set_api_all(1, false);
    etbl_set_api_all(2, false);
    etbl_set_cb_all(0, false);
}

typedef struct {
    void *last_ctx;
    int last_ring;
    uint32_t depth;
    uint32_t corr_id;
    uint64_t api_start[4];
    uint32_t api_dom[4];
    uint32_t api_cbid[4];
    uint32_t api_sync[4];
    uint32_t api_ctx_uid[4];
    uint8_t api_flags[4]; // bit 0 = api_on, bit 1 = cb_on
    void *api_stream[4];
    void *api_event[4];
    void *k_func, *k_stream;
    Dimensions k_grid, k_block;
    uint32_t k_smem;
    void *mc_stream;
    uint64_t mc_bytes;
    uint32_t mc_dir;
    void *ms_stream;
    uint64_t ms_bytes;
    uint32_t ms_val;
    int k_ring, mc_ring, ms_ring;
    bool k_ring_held, mc_ring_held, ms_ring_held;
    uint32_t k_slot, mc_slot, ms_slot;
    bool in_alloc;
    bool in_sync;
    bool in_hw_cb;
    void *api_stream_handle;
    bool api_stream_known;
    bool api_capturing;
    bool api_capturing_known;
    bool in_graph_replay;
    bool capture_driver;
    bool outer_reported;
    bool in_memcpy;
    uint64_t api_mc_bytes;
    uint32_t api_mc_detail;
    // Graph instantiate / launch state for pure LD_LIBRARY_PATH & unified etbl path
    Graph *g_inst_slot;
    void **g_inst_out;
    DynStamps *g_inst_dyn;
    Graph *g_launch_slot, *updating;
    DynStamps *replacement;
    uint64_t matched[GRAPH_MAX_NODES / 64];
    size_t whole_ticket;
    Work g_launch_work;
    uint64_t g_launch_mask;
    bool in_graph_qmd;
    uint32_t g_node_seq;
    int g_qmd_ring;
    uint32_t g_qmd_kind;
    void *qmd_cache;
} EtblTls;

_Static_assert(sizeof(EtblTls) <= TLS_PAGE_BYTES - TLS_OFF_ETBL, "etbl_tls fits");
static inline EtblTls *etbl_tls_ptr(void) {
    return (EtblTls *)(tls_page() + TLS_OFF_ETBL);
}
#define etbl_tls (*etbl_tls_ptr())

static _Atomic(const char *) etbl_cb_names[2][1024];

static const char *etbl_cached_cb_name(uint32_t domain, uint32_t id) {
    if ((domain != 1 && domain != 2) || id >= 1024) {
        return NULL;
    }
    return atomic_load_explicit(&etbl_cb_names[domain - 1][id], memory_order_acquire);
}

static inline void etbl_remember_cb_name(uint32_t pub_dom, uint32_t cbid, const char *name) {
    if ((pub_dom == 1 || pub_dom == 2) && cbid < 1024 && name && *name) {
        if (!atomic_load_explicit(&etbl_cb_names[pub_dom - 1][cbid], memory_order_relaxed)) {
            atomic_store_explicit(&etbl_cb_names[pub_dom - 1][cbid], name, memory_order_release);
        }
    }
}

static inline bool etbl_is_runtime_memcpy(uint32_t cbid) {
    return cbid == 31 || cbid == 41 || cbid == 215 || cbid == 225;
}

static bool etbl_active(void) {
    return LOAD(etbl_state) == 2;
}

static bool etbl_calibrate_ring(size_t idx, int dev) {
    if (!etbl_pt) {
        return false;
    }
    EtblPtimerFn read_pt = (EtblPtimerFn)etbl_pt[6];
    uint64_t g0 = 0, g1 = 0;
    uint64_t c0a = timestamp();
    if (read_pt(dev, &g0) != 0) {
        return false;
    }
    uint64_t c0b = timestamp();
    uint64_t c0 = c0a + (c0b >= c0a ? (c0b - c0a) / 2 : 0);
    uint64_t raw0 = clock_ns(CLOCK_MONOTONIC_RAW);
    for (uint32_t i = 0; i < 40000 && clock_ns(CLOCK_MONOTONIC_RAW) - raw0 < 200000; ++i) {
    }
    uint64_t c1a = timestamp();
    if (read_pt(dev, &g1) != 0) {
        return false;
    }
    uint64_t c1b = timestamp();
    uint64_t c1 = c1a + (c1b >= c1a ? (c1b - c1a) / 2 : 0);
    if (!hw_clock_calibrate(idx, g0, c0, g1, c1)) {
        return false;
    }
    hw_rings[idx].cal_clock = LOAD(clock_fn);
    hw_rings[idx].last_cal_ns = clock_ns(CLOCK_MONOTONIC_RAW);
    return true;
}

static bool etbl_in_internal_cb(void) {
    return etbl_tls.in_alloc;
}

static bool etbl_set_in_alloc(bool v) {
    bool prev = etbl_tls.in_alloc;
    etbl_tls.in_alloc = v;
    return prev;
}

static bool etbl_in_hw_cb(void) {
    return etbl_tls.in_hw_cb;
}

static int etbl_find_ring(void *ctx) {
    if (!ctx) {
        return -1;
    }
    if (etbl_tls.last_ctx == ctx && etbl_tls.last_ring >= 0) {
        if (atomic_load_explicit(&hw_rings[etbl_tls.last_ring].ctx, memory_order_acquire) ==
            (uintptr_t)ctx) {
            return etbl_tls.last_ring;
        }
        etbl_tls.last_ctx = NULL;
        etbl_tls.last_ring = -1;
    }
    for (int i = 0; i < HW_MAX_CTXS; ++i) {
        if (atomic_load_explicit(&hw_rings[i].ctx, memory_order_acquire) == (uintptr_t)ctx) {
            etbl_tls.last_ctx = ctx;
            etbl_tls.last_ring = i;
            return i;
        }
    }
    return -1;
}

static bool etbl_is_default_stream(void *ctx, void *stream) {
    if (!ctx || (uintptr_t)stream <= 2) return false;
    int ridx = etbl_find_ring(ctx);
    return ridx >= 0 &&
           atomic_load_explicit(&hw_rings[ridx].default_stream_ptr, memory_order_acquire) ==
               (uintptr_t)stream;
}

static void etbl_ensure_stream_prio(void *strm, uint32_t sid) {
    int dummy = 0;
    if ((uintptr_t)strm <= 2 || !sid || lookup_stream_prio(sid, &dummy) || in_fork_child())
        return;
    static _Atomic(void *) prio_fn;
    int (*get_prio)(void *, int *) = load_symbol(&prio_fn, "cuStreamGetPriority", DRIVER);
    int prio = 0;
    if (get_prio) {
        bool prev = etbl_set_in_alloc(true);
        if (get_prio(strm, &prio)) prio = 0;
        etbl_set_in_alloc(prev);
    }
    remember_stream_prio(sid, prio);
}

static uint32_t etbl_resolve_stream(void *ctx, HwCtxRing *r, bool api_known, void *api_s,
                                    void *drv_s) {
    if (r && api_known && (uintptr_t)api_s <= 1 && (uintptr_t)drv_s > 2) {
        uintptr_t zero = 0;
        atomic_compare_exchange_strong_explicit(&r->default_stream_ptr, &zero, (uintptr_t)drv_s,
                                                memory_order_release, memory_order_relaxed);
    }
    uint64_t def_drv = r ? (uint64_t)atomic_load_explicit(&r->default_stream_ptr, memory_order_acquire)
                         : 0;
    uint32_t def_id = ctx_default_stream_id(ctx);
    void *eff = api_known ? api_s : drv_s;
    uint32_t mapped = ((uintptr_t)eff > 2 && (uint64_t)(uintptr_t)eff != def_drv) ? uid(eff) : 0;
    return resolve_stream_id(api_known, (uint64_t)(uintptr_t)api_s,
                             (uint64_t)(uintptr_t)drv_s, def_drv, def_id, tid, mapped);
}

enum { CAP_STREAM_SLOTS = 64 };
static atomic_uintptr_t cap_streams[CAP_STREAM_SLOTS];

static void etbl_cap_stream_add(void *stream) {
    uintptr_t v = (uintptr_t)stream;
    if (!v) {
        v = 1;
    }
    for (size_t i = 0; i < CAP_STREAM_SLOTS; ++i) {
        uintptr_t cur = atomic_load_explicit(&cap_streams[i], memory_order_acquire);
        if (cur == v) {
            return;
        }
        if (cur == 0 &&
            atomic_compare_exchange_strong_explicit(&cap_streams[i], &cur, v, memory_order_acq_rel,
                                                    memory_order_relaxed)) {
            return;
        }
    }
}

static void etbl_cap_stream_del(void *stream) {
    uintptr_t v = (uintptr_t)stream;
    if (!v) {
        v = 1;
    }
    for (size_t i = 0; i < CAP_STREAM_SLOTS; ++i) {
        uintptr_t cur = atomic_load_explicit(&cap_streams[i], memory_order_acquire);
        if (cur == v) {
            atomic_compare_exchange_strong_explicit(&cap_streams[i], &cur, 0, memory_order_release,
                                                    memory_order_relaxed);
            return;
        }
    }
}

static void etbl_cap_stream_clear(void) {
    for (size_t i = 0; i < CAP_STREAM_SLOTS; ++i) {
        atomic_store_explicit(&cap_streams[i], 0, memory_order_release);
    }
}

static bool etbl_cap_stream_has(void *stream) {
    uintptr_t v = (uintptr_t)stream;
    if (!v) {
        v = 1;
    }
    for (size_t i = 0; i < CAP_STREAM_SLOTS; ++i) {
        if (atomic_load_explicit(&cap_streams[i], memory_order_acquire) == v) {
            return true;
        }
    }
    return false;
}

static inline bool etbl_stream_capturing(void *stream) {
    if (!LOAD(capture_depth)) {
        return false;
    }
    if (etbl_tls.api_capturing_known) {
        return etbl_tls.api_capturing;
    }
    return etbl_cap_stream_has(stream);
}

static int etbl_acquire_ring(void *ctx) {
    int idx = etbl_find_ring(ctx);
    if (idx < 0) {
        return -1;
    }
    atomic_fetch_add_explicit(&hw_rings[idx].active, 1, memory_order_acq_rel);
    if (atomic_load_explicit(&hw_rings[idx].ctx, memory_order_acquire) != (uintptr_t)ctx) {
        atomic_fetch_sub_explicit(&hw_rings[idx].active, 1, memory_order_release);
        if (etbl_tls.last_ring == idx) {
            etbl_tls.last_ctx = NULL;
            etbl_tls.last_ring = -1;
        }
        return -1;
    }
    return idx;
}

static inline void etbl_release_ring(int idx) {
    if (idx >= 0 && idx < HW_MAX_CTXS) {
        atomic_fetch_sub_explicit(&hw_rings[idx].active, 1, memory_order_release);
    }
}

static void etbl_abort_held_ring(int *ring_out, bool *held_out, uint32_t slot) {
    if (!*held_out) return;
    int ridx = *ring_out;
    *held_out = false;
    *ring_out = -1;
    if (ridx >= 0 && ridx < HW_MAX_CTXS) {
        HwCtxRing *r = &hw_rings[ridx];
        if (r->state && slot < HW_RING_CAP) {
            atomic_store_explicit(&r->state[slot], HW_ST_ABORT, memory_order_release);
        }
        etbl_release_ring(ridx);
    }
}

static void etbl_abort_held_rings(EtblTls *tls) {
    etbl_abort_held_ring(&tls->k_ring, &tls->k_ring_held, tls->k_slot);
    etbl_abort_held_ring(&tls->mc_ring, &tls->mc_ring_held, tls->mc_slot);
    etbl_abort_held_ring(&tls->ms_ring, &tls->ms_ring_held, tls->ms_slot);
}


static int etbl_ensure_ring_stream(void *ctx, void *strm) {
    int idx = etbl_find_ring(ctx);
    if (idx >= 0) {
        if (LOAD(hw_rings[idx].cal_clock) != LOAD(clock_fn) && !etbl_tls.in_alloc) {
            etbl_tls.in_alloc = true;
            etbl_calibrate_ring((size_t)idx, hw_rings[idx].dev);
            etbl_tls.in_alloc = false;
        }
        return idx;
    }
    if (!ctx || etbl_tls.in_alloc || in_fork_child() || (LOAD(users) & EXITING) ||
        etbl_stream_capturing(strm)) {
        return -1;
    }
    etbl_tls.in_alloc = true;
    int saved = errno;
    static _Atomic(void *) fn_alloc, fn_devptr, fn_free, fn_dev;
    int (*alloc_host)(void **, size_t, unsigned int) =
        load_symbol(&fn_alloc, "cuMemHostAlloc", DRIVER);
    int (*get_devptr)(uint64_t *, void *, unsigned int) =
        load_symbol(&fn_devptr, "cuMemHostGetDevicePointer_v2", DRIVER);
    int (*free_h)(void *) = load_symbol(&fn_free, "cuMemFreeHost", DRIVER);
    int (*get_dev)(int *) = load_symbol(&fn_dev, "cuCtxGetDevice", DRIVER);
    if (!alloc_host || !get_devptr) {
        errno = saved;
        etbl_tls.in_alloc = false;
        return -1;
    }
    int claimed = -1;
    for (int i = 0; i < HW_MAX_CTXS; ++i) {
        uintptr_t cur = atomic_load_explicit(&hw_rings[i].ctx, memory_order_acquire);
        if (cur == (uintptr_t)ctx) {
            etbl_tls.last_ctx = ctx;
            etbl_tls.last_ring = i;
            errno = saved;
            etbl_tls.in_alloc = false;
            return i;
        }
        if (cur == 0 && atomic_compare_exchange_strong(&hw_rings[i].ctx, &cur, 1)) {
            claimed = i;
            break;
        }
    }
    if (claimed < 0) {
        errno = saved;
        etbl_tls.in_alloc = false;
        return -1;
    }
    void *hp = NULL;
    uint64_t dp = 0;
    Work *meta = NULL;
    _Atomic uint8_t *st = NULL;
    int dev_ord = 0;
    if (get_dev) {
        get_dev(&dev_ord);
    }
    refresh_ctx_cache_cfg();
    if (dev_ord >= 0) get_dev_props((uint32_t)dev_ord);
    if (alloc_host(&hp, HW_RING_CAP * sizeof(HwStampSlot), 2) != 0 ||
        get_devptr(&dp, hp, 0) != 0) {
        if (hp && free_h) {
            free_h(hp);
        }
        atomic_store_explicit(&hw_rings[claimed].ctx, 0, memory_order_release);
        errno = saved;
        etbl_tls.in_alloc = false;
        return -1;
    }
    memset(hp, 0, HW_RING_CAP * sizeof(HwStampSlot));
    meta = mmap(NULL, HW_RING_CAP * sizeof(Work), PROT_READ | PROT_WRITE,
                MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    st = mmap(NULL, HW_RING_CAP, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (meta == MAP_FAILED || st == MAP_FAILED || !etbl_calibrate_ring((size_t)claimed, dev_ord)) {
        if (meta && meta != MAP_FAILED) {
            munmap(meta, HW_RING_CAP * sizeof(Work));
        }
        if (st && st != MAP_FAILED) {
            munmap((void *)st, HW_RING_CAP);
        }
        if (free_h) {
            free_h(hp);
        }
        atomic_store_explicit(&hw_rings[claimed].ctx, 0, memory_order_release);
        errno = saved;
        etbl_tls.in_alloc = false;
        return -1;
    }
    remember_context(ctx, dev_ord);
    hw_rings[claimed].dev = dev_ord;
    hw_rings[claimed].ctx_uid = uid(ctx);
    atomic_store_explicit(&hw_rings[claimed].default_stream_ptr, 0, memory_order_relaxed);
    hw_rings[claimed].host = (HwStampSlot *)hp;
    hw_rings[claimed].gpu_va = dp;
    hw_rings[claimed].meta = meta;
    hw_rings[claimed].state = st;
    atomic_store_explicit(&hw_rings[claimed].active, 0, memory_order_relaxed);
    qmd_init_ring(claimed, ctx, dev_ord, dp);
    atomic_store_explicit(&hw_rings[claimed].head, 0, memory_order_relaxed);
    atomic_store_explicit(&hw_rings[claimed].cached_head, 0, memory_order_relaxed);
    atomic_store_explicit(&hw_rings[claimed].tail, 0, memory_order_relaxed);
    atomic_store_explicit(&hw_rings[claimed].ctx, (uintptr_t)ctx, memory_order_release);
    etbl_tls.last_ctx = ctx;
    etbl_tls.last_ring = claimed;
    errno = saved;
    etbl_tls.in_alloc = false;
    return claimed;
}

static int etbl_ensure_ring(void *ctx) {
    return etbl_ensure_ring_stream(ctx, NULL);
}

static void etbl_drain_ring_inner(size_t idx, bool flush, bool retiring) {
    HwCtxRing *r = &hw_rings[idx];
    if (!retiring && atomic_load_explicit(&r->ctx, memory_order_acquire) <= 2) {
        return;
    }
    if (!r->host || !r->meta || !r->state) {
        return;
    }
    if (!retiring) {
        if (atomic_exchange_explicit(&r->drain_busy, true, memory_order_acquire)) {
            return;
        }
    } else {
        while (atomic_exchange_explicit(&r->drain_busy, true, memory_order_acquire)) {
            sched_yield();
        }
    }
    uint64_t head = atomic_load_explicit(&r->head, memory_order_relaxed);
    uint64_t tail = atomic_load_explicit(&r->tail, memory_order_acquire);
    size_t limit = hw_scan_limit(head, tail, flush);
    if (limit == 0) {
        if (flush && clock_ns(CLOCK_MONOTONIC_RAW) - r->last_cal_ns >= 2000000000ULL) {
            etbl_calibrate_ring(idx, r->dev);
        }
        atomic_store_explicit(&r->drain_busy, false, memory_order_release);
        return;
    }
    bool advancing = true;
    uint64_t new_head = head;
    for (size_t i = 0; i < limit; ++i) {
        uint64_t seq = head + i;
        size_t slot = seq & (HW_RING_CAP - 1);
        uint8_t st = atomic_load_explicit(&r->state[slot], memory_order_acquire);
        if (st == HW_ST_FREE) {
            if (!flush) {
                break;
            }
            advancing = false;
            continue;
        }
        if (st == HW_ST_DONE) {
            if (advancing) {
                atomic_store_explicit(&r->state[slot], HW_ST_FREE, memory_order_relaxed);
                new_head = seq + 1;
            }
            continue;
        }
        if (st == HW_ST_ABORT) {
            lost_etbl();
            atomic_store_explicit(&r->host[slot].begin.payload, 0, memory_order_relaxed);
            atomic_store_explicit(&r->host[slot].end.payload, 0, memory_order_relaxed);
            atomic_store_explicit(&r->host[slot].begin.timestamp, 0, memory_order_relaxed);
            atomic_store_explicit(&r->host[slot].end.timestamp, 0, memory_order_relaxed);
            if (advancing) {
                atomic_store_explicit(&r->state[slot], HW_ST_FREE, memory_order_relaxed);
                new_head = seq + 1;
            } else {
                atomic_store_explicit(&r->state[slot], HW_ST_DONE, memory_order_relaxed);
            }
            continue;
        }
        if (st == HW_ST_QMD) {
            uint64_t bt = atomic_load_explicit(&r->host[slot].begin.timestamp, memory_order_acquire);
            uint64_t et = atomic_load_explicit(&r->host[slot].end.timestamp, memory_order_acquire);
            if (!bt || !et) {
                if (!flush) {
                    break;
                }
                advancing = false;
                continue;
            }
            if (!hw_emit_qmd_pair(idx, bt, et, &r->meta[slot])) {
                lost_etbl();
            }
            atomic_store_explicit(&r->host[slot].begin.payload, 0, memory_order_relaxed);
            atomic_store_explicit(&r->host[slot].end.payload, 0, memory_order_relaxed);
            atomic_store_explicit(&r->host[slot].begin.timestamp, 0, memory_order_relaxed);
            atomic_store_explicit(&r->host[slot].end.timestamp, 0, memory_order_relaxed);
        } else {
            uint32_t bp = atomic_load_explicit(&r->host[slot].begin.payload, memory_order_acquire);
            uint32_t ep = atomic_load_explicit(&r->host[slot].end.payload, memory_order_acquire);
            if (!bp || !ep) {
                if (!flush) {
                    break;
                }
                advancing = false;
                continue;
            }
            uint64_t bt = atomic_load_explicit(&r->host[slot].begin.timestamp, memory_order_relaxed);
            uint64_t et = atomic_load_explicit(&r->host[slot].end.timestamp, memory_order_relaxed);
            if (!hw_emit_pair(idx, bp, bt, ep, et, &r->meta[slot])) {
                lost_etbl();
            }
            atomic_store_explicit(&r->host[slot].begin.payload, 0, memory_order_relaxed);
            atomic_store_explicit(&r->host[slot].end.payload, 0, memory_order_relaxed);
            atomic_store_explicit(&r->host[slot].begin.timestamp, 0, memory_order_relaxed);
            atomic_store_explicit(&r->host[slot].end.timestamp, 0, memory_order_relaxed);
        }
        if (advancing) {
            atomic_store_explicit(&r->state[slot], HW_ST_FREE, memory_order_relaxed);
            new_head = seq + 1;
        } else {
            atomic_store_explicit(&r->state[slot], HW_ST_DONE, memory_order_relaxed);
        }
    }
    if (new_head != head) {
        atomic_store_explicit(&r->head, new_head, memory_order_release);
    }
    if (!retiring && flush && new_head == tail &&
        clock_ns(CLOCK_MONOTONIC_RAW) - r->last_cal_ns >= 2000000000ULL) {
        etbl_calibrate_ring(idx, r->dev);
    }
    atomic_store_explicit(&r->drain_busy, false, memory_order_release);
}

static void etbl_drain_ring(size_t idx, bool flush) {
    HwCtxRing *r = &hw_rings[idx];
    atomic_fetch_add_explicit(&r->active, 1, memory_order_acq_rel);
    if (atomic_load_explicit(&r->ctx, memory_order_acquire) > 2) {
        etbl_drain_ring_inner(idx, flush, false);
    }
    atomic_fetch_sub_explicit(&r->active, 1, memory_order_release);
}

static void etbl_drain(bool flush) {
    if (!etbl_active() || in_fork_child()) {
        return;
    }
    for (size_t i = 0; i < HW_MAX_CTXS; ++i) {
        if (atomic_load_explicit(&hw_rings[i].ctx, memory_order_acquire) > 2) {
            etbl_drain_ring(i, flush);
        }
    }
}

static void etbl_recalibrate_all(void) {
    if (!etbl_active() || in_fork_child()) {
        return;
    }
    etbl_tls.in_alloc = true;
    for (size_t i = 0; i < HW_MAX_CTXS; ++i) {
        if (atomic_load_explicit(&hw_rings[i].ctx, memory_order_acquire) > 2) {
            etbl_calibrate_ring(i, hw_rings[i].dev);
        }
    }
    etbl_tls.in_alloc = false;
}

enum { ETBL_CTX_DEFERRED = 2, ETBL_RETIRE_WAIT_NS = 100000000 };

static void etbl_reclaim_deferred(void) {
    for (size_t i = 0; i < HW_MAX_CTXS; ++i) {
        HwCtxRing *r = &hw_rings[i];
        uintptr_t c = atomic_load_explicit(&r->ctx, memory_order_acquire);
        if (c != ETBL_CTX_DEFERRED ||
            atomic_load_explicit(&r->active, memory_order_acquire) != 0) {
            continue;
        }
        if (!atomic_compare_exchange_strong_explicit(&r->ctx, &c, 1, memory_order_acq_rel,
                                                     memory_order_acquire)) {
            continue;
        }
        if (atomic_load_explicit(&r->active, memory_order_acquire) != 0) {
            atomic_store_explicit(&r->ctx, ETBL_CTX_DEFERRED, memory_order_release);
            continue;
        }
        (void)qmd_teardown_ring((int)i);
        Work *meta = r->meta;
        _Atomic uint8_t *st = r->state;
        r->host = NULL;
        r->meta = NULL;
        r->state = NULL;
        r->gpu_va = 0;
        atomic_store_explicit(&r->head, 0, memory_order_relaxed);
        atomic_store_explicit(&r->cached_head, 0, memory_order_relaxed);
        atomic_store_explicit(&r->tail, 0, memory_order_relaxed);
        if (meta) {
            munmap(meta, HW_RING_CAP * sizeof(Work));
        }
        if (st) {
            munmap((void *)st, HW_RING_CAP);
        }
        atomic_store_explicit(&r->ctx, 0, memory_order_release);
        if (etbl_tls.last_ring == (int)i) {
            etbl_tls.last_ctx = NULL;
            etbl_tls.last_ring = -1;
        }
    }
}

static void etbl_retire_ctx(void *ctx, int dev_ord) {
    if (!etbl_active() || in_fork_child()) {
        return;
    }
    etbl_reclaim_deferred();
    static _Atomic(void *) fn_free_host, fn_mod_unload;
    int (*free_h)(void *) = load_symbol(&fn_free_host, "cuMemFreeHost", DRIVER);
    int (*unload_mod)(void *) = load_symbol(&fn_mod_unload, "cuModuleUnload", DRIVER);
    for (size_t i = 0; i < HW_MAX_CTXS; ++i) {
        HwCtxRing *r = &hw_rings[i];
        uintptr_t c = atomic_load_explicit(&r->ctx, memory_order_acquire);
        if (c <= ETBL_CTX_DEFERRED) {
            continue;
        }
        if (!((ctx && c == (uintptr_t)ctx) || (!ctx && dev_ord >= 0 && r->dev == dev_ord))) {
            continue;
        }
        if (!atomic_compare_exchange_strong_explicit(&r->ctx, &c, 1, memory_order_acq_rel,
                                                     memory_order_acquire)) {
            continue;
        }
        uint64_t wait_start = 0;
        bool deferred = false;
        for (;;) {
            uint32_t act = atomic_load_explicit(&r->active, memory_order_acquire);
            uint64_t elapsed = 0;
            if (act != 0) {
                uint64_t now = clock_ns(CLOCK_MONOTONIC);
                if (!wait_start) {
                    wait_start = now;
                }
                elapsed = now >= wait_start ? now - wait_start : 0;
            }
            uint32_t action = hw_retire_wait_action(act, elapsed, ETBL_RETIRE_WAIT_NS);
            if (action == 0) {
                break;
            }
            if (action == 2) {
                deferred = true;
                break;
            }
            sched_yield();
        }
        if (deferred) {
            atomic_store_explicit(&r->ctx, ETBL_CTX_DEFERRED, memory_order_release);
            if (etbl_tls.last_ring == (int)i) {
                etbl_tls.last_ctx = NULL;
                etbl_tls.last_ring = -1;
            }
            continue;
        }
        etbl_drain_ring_inner(i, true, true);
        void *tmod = qmd_teardown_ring((int)i);
        HwStampSlot *hp = r->host;
        Work *meta = r->meta;
        _Atomic uint8_t *st = r->state;
        r->host = NULL;
        r->meta = NULL;
        r->state = NULL;
        r->gpu_va = 0;
        atomic_store_explicit(&r->head, 0, memory_order_relaxed);
        atomic_store_explicit(&r->cached_head, 0, memory_order_relaxed);
        atomic_store_explicit(&r->tail, 0, memory_order_relaxed);
        bool prev_alloc = etbl_tls.in_alloc;
        etbl_tls.in_alloc = true;
        if (tmod && unload_mod && current_context() == (void *)c) {
            unload_mod(tmod);
        }
        if (hp && free_h) {
            free_h(hp);
        }
        if (meta) {
            munmap(meta, HW_RING_CAP * sizeof(Work));
        }
        if (st) {
            munmap((void *)st, HW_RING_CAP);
        }
        etbl_tls.in_alloc = prev_alloc;
        atomic_store_explicit(&r->ctx, 0, memory_order_release);
        if (etbl_tls.last_ring == (int)i) {
            etbl_tls.last_ctx = NULL;
            etbl_tls.last_ring = -1;
        }
    }
}

static inline bool etbl_valid_pb(void **pb) {
    return pb != NULL && ((uintptr_t)pb >= 0x10000) && (*pb != NULL);
}

static int etbl_reserve_slot(HwCtxRing *r, size_t ring_idx, uint32_t *out_slot) {
    uint64_t tail = atomic_load_explicit(&r->tail, memory_order_relaxed);
    // A stale lower bound can only force a refresh. CAS also covers the case
    // where many producers simultaneously observe the last free slot.
    uint64_t head = atomic_load_explicit(&r->cached_head, memory_order_acquire);
    for (;;) {
        if (__builtin_expect(tail - head >= HW_RING_CAP - 64, 0)) {
            head = atomic_load_explicit(&r->head, memory_order_acquire);
            if (tail - head >= HW_RING_CAP - 64) {
                etbl_drain_ring(ring_idx, false);
                head = atomic_load_explicit(&r->head, memory_order_acquire);
            }
            atomic_store_explicit(&r->cached_head, head, memory_order_release);
            if (head > tail) {
                tail = atomic_load_explicit(&r->tail, memory_order_relaxed);
                continue;
            }
            if (tail - head >= HW_RING_CAP) {
                lost_etbl();
                return -1;
            }
        }
        if (tail == UINT64_MAX) {
            lost_etbl();
            return -1;
        }
        if (atomic_compare_exchange_weak_explicit(&r->tail, &tail, tail + 1,
                                                  memory_order_relaxed, memory_order_relaxed)) {
            *out_slot = tail & (HW_RING_CAP - 1);
            return 0;
        }
    }
}

static void etbl_extract_sync_args(uint32_t action, const void *params, void **out_stream,
                                   void **out_event) {
    *out_stream = NULL;
    *out_event = NULL;
    if (!params) {
        return;
    }
    const void *const *p = (const void *const *)params;
    if (action == 5) {
        *out_event = (void *)p[0];
        *out_stream = (void *)p[1];
    } else if (action == 1) {
        *out_event = (void *)p[0];
    } else if (action == 2) {
        *out_stream = (void *)p[0];
        *out_event = (void *)p[1];
    } else if (action == 3) {
        *out_stream = (void *)p[0];
    }
}

static inline bool etbl_site_cb_enabled(uint32_t pub_dom, uint32_t cbid) {
    return etbl_test_bit(etbl_cb_bits, pub_dom, cbid);
}

static inline bool etbl_api_enabled(uint32_t pub_dom, uint32_t cbid, uint64_t mask) {
    if (etbl_test_bit(etbl_api_bits, pub_dom, cbid)) {
        return true;
    }
    return scope_is_scoped() && (mask & ACTIVITY_BIT(pub_dom + 3));
}

static bool etbl_is_graph_inst(uint32_t cbid) {
    return cbid == 513 || cbid == 578 || cbid == 643 || cbid == 656 || cbid == 657;
}

static void etbl_graph_begin_inst(void *ctx, const void *params, uint64_t mask) {
    etbl_tls.g_inst_slot = NULL;
    etbl_tls.g_inst_out = NULL;
    etbl_tls.g_inst_dyn = NULL;
    if (!params || !ctx ||
        !(mask & (ACTIVITY_BIT(1) | ACTIVITY_BIT(2) | ACTIVITY_BIT(3) | ACTIVITY_BIT(10) |
                  ACTIVITY_BIT(22))) ||
        !graph_budget) {
        return;
    }
    const void *const *p = (const void *const *)params;
    void **ph_exec = (void **)p[0];
    void *h_graph = (void *)p[1];
    if (!ph_exec || !h_graph || atomic_exchange(&graph_busy, true)) {
        return;
    }
    Graph *slot = NULL;
    for (uint32_t i = 0; i < graph_limit; ++i) {
        if (!graphs[i].exec && !graphs[i].graph.owner && !graphs[i].dyn) {
            slot = &graphs[i];
            break;
        }
    }
    if (!slot) {
        graph_busy = false;
        return;
    }
    int ridx = etbl_ensure_ring(ctx);
    memset(slot, 0, offsetof(Graph, extra));
    slot->context = ctx;
    slot->source = h_graph;
    slot->hardware = ridx >= 0 && qmd_has_tramp(ridx);
    etbl_tls.in_alloc = true;
    DynStamps *ds = NULL;
    if (slot->hardware)
        graph_metadata(slot, h_graph);
    else
        ds = dyn_splice_graph(h_graph, ctx, ridx, graph_budget);
    etbl_tls.in_alloc = false;
    if (!ds && !slot->hardware)
        slot->whole = true;
    etbl_tls.g_inst_slot = slot;
    etbl_tls.g_inst_out = ph_exec;
    etbl_tls.g_inst_dyn = ds;
}

static void etbl_graph_end_inst(int rc) {
    Graph *slot = etbl_tls.g_inst_slot;
    void **ph_exec = etbl_tls.g_inst_out;
    DynStamps *ds = etbl_tls.g_inst_dyn;
    etbl_tls.g_inst_slot = NULL;
    etbl_tls.g_inst_out = NULL;
    etbl_tls.g_inst_dyn = NULL;
    if (!slot)
        return;
    etbl_tls.in_alloc = true;
    if (ds)
        dyn_strip_injected();
    if (!rc && ph_exec && *ph_exec) {
        slot->dyn = ds;
        graph_publish(slot, *ph_exec);
        live_graphs = true;
    } else {
        dyn_release(ds, false);
        graph_free_storage(slot);
    }
    etbl_tls.in_alloc = false;
    graph_busy = false;
}

static inline uint64_t etbl_fast_mask(void *ctx);

static void etbl_graph_begin_launch(void *ctx, const void *params, uint32_t corr_id) {
    etbl_tls.g_launch_slot = NULL;
    etbl_tls.in_graph_replay = false;
    etbl_tls.in_graph_qmd = false;
    etbl_tls.g_node_seq = 0;
    if (!params) {
        return;
    }
    const void *const *p = (const void *const *)params;
    void *exec = (void *)p[0];
    void *strm = (void *)p[1];
    if (!exec) {
        return;
    }
    Graph *slot = graph_lock(exec);
    if (graph_whole || (slot && slot->whole)) {
        if (slot) graph_unlock(slot);
        Work whole = graph_op(exec, strm).work;
        whole.id = corr_id;
        whole.name = "<graph>";
        whole.context = uid(ctx);
        whole.stream = uid(strm);
        uint64_t mask = etbl_fast_mask(ctx);
        whole.kind = (mask & ACTIVITY_BIT(10)) ? 10 : (mask & ACTIVITY_BIT(3)) ? 3 : 0;
        if (whole.kind && !capturing(strm)) {
            etbl_tls.in_alloc = true;
            etbl_tls.whole_ticket = gpu_begin((uintptr_t)ctx, (uintptr_t)strm, &whole, &lane);
            etbl_tls.in_alloc = false;
        }
        etbl_tls.in_graph_replay = true;
        return;
    }
    if (ctx && qmd_is_ready() && (!slot || slot->hardware)) {
        int qidx = etbl_find_ring(ctx);
        if (qidx < 0) {
            qidx = etbl_ensure_ring(ctx);
        }
        if (qidx >= 0 && qmd_has_tramp(qidx)) {
            uint64_t qmask = etbl_fast_mask(ctx);
            uint32_t g_id = uid(exec);
            etbl_tls.g_launch_work = (Work){
                .id = corr_id,
                .device = (uint32_t)hw_rings[qidx].dev,
                .context = hw_rings[qidx].ctx_uid,
                .stream = uid(strm),
                .graph = g_id ? g_id : 1,
            };
            etbl_tls.g_qmd_ring = qidx;
            etbl_tls.g_qmd_kind = (qmask & ACTIVITY_BIT(10)) ? 10 : ((qmask & ACTIVITY_BIT(3)) ? 3 : 0);
            etbl_tls.g_launch_slot = slot;
            if (slot)
                memset(etbl_tls.matched, 0, ((slot->count + 63) / 64) * sizeof(uint64_t));
            etbl_tls.in_graph_qmd = true;
            return;
        }
    }
    if (!slot || !slot->dyn) {
        if (slot)
            graph_unlock(slot);
        return;
    }
    DynStamps *ds = slot->dyn;
    if (ds->ring.pending == DYN_BANKS) {
        etbl_tls.in_alloc = true;
        dyn_drain(ds);
        etbl_tls.in_alloc = false;
    }
    uint32_t g_id = uid(exec);
    if (!g_id) {
        g_id = 1;
    }
    uint64_t mask = scoped_mask(ctx, LOAD(kinds));
    int ridx = etbl_find_ring(ctx);
    etbl_tls.g_launch_work = (Work){
        .kind = (mask & ACTIVITY_BIT(10)) ? 10 : ((mask & ACTIVITY_BIT(3)) ? 3 : 0),
        .id = corr_id,
        .device = ridx >= 0 ? (uint32_t)hw_rings[ridx].dev : 0,
        .context = ctx ? uid(ctx) : 1,
        .stream = etbl_resolve_stream(ctx, ridx >= 0 ? &hw_rings[ridx] : NULL, true, strm, strm),
        .graph = g_id,
    };
    etbl_tls.g_launch_mask = mask;
    etbl_tls.g_launch_slot = slot;
    etbl_tls.in_graph_replay = true;
}

static void etbl_graph_end_launch(int rc) {
    if (etbl_tls.whole_ticket) {
        etbl_tls.in_alloc = true;
        gpu_end(etbl_tls.whole_ticket, !rc);
        etbl_tls.whole_ticket = 0;
        etbl_tls.in_alloc = false;
    }
    Graph *slot = etbl_tls.g_launch_slot;
    etbl_tls.g_launch_slot = NULL;
    etbl_tls.in_graph_replay = false;
    etbl_tls.in_graph_qmd = false;
    if (!slot) {
        return;
    }
    DynStamps *ds = slot->dyn;
    if (!rc && ds) {
        StampRing *q = &ds->ring;
        if (q->pending == DYN_BANKS) {
            lost_etbl();
        }
        size_t bidx = q->submitted & (DYN_BANKS - 1);
        dyn_forget(ds, bidx);
        ds->work[bidx] = etbl_tls.g_launch_work;
        ds->launch_mask[bidx] = etbl_tls.g_launch_mask;
        if (ds->module->clock != LOAD(clock_fn)) {
            ds->work[bidx].kind = 0;
            ds->launch_mask[bidx] = 0;
            lost_etbl();
        }
        stamp_shift(q, true);
    }
    graph_unlock(slot);
}

static void etbl_graph_destroy(const void *params) {
    if (!params || !LOAD(live_graphs) || !graph_registered(*(void *const *)params))
        return;
    while (atomic_exchange(&graph_busy, true)) {}
    Graph *slot = graph_lock(*(void *const *)params);
    if (slot) {
        etbl_tls.in_alloc = true;
        dyn_release(slot->dyn, false);
        slot->dyn = NULL;
        graph_free_storage(slot);
        graph_unlock(slot);
        while (graph_high && !graphs[graph_high - 1].exec)
            --graph_high;
        live_graphs = graph_high != 0;
        etbl_tls.in_alloc = false;
    }
    graph_busy = false;
}

// Match each captured work node once per submission. Graph enumeration order
// is only a hint. Different streams may be scheduled in a different order.
static const Work *etbl_graph_node(EtblTls *tls, const Work *work, uint64_t fn) {
    Graph *slot = tls->g_launch_slot;
    if (!slot || !slot->hardware || !slot->count)
        return NULL;
    size_t i = tls->g_node_seq - 1;
    for (size_t j = 0; j < slot->count; ++j, ++i) {
        if (i >= slot->count)
            i = 0;
        uint64_t bit = UINT64_C(1) << (i % 64);
        Work *node = &slot->nodes[i];
        if ((tls->matched[i / 64] & bit) || (fn ? node->kind != 10 : node->kind != work->kind))
            continue;
        if (fn && (slot->copies[i] != fn || memcmp(&node->grid, &work->grid, sizeof(Dimensions)) ||
                   memcmp(&node->block, &work->block, sizeof(Dimensions))))
            continue;
        tls->matched[i / 64] |= bit;
        return node;
    }
    return NULL;
}

static void etbl_attribute_node(EtblTls *tls, Work *work, uint64_t fn) {
    const Work *node = etbl_graph_node(tls, work, fn);
    if (node) {
        work->node = node->node;
        if (node->stream) work->stream = node->stream;
        if (node->graph) work->graph = node->graph;
        work->dynamic = node->dynamic;
    }
}

static inline uint64_t etbl_fast_mask(void *ctx) {
    uint64_t k = LOAD(kinds);
    return __builtin_expect(!scope_is_scoped(), 1) ? k : scoped_mask(ctx, k);
}

int shim_qmd_acquire_ring(void *ctx) { return etbl_acquire_ring(ctx); }
void shim_qmd_release_ring(int ridx) { etbl_release_ring(ridx); }
bool shim_qmd_stream_capturing(void *strm) { return etbl_stream_capturing(strm); }
bool shim_qmd_valid_pb(void **pb) { return etbl_valid_pb(pb); }
uint64_t shim_qmd_fast_mask(void *ctx) { return etbl_fast_mask(ctx); }
void shim_qmd_ring_info(int ridx, uint64_t *out_gpu_va, int *out_dev, uint32_t *out_ctx_uid) {
    HwCtxRing *r = &hw_rings[ridx];
    *out_gpu_va = r->gpu_va;
    *out_dev = r->dev;
    *out_ctx_uid = r->ctx_uid;
}
int shim_qmd_reserve_slot(int ridx, uint32_t *out_slot) {
    return etbl_reserve_slot(&hw_rings[ridx], (size_t)ridx, out_slot);
}
void shim_qmd_commit_slot(int ridx, uint32_t slot, const Work *work, uint8_t state) {
    HwCtxRing *r = &hw_rings[ridx];
    if (work) {
        r->meta[slot] = *work;
    }
    atomic_store_explicit(&r->state[slot], state, memory_order_release);
}
const char *shim_qmd_kernel_info(void *fn, uint32_t *out_shared) {
    Symbol *symbol = kernel_symbol(fn, 1, NULL);
    *out_shared = symbol ? symbol->resources.shared : 0;
    return symbol ? symbol->name : "<unknown>";
}
uint32_t shim_qmd_next_corr_id(void) {
    return atomic_fetch_add_explicit(&next_id, 1, memory_order_relaxed) + 1;
}
typedef struct {
    const void *owner;
    uint32_t ordinal;
    uint32_t index;
} QmdNodeMatch;

bool shim_qmd_match_graph_node(Work *tpl, uint64_t fn, uint32_t ordinal, QmdNodeMatch *m) {
    EtblTls *tls = etbl_tls_ptr();
    Graph *g = tls->g_launch_slot;
    if (g && g->count) {
        uint32_t i = m->index;
        if (__builtin_expect(m->owner == g && m->ordinal == ordinal && i < g->count &&
                !(tls->matched[i / 64] & (UINT64_C(1) << (i % 64))), 1)) {
            tls->matched[i / 64] |= UINT64_C(1) << (i % 64);
            return true;
        }
        const Work *node = etbl_graph_node(tls, tpl, fn);
        m->owner = node ? g : NULL;
        m->ordinal = ordinal;
        m->index = node ? (uint32_t)(node - g->nodes) : 0;
        tpl->dynamic = node ? node->dynamic : 0;
        tpl->stream = node ? node->stream : 0;
        tpl->graph = node ? node->graph : 0;
        tpl->node = node ? node->node : 0;
        return node != NULL;
    } else if (m->owner) {
        m->owner = NULL;
        tpl->dynamic = tpl->stream = tpl->graph = 0;
        tpl->node = 0;
    }
    return false;
}

static inline uint32_t etbl_ctx_uid(EtblTls *tls, void *ctx) {
    if (!ctx) {
        return 1;
    }
    if (tls->last_ctx == ctx && tls->last_ring >= 0) {
        return hw_rings[tls->last_ring].ctx_uid;
    }
    return uid(ctx);
}

// CUDA 12 and 13 driver callback IDs. The old and v2 update result
// arguments occupy different positions. Both report success as zero.
static bool etbl_is_update(uint32_t id) {
    return id == 561 || id == 696 || id == 538 || id == 692 || id == 562 || id == 563 ||
           id == 586 || id == 714;
}

static void etbl_update_begin(uint32_t id, const void *params, EtblTls *tls) {
    void *const *p = params;
    if (!p || (id != 561 && id != 696) || !LOAD(live_graphs))
        return;
    // Mirror the PTX markers in the candidate graph for CUDA's topology
    // comparison. Keep the current rows and metadata intact on failure.
    while (atomic_exchange(&graph_busy, true)) {}
    Graph *g = graph_lock(p[0]);
    if (!g || !g->dyn) {
        if (g) graph_unlock(g);
        graph_busy = false;
        return;
    }
    tls->in_alloc = true;
    tls->updating = g;
    tls->replacement = dyn_splice_graph(p[1], g->context, g->dyn->hw_ring_idx, graph_budget);
    tls->in_alloc = false;
}

static void etbl_update_end(uint32_t id, const void *params, int rc, EtblTls *tls) {
    void *const *p = params;
    bool full = id == 561 || id == 696;
    if (!rc && full && p) {
        const int *result = p[id == 561 ? 3 : 2];
        if (result) rc = *result;
    }
    tls->in_alloc = true;
    if (full && tls->updating) {
        Graph *g = tls->updating;
        DynStamps *candidate = tls->replacement;
        if (candidate)
            dyn_strip_injected();
        if (!rc) {
            DynStamps *old = g->dyn;
            g->dyn = candidate;
            g->whole = !candidate;
            g->source = p[1];
            dyn_release(old, false);
            qmd_bump_cache_gen();
        } else {
            dyn_release(candidate, false);
        }
        tls->updating = NULL;
        tls->replacement = NULL;
        graph_unlock(g);
        graph_busy = false;
    } else if (!rc && p) {
        const void *value = p[2];
        // CUgraphNodeParams starts with four words followed by the tagged
        // union. CUDA_MEMCPY_NODE_PARAMS also has flags and a copy context.
        if (id == 714 && value) {
            int type;
            memcpy(&type, value, sizeof type);
            value = (const uint8_t *)value + 16;
            if (type == 0) id = 692;
            if (type == 1) {
                id = 562;
                value = (const uint8_t *)value + 16;
            }
            if (type == 2) id = 563;
            if (type == 4) {
                id = 586;
                memcpy(&value, value, sizeof value);
            }
        }
        bool plan = full || id == 586;
        if (plan) while (atomic_exchange(&graph_busy, true)) {}
        Graph *g = graph_lock(p[0]);
        if (g) {
            if (full && g->hardware) {
                graph_metadata(g, p[1]);
            } else if (g->dyn && !full && id != 714) {
                dyn_update_node(g->dyn, id, (uintptr_t)p[1], value);
            } else if (g->hardware && (id == 538 || id == 692) && value) {
                const KernelParams *kp = value;
                for (size_t i = 0; i < g->count; ++i) {
                    if (g->nodes[i].node != (uintptr_t)p[1]) continue;
                    g->copies[i] = (uintptr_t)kp->function;
                    g->nodes[i].grid = kp->grid;
                    g->nodes[i].block = kp->block;
                    g->nodes[i].dynamic = kp->shared;
                    break;
                }
            } else if (g->hardware && id == 586) {
                graph_update_child(g, (uintptr_t)p[1], (void *)value);
            }
            qmd_bump_cache_gen();
            graph_unlock(g);
        } else {
            qmd_bump_cache_gen();
        }
        if (plan) graph_busy = false;
    }
    tls->in_alloc = false;
}

static uint32_t dispatch_transfer_detail(void);
static bool etbl_is_ptsz_api(uint32_t domain, uint32_t id) {
    if (domain == 7) {
        return id == 214 || id == 225 || id == 228 || id == 235 || id == 236 || id == 239 ||
               id == 242 || id == 244 || id == 246 || id == 247 || id == 250 || id == 270 ||
               id == 371 || id == 431 || id == 442 || id == 506;
    }
    return (id >= 418 && id <= 442) || id == 478 || id == 588 || id == 653 || id == 777 ||
           id == 779 || id == 797 || id == 799;
}

static bool etbl_api_stream(uint32_t domain, uint32_t id, const void *params, void **out) {
    if (!params) return false;
    void *const *args = params;
    int slot = etbl_stream_arg_slot(domain, id);
    if (slot >= 0) {
        *out = (!args[slot] && etbl_is_ptsz_api(domain, id)) ? (void *)2 : args[slot];
        return true;
    }
    if (slot == -2) {
        if (!args[0]) return false;
        void *s = domain == 7 ? ((const RuntimeLaunchConfig *)args[0])->stream
                              : ((const DriverLaunchConfig *)args[0])->stream;
        *out = (!s && etbl_is_ptsz_api(domain, id)) ? (void *)2 : s;
        return true;
    }
    return false;
}

static void etbl_capture_leaf(uint32_t domain, uint32_t id, const void *params) {
    if (!params || !LOAD(capture_depth) ||
        (domain == 6 && (id == 295 || id == 436)) ||
        (domain == 7 && (id == 147 || id == 247)))
        return;
    void *stream = NULL;
    if (!etbl_api_stream(domain, id, params, &stream))
        return;
    static _Atomic(void *) key;
    int (*info)(void *, int *, uint64_t *, void **, const uint64_t **, size_t *) =
        load_symbol(&key, "cuStreamGetCaptureInfo_v2", DRIVER);
    int status = 0;
    void *graph = NULL;
    uint64_t seq = 0;
    const uint64_t *deps = NULL;
    size_t n = 0;
    etbl_tls.in_alloc = true;
    if (info && !info(stream, &status, &seq, &graph, &deps, &n) &&
        status == 1 && graph && n == 1 && deps)
        capture_stream(graph, deps[0], stream);
    etbl_tls.in_alloc = false;
}

static void etbl_driver_enter_hooks(uint32_t cbid, const EtblApiCbData *cb, EtblTls *tls,
                                    uint64_t mask) {
    if (etbl_is_graph_inst(cbid)) {
        etbl_graph_begin_inst(cb->context, cb->functionParams, mask);
    } else if (cbid == 514 || cbid == 515) {
        etbl_graph_begin_launch(cb->context, cb->functionParams, tls->corr_id);
    } else if (etbl_is_update(cbid)) {
        etbl_update_begin(cbid, cb->functionParams, tls);
    } else if (cbid == 11 || cbid == 322) {
        const void *const *p = (const void *const *)cb->functionParams;
        if (p && p[0]) {
            etbl_retire_ctx((void *)p[0], -1);
        }
    } else if (cbid == 389 || cbid == 545) {
        if (cb->functionParams) {
            etbl_retire_ctx(NULL, *(const int *)cb->functionParams);
        }
    }
}

static void etbl_driver_exit_hooks(uint32_t cbid, int rc, const void *params) {
    if (!rc && LOAD(capture_depth))
        etbl_capture_leaf(6, cbid, params);
    if (etbl_is_graph_inst(cbid)) {
        etbl_graph_end_inst(rc);
    } else if (cbid == 514 || cbid == 515) {
        etbl_graph_end_launch(rc);
    } else if (etbl_is_update(cbid)) {
        etbl_update_end(cbid, params, rc, etbl_tls_ptr());
    } else if (!rc && cbid == 516) {
        qmd_bump_cache_gen();
        etbl_graph_destroy(params);
    } else if (!rc && cbid == 517 && params) {
        capture_forget(*(void *const *)params);
    } else if (cbid == 495 || cbid == 496 || cbid == 539 || cbid == 540 || cbid == 720 ||
               cbid == 721) {
        etbl_tls.capture_driver = true;
        if (!rc && params) {
            etbl_cap_stream_add(*(void *const *)params);
        }
        capture_change(rc, true);
        etbl_sync_domains();
    } else if (cbid == 497 || cbid == 498) {
        etbl_tls.capture_driver = true;
        if (capture_should_remove_stream(rc) && params) {
            etbl_cap_stream_del(*(void *const *)params);
        }
        capture_change(rc, false);
        if (!LOAD(capture_depth)) {
            etbl_cap_stream_clear();
        }
        etbl_sync_domains();
    } else if (!rc && LOAD(capture_depth) && (cbid == 295 || cbid == 436) && params) {
        // Forked multi-stream CUDA Graph capture enters capture mode on wait-event.
        void *s = *(void *const *)params;
        bool prev = etbl_tls.in_alloc;
        etbl_tls.in_alloc = true;
        bool cap = capturing(s);
        etbl_tls.in_alloc = prev;
        if (cap) etbl_cap_stream_add(s);
    }
}

static void etbl_emit_sync(EtblTls *tls, uint32_t d, uint32_t act, void *ctx, uint32_t ctx_uid,
                           uint64_t mask, uint64_t start, uint64_t end, int rc) {
    void *st = tls->api_stream[d];
    void *ev = tls->api_event[d];
    uint32_t ev_id = ev ? uid(ev) : UINT32_MAX;
    uint32_t id = tls->api_cbid[d];
    bool ptsz = tls->api_dom[d] == 2 ? (id == 239 || id == 242 || id == 247 || id == 371)
                                     : (id == 436 || id == 440 || id == 441 || id == 588);
    uint32_t stream_id = 0;
    if (act == 2 || act == 3 || act == 5) {
        if ((!st && ptsz) || st == (void *)2) {
            stream_id = tid;
        } else {
            int ridx = etbl_find_ring(ctx);
            HwCtxRing *r = ridx >= 0 ? &hw_rings[ridx] : NULL;
            stream_id = etbl_resolve_stream(ctx, r, true, st, st);
        }
    }
    if (act == 5) {
        if (!rc && (mask & (ACTIVITY_BIT(36) | ACTIVITY_BIT(38)))) {
            sequences[ev_id % EVENT_SLOTS] = tls->corr_id;
        }
        if (!rc && (mask & ACTIVITY_BIT(36))) {
            Work w = {
                .kind = 36,
                .id = tls->corr_id,
                .context = ctx_uid,
                .stream = stream_id,
                .event = ev_id,
                .sequence = tls->corr_id,
            };
            emit_work(&w, 0, 0, 0);
        }
    } else if (mask & ACTIVITY_BIT(38)) {
        uint64_t seq = ev ? LOAD(sequences[ev_id % EVENT_SLOTS]) : 0;
        Work w = {
            .kind = 38,
            .id = tls->corr_id,
            .context = ctx_uid,
            .stream = (act == 1 || act == 4) ? UINT32_MAX : stream_id,
            .detail = act,
            .event = ev_id,
            .sequence = seq,
        };
        emit_work(&w, start, end, rc);
    }
}

static void etbl_invoke_sub(ApiCallback sub, uint32_t site, uint32_t pub_dom, uint32_t norm_cbid,
                            const EtblApiCbData *cb, int *result, uint32_t ctx_uid,
                            uint32_t corr_id) {
    CallbackInfo info = {
        .site = site,
        .name = cb->functionName,
        .params = cb->functionParams,
        .result = result,
        .kernel_name = cb->symbolName,
        .context = cb->context,
        .uid = ctx_uid,
        .data = cb->correlationData,
        .id = corr_id,
    };
    if (callback_enter()) {
        if (subscriber == sub) sub(user, pub_dom, norm_cbid, &info);
        callback_leave();
    }
}

static bool etbl_on_nested_driver(uint32_t cbid, const EtblApiCbData *cb, uint32_t site,
                                  EtblTls *tls) {
    if (site == 0 && tls->depth > 0) {
        tls->depth += 1;
        if (cbid >= 495 || cbid == 11 || cbid == 322 || cbid == 389) {
            uint64_t mask = etbl_fast_mask(cb->context);
            etbl_driver_enter_hooks(cbid, cb, tls, mask);
        }
        if (cb->context && etbl_find_ring(cb->context) < 0) {
            uint64_t mask = etbl_fast_mask(cb->context);
            if (mask & (ACTIVITY_BIT(1) | ACTIVITY_BIT(2) | ACTIVITY_BIT(3) | ACTIVITY_BIT(10) |
                        ACTIVITY_BIT(22))) {
                etbl_ensure_ring(cb->context);
            }
        }
        return true;
    }
    if (site != 0 && tls->depth > 1) {
        if (cbid >= 495 || LOAD(capture_depth)) {
            int rc = cb->functionReturnValue ? *(const int *)cb->functionReturnValue : 0;
            etbl_driver_exit_hooks(cbid, rc, cb->functionParams);
        }
        tls->depth -= 1;
        return true;
    }
    return false;
}

static void etbl_on_api(uint32_t domain, uint32_t cbid, const EtblApiCbData *cb, EtblTls *tls) {
    uint32_t site = cb->callbackSite;
    if (domain == 6 && tls->outer_reported && tls->api_dom[0] == 2 &&
        etbl_on_nested_driver(cbid, cb, site, tls)) {
        return;
    }
    uint32_t pub_dom = hw_map_domain(domain);
    uint32_t norm_cbid = pub_dom == 2 ? hw_normalize_cbid(cbid) : cbid;
    uint64_t mask = etbl_fast_mask(cb->context);

    if (site == 0) {
        etbl_remember_cb_name(pub_dom, norm_cbid, cb->functionName);
        uint32_t d = tls->depth;
        ApiCallback sub = LOAD(subscriber);
        bool cb_on = sub && etbl_site_cb_enabled(pub_dom, norm_cbid);
        bool api_on = etbl_api_enabled(pub_dom, norm_cbid, mask);
        if (d == 0) {
            tls->corr_id = atomic_fetch_add_explicit(&next_id, 1, memory_order_relaxed) + 1;
            tls->capture_driver = false;
            tls->outer_reported = (domain == 7) && (cb_on || api_on);
            tls->in_memcpy = false;
            tls->api_stream_handle = NULL;
            tls->api_stream_known = false;
            tls->api_capturing = false;
            tls->api_capturing_known = false;
            {
                void *api_s = NULL;
                if (etbl_api_stream(domain, norm_cbid, cb->functionParams, &api_s)) {
                    tls->api_stream_handle = api_s;
                    tls->api_stream_known = true;
                    if ((uintptr_t)api_s > 2 && !etbl_is_default_stream(cb->context, api_s)) {
                        etbl_ensure_stream_prio(api_s, uid(api_s));
                    }
                    if (LOAD(capture_depth)) {
                        bool prev = tls->in_alloc;
                        tls->in_alloc = true;
                        tls->api_capturing = capturing(api_s);
                        tls->in_alloc = prev;
                        tls->api_capturing_known = true;
                        if (tls->api_capturing) {
                            etbl_cap_stream_add(api_s);
                        }
                    }
                }
            }
            if (domain == 7 && (norm_cbid == 31 || norm_cbid == 49) && !tls->api_stream_known) {
                tls->api_stream_handle = NULL;
                tls->api_stream_known = true;
            } else if (domain == 7 && (norm_cbid == 215 || norm_cbid == 233) &&
                       !tls->api_stream_known) {
                tls->api_stream_handle = (void *)2;
                tls->api_stream_known = true;
            }
            if (domain == 7 && etbl_is_runtime_memcpy(norm_cbid) && cb->functionParams) {
                const uintptr_t *p = (const uintptr_t *)cb->functionParams;
                tls->in_memcpy = true;
                tls->api_mc_bytes = (uint64_t)p[2];
                uint32_t td = dispatch_transfer_detail();
                tls->api_mc_detail =
                    (td & 0xffu)
                        ? td
                        : resolve_rt_memcpy_detail((const void *)p[0], (const void *)p[1],
                                                   (uint32_t)p[3]);
            }
        }
        if (cb->context && etbl_find_ring(cb->context) < 0 &&
            (mask & (ACTIVITY_BIT(1) | ACTIVITY_BIT(2) | ACTIVITY_BIT(3) | ACTIVITY_BIT(10) |
                     ACTIVITY_BIT(22)))) {
            etbl_ensure_ring(cb->context);
        }
        uint32_t ctx_uid = cb_on ? etbl_ctx_uid(tls, cb->context) : 1;
        if (d < 4) {
            uint32_t act = (d == 0) ? hw_sync_action(pub_dom, norm_cbid) : 0;
            if (act && !cb_on) {
                ctx_uid = etbl_ctx_uid(tls, cb->context);
            }
            tls->api_start[d] = (api_on || act) ? timestamp() : 0;
            tls->api_dom[d] = pub_dom;
            tls->api_cbid[d] = norm_cbid;
            tls->api_sync[d] = act;
            tls->api_ctx_uid[d] = ctx_uid;
            tls->api_flags[d] = (uint8_t)((api_on ? 1u : 0u) | (cb_on ? 2u : 0u));
            if (act) {
                etbl_extract_sync_args(act, cb->functionParams, &tls->api_stream[d],
                                       &tls->api_event[d]);
            }
        }
        tls->depth = d + 1;
        if (domain == 6 && (cbid >= 495 || cbid == 11 || cbid == 322 || cbid == 389)) {
            etbl_driver_enter_hooks(cbid, cb, tls, mask);
        }
        if (cb_on && can_call()) {
            etbl_invoke_sub(sub, 0, pub_dom, norm_cbid, cb, (int *)cb->functionReturnValue,
                            ctx_uid, tls->corr_id);
        }
        return;
    }

    int rc = cb->functionReturnValue ? *(const int *)cb->functionReturnValue : 0;
    if (domain == 6 && (cbid >= 495 || LOAD(capture_depth))) {
        etbl_driver_exit_hooks(cbid, rc, cb->functionParams);
    }
    if (domain == 7 && tls->depth == 1) {
        bool begin = cbid == 315 || cbid == 316 || cbid == 452 || cbid == 453;
        bool end = cbid == 319 || cbid == 320;
        if (!tls->capture_driver &&
            ((begin && !rc) || (end && capture_should_remove_stream(rc)))) {
            if (cb->functionParams) {
                void *s = *(void *const *)cb->functionParams;
                if (begin) {
                    etbl_cap_stream_add(s);
                } else {
                    etbl_cap_stream_del(s);
                }
            }
            capture_change(rc, begin);
            if (!LOAD(capture_depth)) {
                etbl_cap_stream_clear();
            }
            etbl_sync_domains();
        }
        if (!rc && LOAD(capture_depth) && (cbid == 147 || cbid == 247) && cb->functionParams) {
            void *s = *(void *const *)cb->functionParams;
            bool prev = tls->in_alloc;
            tls->in_alloc = true;
            bool cap = capturing(s);
            tls->in_alloc = prev;
            if (cap) etbl_cap_stream_add(s);
        }
        if (!rc && (norm_cbid == 211 || norm_cbid == 214 || norm_cbid == 269 ||
                    norm_cbid == 270 || norm_cbid == 430 || norm_cbid == 431))
            etbl_capture_leaf(7, norm_cbid, cb->functionParams);
    }
    uint32_t d = tls->depth ? tls->depth - 1 : 0;
    tls->depth = d;
    if (d == 0) {
        etbl_abort_held_rings(tls);
        tls->outer_reported = false;
        tls->in_memcpy = false;
        tls->api_mc_detail = 0;
        tls->api_stream_handle = NULL;
        tls->api_stream_known = false;
        tls->api_capturing = false;
        tls->api_capturing_known = false;
    }
    uint8_t flags = d < 4 ? tls->api_flags[d] : 0;
    bool api_on = (d < 4) ? ((flags & 1u) != 0) : etbl_api_enabled(pub_dom, norm_cbid, mask);
    bool cb_on = (d < 4) ? ((flags & 2u) != 0) : etbl_site_cb_enabled(pub_dom, norm_cbid);
    uint32_t act = d < 4 ? tls->api_sync[d] : 0;
    uint64_t end = (api_on || act) ? timestamp() : 0;
    uint64_t start = d < 4 ? tls->api_start[d] : end;
    if (end < start) {
        end = start;
    }
    if (api_on) {
        ApiRecord rec = {
            .kind = pub_dom + 3,
            .cbid = norm_cbid,
            .start = start,
            .end = end,
            .pid = pid,
            .tid = tid,
            .id = tls->corr_id,
            .result = rc,
        };
        reset_stack();
        emit_api(&rec, (mask & ACTIVITY_BIT(39)) ? ext_stack() : NULL);
    }
    uint32_t ctx_uid = d < 4 ? tls->api_ctx_uid[d] : etbl_ctx_uid(tls, cb->context);
    if (act) {
        etbl_emit_sync(tls, d, act, cb->context, ctx_uid, mask, start, end, rc);
    }
    if (cb_on) {
        ApiCallback sub = LOAD(subscriber);
        if (sub && can_call()) {
            etbl_invoke_sub(sub, 1, pub_dom, norm_cbid, cb, &rc, ctx_uid, tls->corr_id);
        }
    }
}

static uint32_t dispatch_shared_bytes(void);
static bool dispatch_launch_dims(Dimensions *, Dimensions *, uint32_t *);

static void etbl_on_kernel(uint32_t cbid, const uint64_t *w, EtblPbWfiFn fn_wfi,
                           EtblPbRelTsFn fn_rel, EtblTls *tls) {
    if (tls->in_graph_qmd) {
        return;
    }
    if (cbid == 1) {
        tls->k_stream = (void *)w[2];
        tls->k_func = (void *)w[4];
        if (tls->depth && dispatch_launch_dims(&tls->k_grid, &tls->k_block, &tls->k_smem)) {
            if (!atomic_load_explicit(&etbl_dom3_layout, memory_order_relaxed)) {
                uint64_t g_xy = (uint64_t)tls->k_grid.x | ((uint64_t)tls->k_grid.y << 32);
                uint64_t gz_bx = (uint64_t)tls->k_grid.z | ((uint64_t)tls->k_block.x << 32);
                uint64_t b_yz = (uint64_t)tls->k_block.y | ((uint64_t)tls->k_block.z << 32);
                uint8_t cal = hw_dom3_calibrate(w[5], w[6], w[7], g_xy, gz_bx, b_yz);
                if (cal) {
                    atomic_store_explicit(&etbl_dom3_layout, cal, memory_order_release);
                }
            }
        } else {
            uint32_t dims[6] = {0};
            hw_dom3_decode_dims(atomic_load_explicit(&etbl_dom3_layout, memory_order_acquire),
                                w[5], w[6], w[7], dims);
            tls->k_grid = (Dimensions){dims[0], dims[1], dims[2]};
            tls->k_block = (Dimensions){dims[3], dims[4], dims[5]};
            tls->k_smem = tls->depth ? dispatch_shared_bytes() : 0;
        }
        return;
    }
    if (cbid == 4) {
        etbl_abort_held_ring(&tls->k_ring, &tls->k_ring_held, tls->k_slot);
        void *strm = tls->api_stream_known ? tls->api_stream_handle : ((void *)w[2] ? (void *)w[2] : tls->k_stream);
        if (tls->in_graph_replay || tls->in_graph_qmd || etbl_stream_capturing(strm)) {
            return;
        }
        void *ctx = (void *)w[1];
        void **pb = (void **)w[6];
        uint64_t mask = etbl_fast_mask(ctx);
        bool as_memcpy = tls->in_memcpy;
        uint64_t want = as_memcpy ? (ACTIVITY_BIT(1) | ACTIVITY_BIT(22))
                                  : (ACTIVITY_BIT(3) | ACTIVITY_BIT(10));
        if (!(mask & want) || !ctx || !etbl_valid_pb(pb)) {
            return;
        }
        int ridx = etbl_acquire_ring(ctx);
        if (ridx < 0) {
            return;
        }
        HwCtxRing *r = &hw_rings[ridx];
        uint32_t slot = 0;
        if (etbl_reserve_slot(r, (size_t)ridx, &slot) != 0) {
            etbl_release_ring(ridx);
            return;
        }
        uint32_t cid = tls->depth
                           ? tls->corr_id
                           : (atomic_fetch_add_explicit(&next_id, 1, memory_order_relaxed) + 1);
        void *drv_strm = (void *)w[2] ? (void *)w[2] : tls->k_stream;
        uint32_t stream_id =
            etbl_resolve_stream(ctx, r, tls->api_stream_known, tls->api_stream_handle, drv_strm);
        if (as_memcpy) {
            r->meta[slot] = (Work){
                .kind = 1,
                .id = cid,
                .device = (uint32_t)r->dev,
                .context = r->ctx_uid,
                .stream = stream_id,
                .detail = tls->api_mc_detail,
                .bytes = tls->api_mc_bytes,
                .event = 1,
            };
        } else {
            void *func = (void *)w[4] ? (void *)w[4] : tls->k_func;
            tls->in_alloc = true;
            const char *kname = kernel_name(func, 1, NULL);
            tls->in_alloc = false;
            r->meta[slot] = (Work){
                .kind = (mask & ACTIVITY_BIT(10)) ? 10 : 3,
                .id = cid,
                .device = (uint32_t)r->dev,
                .context = r->ctx_uid,
                .stream = stream_id,
                .name = kname,
                .grid = tls->k_grid,
                .block = tls->k_block,
                .dynamic = tls->k_smem,
            };
        }
        stamp_metadata(&r->meta[slot]);
        uint64_t va = hw_slot_va(r->gpu_va, slot, false);
        if (fn_wfi(pb, ctx) == 0 && fn_rel(ctx, hw_pushbuf_engine(10, 0), pb, va) == 0) {
            tls->k_ring = ridx;
            tls->k_ring_held = true;
            tls->k_slot = slot;
        } else {
            atomic_store_explicit(&r->state[slot], HW_ST_ABORT, memory_order_release);
            etbl_release_ring(ridx);
        }
        return;
    }
    if (cbid == 5) {
        if (!tls->k_ring_held) {
            return;
        }
        int ridx = tls->k_ring;
        tls->k_ring_held = false;
        tls->k_ring = -1;
        HwCtxRing *r = &hw_rings[ridx];
        uint32_t slot = tls->k_slot;
        void *ctx = (void *)w[1];
        void **pb = (void **)w[6];
        uint64_t va = hw_slot_va(r->gpu_va, slot, true);
        if (ctx && etbl_valid_pb(pb) && fn_wfi(pb, ctx) == 0 &&
            fn_rel(ctx, hw_pushbuf_engine(10, 0), pb, va) == 0) {
            atomic_store_explicit(&r->state[slot], HW_ST_LIVE, memory_order_release);
        } else {
            atomic_store_explicit(&r->state[slot], HW_ST_ABORT, memory_order_release);
        }
        etbl_release_ring(ridx);
    }
}

// QMD owns kernel nodes only. Copy and fill nodes still need their engine timestamps.
static void etbl_on_memcpy(uint32_t cbid, const uint64_t *w, EtblPbRelTsFn fn_rel, EtblTls *tls) {
    if (cbid == 1) {
        tls->mc_stream = (void *)w[2];
        tls->mc_bytes = w[3];
        tls->mc_dir = (uint32_t)w[4];
        return;
    }
    if (cbid == 2) {
        etbl_abort_held_ring(&tls->mc_ring, &tls->mc_ring_held, tls->mc_slot);
        void *strm = (void *)w[2] ? (void *)w[2] : tls->mc_stream;
        if (tls->in_graph_replay || (!tls->in_graph_qmd && etbl_stream_capturing(strm))) {
            return;
        }
        void *ctx = (void *)w[1];
        void **pb = (void **)w[5];
        uint64_t mask = etbl_fast_mask(ctx);
        if (!(mask & (ACTIVITY_BIT(1) | ACTIVITY_BIT(22))) || !ctx || !etbl_valid_pb(pb)) {
            return;
        }
        int ridx = etbl_acquire_ring(ctx);
        if (ridx < 0) {
            return;
        }
        HwCtxRing *r = &hw_rings[ridx];
        uint32_t slot = 0;
        if (etbl_reserve_slot(r, (size_t)ridx, &slot) != 0) {
            etbl_release_ring(ridx);
            return;
        }
        uint32_t cid = tls->depth
                           ? tls->corr_id
                           : (atomic_fetch_add_explicit(&next_id, 1, memory_order_relaxed) + 1);
        uint64_t bytes = w[3] ? w[3] : tls->mc_bytes;
        uint32_t mc_stream =
            (tls->in_graph_qmd && tls->g_launch_work.stream)
                ? tls->g_launch_work.stream
                : etbl_resolve_stream(ctx, r, tls->api_stream_known, tls->api_stream_handle, strm);
        r->meta[slot] = (Work){
            .kind = 1,
            .id = cid,
            .device = (uint32_t)r->dev,
            .context = r->ctx_uid,
            .stream = mc_stream,
            .detail = (tls->in_memcpy && (tls->api_mc_detail & 0xffu)) ? tls->api_mc_detail
                                                                       : copy_detail(tls->mc_dir),
            .bytes = bytes,
            .graph = tls->in_graph_qmd ? tls->g_launch_work.graph : 0,
            .node = tls->in_graph_qmd ? ++tls->g_node_seq : 0,
            .event = 2,
        };
        stamp_metadata(&r->meta[slot]);
        if (tls->in_graph_qmd)
            etbl_attribute_node(tls, &r->meta[slot], 0);
        uint64_t va = hw_slot_va(r->gpu_va, slot, false);
        if (fn_rel(ctx, hw_pushbuf_engine(1, 2), pb, va) == 0) {
            tls->mc_ring = ridx;
            tls->mc_ring_held = true;
            tls->mc_slot = slot;
        } else {
            atomic_store_explicit(&r->state[slot], HW_ST_ABORT, memory_order_release);
            etbl_release_ring(ridx);
        }
        return;
    }
    if (cbid == 3) {
        if (!tls->mc_ring_held) {
            return;
        }
        int ridx = tls->mc_ring;
        tls->mc_ring_held = false;
        tls->mc_ring = -1;
        HwCtxRing *r = &hw_rings[ridx];
        uint32_t slot = tls->mc_slot;
        void *ctx = (void *)w[1];
        void **pb = (void **)w[4];
        uint64_t va = hw_slot_va(r->gpu_va, slot, true);
        if (ctx && etbl_valid_pb(pb) && fn_rel(ctx, hw_pushbuf_engine(1, 2), pb, va) == 0) {
            atomic_store_explicit(&r->state[slot], HW_ST_LIVE, memory_order_release);
        } else {
            atomic_store_explicit(&r->state[slot], HW_ST_ABORT, memory_order_release);
        }
        etbl_release_ring(ridx);
    }
}

static void etbl_on_memset(uint32_t cbid, const uint64_t *w, EtblPbRelTsFn fn_rel, EtblTls *tls) {
    if (cbid == 3) {
        tls->ms_stream = (void *)w[2];
        uint64_t esz = (uint32_t)w[5];
        uint64_t cnt = w[6] ? w[6] : 1;
        uint64_t h = w[7] ? w[7] : 1;
        tls->ms_bytes = esz * cnt * h;
        tls->ms_val = (uint32_t)(w[5] >> 32);
        return;
    }
    if (cbid == 1) {
        etbl_abort_held_ring(&tls->ms_ring, &tls->ms_ring_held, tls->ms_slot);
        void *strm = (void *)w[2] ? (void *)w[2] : tls->ms_stream;
        if (tls->in_graph_replay || (!tls->in_graph_qmd && etbl_stream_capturing(strm))) {
            return;
        }
        void *ctx = (void *)w[1];
        void **pb = (void **)w[9];
        uint64_t mask = etbl_fast_mask(ctx);
        if (!(mask & ACTIVITY_BIT(2)) || !ctx || !etbl_valid_pb(pb)) {
            return;
        }
        int ridx = etbl_acquire_ring(ctx);
        if (ridx < 0) {
            return;
        }
        HwCtxRing *r = &hw_rings[ridx];
        uint32_t slot = 0;
        if (etbl_reserve_slot(r, (size_t)ridx, &slot) != 0) {
            etbl_release_ring(ridx);
            return;
        }
        uint32_t cid = tls->depth
                           ? tls->corr_id
                           : (atomic_fetch_add_explicit(&next_id, 1, memory_order_relaxed) + 1);
        uint64_t ms_bytes = tls->ms_bytes;
        uint32_t ms_val = tls->ms_val;
        tls->ms_bytes = 0;
        tls->ms_val = 0;
        if (!ms_bytes) {
            ms_bytes = w[6];
            ms_val = (uint32_t)w[7];
        }
        uint32_t ms_stream =
            (tls->in_graph_qmd && tls->g_launch_work.stream)
                ? tls->g_launch_work.stream
                : etbl_resolve_stream(ctx, r, tls->api_stream_known, tls->api_stream_handle, strm);
        r->meta[slot] = (Work){
            .kind = 2,
            .id = cid,
            .device = (uint32_t)r->dev,
            .context = r->ctx_uid,
            .stream = ms_stream,
            .detail = ms_val,
            .bytes = ms_bytes,
            .graph = tls->in_graph_qmd ? tls->g_launch_work.graph : 0,
            .node = tls->in_graph_qmd ? ++tls->g_node_seq : 0,
        };
        stamp_metadata(&r->meta[slot]);
        if (tls->in_graph_qmd)
            etbl_attribute_node(tls, &r->meta[slot], 0);
        uint32_t ms_eng = hw_pushbuf_engine(2, tls->in_graph_qmd ? 0 : 6);
        uint64_t va = hw_slot_va(r->gpu_va, slot, false);
        if (fn_rel(ctx, ms_eng, pb, va) == 0) {
            tls->ms_ring = ridx;
            tls->ms_ring_held = true;
            tls->ms_slot = slot;
        } else {
            atomic_store_explicit(&r->state[slot], HW_ST_ABORT, memory_order_release);
            etbl_release_ring(ridx);
        }
        return;
    }
    if (cbid == 2) {
        if (!tls->ms_ring_held) {
            return;
        }
        int ridx = tls->ms_ring;
        tls->ms_ring_held = false;
        tls->ms_ring = -1;
        HwCtxRing *r = &hw_rings[ridx];
        uint32_t slot = tls->ms_slot;
        void *ctx = (void *)w[1];
        void **pb = (void **)w[5];
        uint64_t va = hw_slot_va(r->gpu_va, slot, true);
        uint32_t ms_eng = hw_pushbuf_engine(2, tls->in_graph_qmd ? 0 : 6);
        if (ctx && etbl_valid_pb(pb) && fn_rel(ctx, ms_eng, pb, va) == 0) {
            atomic_store_explicit(&r->state[slot], HW_ST_LIVE, memory_order_release);
        } else {
            atomic_store_explicit(&r->state[slot], HW_ST_ABORT, memory_order_release);
        }
        etbl_release_ring(ridx);
    }
}

static void etbl_on_callback(void *ud, uint32_t domain, uint32_t cbid, const void *cbdata) {
    (void)ud;
    if (in_fork_child() || (LOAD(users) & EXITING) || !cbdata)
        return;
    EtblTls *tls = etbl_tls_ptr();
    if (tls->in_alloc) {
        return;
    }
    if (!tid) {
        tid = gettid();
        pid = LOAD(owner);
    }
    if (domain == 6 || domain == 7) {
        etbl_on_api(domain, cbid, (const EtblApiCbData *)cbdata, tls);
        return;
    }
    if (domain == 11 && cbid == 3) {
        QmdTlsArgs qa = {
            .in_graph_replay = tls->in_graph_replay,
            .in_graph_qmd = tls->in_graph_qmd,
            .g_qmd_ring = tls->g_qmd_ring,
            .g_qmd_kind = tls->g_qmd_kind,
            .depth = tls->depth,
            .corr_id = tls->corr_id,
            .g_launch_stream = tls->g_launch_work.stream,
            .g_launch_graph = tls->g_launch_work.graph,
            .g_node_seq = &tls->g_node_seq,
            .qmd_cache = &tls->qmd_cache,
        };
        qmd_on_graph_kernel((const uint64_t *)cbdata, &qa);
    } else if (domain == 3) {
        if (!tls->in_graph_qmd) {
            bool prev_hw = tls->in_hw_cb;
            tls->in_hw_cb = true;
            etbl_on_kernel(cbid, (const uint64_t *)cbdata, (EtblPbWfiFn)etbl_pb[5],
                           (EtblPbRelTsFn)etbl_pb[29], tls);
            tls->in_hw_cb = prev_hw;
        }
    } else if (domain == 8) {
        bool prev_hw = tls->in_hw_cb;
        tls->in_hw_cb = true;
        etbl_on_memcpy(cbid, (const uint64_t *)cbdata, (EtblPbRelTsFn)etbl_pb[29], tls);
        tls->in_hw_cb = prev_hw;
    } else if (domain == 9) {
        bool prev_hw = tls->in_hw_cb;
        tls->in_hw_cb = true;
        etbl_on_memset(cbid, (const uint64_t *)cbdata, (EtblPbRelTsFn)etbl_pb[29], tls);
        tls->in_hw_cb = prev_hw;
    } else if (domain == 24 && cbid == 8) {
        uint32_t *out = *(uint32_t *const *)((const uint8_t *)cbdata + 0x30);
        if (out) {
            *out = 1;
        }
    } else if (domain == 2 || domain == 5) {
        if (domain == 2 && cbid == 1 && qmd_is_ready()) {
            void *c = (void *)((const uint64_t *)cbdata)[1];
            if (c) {
                etbl_ensure_ring(c);
            }
        }
        uint32_t pub_dom = hw_map_domain(domain);
        if (pub_dom >= 3 && pub_dom <= 4) {
            report_callback(pub_dom, cbid, cbdata);
        }
    }
}
static uint64_t etbl_applied_api[2][16];
static bool etbl_applied_dom_all[2];
static uint32_t etbl_applied_fixed;

static bool etbl_ensure_init(void) {
    int st = LOAD(etbl_state);
    if (st == 2) {
        return true;
    }
    if (st == -1 || in_fork_child() || (LOAD(users) & EXITING)) {
        return false;
    }
    const char *force = getenv("RUPTI_FORCE_EVENTS");
    if (force && force[0] == '1') {
        atomic_store_explicit(&etbl_state, -1, memory_order_release);
        rupti_debug_log_backend("events");
        return false;
    }
    int zero = 0;
    if (!atomic_compare_exchange_strong(&etbl_state, &zero, 1)) {
        while (LOAD(etbl_state) == 1) {
        }
        return LOAD(etbl_state) == 2;
    }
    static _Atomic(void *) fn_et;
    int (*get_et)(const void **, const EtblUuid *) =
        load_symbol(&fn_et, "cuGetExportTable", DRIVER);
    if (!get_et) {
        atomic_store_explicit(&etbl_state, 0, memory_order_release);
        return false;
    }
    static const EtblUuid uuid_tc = {{0x2c, 0x8e, 0x0a, 0xd8, 0x07, 0x10, 0xab, 0x4e,
                                      0x90, 0xdd, 0x54, 0x71, 0x9f, 0xe5, 0xf7, 0x4b}};
    static const EtblUuid uuid_pb = {{0xa6, 0xb1, 0xff, 0x99, 0xec, 0xc4, 0xc9, 0x4f,
                                      0x92, 0xf9, 0x19, 0x28, 0x66, 0x3d, 0x55, 0x85}};
    static const EtblUuid uuid_pt = {{0xb1, 0x05, 0x41, 0xe1, 0xf7, 0xc7, 0xc7, 0x4a,
                                      0x9f, 0x64, 0xf2, 0x23, 0xbe, 0x99, 0xf1, 0xe2}};
    const void *tc = NULL, *pb = NULL, *pt = NULL;
    if (get_et(&tc, &uuid_tc) != 0 || !tc || *(const size_t *)tc < 80 ||
        get_et(&pb, &uuid_pb) != 0 || !pb || *(const size_t *)pb < 240 ||
        get_et(&pt, &uuid_pt) != 0 || !pt || *(const size_t *)pt < 56) {
        atomic_store_explicit(&etbl_state, 0, memory_order_release);
        return false;
    }
    EtblPtimerFn read_pt = (EtblPtimerFn)((const void **)pt)[6];
    static _Atomic(void *) fn_probe_dev;
    int (*probe_dev_fn)(int *) = load_symbol(&fn_probe_dev, "cuCtxGetDevice", DRIVER);
    uint64_t pt_test = 0;
    int probe_dev = -1;
    bool pt_ok = false;
    if (probe_dev_fn && probe_dev_fn(&probe_dev) == 0 && probe_dev >= 0 &&
        read_pt(probe_dev, &pt_test) == 0) {
        pt_ok = true;
    } else {
        for (int d = 0; d < 8; ++d) {
            if (d != probe_dev && read_pt(d, &pt_test) == 0) {
                pt_ok = true;
                break;
            }
        }
    }
    if (!pt_ok) {
        atomic_store_explicit(&etbl_state, 0, memory_order_release);
        return false;
    }
    uint32_t h = 0;
    if (((EtblSubscribeFn)((const void **)tc)[3])(&h, etbl_dispatch, NULL) != 0 || !h) {
        atomic_store_explicit(&etbl_state, -1, memory_order_release);
        rupti_debug_log_backend("events");
        return false;
    }
    etbl_tc = (const void **)tc;
    etbl_pb = (const void **)pb;
    etbl_pt = (const void **)pt;
    etbl_handle = h;
    memset(etbl_applied_api, 0, sizeof etbl_applied_api);
    etbl_applied_dom_all[0] = etbl_applied_dom_all[1] = false;
    etbl_applied_fixed = 0;
    const char *force_ptx = getenv("RUPTI_FORCE_PTX_GRAPH");
    graph_budget = graph_node_budget();
    graph_whole = graph_budget == 0;
    if (!graph_whole && (!force_ptx || force_ptx[0] != '1')) {
        static const EtblUuid uuid_cbl = {{0x21, 0x31, 0x8c, 0x60, 0x97, 0x14, 0x32, 0x48,
                                           0x8c, 0xa6, 0x41, 0xff, 0x73, 0x24, 0xc8, 0xf2}};
        static const EtblUuid uuid_mod = {{0x6e, 0x16, 0x3f, 0xbe, 0xb9, 0x58, 0x44, 0x4d,
                                           0x83, 0x5c, 0xe1, 0x82, 0xaf, 0xf1, 0x99, 0x1e}};
        static const EtblUuid uuid_304 = {{0x35, 0x77, 0x0f, 0x1b, 0x09, 0x2e, 0x03, 0x48,
                                           0xa4, 0x8e, 0x05, 0x6f, 0xc4, 0x23, 0x96, 0x8d}};
        const void *cbl = NULL, *mod = NULL, *t304 = NULL;
        if (get_et(&cbl, &uuid_cbl) == 0 && cbl && *(const size_t *)cbl >= 0x248 &&
            get_et(&mod, &uuid_mod) == 0 && mod && *(const size_t *)mod >= 0x140 &&
            get_et(&t304, &uuid_304) == 0 && t304 && *(const size_t *)t304 >= 0x50) {
            const void **t304_arr = (const void **)t304;
            if (t304_arr[9]) {
                ((EtblT304InitFn)t304_arr[9])(1);
            }
            EtblEnableFeatFn en_feat = (EtblEnableFeatFn)etbl_tc[9];
            static const uint32_t feats[] = {0, 1, 2, 3, 5, 7};
            for (size_t i = 0; i < sizeof(feats) / sizeof(feats[0]); ++i) {
                en_feat(1, h, feats[i]);
            }
            qmd_configure_tables((const void **)cbl, (const void **)mod, t304_arr);
        }
    }
    atomic_store_explicit(&etbl_state, 2, memory_order_release);
    rupti_debug_log_backend("etbl");
    void *ctx = current_context();
    if (ctx) {
        etbl_ensure_ring(ctx);
    }
    return true;
}


static inline void etbl_want_bit(uint64_t bits[2][16], uint32_t pub_dom, uint32_t id) {
    if (pub_dom >= 1 && pub_dom <= 2 && id > 0 && id < 1024) {
        bits[pub_dom - 1][id >> 6] |= UINT64_C(1) << (id & 63);
    }
}

static void collect_metadata_bits(uint64_t want[2][16], uint64_t k);

static void etbl_apply_fixed_group(EtblEnableDomFn en_dom, EtblEnableCbFn en_cb, uint32_t bit,
                                   uint32_t on, bool want_qmd_ctx) {
    switch (bit) {
    case 0:
        en_cb(on, etbl_handle, 2, 1);
        en_cb(on, etbl_handle, 24, 1);
        en_cb(on, etbl_handle, 24, 8);
        break;
    case 1:
        en_cb(on, etbl_handle, 3, 1);
        en_cb(on, etbl_handle, 3, 4);
        en_cb(on, etbl_handle, 3, 5);
        break;
    case 2:
        en_cb(on, etbl_handle, 11, 3);
        break;
    case 3:
        en_cb(on, etbl_handle, 8, 1);
        en_cb(on, etbl_handle, 8, 2);
        en_cb(on, etbl_handle, 8, 3);
        break;
    case 4:
        en_cb(on, etbl_handle, 9, 1);
        en_cb(on, etbl_handle, 9, 2);
        en_cb(on, etbl_handle, 9, 3);
        break;
    case 5:
        en_dom(on, etbl_handle, 2);
        if (!on && want_qmd_ctx) {
            en_cb(1, etbl_handle, 2, 1);
        }
        break;
    case 6:
        en_dom(on, etbl_handle, 5);
        break;
    default:
        break;
    }
}

static void etbl_diff_api_domain(EtblEnableDomFn en_dom, EtblEnableCbFn en_cb, uint32_t drv_dom,
                                 uint32_t idx, const uint64_t want[16], bool want_all) {
    if (want_all) {
        if (!etbl_applied_dom_all[idx]) {
            en_dom(1, etbl_handle, drv_dom);
            etbl_applied_dom_all[idx] = true;
            for (size_t w = 0; w < 16; ++w) {
                etbl_applied_api[idx][w] = UINT64_MAX;
            }
            etbl_applied_api[idx][0] &= ~UINT64_C(1);
        }
        return;
    }
    if (etbl_applied_dom_all[idx]) {
        etbl_applied_dom_all[idx] = false;
    }
    // Enable 0->1 first so active callbacks never observe a transient disable window.
    for (size_t w = 0; w < 16; ++w) {
        uint64_t add = want[w] & ~etbl_applied_api[idx][w];
        while (add) {
            uint32_t b = (uint32_t)__builtin_ctzll(add);
            uint32_t id = (uint32_t)(w * 64 + b);
            if (id > 0) {
                en_cb(1, etbl_handle, drv_dom, id);
            }
            add &= add - 1;
        }
    }
    // Disable only 1->0 transitions; never call en_all(0) during live transitions.
    for (size_t w = 0; w < 16; ++w) {
        uint64_t del = etbl_applied_api[idx][w] & ~want[w];
        while (del) {
            uint32_t b = (uint32_t)__builtin_ctzll(del);
            uint32_t id = (uint32_t)(w * 64 + b);
            if (id > 0) {
                en_cb(0, etbl_handle, drv_dom, id);
            }
            del &= del - 1;
        }
        etbl_applied_api[idx][w] = want[w];
    }
}

static inline void etbl_compute_sigs(uint64_t *out_a, uint64_t *out_b, uint64_t *out_k) {
    uint64_t k = LOAD(kinds);
    *out_k = k;
    *out_a = k | (qmd_patched_live_count() ? ACTIVITY_BIT(61) : 0) |
             (scope_is_scoped() ? ACTIVITY_BIT(62) : 0) |
             (LOAD(live_graphs) ? ACTIVITY_BIT(63) : 0);
    *out_b = (LOAD(capture_depth) ? 16ULL : 0) | (LOAD(etbl_bits_gen) << 8) |
             (LOAD(subscriber) ? 1ULL : 0) | (scope_domain_bits(3) ? 4ULL : 0) |
             (scope_domain_bits(4) ? 8ULL : 0);
}

static void etbl_sync_domains(void) {
    if (!etbl_active() || in_fork_child() || (LOAD(users) & EXITING) || etbl_tls.in_sync) {
        return;
    }
    uint64_t k = 0, sig_a = 0, sig_b = 0;
    etbl_compute_sigs(&sig_a, &sig_b, &k);
    if (sig_a == LOAD(etbl_sig_a) && sig_b == LOAD(etbl_sig_b)) {
        return;
    }
    etbl_tls.in_sync = true;
    while (atomic_exchange_explicit(&etbl_sync_lock, true, memory_order_acquire)) {
        sched_yield();
    }
    EtblEnableDomFn en_dom = (EtblEnableDomFn)etbl_tc[7];
    EtblEnableCbFn en_cb = (EtblEnableCbFn)etbl_tc[6];

    for (;;) {
        if (!etbl_active() || in_fork_child() || (LOAD(users) & EXITING)) {
            break;
        }
        etbl_compute_sigs(&sig_a, &sig_b, &k);
        if (sig_a == LOAD(etbl_sig_a) && sig_b == LOAD(etbl_sig_b)) {
            break;
        }
        bool qmd_disarm = qmd_patched_live_count() != 0;
        bool need_gpu = (k & (ACTIVITY_BIT(1) | ACTIVITY_BIT(2) | ACTIVITY_BIT(3) |
                              ACTIVITY_BIT(10) | ACTIVITY_BIT(22))) ||
                        scope_is_scoped();
        bool force_all = scope_is_scoped();
        bool sub = LOAD(subscriber) != NULL;
        bool cap_active = LOAD(capture_depth) != 0;

        uint32_t want_fixed = 0;
        if (qmd_is_ready() && (need_gpu || qmd_disarm)) want_fixed |= 1u << 0;
        if ((k & (ACTIVITY_BIT(1) | ACTIVITY_BIT(3) | ACTIVITY_BIT(10) | ACTIVITY_BIT(22))) || force_all) want_fixed |= 1u << 1;
        if (qmd_is_ready() &&
            ((k & (ACTIVITY_BIT(3) | ACTIVITY_BIT(10))) || force_all || qmd_disarm))
            want_fixed |= 1u << 2;
        if ((k & (ACTIVITY_BIT(1) | ACTIVITY_BIT(22))) || force_all) want_fixed |= 1u << 3;
        if ((k & ACTIVITY_BIT(2)) || force_all) want_fixed |= 1u << 4;
        if (scope_domain_bits(3)) want_fixed |= 1u << 5;
        if (scope_domain_bits(4)) want_fixed |= 1u << 6;

        uint64_t want_api[2][16];
        bool want_all[2] = {force_all, force_all};
        for (uint32_t idx = 0; idx < 2; ++idx) {
            uint64_t all_and = UINT64_MAX;
            for (size_t w = 0; w < 16; ++w) {
                uint64_t bits = LOAD(etbl_api_bits[idx][w]) | (sub ? LOAD(etbl_cb_bits[idx][w]) : 0);
                want_api[idx][w] = bits;
                all_and &= bits;
            }
            want_api[idx][0] &= ~UINT64_C(1);
            if (all_and == UINT64_MAX) {
                want_all[idx] = true;
            }
        }

        if (need_gpu) {
            static const uint32_t rt_capture[] = {315, 316, 319, 320, 452, 453};
            for (size_t i = 0; i < sizeof rt_capture / sizeof *rt_capture; ++i)
                etbl_want_bit(want_api, 2, rt_capture[i]);
            if (cap_active) {
                static const uint32_t rt_cap_ops[] = {
                    41,  44,  51,  52,  143, 145, 147, 161, 163, 211, 214, 225, 228,
                    235, 236, 244, 246, 247, 250, 269, 270, 430, 431, 505, 506};
                for (size_t i = 0; i < sizeof rt_cap_ops / sizeof *rt_cap_ops; ++i)
                    etbl_want_bit(want_api, 2, rt_cap_ops[i]);
            }
        }
        if (k & (ACTIVITY_BIT(36) | ACTIVITY_BIT(38))) {
            static const uint32_t rt_sync[] = {126, 131, 135, 137, 147, 165,
                                               239, 242, 247, 370, 371};
            for (size_t i = 0; i < sizeof(rt_sync) / sizeof(rt_sync[0]); ++i)
                etbl_want_bit(want_api, 2, rt_sync[i]);
        }

        collect_metadata_bits(want_api, k);

        if (need_gpu || qmd_disarm || LOAD(live_graphs) ||
            (k & (ACTIVITY_BIT(36) | ACTIVITY_BIT(38)))) {
            if (cap_active) {
                static const uint32_t capture_ids[] = {
                    60,  62,  64,  66,  67,  68,  69,  70,  119, 216, 218, 220, 234, 277, 279,
                    281, 283, 289, 291, 293, 295, 306, 307, 319, 321, 418, 419, 420, 421, 422,
                    423, 424, 425, 426, 427, 428, 429, 430, 436, 441, 442, 477, 478, 587, 588,
                    652, 653, 776, 777, 778, 779, 796, 797, 798, 799};
                for (size_t j = 0; j < sizeof capture_ids / sizeof *capture_ids; ++j)
                    etbl_want_bit(want_api, 1, capture_ids[j]);
            }
            static const uint32_t drv_min[] = {11,  322, 389, 495, 496, 497, 498, 513, 514, 515,
                                               516, 517, 538, 539, 540, 545, 561, 562, 563, 578,
                                               586, 643, 656, 657, 692, 696, 714, 720, 721};
            for (size_t i = 0; i < sizeof(drv_min) / sizeof(drv_min[0]); ++i)
                etbl_want_bit(want_api, 1, drv_min[i]);
            if (k & (ACTIVITY_BIT(36) | ACTIVITY_BIT(38))) {
                static const uint32_t drv_sync[] = {17,  119, 121, 126, 295, 436,
                                                    440, 441, 587, 588, 800};
                for (size_t i = 0; i < sizeof(drv_sync) / sizeof(drv_sync[0]); ++i)
                    etbl_want_bit(want_api, 1, drv_sync[i]);
            }
        }

        // Apply fixed groups: enable 0->1 first, disable 1->0 second (never en_all(0)).
        uint32_t add_fixed = want_fixed & ~etbl_applied_fixed;
        uint32_t del_fixed = etbl_applied_fixed & ~want_fixed;
        bool want_qmd_ctx = (want_fixed & 1u) != 0;
        for (uint32_t bit = 0; bit < 7; ++bit) {
            if (add_fixed & (1u << bit)) {
                etbl_apply_fixed_group(en_dom, en_cb, bit, 1, want_qmd_ctx);
            }
        }
        etbl_diff_api_domain(en_dom, en_cb, 7, 1, want_api[1], want_all[1]);
        etbl_diff_api_domain(en_dom, en_cb, 6, 0, want_api[0], want_all[0]);
        for (uint32_t bit = 0; bit < 7; ++bit) {
            if (del_fixed & (1u << bit)) {
                etbl_apply_fixed_group(en_dom, en_cb, bit, 0, want_qmd_ctx);
            }
        }
        etbl_applied_fixed = want_fixed;

        if (need_gpu) {
            void *ctx = current_context();
            if (ctx) {
                etbl_ensure_ring(ctx);
            }
        }
        atomic_store_explicit(&etbl_sig_a, sig_a, memory_order_release);
        atomic_store_explicit(&etbl_sig_b, sig_b, memory_order_release);
    }
    atomic_store_explicit(&etbl_sync_lock, false, memory_order_release);
    etbl_tls.in_sync = false;
}

static void etbl_finalize(void) {
    etbl_cap_stream_clear();
    atomic_store_explicit(&etbl_dom3_layout, 0, memory_order_release);
    if (!etbl_active() || in_fork_child()) {
        return;
    }
    EtblEnableAllFn en_all = (EtblEnableAllFn)etbl_tc[8];
    en_all(0, etbl_handle);
    memset(etbl_applied_api, 0, sizeof etbl_applied_api);
    etbl_applied_dom_all[0] = etbl_applied_dom_all[1] = false;
    etbl_applied_fixed = 0;
    etbl_drain(true);
    etbl_reclaim_deferred();
    etbl_sig_a = 0;
    etbl_sig_b = 0;
    detach_driver();
}
