#define NVTX_LIBRARY "libnvToolsExt.so.1"

typedef struct {
    void *domain;
    uint32_t key;
} NvtxFrame;

THREAD_LOCAL uint32_t depth, range_generation;
_Static_assert(sizeof(NvtxFrame[64]) <= TLS_OFF_ETBL - TLS_OFF_NVTX, "nvtx ranges fit");
static inline NvtxFrame *nvtx_ranges(void) {
    return (NvtxFrame *)(tls_page() + TLS_OFF_NVTX);
}
static atomic_uint marker_id;

typedef struct {
    uint16_t version;
    uint16_t size;
    uint32_t category;
    int32_t color_type;
    uint32_t color;
    int32_t payload_type;
    int32_t reserved0;
    uint64_t payload;
    int32_t message_type;
    union {
        const char *ascii;
        const wchar_t *unicode;
        void *registered;
    } message;
} NvtxEventAttributes;

_Static_assert(sizeof(NvtxEventAttributes) == 48 && offsetof(NvtxEventAttributes, message) == 40,
               "nvtx");

typedef void (*NvtxFunctionPointer)(void);
typedef NvtxFunctionPointer **NvtxFunctionTable;

typedef struct {
    size_t struct_size;
    int (*get_module_function_table)(uint32_t module, NvtxFunctionTable *out_table,
                                     unsigned int *out_size);
} NvtxExportTableCallbacks;

typedef struct {
    size_t struct_size;
    uint32_t version;
    uint32_t reserved0;
    void (*set_injection_nvtx_version)(uint32_t version);
} NvtxExportTableVersionInfo;

typedef const void *(*NvtxGetExportTableFunc)(uint32_t id);

static char nvtx_reg_strings[4096][128];
static atomic_uint nvtx_reg_used;
static char nvtx_domains[256][64];
static atomic_uint nvtx_dom_used;

typedef struct {
    atomic_uint state; // empty, publishing, immutable
    uint32_t hash;
    const char *text;
} Marker;
static Marker markers[4096];
static char marker_text[4 * 1024 * 1024];
static atomic_size_t marker_used;

static void reset_markers(void) {
    for (size_t i = 0; i < 4096; ++i) markers[i].state = 0;
    marker_used = 0;
    marker_id = 0;
}

static const char *marker_name(const char *text) {
    if (!text) return NULL;
    size_t length = strnlen(text, sizeof marker_text);
    if (length == sizeof marker_text) {
        lost();
        return "<marker>";
    }
    uint32_t hash = 2166136261u;
    for (size_t i = 0; i < length; ++i)
        hash = (hash ^ (unsigned char)text[i]) * 16777619u;
    for (unsigned step = 0; step < 4096; ++step) {
        Marker *slot = &markers[intern_slot(hash, step)];
        for (;;) {
            unsigned state = atomic_load_explicit(&slot->state, memory_order_acquire);
            if (state == 1) continue;
            bool match = state && slot->hash == hash;
            unsigned action = intern_action(state, match, match && !strcmp(text, slot->text));
            if (!action) break;
            if (action == 2) return slot->text;
            if (!atomic_compare_exchange_strong(&slot->state, &state, 1)) continue;
            size_t offset = LOAD(marker_used);
            do {
                if (length >= sizeof marker_text - offset) {
                    slot->state = 0;
                    lost();
                    return "<marker>";
                }
            } while (!atomic_compare_exchange_weak(&marker_used, &offset, offset + length + 1));
            slot->hash = hash;
            slot->text = memcpy(marker_text + offset, text, length + 1);
            atomic_store_explicit(&slot->state, 2, memory_order_release);
            return slot->text;
        }
    }
    lost();
    return "<marker>";
}

static const char *nvtx_attr_text(const NvtxEventAttributes *attr, char narrow[128]) {
    if (!attr || INVALID_POINTER(attr))
        return NULL;
    if (attr->message_type == 1)
        return attr->message.ascii;
    if (attr->message_type == 3) {
        uintptr_t handle = (uintptr_t)attr->message.registered;
        unsigned count = LOAD(nvtx_reg_used);
        if (handle >= 1 && handle <= count && handle <= 4096)
            return nvtx_reg_strings[handle - 1];
        return NULL;
    }
    if (attr->message_type == 2 && attr->message.unicode && !INVALID_POINTER(attr->message.unicode)) {
        size_t i = 0;
        while (i < 127 && attr->message.unicode[i]) {
            wchar_t ch = attr->message.unicode[i];
            narrow[i++] = (ch >= 0x20 && ch < 0x7f) ? (char)ch : '?';
        }
        narrow[i] = '\0';
        return narrow;
    }
    return NULL;
}

static void marker_in_domain(uint32_t id, const char *name, void *domain, const char *text,
                             uint64_t range, const void *result) {
    if (!begin())
        return;
    int saved = errno;
    const void *info[] = {name, id == 7 ? (const void *)&range : id == 11 ? NULL : &text, result};
    report_callback(5, id, info);
    if (current_mask() & ACTIVITY_BIT(12)) {
        if (range_generation != LOAD(generation)) {
            range_generation = LOAD(generation);
            depth = 0;
        }
        uint32_t key = (uint32_t)range;
        if (id == 1 || id == 8)
            key = atomic_fetch_add(&marker_id, 1) + 1;
        if (id == 8) {
            if (depth < 64) {
                nvtx_ranges()[depth].domain = domain;
                nvtx_ranges()[depth].key = key;
            } else {
                key = 0;
            }
            if (depth != UINT32_MAX)
                ++depth;
        }
        if (id == 11 && depth) {
            if (depth <= 64) {
                uint32_t match = depth;
                for (uint32_t k = depth; k > 0; --k) {
                    if (nvtx_ranges()[k - 1].domain == domain) {
                        match = k - 1;
                        break;
                    }
                }
                if (match < depth) {
                    key = nvtx_ranges()[match].key;
                    for (uint32_t k = match; k + 1 < depth; ++k)
                        nvtx_ranges()[k] = nvtx_ranges()[k + 1];
                }
            }
            --depth;
        }
        if (key) {
            Work work = {.kind = 12,
                         .detail = id == 1 ? 1u
                                   : text  ? 2u
                                           : 4u,
                         .id = key,
                         .dynamic = LOAD(owner),
                         .stream = gettid(),
                         .name = marker_name(text)};
            uint64_t now = timestamp();
            emit_work(&work, now, now, 0);
        } else {
            lost();
        }
    }
    finish();
    errno = saved;
}

static void marker(uint32_t id, const char *name, const char *text, uint64_t range,
                   const void *result) {
    marker_in_domain(id, name, NULL, text, range, result);
}

void nvtxMarkA(const char *message) {
    static _Atomic(void *) cache;
    void (*real)(const char *) = load_symbol(&cache, "nvtxMarkA", NVTX_LIBRARY);
    if (real)
        real(message);
    marker(1, "nvtxMarkA", message, 0, NULL);
}

int nvtxRangePushA(const char *message) {
    static _Atomic(void *) cache;
    int (*real)(const char *) = load_symbol(&cache, "nvtxRangePushA", NVTX_LIBRARY);
    int rc = real ? real(message) : (int)depth;
    marker(8, "nvtxRangePushA", message, 0, &rc);
    return rc;
}

int nvtxRangePop(void) {
    static _Atomic(void *) cache;
    int (*real)(void) = load_symbol(&cache, "nvtxRangePop", NVTX_LIBRARY);
    int rc = real ? real() : (int)depth - 1;
    marker(11, "nvtxRangePop", NULL, 0, &rc);
    return rc;
}

uint64_t nvtxRangeStartA(const char *message) {
    static _Atomic(void *) cache;
    uint64_t (*real)(const char *) = load_symbol(&cache, "nvtxRangeStartA", NVTX_LIBRARY);
    uint64_t key = real ? real(message) : atomic_fetch_add(&marker_id, 1) + 1;
    marker(4, "nvtxRangeStartA", message, key, &key);
    return key;
}

void nvtxRangeEnd(uint64_t range) {
    static _Atomic(void *) cache;
    void (*real)(uint64_t) = load_symbol(&cache, "nvtxRangeEnd", NVTX_LIBRARY);
    if (real)
        real(range);
    marker(7, "nvtxRangeEnd", NULL, range, NULL);
}

// NVTX3 header-only injection callbacks (lock-free, bounded, fork-safe).
static void nvtx3_mark_ex(const NvtxEventAttributes *attr) {
    char narrow[128];
    marker_in_domain(1, "nvtxMarkEx", NULL, nvtx_attr_text(attr, narrow), 0, NULL);
}

static void nvtx3_mark_a(const char *message) {
    marker_in_domain(1, "nvtxMarkA", NULL, message, 0, NULL);
}

static uint64_t nvtx3_range_start_ex(const NvtxEventAttributes *attr) {
    char narrow[128];
    uint64_t key = atomic_fetch_add(&marker_id, 1) + 1;
    marker_in_domain(4, "nvtxRangeStartEx", NULL, nvtx_attr_text(attr, narrow), key, &key);
    return key;
}

static uint64_t nvtx3_range_start_a(const char *message) {
    uint64_t key = atomic_fetch_add(&marker_id, 1) + 1;
    marker_in_domain(4, "nvtxRangeStartA", NULL, message, key, &key);
    return key;
}

static void nvtx3_range_end(uint64_t range) {
    marker_in_domain(7, "nvtxRangeEnd", NULL, NULL, range, NULL);
}

static int nvtx3_range_push_ex(const NvtxEventAttributes *attr) {
    char narrow[128];
    int rc = (int)depth;
    marker_in_domain(8, "nvtxRangePushEx", NULL, nvtx_attr_text(attr, narrow), 0, &rc);
    return rc;
}

static int nvtx3_range_push_a(const char *message) {
    int rc = (int)depth;
    marker_in_domain(8, "nvtxRangePushA", NULL, message, 0, &rc);
    return rc;
}

static int nvtx3_range_pop(void) {
    int rc = depth ? (int)depth - 1 : -1;
    marker_in_domain(11, "nvtxRangePop", NULL, NULL, 0, &rc);
    return rc;
}

static void *nvtx3_domain_create_a(const char *name) {
    if (in_fork_child() || foreign_pid())
        return NULL;
    unsigned index = LOAD(nvtx_dom_used);
    while (index < 256) {
        if (!atomic_compare_exchange_weak(&nvtx_dom_used, &index, index + 1))
            continue;
        if (name && !INVALID_POINTER(name)) {
            size_t len = strnlen(name, sizeof nvtx_domains[index] - 1);
            memcpy(nvtx_domains[index], name, len);
            nvtx_domains[index][len] = '\0';
        } else {
            nvtx_domains[index][0] = '\0';
        }
        return (void *)(uintptr_t)(index + 1);
    }
    lost();
    return NULL;
}

static void nvtx3_domain_destroy(void *domain) {
    (void)domain;
}

static void *nvtx3_domain_register_string_a(void *domain, const char *str) {
    (void)domain;
    if (!str || INVALID_POINTER(str) || in_fork_child() || foreign_pid())
        return NULL;
    unsigned index = LOAD(nvtx_reg_used);
    while (index < 4096) {
        if (!atomic_compare_exchange_weak(&nvtx_reg_used, &index, index + 1))
            continue;
        size_t len = strnlen(str, sizeof nvtx_reg_strings[index] - 1);
        memcpy(nvtx_reg_strings[index], str, len);
        nvtx_reg_strings[index][len] = '\0';
        return (void *)(uintptr_t)(index + 1);
    }
    lost();
    return NULL;
}

static void nvtx3_domain_mark_ex(void *domain, const NvtxEventAttributes *attr) {
    char narrow[128];
    marker_in_domain(1, "nvtxDomainMarkEx", domain, nvtx_attr_text(attr, narrow), 0, NULL);
}

static uint64_t nvtx3_domain_range_start_ex(void *domain, const NvtxEventAttributes *attr) {
    char narrow[128];
    uint64_t key = atomic_fetch_add(&marker_id, 1) + 1;
    marker_in_domain(4, "nvtxDomainRangeStartEx", domain, nvtx_attr_text(attr, narrow), key, &key);
    return key;
}

static void nvtx3_domain_range_end(void *domain, uint64_t range) {
    marker_in_domain(7, "nvtxDomainRangeEnd", domain, NULL, range, NULL);
}

static int nvtx3_domain_range_push_ex(void *domain, const NvtxEventAttributes *attr) {
    char narrow[128];
    int rc = (int)depth;
    marker_in_domain(8, "nvtxDomainRangePushEx", domain, nvtx_attr_text(attr, narrow), 0, &rc);
    return rc;
}

static int nvtx3_domain_range_pop(void *domain) {
    int rc = depth ? (int)depth - 1 : -1;
    marker_in_domain(11, "nvtxDomainRangePop", domain, NULL, 0, &rc);
    return rc;
}

static void nvtx3_set_slot(NvtxFunctionTable table, unsigned int size, unsigned int slot,
                           NvtxFunctionPointer fn) {
    if (slot < size && table && table[slot])
        *table[slot] = fn;
}

int InitializeInjectionNvtx2(NvtxGetExportTableFunc get_export_table) {
    if (!get_export_table || INVALID_POINTER(get_export_table) || in_fork_child() || foreign_pid())
        return 0;
    const NvtxExportTableVersionInfo *ver =
        (const NvtxExportTableVersionInfo *)get_export_table(3);
    if (ver && ver->struct_size >= sizeof *ver && ver->set_injection_nvtx_version)
        ver->set_injection_nvtx_version(3);
    const NvtxExportTableCallbacks *cb = (const NvtxExportTableCallbacks *)get_export_table(1);
    if (!cb || cb->struct_size < sizeof *cb || !cb->get_module_function_table)
        return 0;
    NvtxFunctionTable table = NULL;
    unsigned int size = 0;
    if (cb->get_module_function_table(1, &table, &size) && table) {
        nvtx3_set_slot(table, size, 1, (NvtxFunctionPointer)nvtx3_mark_ex);
        nvtx3_set_slot(table, size, 2, (NvtxFunctionPointer)nvtx3_mark_a);
        nvtx3_set_slot(table, size, 4, (NvtxFunctionPointer)nvtx3_range_start_ex);
        nvtx3_set_slot(table, size, 5, (NvtxFunctionPointer)nvtx3_range_start_a);
        nvtx3_set_slot(table, size, 7, (NvtxFunctionPointer)nvtx3_range_end);
        nvtx3_set_slot(table, size, 8, (NvtxFunctionPointer)nvtx3_range_push_ex);
        nvtx3_set_slot(table, size, 9, (NvtxFunctionPointer)nvtx3_range_push_a);
        nvtx3_set_slot(table, size, 11, (NvtxFunctionPointer)nvtx3_range_pop);
    }
    table = NULL;
    size = 0;
    if (cb->get_module_function_table(5, &table, &size) && table) {
        nvtx3_set_slot(table, size, 1, (NvtxFunctionPointer)nvtx3_domain_mark_ex);
        nvtx3_set_slot(table, size, 2, (NvtxFunctionPointer)nvtx3_domain_range_start_ex);
        nvtx3_set_slot(table, size, 3, (NvtxFunctionPointer)nvtx3_domain_range_end);
        nvtx3_set_slot(table, size, 4, (NvtxFunctionPointer)nvtx3_domain_range_push_ex);
        nvtx3_set_slot(table, size, 5, (NvtxFunctionPointer)nvtx3_domain_range_pop);
        nvtx3_set_slot(table, size, 10, (NvtxFunctionPointer)nvtx3_domain_register_string_a);
        nvtx3_set_slot(table, size, 12, (NvtxFunctionPointer)nvtx3_domain_create_a);
        nvtx3_set_slot(table, size, 14, (NvtxFunctionPointer)nvtx3_domain_destroy);
    }
    return 1;
}
