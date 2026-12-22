typedef struct {
    _Atomic(void *) context;
    atomic_uint_fast64_t enabled, disabled;
} Scope;

static Scope scopes[64];
static atomic_bool scoped;
static atomic_uint_fast64_t domains[3];
#define EXTRA_BIT ACTIVITY_BIT(61)

static uint64_t scoped_mask(void *context, uint64_t mask) {
    if (!LOAD(scoped) || !context)
        return mask;
    for (size_t i = 0; i < 64; ++i) {
        Scope *slot = &scopes[(uid(context) + i) % 64];
        void *key = slot->context;
        if (!key)
            break;
        if (key == context)
            return (mask | slot->enabled) & ~slot->disabled;
    }
    return mask;
}

static void refresh(void);
static int set_context(void *context, uint32_t kind, bool on) {
    if (in_fork_child() || !context)
        return 1;
    if (kind >= 61 || !record_size(kind))
        return 21;
    for (size_t i = 0; i < 64; ++i) {
        Scope *slot = &scopes[(uid(context) + i) % 64];
        void *key = NULL;
        if (!atomic_compare_exchange_strong(&slot->context, &key, context) && key != context)
            continue;
        uint64_t bit = ACTIVITY_BIT(kind);
        atomic_fetch_and(on ? &slot->disabled : &slot->enabled, ~bit);
        atomic_fetch_or(on ? &slot->enabled : &slot->disabled, bit);
        scoped = true;
        refresh();
        return 0;
    }
    return 12;
}

int cuptiActivityEnableContext(void *context, uint32_t kind) {
    return set_context(context, kind, true);
}
int cuptiActivityDisableContext(void *context, uint32_t kind) {
    return set_context(context, kind, false);
}

static void report_callback(uint32_t domain, uint32_t id, const void *data) {
    ApiCallback callback = subscriber;
    if (callback && (LOAD(domains[domain - 3]) & ACTIVITY_BIT(id)) && can_call()) {
        callback(user, domain, id, data);
    }
}

static void reset_scopes(void) {
    for (size_t i = 0; i < 64; ++i) {
        scopes[i].enabled = scopes[i].disabled = 0;
        scopes[i].context = NULL;
    }
    scoped = false;
    for (size_t i = 0; i < 3; ++i)
        domains[i] = 0;
}
