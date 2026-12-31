// Exercise the probe's actual read and stop paths with a recording RM backend.
#define main probe_main
#define rupti_pm_exec record_exec
#include "../../benchmarks/probe/openrm_probe.c"
#undef main
#undef rupti_pm_exec
#include <assert.h>

static unsigned domains, stops, reads;
static const uint32_t *selected;

int record_exec(const rupti_rm *rm, const rupti_profile *bounds, rupti_batch *b) {
    (void)rm;
    (void)bounds;
    if (b->ops[0].op == 0) {
        assert(b->count == domains);
        for (unsigned i = 0; i < domains; ++i) {
            b->ops[i].value = (reads + 1) * (i + 1);
            assert(b->ops[i].op == 0 && b->ops[i].offset == selected[i]);
        }
        ++reads;
        return 0;
    }
    assert(stops < domains && b->count == 1);
    assert(b->ops[0].op == 1 && b->ops[0].value == 0 && b->ops[0].mask == UINT32_MAX);
    assert(b->ops[0].offset == selected[stops] - 0x78 + 0x9c);
    return ++stops == 1 ? -EIO : 0; // Later domains still need cleanup.
}

static void check(rupti_topology top, const uint32_t profile[9], unsigned expected) {
    rupti_rm rm = {0};
    uint32_t prev[4] = {0};
    selected = profile + 4;
    domains = expected;
    stops = reads = 0;
    assert(counters(&rm, selected, prev, pm_domain_count(&top), 1) == 0);
    assert(counters(&rm, selected, prev, domains, 0) == 0);
    assert(stop_programmed(&rm, profile, &top) == -EIO);
    assert(stops == expected && reads == 2);
    const uint32_t explicit_regs[] = {0x10, 0x20, 0x30, 0x40};
    selected = explicit_regs;
    domains = 4;
    assert(counters(&rm, selected, prev, 0, 1) == 0);
    assert(counters(&rm, selected, prev, 0, 0) == 0);
    assert(reads == 4);
}

int main(void) {
    const uint32_t sparse[] = {0x204a9c, 5, 0x204a9c, 0, 0x204a78, 0x205a78,
                               0x180478, 0x263078, 0x204abc};
    const uint32_t embedded[] = {0x18069c, 5, 0x18069c, 0, 0x180678, 0x181278,
                                 0x200278, 0x240078, 0x1806bc};
    check((rupti_topology){.architecture = 0x1b0, .implementation = 2}, sparse, 4);
    check((rupti_topology){.architecture = 0x1b0, .implementation = 0xb}, embedded, 2);
    return 0;
}
