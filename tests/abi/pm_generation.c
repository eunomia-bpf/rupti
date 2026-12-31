#define _GNU_SOURCE
#include "rupti.h"
#include <assert.h>
#include <errno.h>
#include <string.h>

_Static_assert(sizeof(rupti_full_snapshot) == 96, "full snapshot ABI");
_Static_assert(sizeof(rupti_counter_snapshot) == 32, "basic snapshot ABI");

#ifdef PM_RELOAD
#include <dlfcn.h>

int main(void) {
    rupti_counter_source src = {.profiler.fd = INT32_MAX, .subdevice = 1, .read_end = 4};
    uint64_t old_gen = 0;
    for (int load = 0; load < 2; ++load) {
        void *lib = dlopen("librupti.so", RTLD_NOW | RTLD_LOCAL);
        assert(lib);
        __typeof__(&rupti_pm_attach) attach = dlsym(lib, "rupti_pm_attach");
        __typeof__(&rupti_pm_peaks) peaks = dlsym(lib, "rupti_pm_peaks");
        __typeof__(&rupti_pm_auto_close_gen) close_gen = dlsym(lib, "rupti_pm_auto_close_gen");
        __typeof__(&rupti_pm_detach) detach = dlsym(lib, "rupti_pm_detach");
        assert(attach && peaks && close_gen && detach);
#ifdef __GLIBC__
        // Both instances see the same load count before their first publication.
        void *other = dlmopen(LM_ID_NEWLM, "librupti.so", RTLD_NOW | RTLD_LOCAL);
        assert(other);
        __typeof__(attach) attach_other = dlsym(other, "rupti_pm_attach");
        __typeof__(peaks) peaks_other = dlsym(other, "rupti_pm_peaks");
        __typeof__(close_gen) close_other = dlsym(other, "rupti_pm_auto_close_gen");
        __typeof__(detach) detach_other = dlsym(other, "rupti_pm_detach");
        assert(attach_other && peaks_other && close_other && detach_other);
#endif
        uint64_t current[3], check[3];
        assert(!attach(&src) && !peaks(0, current));
        assert(current[2] & (UINT64_C(1) << 32));
        if (load) {
            assert((current[2] >> 32) != (old_gen >> 32));
            assert(close_gen(0, old_gen) == -ENODEV);
            assert(!peaks(0, check) && !memcmp(current, check, sizeof check));
        }
#ifdef __GLIBC__
        uint64_t parallel[3];
        assert(!attach_other(&src) && !peaks_other(0, parallel));
        assert(parallel[2] & (UINT64_C(1) << 32));
        assert((parallel[2] >> 32) != (current[2] >> 32));
        assert(close_gen(0, parallel[2]) == -ENODEV);
        assert(close_other(0, current[2]) == -ENODEV);
        assert(!peaks(0, check) && !memcmp(current, check, sizeof check));
        assert(!peaks_other(0, check) && !memcmp(parallel, check, sizeof check));
        assert(!detach_other(0) && !dlclose(other));
#endif
        old_gen = current[2];
        assert(!detach(0) && !dlclose(lib));
        assert(!dlopen("librupti.so", RTLD_NOW | RTLD_NOLOAD));
    }
    return 0;
}
#else
int main(void) {
    rupti_counter_source src = {.profiler.fd = INT32_MAX, .subdevice = 1, .read_end = 4};
    uint64_t original[3], current[3], check[3], storage[4];
    rupti_full_snapshot packet = {.time = 99};
    size_t count = 17;
    int overflow = 23;
    uint64_t peak = 42;

    assert(rupti_pm_auto_open_peaks(0, NULL) == -EINVAL);
    assert(rupti_pm_auto_open_peaks(0, (uint64_t *)((char *)storage + 1)) == -EINVAL);
    assert(!rupti_pm_attach(&src));
    assert(!rupti_pm_peaks(0, original) && original[2]);
    assert(!rupti_pm_auto_open(0)); // Legacy open remains idempotent.
    const uint64_t sentinel[3] = {17, 23, 42};
    memcpy(check, sentinel, sizeof check);
    assert(rupti_pm_auto_open_peaks(0, check) == -EEXIST);
    assert(!memcmp(check, sentinel, sizeof check));
    assert(!rupti_pm_peaks(0, check) && !memcmp(check, original, sizeof check));
    assert(!rupti_pm_detach(0));
    assert(!rupti_pm_attach(&src));
    assert(!rupti_pm_peaks(0, current) && current[2] && current[2] != original[2]);

    typedef int (*drain_fn)(uint32_t, uint64_t, rupti_full_snapshot *, size_t, size_t *, int *, uint64_t *);
    const drain_fn drains[] = {rupti_pm_stream_drain_gen, rupti_pm_stream_drain_status_gen};
    for (int stale = 0; stale <= 1; ++stale) {
        uint64_t gen = stale ? original[2] : 0;
        int expected = stale ? -ENODEV : -EINVAL;
        assert(rupti_pm_auto_close_gen(0, gen) == expected);
        assert(rupti_pm_stream_start_gen(0, 100000, gen, 0) == expected);
        assert(rupti_pm_stream_stop_gen(0, gen) == expected);
        for (size_t i = 0; i < sizeof drains / sizeof *drains; ++i)
            assert(drains[i](0, gen, &packet, 1, &count, &overflow, &peak) == expected);
    }
    for (size_t i = 0; i < sizeof drains / sizeof *drains; ++i) {
        drain_fn drain = drains[i];
        assert(drain(0, original[2], NULL, 1, &count, &overflow, NULL) == -EINVAL);
        assert(drain(0, original[2], &packet, 1, NULL, &overflow, NULL) == -EINVAL);
        assert(drain(0, original[2], &packet, 1, &count, NULL, NULL) == -EINVAL);
        assert(drain(0, original[2], NULL, 0, &count, &overflow, NULL) == -ENODEV);
        assert(drain(0, original[2], &packet, 1, &count, &overflow,
                     (uint64_t *)((char *)storage + 1)) == -EINVAL);
    }
    assert(packet.time == 99 && count == 17 && overflow == 23 && peak == 42);
    assert(!rupti_pm_peaks(0, check) && !memcmp(check, current, sizeof check));
    assert(!rupti_pm_auto_close_gen(0, current[2])); // Borrowed, still attached.
    assert(!rupti_pm_detach(0));
    assert(rupti_pm_auto_close_gen(0, current[2]) == -ENODEV);
    return 0;
}
#endif
