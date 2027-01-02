#include "cupti_test.h"
#include "profiler_params.h"
#include <fcntl.h>
#include <stdatomic.h>
#include <pthread.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

enum { REFRESH_GPU = 9, FULL_IMAGE_GPU = 10, BACKLOG_GPU = 11, DISCRETE_GPU = 12, UNIFIED_GPU = 13,
       RETRY_GPU = 14, STOPPED_BACKLOG_GPU = 15, BACKLOG = 17 * 256 };

enum operation { NO_RACE, START_RACE, DRAIN_RACE, STOP_RACE, CLOSE_RACE, OPEN_RACE };
struct refresh_control {
    enum operation race;
    int track_fds, fds[2];
    unsigned atomic_opens, gen_closes, gen_drain_attempts, rejected, unchecked_stops;
    uint32_t required_mask;
    int supported;
    int gen_owned, zero_generation, overflow_only, drain_error, restart_after_drain;
    unsigned batch_snapshots, blocked_restarts;
    int error_after_batch, overflow_after_batch, confirm_empty, stopped, fail_after_stop;
    atomic_uint poll_snapshots;
    atomic_int snapshot_busy, snapshot_error;
    unsigned reset_tick, extra_ticks;
    int missing_on_query, probe_zero;
    unsigned queries, starts, drains, stops, closes, snapshots;
    int start_error, close_error, close_busy, close_removed, after_close, keep_on_error, empty, after_drain, replace_on_drain;
    int error, fail_second_read, stop_busy, stop_error, after_stop, replace_on_stop;
    uint64_t generation, dram, lts;
};

#ifdef PM_LATE_PEAKS
unsigned peak_queries;
int late_error;

int rupti_pm_peaks(uint32_t ordinal, uint64_t out[3]) {
    out[2] = 1;
    if (ordinal == REFRESH_GPU) {
        out[2] = late_error ? 1 : 0;
        return late_error;
    }
    assert(ordinal == DISCRETE_GPU);
    ++peak_queries;
    out[0] = 1800000;
    out[1] = 800000;
    return 0;
}
#elif defined(PM_PROVIDER)
// GPUs 0 and 1 have borrowed collectors. Higher ordinals require automatic setup.
static atomic_uint ticks[16];
static atomic_int opened[16];
static atomic_uint peak_reads;
static unsigned backlog_reads, full_reads, sm_reads;
int retry_busy, busy_after_stop;
struct refresh_control pm_refresh;
static unsigned borrowed_reads;
static uint64_t borrowed_dram, borrowed_lts;

unsigned pm_replace_borrowed(uint64_t dram, uint64_t lts) {
    unsigned reads = borrowed_reads;
    borrowed_reads = 0;
    borrowed_dram = dram;
    borrowed_lts = lts;
    return reads;
}

int rupti_pm_peaks(uint32_t ordinal, uint64_t out[3]) {
    if (!ordinal && pm_refresh.probe_zero)
        ordinal = REFRESH_GPU;
    out[2] = 1;
    if (ordinal == 0) {
        ++borrowed_reads;
        if (!borrowed_lts)
            return -ENODEV;
        out[0] = borrowed_dram;
        out[1] = borrowed_lts;
        return 0;
    }
    if ((ordinal == RETRY_GPU || ordinal == STOPPED_BACKLOG_GPU) && retry_busy) {
        assert(ticks[ordinal] == (ordinal == RETRY_GPU ? 300 : 2));
        --retry_busy;
        return -EBUSY;
    }
    if (ordinal == REFRESH_GPU) {
        ++pm_refresh.queries;
        if (!opened[ordinal])
            return -ENODEV;
        if (pm_refresh.missing_on_query)
            opened[ordinal] = 0;
        if (pm_refresh.error)
            return pm_refresh.error;
        out[0] = pm_refresh.dram ? pm_refresh.dram : 1000000;
        out[1] = pm_refresh.lts ? pm_refresh.lts : (ticks[ordinal] > 2 ? 2000000 : 300000);
        out[2] = pm_refresh.generation;
        return 0;
    }
    if (ordinal == STOPPED_BACKLOG_GPU) {
        assert(opened[ordinal]);
        out[0] = 1000000;
        out[1] = ticks[ordinal] > 2 + 16 * 256 ? 2000000 : 300000;
        return 0;
    }
    if (ordinal == DISCRETE_GPU || ordinal == UNIFIED_GPU || ordinal == RETRY_GPU) {
        assert(opened[ordinal]);
        out[0] = ordinal == DISCRETE_GPU ? 1800000 : 0;
        out[1] = 800000;
        return 0;
    }
    if (ordinal == FULL_IMAGE_GPU || ordinal == BACKLOG_GPU) {
        assert(opened[ordinal]);
        if (ordinal == FULL_IMAGE_GPU && ++full_reads == 2)
            return -EBUSY;
        if (ordinal == BACKLOG_GPU) {
            // Enable, Start, Stop, 16 rounds, refresh, then the final batch and empty read.
            unsigned read = backlog_reads++;
            unsigned expected = read < 3 ? 0 : read < 19 ? (read - 3) * 256 :
                                read < 21 ? 16 * 256 : BACKLOG;
            assert(read < 24 && ticks[ordinal] == expected);
        }
        unsigned low_limit = ordinal == FULL_IMAGE_GPU ? 2 : 16 * 256;
        out[0] = 1000000;
        // Before stream start the provider may still report an older LTS peak.
        out[1] = (ordinal == FULL_IMAGE_GPU && !ticks[ordinal]) || ticks[ordinal] > low_limit
                     ? 2000000 : 300000;
        return 0;
    }
    if (ordinal >= 5 && ordinal <= 8) {
        assert(opened[ordinal]);
        if (ordinal == 6) {
            // Enable, Start, Stop, pre-drain check, empty tail confirmation and Disable.
            assert(ticks[ordinal] == (sm_reads + 4) / 6);
            ++sm_reads;
        }
        return 0;
    }
    if (ordinal != 4)
        return -ENODEV;
    assert(opened[ordinal]);
    // The third decode contends with a higher clock observation.
    unsigned batch = atomic_fetch_add(&peak_reads, 1);
    if (batch == 8)
        return -EBUSY;
    out[0] = 1000000;
    out[1] = batch < 6 ? 300000 : batch == 6 ? 1000000 : 2000000;
    return 0;
}
int rupti_pm_auto_open(uint32_t ordinal) {
    if (!ordinal && pm_refresh.probe_zero)
        ordinal = REFRESH_GPU;
    assert(ordinal >= 2 && ordinal < 16);
    if (ordinal == 2)
        return -EACCES;
    if (ordinal == 3)
        return -ENOTSUP;
    assert(!atomic_exchange(&opened[ordinal], 1));
    if (ordinal == REFRESH_GPU)
        pm_refresh.generation = 1;
    return 0;
}
int rupti_pm_auto_close(uint32_t ordinal) {
    if (!ordinal && pm_refresh.probe_zero)
        ordinal = REFRESH_GPU;
    if (ordinal == REFRESH_GPU) {
        ++pm_refresh.closes;
        if (pm_refresh.close_error)
            return pm_refresh.close_error;
        if (pm_refresh.close_busy) {
            pm_refresh.close_busy = 0;
            return -EBUSY;
        }
        if (pm_refresh.close_removed) {
            pm_refresh.close_removed = 0;
            pm_refresh.error = pm_refresh.after_close;
            if (!pm_refresh.keep_on_error)
                opened[ordinal] = 0;
            return -ENODEV;
        }
    }
    assert(ordinal && atomic_exchange(&opened[ordinal], 0));
    if (ordinal == REFRESH_GPU)
        pm_refresh.gen_owned = 0;
    if (ordinal == REFRESH_GPU && pm_refresh.track_fds) {
        assert(pm_refresh.stopped);
        assert(!close(pm_refresh.fds[0]) && !close(pm_refresh.fds[1]));
    }
    return 0;
}
int rupti_pm_snapshot_full(uint32_t ordinal, Q (*now)(void), rupti_full_snapshot *out) {
    if (!ordinal && pm_refresh.probe_zero)
        ordinal = REFRESH_GPU;
    if (ordinal == REFRESH_GPU) {
        ++pm_refresh.snapshots;
        if (!opened[ordinal])
            return -ENODEV;
        if (pm_refresh.generation == 2)
            return 0; // A new Enable can borrow the externally installed collector.
        assert(pm_refresh.keep_on_error);
        return -ENOTSUP; // A live streaming collector rejects snapshots.
    }
    if (ordinal >= 2) {
        assert(!opened[ordinal]); // Never read domain clocks after auto-open.
        return -ENODEV;
    }
    if (!ordinal && pm_refresh.snapshot_error)
        return pm_refresh.snapshot_error;
    if (!ordinal && pm_refresh.snapshot_busy) {
        // A replacement keeps the same clock and warp peak but starts counters at zero.
        pm_refresh.reset_tick = ticks[0] + pm_refresh.extra_ticks + 1;
        --pm_refresh.snapshot_busy;
        return -EBUSY;
    }
    assert(now());
    static const U increments[20] = {10, 5, 80, 90, 20, 15, 100, 50, 60, 40,
                                     50, 11, 12, 13, 14, 15, 16, 17, 18, 19};
    U tick = ++ticks[ordinal], base = 4;
    if (!ordinal) {
        ++pm_refresh.poll_snapshots;
        tick += pm_refresh.extra_ticks;
        if (pm_refresh.reset_tick)
            base = pm_refresh.reset_tick;
    }
    out->time = (Q)tick * 100000 + ordinal;
    out->peak_warps = 20;
    for (U i = 0; i < 20; ++i)
        out->words[i] = (tick - base) * increments[i] * (ordinal + 1);
    return 0;
}

// GPU 4 exercises autonomous hardware PMA DMA streaming: 256-snapshot batch
// drain verification + hardware overflow latching across stop_pm() -> decode().
static atomic_uint dma_pending;
static atomic_uint dma_seq;
static atomic_uint dma_drain_calls;
static atomic_int dma_overflow_on_stop;
static atomic_int dma_started;

static int start_packets(uint32_t ordinal, uint64_t interval_ns) {
    assert(ordinal >= 2); // Borrowed collectors use the polling worker.
    if (ordinal >= REFRESH_GPU && ordinal <= STOPPED_BACKLOG_GPU) {
        assert(opened[ordinal] && interval_ns == 100000);
        if (ordinal == REFRESH_GPU) {
            if (pm_refresh.confirm_empty)
                return -EBUSY;
            ++pm_refresh.starts;
            pm_refresh.stopped = pm_refresh.confirm_empty = 0;
            if (pm_refresh.start_error)
                return pm_refresh.start_error;
        }
        if (ordinal == FULL_IMAGE_GPU)
            assert(full_reads == 3); // The busy attempt must not start DMA.
        ticks[ordinal] = 0;
        return 0;
    }
    if (ordinal == 5 || ordinal == 6) {
        assert(opened[ordinal]);
        assert(interval_ns == 100000000);
        ++ticks[ordinal];
        return ordinal == 5 ? -ENOTSUP : 0;
    }
    if (ordinal != 4)
        return -ENOTSUP;
    assert(interval_ns == 100000);
    atomic_store(&dma_started, 1);
    atomic_store(&dma_seq, 0);
    atomic_store(&dma_drain_calls, 0);
    // Queue 300 snapshots so a 256-sample batch drains them in 2 calls (256 + 44)!
    atomic_store(&dma_pending, 300);
    atomic_store(&dma_overflow_on_stop, 0);
    return 0;
}

int rupti_pm_stream_start(uint32_t ordinal, uint64_t interval_ns) {
    if (ordinal == REFRESH_GPU && pm_refresh.gen_owned)
        return -EBUSY;
    return start_packets(ordinal, interval_ns);
}

static int stop_packets(uint32_t ordinal) {
    if (ordinal == REFRESH_GPU) {
        ++pm_refresh.stops;
        if (!opened[ordinal])
            return -ENODEV;
        if (pm_refresh.stop_busy) {
            pm_refresh.stop_busy = 0;
            return -EBUSY;
        }
        if (pm_refresh.stop_error) {
            if (pm_refresh.stop_error == -ENODEV && !pm_refresh.keep_on_error)
                opened[ordinal] = 0;
            return pm_refresh.stop_error;
        }
        if (pm_refresh.replace_on_stop)
            ++pm_refresh.generation;
        if (pm_refresh.after_stop)
            pm_refresh.error = pm_refresh.after_stop;
        pm_refresh.after_stop = 0;
        pm_refresh.stopped = 1;
        // Simulate a mux restore failure after the trigger has been disarmed.
        if (pm_refresh.fail_after_stop)
            return -EBUSY;
        return 0;
    }
    if (ordinal == FULL_IMAGE_GPU || ordinal == BACKLOG_GPU) {
        assert(opened[ordinal]);
        assert(ticks[ordinal] == (ordinal == FULL_IMAGE_GPU ? 3 : 0));
        return 0;
    }
    if (ordinal == STOPPED_BACKLOG_GPU && busy_after_stop) {
        retry_busy = 1;
        busy_after_stop = 0;
    }
    if (ordinal == 6 || ordinal == DISCRETE_GPU || ordinal == UNIFIED_GPU || ordinal == RETRY_GPU ||
        ordinal == STOPPED_BACKLOG_GPU) {
        assert(opened[ordinal]);
        return 0;
    }
    if (ordinal != 4)
        return -ENOTSUP;
    // Two initial drains and two updates. The busy retry skips the drain.
    assert(atomic_load(&dma_drain_calls) == 4);
    assert(atomic_load(&peak_reads) == 11);
    atomic_store(&dma_started, 0);
    // Trigger a hardware PMA overflow right as stop_pm() drains!
    atomic_store(&dma_overflow_on_stop, 1);
    return 0;
}

int rupti_pm_stream_stop(uint32_t ordinal) {
    if (ordinal == REFRESH_GPU)
        ++pm_refresh.unchecked_stops;
    if (ordinal == REFRESH_GPU && pm_refresh.gen_owned)
        return -EBUSY;
    return stop_packets(ordinal);
}

static int drain_packets(uint32_t ordinal, rupti_full_snapshot *out, size_t max_out,
                          size_t *count_out, int *overflow_out) {
    if (ordinal == DISCRETE_GPU || ordinal == UNIFIED_GPU) {
        assert(opened[ordinal] && max_out >= 2);
        *overflow_out = 0;
        *count_out = ticks[ordinal]++ ? 0 : 2;
        if (*count_out) {
            out[0] = (rupti_full_snapshot){.time = 100000};
            out[1] = (rupti_full_snapshot){.time = 200000, .words = {[2] = 40, [3] = 90}};
        }
        return 0;
    }
    if (ordinal == FULL_IMAGE_GPU || ordinal == BACKLOG_GPU || ordinal == RETRY_GPU ||
        ordinal == STOPPED_BACKLOG_GPU || ordinal == REFRESH_GPU) {
        assert(opened[ordinal] && max_out > 0 && max_out <= 256);
        if (ordinal == RETRY_GPU && ticks[ordinal] == 256)
            assert(max_out == 44); // 255 unread intervals and one priming snapshot.
        unsigned limit = ordinal == BACKLOG_GPU ? BACKLOG : (ticks[ordinal] ? 3 : 2);
        if (ordinal == REFRESH_GPU) {
            ++pm_refresh.drains;
            if (pm_refresh.replace_on_drain)
                ++pm_refresh.generation;
            if (pm_refresh.overflow_only) {
                *count_out = 0;
                *overflow_out = 1;
                return 0;
            }
            if (pm_refresh.empty || pm_refresh.confirm_empty)
                limit = 0;
            if (pm_refresh.batch_snapshots)
                limit = pm_refresh.batch_snapshots;
            if (pm_refresh.drains == 1) {
                pm_refresh.drain_error = pm_refresh.error_after_batch;
                pm_refresh.overflow_only = pm_refresh.overflow_after_batch;
            }
            if (pm_refresh.fail_second_read) {
                if (pm_refresh.drains == 2)
                    return -EBUSY;
                limit = 256;
            }
        }
        if ((ordinal == RETRY_GPU && ticks[ordinal] == 256) || (ordinal == STOPPED_BACKLOG_GPU && !ticks[ordinal]))
            retry_busy = 1;
        if (ordinal == RETRY_GPU)
            limit = ticks[ordinal] < 300 ? 300 : 301;
        if (ordinal == STOPPED_BACKLOG_GPU)
            limit = ticks[ordinal] ? 2 + BACKLOG : 2;
        size_t n = 0;
        while (n < max_out && ticks[ordinal] < limit) {
            unsigned seq = ++ticks[ordinal];
            out[n++] = (rupti_full_snapshot){
                .time = (Q)seq * 100000,
                .words = {[0] = seq * 10, [2] = seq * 15, [3] = seq * 50}
            };
        }
        if (ordinal == REFRESH_GPU) {
            // The default stopped script ends after its first short batch.
            pm_refresh.confirm_empty = pm_refresh.stopped && n && n < max_out && !pm_refresh.batch_snapshots;
            if (pm_refresh.after_drain && !pm_refresh.confirm_empty) {
                pm_refresh.error = pm_refresh.after_drain;
                pm_refresh.after_drain = 0;
            }
        }
        *count_out = n;
        *overflow_out = 0;
        return 0;
    }
    if (ordinal == 6) {
        assert(opened[ordinal]);
        *count_out = 0;
        *overflow_out = 0;
        return 0;
    }
    if (ordinal != 4)
        return -ENOTSUP;
    // Verify drain batch size was increased to 256 (not 8)!
    assert(max_out == 256);
    unsigned call = atomic_fetch_add(&dma_drain_calls, 1);
    if (call == 2)
        atomic_store(&dma_pending, 1);
    if (call == 3)
        atomic_store(&dma_pending, 2); // Re-prime after overflow, then publish one interval.
    if (atomic_exchange(&dma_overflow_on_stop, 0)) {
        *count_out = 0;
        *overflow_out = 1;
        return 0;
    }
    *overflow_out = call == 3;
    static const U inc[20] = {10, 5, 80, 90, 20, 15, 100, 50, 60, 40,
                              50, 11, 12, 13, 14, 15, 16, 17, 18, 19};
    size_t n = 0;
    while (n < max_out) {
        U rem = atomic_load(&dma_pending);
        if (!rem)
            break;
        if (!atomic_compare_exchange_weak(&dma_pending, &rem, rem - 1))
            continue;
        U seq = atomic_fetch_add(&dma_seq, 1) + 1;
        out[n].time = (Q)seq * 100000;
        out[n].peak_warps = 20;
        // Simulate 2 PMA_TAG_SM0 partitions aggregated into words[4] (Issue #72).
        out[n].reserved = 2;
        for (U w = 0; w < 20; ++w)
            out[n].words[w] = seq * inc[w];
        ++n;
    }
    *count_out = n;
    return 0;
}

int rupti_pm_stream_drain(uint32_t ordinal, rupti_full_snapshot *out, size_t max_out,
                          size_t *count_out, int *overflow_out) {
    if (ordinal == REFRESH_GPU && pm_refresh.gen_owned)
        return -EBUSY;
    return drain_packets(ordinal, out, max_out, count_out, overflow_out);
}

#ifdef PM_GENERATION
int rupti_pm_supported_counters(uint32_t ordinal, uint64_t generation) {
    if (ordinal != REFRESH_GPU || !pm_refresh.supported)
        return 0xfffff;
    assert(generation == pm_refresh.generation);
    return pm_refresh.supported;
}

int pm_refresh_opened(void) {
    return opened[REFRESH_GPU];
}

int rupti_pm_auto_open_peaks(uint32_t ordinal, uint64_t out[3]) {
    assert(ordinal == REFRESH_GPU);
    if (pm_refresh.race == OPEN_RACE) {
        assert(!atomic_exchange(&opened[ordinal], 1));
        pm_refresh.generation = 2;
        return -EEXIST;
    }
    int rc = rupti_pm_auto_open(ordinal);
    if (!rc) {
        if (pm_refresh.track_fds)
            assert(!pipe(pm_refresh.fds));
        ++pm_refresh.atomic_opens;
        out[0] = pm_refresh.dram = 4200000;
        out[1] = 0;
        out[2] = pm_refresh.generation = pm_refresh.zero_generation ? 0 : UINT64_C(0x123456789);
    }
    return rc;
}

// Replace after the last possible client-side check, at backend entry.
static int check_generation(uint32_t ordinal, uint64_t expected, enum operation op) {
    assert(ordinal == REFRESH_GPU && expected == UINT64_C(0x123456789));
    if (pm_refresh.race == op) {
        pm_refresh.generation = 2;
        pm_refresh.error = 0; // The replacement publishes readable peaks.
    }
    if (!opened[ordinal] || pm_refresh.generation != expected) {
        ++pm_refresh.rejected;
        return -ENODEV;
    }
    return 0;
}

int rupti_pm_auto_close_gen(uint32_t ordinal, uint64_t expected) {
    ++pm_refresh.gen_closes;
    int rc = check_generation(ordinal, expected, CLOSE_RACE);
    // Auto-close stops a live stream under the same generation check.
    if (!rc && pm_refresh.gen_owned && !pm_refresh.stopped)
        rc = stop_packets(ordinal);
    return rc ? rc : rupti_pm_auto_close(ordinal);
}

int rupti_pm_stream_start_gen(uint32_t ordinal, uint64_t interval, uint64_t expected,
                              uint32_t required_mask) {
    pm_refresh.required_mask = required_mask;
    int rc = check_generation(ordinal, expected, START_RACE);
    if (!rc)
        rc = start_packets(ordinal, interval);
    if (!rc)
        pm_refresh.gen_owned = 1;
    return rc;
}

#ifndef PM_NO_STOP_GEN
int rupti_pm_stream_stop_gen(uint32_t ordinal, uint64_t expected) {
    int rc = check_generation(ordinal, expected, STOP_RACE);
    return rc ? rc : stop_packets(ordinal);
}
#endif

int rupti_pm_stream_drain_gen(uint32_t ordinal, uint64_t expected, rupti_full_snapshot *out,
                              size_t limit, size_t *count, int *overflow, uint64_t *lts_peak_out) {
    ++pm_refresh.gen_drain_attempts;
    int rc = check_generation(ordinal, expected, DRAIN_RACE);
    if (rc || pm_refresh.drain_error)
        return rc ? rc : pm_refresh.drain_error;
    rc = drain_packets(ordinal, out, limit, count, overflow);
    if (!rc && lts_peak_out)
        *lts_peak_out = pm_refresh.lts ? pm_refresh.lts : (ticks[ordinal] > 2 ? 2000000 : 300000);
    if (!rc && pm_refresh.restart_after_drain) {
        // Race a same-generation Start after each stopped read releases the lock.
        assert(pm_refresh.stopped && !*overflow && *count < limit);
        assert(rupti_pm_stream_start(ordinal, 100000) == -EBUSY && ticks[ordinal] == 2);
        ++pm_refresh.blocked_restarts;
        if (!*count)
            pm_refresh.lts = 2000000; // A later observation cannot change the saved peak.
    }
    return rc;
}
#ifdef PM_STATUS
static int terminal_batch = -1;

const unsigned *pm_terminal_batch(unsigned snapshots, int fail_stop) {
    pm_refresh = (struct refresh_control){.batch_snapshots = snapshots, .empty = !snapshots,
                                          .fail_after_stop = fail_stop};
    terminal_batch = snapshots;
    return &pm_refresh.gen_drain_attempts;
}

int rupti_pm_stream_drain_status_gen(uint32_t ordinal, uint64_t expected, rupti_full_snapshot *out,
                                     size_t limit, size_t *count, int *status, uint64_t *lts_peak_out) {
    int rc = rupti_pm_stream_drain_gen(ordinal, expected, out, limit, count, status, lts_peak_out);
    if (terminal_batch >= 0) {
        assert(!rc && pm_refresh.gen_drain_attempts == pm_refresh.starts);
        assert(limit == 256 && *count == (unsigned)terminal_batch);
        // The collector has stopped, even if CUPTI never saw Stop succeed.
        pm_refresh.stopped = 1;
        pm_refresh.stop_error = -EIO; // A stale Stop must stay local.
        *status = 2;
    }
    if (!rc && *status && pm_refresh.stopped && pm_refresh.overflow_only == 2)
        *status = 2;
    return rc;
}
#endif
#endif

int cuDeviceGetAttribute(int *out, int attr, int device) {
    if (attr != 13 || device == 7)
        return 1;
    *out = device == 8 ? 0 : device == 9 ? -1 : 2000000;
    return 0;
}

int pm_state(U device, U starts) {
    assert(ticks[device] == starts);
    return opened[device];
}
#else
#include <sys/mman.h>
#include <sys/syscall.h>

// Fail exactly one mapping of the requested size.
static size_t fail_mapping;
static int track_start;
static unsigned mapped, unmapped;
static unsigned mapping_bit(size_t len) {
    if (len == 65536 * (sizeof(CounterSample) + sizeof(uint64_t)))
        return 4;
    if (len == 4 * (sizeof(CounterSample) + sizeof(uint64_t)))
        return 1;
    return len == 256 * sizeof(rupti_full_snapshot) ? 2 : 0;
}
void *mmap(void *addr, size_t len, int prot, int flags, int fd, off_t off) {
    if (fail_mapping && len == fail_mapping) {
        fail_mapping = 0;
        errno = ENOMEM;
        return MAP_FAILED;
    }
    void *result = (void *)syscall(SYS_mmap, addr, len, prot, flags, fd, off);
    if (track_start && result != MAP_FAILED)
        mapped |= mapping_bit(len);
    return result;
}

int munmap(void *addr, size_t len) {
    int rc = syscall(SYS_munmap, addr, len);
    if (track_start && !rc)
        unmapped |= mapping_bit(len);
    return rc;
}

#ifdef PM_CROSS_PROFILE
#include <stdio.h>

static int (*entry(void *lib, const char *name))(void *) {
    int (*fn)(void *) = dlsym(lib, name);
    assert(fn);
    return fn;
}

static int address_mapped(uintptr_t addr) {
    FILE *maps = fopen("/proc/self/maps", "r");
    assert(maps);
    char line[512];
    unsigned long lo, hi;
    int found = 0;
    while (fgets(line, sizeof line, maps))
        if (sscanf(line, "%lx-%lx", &lo, &hi) == 2 && lo <= addr && addr < hi) {
            found = 1;
            break;
        }
    assert(!fclose(maps));
    return found;
}

enum unload_case { DMA, PENDING_CLOSE, POLL_JOINED, POLL_LIVE };

static void check_poll_unload(void *lib, uintptr_t addr, struct refresh_control *state, int live) {
    PmSamplingEnable enable = {sizeof enable, NULL, 0, NULL};
    assert(!entry(lib, "cuptiPmSamplingEnable")(&enable));
    void *obj = enable.pPmSamplingObject;
    MetricPlan plan = {0x52555032, 1};
    PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                               4 * sizeof(CounterSample), 2000000, 1, 0};
    assert(!entry(lib, "cuptiPmSamplingSetConfig")(&set));
    PmSamplingStart start = {sizeof start, NULL, obj};
    track_start = 1;
    assert(!entry(lib, "cuptiPmSamplingStart")(&start));
    assert(mapped == 1 && !unmapped);
    if (!live) {
        PmSamplingStop stop = {sizeof stop, NULL, obj};
        PmSamplingDisable disable = {sizeof disable, NULL, obj};
        assert(!entry(lib, "cuptiPmSamplingStop")(&stop));
        assert(!entry(lib, "cuptiPmSamplingDisable")(&disable));
        assert(!dlclose(lib) && !address_mapped(addr) && unmapped == 1);
        return;
    }
    assert(!dlclose(lib) && address_mapped(addr) && !unmapped);
    // Observe work after dlclose, independent of the synchronous Start snapshot.
    unsigned before = state->poll_snapshots;
    for (unsigned i = 0; i < 2000 && state->poll_snapshots == before; ++i)
        usleep(1000);
    assert(state->poll_snapshots > before && address_mapped(addr));
    exit(0); // Run the ELF finalizers with the worker still pinned.
}

// Start in a fresh process before the fallback provider is pinned by the other tests.
static void check_unload(const char *program, const char *profile, enum unload_case scenario, int error) {
    assert(!fflush(NULL));
    pid_t pid = fork();
    assert(pid >= 0);
    if (pid) {
        int status;
        assert(waitpid(pid, &status, 0) == pid && WIFEXITED(status) && !WEXITSTATUS(status));
        return;
    }
    const char *slash = strrchr(program, '/');
    assert(slash);
    char path[strlen(program) + sizeof "/generation/librupti.so"];
    snprintf(path, sizeof path, "%.*s/generation/librupti.so", (int)(slash - program), program);
    void *provider = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    assert(provider);
    struct refresh_control *state = dlsym(provider, "pm_refresh");
    int (*opened)(void) = dlsym(provider, "pm_refresh_opened");
    assert(state && opened && !opened());
    for (int reload = 0; reload < 2; ++reload) {
        void *lib = dlopen(profile, RTLD_NOW | RTLD_LOCAL);
        assert(lib);
        int (*initialize)(void *) = entry(lib, "cuptiProfilerInitialize");
        uintptr_t addr = (uintptr_t)initialize;
        assert(address_mapped(addr));
        ProfilerInitialize init = {sizeof init, NULL};
        assert(!initialize(&init));
        if (scenario == PENDING_CLOSE) {
            MetricPlan probe = {0};
            PmSamplingGetCounterAvailability avail = {sizeof avail, NULL, REFRESH_GPU,
                                                      sizeof probe, (uint8_t *)&probe};
            state->close_busy = 1;
            assert(entry(lib, "cuptiPmSamplingGetCounterAvailability")(&avail) == 13 && probe.mask);
            assert(opened() && state->closes == 1 && !state->close_busy);
            state->close_busy = 1;
            assert(!dlclose(lib) && !address_mapped(addr));
            assert(!opened() && !state->close_busy && state->closes == 3 && state->gen_closes == 3);
            break;
        }
        if (scenario == POLL_JOINED || scenario == POLL_LIVE) {
            check_poll_unload(lib, addr, state, scenario == POLL_LIVE);
            break;
        }
        PmSamplingEnable enable = {sizeof enable, NULL, REFRESH_GPU, NULL};
        assert(!entry(lib, "cuptiPmSamplingEnable")(&enable));
        void *obj = enable.pPmSamplingObject;
        assert(obj && opened() && state->atomic_opens == 1u + reload);
        if (reload) {
            PmSamplingDisable disable = {sizeof disable, NULL, obj};
            assert(!entry(lib, "cuptiPmSamplingDisable")(&disable));
            assert(!dlclose(lib) && !address_mapped(addr) && !opened());
            break;
        }
        MetricPlan plan = {0x52555032, 1u << 3};
        PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                                   4 * sizeof(CounterSample), 100000, 1, 0};
        assert(!entry(lib, "cuptiPmSamplingSetConfig")(&set));
        PmSamplingStart start = {sizeof start, NULL, obj};
        track_start = 1;
        assert(!entry(lib, "cuptiPmSamplingStart")(&start));
        assert(mapped == 3 && !unmapped);
        state->stop_busy = state->close_busy = !error;
        state->stop_error = error;
        assert(!dlclose(lib));
        track_start = 0;
        assert(!address_mapped(addr) && unmapped == 3);
        if (error) {
            assert(state->stops == (error == -EAGAIN ? 8u : 1u));
            assert(!state->closes && opened());
            break;
        }
        assert(state->stops == 2 && state->closes == 2 && state->gen_closes == 2);
        assert(!state->stop_busy && !state->close_busy && !opened());
    }
    _exit(0);
}

int main(int argc, char **argv) {
    assert(argc == 2 || argc == 3);
    if (argc == 3) {
        for (int i = 1; i <= 2; ++i) {
            check_unload(argv[0], argv[i], DMA, 0);
            check_unload(argv[0], argv[i], DMA, -EIO);
            check_unload(argv[0], argv[i], DMA, -EAGAIN);
            check_unload(argv[0], argv[i], PENDING_CLOSE, 0);
            check_unload(argv[0], argv[i], POLL_JOINED, 0);
            check_unload(argv[0], argv[i], POLL_LIVE, 0);
            printf("PM unload/reload, retry bound, pending close and polling lifetime passed for %s\n", argv[i]);
        }
    }
    void *first = NULL;
    struct { ImageHeader header; CounterSample samples[2]; } images[2] = {0};
    // Use the same device, plan and first serial in each library.
    for (unsigned i = 0; i < 2; ++i) {
        void *lib = dlopen(argv[argc == 2 ? 1 : i + 1], RTLD_NOW | RTLD_LOCAL);
        assert(lib && lib != first);
        ProfilerInitialize init = {sizeof init, NULL};
        assert(!entry(lib, "cuptiProfilerInitialize")(&init));
        PmSamplingEnable enable = {sizeof enable, NULL, DISCRETE_GPU, NULL};
        assert(!entry(lib, "cuptiPmSamplingEnable")(&enable));
        void *obj = enable.pPmSamplingObject;
        MetricPlan plan = {0x52555032, 1u << 3};
        PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                                   4096, 100000, 1, 0};
        assert(!entry(lib, "cuptiPmSamplingSetConfig")(&set));
        PmSamplingStart start = {sizeof start, NULL, obj};
        assert(!entry(lib, "cuptiPmSamplingStart")(&start));
        int (*decode)(void *) = entry(lib, "cuptiPmSamplingDecodeData");
        PmSamplingDecodeData params = {sizeof params, NULL, obj, (uint8_t *)&images[0],
                                       sizeof images[0], 0, 0};
        if (i) {
            uint8_t saved[sizeof images[0]];
            memcpy(saved, &images[0], sizeof saved);
            assert(decode(&params) == 1);
            assert(images[0].header.count == 1 && !memcmp(saved, &images[0], sizeof saved));
        }
        params.pCounterDataImage = (uint8_t *)&images[i];
        PmSamplingCounterDataImageInitialize image = {sizeof image, NULL, obj, sizeof images[i],
                                                       params.pCounterDataImage};
        assert(!entry(lib, "cuptiPmSamplingCounterDataImageInitialize")(&image));
        assert(!decode(&params));
        assert(images[i].header.count == 1 && images[i].header.peak_dram_bps == 1800000);
        PmSamplingStop stop = {sizeof stop, NULL, obj};
        assert(!entry(lib, "cuptiPmSamplingStop")(&stop));
        PmSamplingDisable disable = {sizeof disable, NULL, obj};
        assert(!entry(lib, "cuptiPmSamplingDisable")(&disable));
        ProfilerDeInitialize end = {sizeof end, NULL};
        assert(!entry(lib, "cuptiProfilerDeInitialize")(&end));
        if (!i && argc == 3)
            first = lib; // Keep both profiles loaded together.
        else
            assert(!dlclose(lib));
    }
    assert(images[0].header.session != images[1].header.session);
    if (first)
        assert(!dlclose(first));
    return 0;
}
#else
static const char *names[] = {
    "sm__cycles_active.sum", "sm__cycles_elapsed.sum", "sm__inst_issued.sum",
    "sm__warps_active.avg.pct_of_peak_sustained_active",
    "sm__pipe_tensor_cycles_active.sum",
    "l1tex__t_sectors.sum", "lts__t_sectors.sum", "lts__t_sector_hit_rate.pct",
    "dram__bytes.sum", "dram__bytes_read.sum", "dram__bytes_write.sum",
    "nvlrx__bytes.sum", "nvltx__bytes.sum", "pcie__read_bytes.sum", "pcie__write_bytes.sum",
    "smsp__warp_issue_stalled_long_scoreboard_per_warp_active.pct",
    "smsp__warp_issue_stalled_wait_per_warp_active.pct",
    "smsp__warp_issue_stalled_barrier_per_warp_active.pct",
    "smsp__warp_issue_stalled_short_scoreboard_per_warp_active.pct",
    "smsp__warp_issue_stalled_math_pipe_throttle_per_warp_active.pct",
};

static const char *throughput[9] = {
    "lts__t_sectors.avg.pct_of_peak_sustained_elapsed",
    "lts__throughput.avg.pct_of_peak_sustained_elapsed",
    "lts__t_sector_throughput.avg.pct_of_peak_sustained_elapsed",
    "dram__read_throughput.avg.pct_of_peak_sustained_elapsed",
    "dram__write_throughput.avg.pct_of_peak_sustained_elapsed",
    "dram__throughput.avg.pct_of_peak_sustained_elapsed",
    "dramc__read_throughput.avg.pct_of_peak_sustained_elapsed",
    "dramc__write_throughput.avg.pct_of_peak_sustained_elapsed",
    "dramc__throughput.avg.pct_of_peak_sustained_elapsed",
};

#define SESSION_UNBOUNDED (UINT32_C(1) << 31)
typedef struct { MetricPlan plan; size_t count; } ImageHeaderV1;
_Static_assert(sizeof(ImageHeader) == 32, "v2 header");

static void check_gb110_windows(void *h, MetricPlan plan) {
    assert(plan.signature == 0x52555033);
    struct { ImageHeader header; CounterSample sample; } image = {
        {plan, 1, 0, 7928064000000ULL, 1081188000000ULL}, {0}
    };
    _Static_assert(sizeof image == 136, "v2 layout");
    uint8_t *data = (uint8_t *)&image;
    const char *metrics[] = {names[0], throughput[0]};
    double values[2] = {-1, -2};
    ProfilerHostEvaluateToGpuValues eval = {sizeof eval, NULL, h, data, sizeof image,
                                            0, metrics, 2, values};
    image.sample.delta[0] = 17;
    image.sample.end = 10000000;
    image.sample.delta[2] = (uint32_t)5000000000ULL;
    assert(image.sample.delta[2] == 705032704);
    assert(cuptiProfilerHostEvaluateToGpuValues(&eval) == 27);
    assert(values[0] == -1 && values[1] == -2);
    metrics[1] = "lts__t_sectors.sum.per_second";
    assert(cuptiProfilerHostEvaluateToGpuValues(&eval) == 27);
    assert(values[0] == -1 && values[1] == -2);
    // lts__t_bytes reads the same 32-bit d[2] counter (x32), so it
    // fails closed on a non-representable LTS window just like ID 41.
    metrics[1] = "lts__t_bytes.sum.per_second";
    assert(cuptiProfilerHostEvaluateToGpuValues(&eval) == 27);
    assert(values[0] == -1 && values[1] == -2);
    image.header.peak_lts_sps = 0;
    image.sample.end = 100000;
    assert(cuptiProfilerHostEvaluateToGpuValues(&eval) == 27);
    assert(values[0] == -1 && values[1] == -2);
    // Zero peak is also non-representable for ID 56.
    metrics[1] = "lts__t_bytes.sum.per_second";
    assert(cuptiProfilerHostEvaluateToGpuValues(&eval) == 27);
    assert(values[0] == -1 && values[1] == -2);
    image.header.peak_lts_sps = 1081188000000ULL;
    image.sample.end = 1000000;
    image.sample.delta[2] = 428;
    assert(cuptiProfilerHostEvaluateToGpuValues(&eval) == 27);
    assert(values[0] == -1 && values[1] == -2);
    image.sample.end = 3900000;
    image.sample.delta[2] = 5998568;
    assert(cuptiProfilerHostEvaluateToGpuValues(&eval) == 27);
    assert(values[0] == -1 && values[1] == -2);
    image.sample.end = 100000;
    metrics[1] = throughput[0];
    image.header.peak_lts_sps = 564ULL * 1903798 * 1000;
    image.sample.end = 4000000;
    image.sample.delta[2] = 428;
    assert(cuptiProfilerHostEvaluateToGpuValues(&eval) == 27);
    assert(values[0] == -1 && values[1] == -2);
    image.header.peak_lts_sps = 1081188000000ULL;
    image.sample.end = 3900000;
    image.sample.delta[2] = (uint32_t)4300965864ULL; // 102% of sustained LTS.
    assert(image.sample.delta[2] == 5998568);
    assert(cuptiProfilerHostEvaluateToGpuValues(&eval) == 27);
    assert(values[0] == -1 && values[1] == -2);
    image.sample.end = 1000000;
    image.sample.delta[3] = (uint32_t)4294967296ULL;
    assert(image.sample.delta[3] == 0);
    // The 1 ms DRAM window fits the sector counter now, so all DRAM
    // throughputs evaluate (delta[3] is 0) instead of rejecting.
    for (unsigned i = 3; i < 9; ++i) {
        metrics[1] = throughput[i];
        assert(!cuptiProfilerHostEvaluateToGpuValues(&eval));
        assert(values[0] == 17 && values[1] == 0);
    }

    // Half of peak at 500 us for DRAM and 100/900 us for LTS. delta[3]
    // is a raw sector count, so half peak is peak_ns/64, not /2.
    image.sample.end = 500000;
    image.sample.delta[3] = 61938000;
    metrics[1] = throughput[5]; // dram__throughput reads delta[3]
    assert(!cuptiProfilerHostEvaluateToGpuValues(&eval));
    assert(values[0] == 17 && values[1] == 50);
    metrics[1] = throughput[0];
    for (unsigned us = 100; us <= 900; us += 800) {
        image.sample.end = us * 1000;
        image.sample.delta[2] = 540594 * us;
        assert(!cuptiProfilerHostEvaluateToGpuValues(&eval));
        assert(values[0] == 17 && values[1] == 50);
    }

    PmSamplingGetCounterDataInfo info = {sizeof info, NULL, data, sizeof image, 0, 0, 0};
    assert(!cuptiPmSamplingGetCounterDataInfo(&info));
    assert(info.numCompletedSamples == 1);
    eval.counterDataImageSize = info.counterDataImageSize = sizeof(ImageHeaderV1) + sizeof(CounterSample);
    values[0] = values[1] = -1;
    assert(cuptiProfilerHostEvaluateToGpuValues(&eval) == 1);
    assert(values[0] == -1 && values[1] == -1);
    assert(cuptiPmSamplingGetCounterDataInfo(&info) == 1);
}

static void check_stopped_peaks(void *h, uint8_t *config) {
    void *provider = dlopen("librupti.so", RTLD_NOW);
    assert(provider);
    unsigned (*replace)(uint64_t, uint64_t) = dlsym(provider, "pm_replace_borrowed");
    assert(replace);
    assert(!replace(1800000, 800000));
    PmSamplingEnable enable = {sizeof enable, NULL, 0, NULL};
    assert(!cuptiPmSamplingEnable(&enable));
    void *obj = enable.pPmSamplingObject;
    PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof(MetricPlan), config,
                               4096, 100000000, 1, 0};
    assert(!cuptiPmSamplingSetConfig(&set));
    assert(!cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, obj}));
    struct { ImageHeader header; CounterSample sample; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 0, 0};
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(!replace(0, 0));
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    assert(!replace(3600000, 1600000));
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(!replace(0, 0));
    assert(image.header.count == 1 && image.header.session > SESSION_UNBOUNDED);
    assert(!image.header.peak_dram_bps && !image.header.peak_lts_sps);
    const char *metrics[] = {names[1], names[8]};
    double values[] = {-1, -2};
    ProfilerHostEvaluateToGpuValues eval = {sizeof eval, NULL, h, data, sizeof image,
                                            0, metrics, 2, values};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&eval));
    // names[8] is dram__bytes.sum over raw sectors: 90 * 32 bytes.
    assert(values[0] == 20 && values[1] == 2880);
    for (unsigned i = 0; i < 9; ++i) {
        metrics[1] = throughput[i];
        values[0] = -1;
        values[1] = -2;
        assert(cuptiProfilerHostEvaluateToGpuValues(&eval) == 27);
        assert(values[0] == -1 && values[1] == -2);
    }
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(!dlclose(provider));
}

static void *configure_stream(U gpu, uint8_t *config, size_t cells) {
    PmSamplingEnable enable = {sizeof enable, NULL, gpu, NULL};
    assert(!cuptiPmSamplingEnable(&enable));
    void *obj = enable.pPmSamplingObject;
    PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof(MetricPlan), config,
                               cells * sizeof(CounterSample), 100000, 1, 0};
    assert(!cuptiPmSamplingSetConfig(&set));
    return obj;
}

static void *start_peak_stream(U gpu, uint8_t *config) {
    size_t cells = gpu == RETRY_GPU ? 299 : gpu == STOPPED_BACKLOG_GPU ? 4096 : BACKLOG;
    void *obj = configure_stream(gpu, config, cells);
    PmSamplingStart start = {sizeof start, NULL, obj};
    if (gpu == FULL_IMAGE_GPU) {
        assert(cuptiPmSamplingStart(&start) == 13);
        assert(cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}) == 1);
    }
    assert(!cuptiPmSamplingStart(&start));
    return obj;
}

static void check_busy_ring(uint8_t *config, int stop_before_retry) {
    _Static_assert(sizeof(CounterSample) == 104, "DMA sample size");
    void *obj = start_peak_stream(RETRY_GPU, config);
    struct { ImageHeader header; CounterSample samples[512]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 0, 0};
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    assert(cuptiPmSamplingDecodeData(&decode) == 13 && !image.header.count);
    if (stop_before_retry)
        assert(!cuptiPmSamplingStop(&stop));
    else
        decode.counterDataImageSize = sizeof(ImageHeader) + 299 * sizeof(CounterSample);
    decode.decodeStopReason = 2;
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(!decode.overflow && image.header.count == 299);
    assert(decode.decodeStopReason == (stop_before_retry ? 0u : 1u));
    decode.counterDataImageSize = sizeof image;
    assert(image.samples[0].start == 100000 && image.samples[298].end == 30000000);
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(!decode.overflow && image.header.count == 300 && decode.decodeStopReason == 2);
    assert(image.samples[299].start == 30000000 && image.samples[299].end == 30100000);
    if (stop_before_retry)
        assert(!cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, obj}));
    else
        assert(!cuptiPmSamplingStop(&stop));
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_stopped_backlog(uint8_t *config) {
    void *obj = start_peak_stream(STOPPED_BACKLOG_GPU, config);
    static struct { ImageHeader header; CounterSample samples[BACKLOG + 2]; } image;
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 2, 0};
    PmSamplingStart start = {sizeof start, NULL, obj};
    assert(cuptiPmSamplingDecodeData(&decode) == 13 && !image.header.count);
    // Keep the provider busy for Stop too. Decode must retry before pulling.
    void *provider = dlopen("librupti.so", RTLD_NOW);
    assert(provider);
    int *busy = dlsym(provider, "retry_busy");
    assert(busy && !*busy);
    int *after_stop = dlsym(provider, "busy_after_stop");
    assert(after_stop);
    *busy = *after_stop = 1;
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    assert(cuptiPmSamplingStop(&stop) == 13 && !*busy && *after_stop);
    assert(!cuptiPmSamplingStop(&stop) && !*after_stop);
    assert(!*busy && !dlclose(provider));
    // The retry copies only the buffered interval. All 17 batches remain in hardware.
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(!decode.overflow && decode.decodeStopReason == 0 && image.header.count == 1);
    assert(cuptiPmSamplingStart(&start) == 1);
    decode.decodeStopReason = 2;
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(!decode.overflow && decode.decodeStopReason == 0 && image.header.count == 1 + 16 * 256);
    assert(image.header.peak_lts_sps == 300000 && cuptiPmSamplingStart(&start) == 1);
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(!decode.overflow && decode.decodeStopReason == 2 && image.header.count == 1 + BACKLOG);
    assert(image.header.peak_lts_sps == 2000000);
    for (unsigned i = 0; i < image.header.count; ++i) {
        assert(image.samples[i].start == (Q)(i + 1) * 100000);
        assert(image.samples[i].end == (Q)(i + 2) * 100000);
    }
    assert(!cuptiPmSamplingStart(&start));
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

enum stop_point { BEFORE_RETRY, AFTER_FIRST_IMAGE, AFTER_SWITCH };

static void check_backlog_images(uint8_t *config, enum stop_point when) {
    void *obj = start_peak_stream(STOPPED_BACKLOG_GPU, config);
    struct { ImageHeader header; CounterSample samples[2]; } first = {0};
    static struct { ImageHeader header; CounterSample samples[BACKLOG]; } rest;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof first, (uint8_t *)&first};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, (uint8_t *)&first, sizeof first, 2, 0};
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    PmSamplingStart start = {sizeof start, NULL, obj};
    assert(cuptiPmSamplingDecodeData(&decode) == 13 && !first.header.count);
    if (when == BEFORE_RETRY) {
        // Stop confirms the pending peak. Decode copies that interval before pulling.
        assert(!cuptiPmSamplingStop(&stop));
    }
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(!decode.overflow && decode.decodeStopReason == 0 && first.header.count == 1);
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(!decode.overflow && decode.decodeStopReason == 1 && first.header.count == 2);
    // Stop leaves all 4,095 confirmed intervals in place and defers the tail.
    if (when == AFTER_FIRST_IMAGE)
        assert(!cuptiPmSamplingStop(&stop));
    if (when == AFTER_SWITCH) {
        // Reusing the full image leaves the 4,095 unread intervals buffered.
        assert(!cuptiPmSamplingDecodeData(&decode));
        assert(!decode.overflow && decode.decodeStopReason == 1 && first.header.count == 2);
    }
    assert(cuptiPmSamplingStart(&start) == 1);
    init.pCounterData = decode.pCounterDataImage = (uint8_t *)&rest;
    init.counterDataSize = decode.counterDataImageSize = sizeof rest;
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(!decode.overflow && decode.decodeStopReason == 0);
    assert(rest.header.count == 4095);
    if (when == AFTER_SWITCH)
        assert(!cuptiPmSamplingStop(&stop));
    assert(cuptiPmSamplingStart(&start) == 1);
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(!decode.overflow && decode.decodeStopReason == 2 && rest.header.count == BACKLOG - 1);
    assert(rest.header.session == first.header.session && rest.header.peak_lts_sps == 2000000);
    for (unsigned i = 0; i < BACKLOG + 1; ++i) {
        CounterSample sample = i < 2 ? first.samples[i] : rest.samples[i - 2];
        assert(sample.start == (Q)(i + 1) * 100000 && sample.end == (Q)(i + 2) * 100000);
    }
    assert(!cuptiPmSamplingStart(&start));
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_sm_only(void *host, int error, struct refresh_control *provider) {
    *provider = (struct refresh_control){0};
    MetricPlan plan = {0x52555032, 1};
    void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
    int status = (error == -EBUSY || error == -EAGAIN) ? 13 : 27;
    provider->error = error;
    struct { ImageHeader header; CounterSample samples[3]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 0, 0};
    assert(cuptiPmSamplingDecodeData(&decode) == status);
    assert(!provider->drains && !image.header.count && provider->queries == 3);
    provider->error = 0;
    assert(!cuptiPmSamplingDecodeData(&decode) && image.header.count == 1);
    assert(!cuptiPmSamplingDecodeData(&decode) && image.header.count == 2);
    assert(!decode.overflow && image.header.peak_lts_sps == 2000000 && image.header.peak_dram_bps == 1000000);
    double value = -1;
    ProfilerHostEvaluateToGpuValues eval = {sizeof eval, NULL, host, data, sizeof image,
                                            1, names, 1, &value};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&eval) && value == 10);
    assert(provider->queries == 7); // Check and confirm each unchecked read.
    provider->error = error;
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    assert(cuptiPmSamplingStop(&stop) == status);
    assert(!provider->stops && provider->queries == 8);
    provider->error = 0;
    assert(!cuptiPmSamplingStop(&stop) && provider->queries == 11);
    assert(!cuptiPmSamplingDecodeData(&decode) && decode.decodeStopReason == 2);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_late_peaks(const char *path) {
    MetricPlan plan = {0x52555032, 1u << 2};
    void *obj = start_peak_stream(DISCRETE_GPU, (uint8_t *)&plan);
    void *legacy = dlopen("librupti.so", RTLD_NOW);
    assert(legacy);
    struct refresh_control *state = dlsym(legacy, "pm_refresh");
    assert(state);
    *state = (struct refresh_control){0};
    void *late = configure_stream(REFRESH_GPU, (uint8_t *)&plan, 4);
    void *provider = dlopen(path, RTLD_NOW | RTLD_GLOBAL);
    assert(provider);
    unsigned *queries = dlsym(provider, "peak_queries");
    assert(queries && !*queries);
    int *error = dlsym(provider, "late_error");
    assert(error);
    const int errors[] = {-ENODEV, -EIO, -ENOSYS, -EBUSY, 0}; // Success with generation zero.
    for (size_t i = 0; i < sizeof errors / sizeof *errors; ++i) {
        *error = errors[i];
        PmSamplingStart start = {sizeof start, NULL, late};
        assert(cuptiPmSamplingStart(&start) == (*error == -EBUSY ? 13 : 27));
        assert(!state->starts && !state->stops);
    }
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, late}));
    assert(state->closes == 1 && !dlclose(legacy));
    struct { ImageHeader header; CounterSample samples[2]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 0, 0};
    assert(!cuptiPmSamplingDecodeData(&decode) && image.header.count == 1);
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    assert(!cuptiPmSamplingDecodeData(&decode) && decode.decodeStopReason == 2);
    assert(!*queries && !image.header.peak_dram_bps && !image.header.peak_lts_sps);
    // Confirm that the symbol is visible to the next session.
    assert(!cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, obj}));
    assert(*queries == 1);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(!dlclose(provider));
}

static void check_final_peak(uint8_t *config, int error, int full, struct refresh_control *provider) {
    *provider = (struct refresh_control){0};
    void *obj = start_peak_stream(REFRESH_GPU, config);
    struct { ImageHeader header; CounterSample samples[2]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 1};
    PmSamplingStart start = {sizeof start, NULL, obj};
    if (full)
        decode.counterDataImageSize -= sizeof(CounterSample);
    assert(provider->queries == 2);
    provider->after_drain = error;
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    // A short read yielded one interval. A confirmed peak survives provider loss.
    assert(provider->queries == 6 && provider->drains == 2);
    provider->error = error ? error : -ENODEV;
    if (error) {
        uint8_t saved[sizeof image];
        memcpy(saved, data, sizeof saved);
        assert(cuptiPmSamplingDecodeData(&decode) == (error == -EBUSY ? 13 : 27));
        assert(!memcmp(saved, data, sizeof saved));
        assert(decode.decodeStopReason == 7 && decode.overflow == 1);
        assert(cuptiPmSamplingStart(&start) == 1);
        assert(provider->queries == 7 && provider->drains == 2);
        provider->error = 0;
    }
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(provider->queries == (error ? 8u : 6u) && provider->drains == 2);
    assert(!decode.overflow && decode.decodeStopReason == (full ? 1u : 2u));
    assert(image.header.count == 1 && image.header.peak_lts_sps == 300000);
    assert(image.samples[0].start == 100000 && image.samples[0].end == 200000);
    provider->error = 0;
    assert(!cuptiPmSamplingStart(&start));
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_dma_permission(uint8_t *config, struct refresh_control *provider) {
    *provider = (struct refresh_control){0};
    void *obj = start_peak_stream(REFRESH_GPU, config);
    uint8_t image[sizeof(ImageHeader) + 2 * sizeof(CounterSample)] = {0}, saved[sizeof image];
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, image};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    memcpy(saved, image, sizeof saved);
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, image, sizeof image, 7, 1};
    provider->error = -EACCES;
    assert(cuptiPmSamplingDecodeData(&decode) == 35 && !provider->drains);
    assert(!memcmp(saved, image, sizeof saved) && decode.decodeStopReason == 7 && decode.overflow);
    assert(cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}) == 35);
    assert(!provider->stops && !provider->drains);
    provider->error = 0;
    provider->after_drain = -EACCES;
    assert(cuptiPmSamplingDecodeData(&decode) == 35 && provider->drains == 1);
    assert(!memcmp(saved, image, sizeof saved) && decode.decodeStopReason == 7 && decode.overflow);
    provider->error = 0;
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(provider->stops == 1 && provider->closes == 1);
}

static void check_failed_refresh(uint8_t *config, struct refresh_control *provider) {
    *provider = (struct refresh_control){0};
    void *obj = start_peak_stream(REFRESH_GPU, config);
    struct { ImageHeader header; CounterSample samples[3]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 0, 0};
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(image.header.count == 1 && image.header.peak_lts_sps == 300000);
    uint8_t saved[sizeof image];
    memcpy(saved, data, sizeof saved);
    provider->after_drain = -ENODEV;
    assert(cuptiPmSamplingDecodeData(&decode) == 27);
    assert(!memcmp(saved, data, sizeof saved) && provider->drains == 2);
    provider->error = 0;
    provider->dram = 4000000; // Even the same generation must match the latched DRAM rate.
    assert(cuptiPmSamplingDecodeData(&decode) == 27 && !memcmp(saved, data, sizeof saved));
    provider->dram = 0;
    provider->generation = 0;
    assert(cuptiPmSamplingDecodeData(&decode) == 27 && !memcmp(saved, data, sizeof saved));
    provider->generation = 1;
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(provider->queries == 9 && provider->drains == 2);
    assert(!decode.overflow && decode.decodeStopReason == 0 && image.header.count == 2);
    assert(image.header.peak_lts_sps == 2000000);
    assert(image.samples[1].start == 200000 && image.samples[1].end == 300000);
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(provider->queries == 13 && provider->drains == 3); // Confirm the empty stopped read too.
}

static void check_partial_drain(uint8_t *config, struct refresh_control *provider) {
    *provider = (struct refresh_control){.fail_second_read = 1};
    void *obj = start_peak_stream(REFRESH_GPU, config);
    struct { ImageHeader header; CounterSample samples[256]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 1};
    // The second read fails after 256 snapshots. Retry the first batch's peak before another read.
    assert(cuptiPmSamplingDecodeData(&decode) == 13 && !image.header.count);
    assert(provider->queries == 4 && provider->drains == 2);
    provider->error = -ENODEV;
    assert(cuptiPmSamplingDecodeData(&decode) == 27 && !image.header.count);
    assert(decode.decodeStopReason == 7 && decode.overflow == 1);
    provider->error = 0;
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(provider->queries == 6 && provider->drains == 2);
    assert(!decode.overflow && decode.decodeStopReason == 0);
    assert(image.header.count == 255 && image.header.peak_lts_sps == 2000000);
    assert(image.samples[0].start == 100000 && image.samples[254].end == 25600000);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_busy_stop(uint8_t *config, struct refresh_control *provider, int disabling) {
    *provider = (struct refresh_control){.stop_busy = 1};
    void *obj = start_peak_stream(REFRESH_GPU, config);
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    PmSamplingDisable disable = {sizeof disable, NULL, obj};
    PmSamplingStart start = {sizeof start, NULL, obj};
    struct { ImageHeader header; CounterSample samples[3]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 0, 0};

    provider->error = -EBUSY;
    assert((disabling ? cuptiPmSamplingDisable(&disable) : cuptiPmSamplingStop(&stop)) == 13);
    assert(!provider->stops && !provider->closes && provider->queries == 3);
    provider->error = 0;
    assert((disabling ? cuptiPmSamplingDisable(&disable) : cuptiPmSamplingStop(&stop)) == 13);
    assert(!provider->stop_busy && !provider->drains && provider->queries == 4);
    // A short live read cannot release the ring. Another packet arrives before shutdown.
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(provider->drains == 1 && image.header.count == 1 && image.samples[0].end == 200000);
    assert(cuptiPmSamplingStart(&start) == 1);
    assert(!cuptiPmSamplingStop(&stop));
    assert(provider->drains == 3 && provider->queries == 10);
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(decode.decodeStopReason == 2 && !decode.overflow && image.header.count == 2);
    assert(image.samples[1].start == 200000 && image.samples[1].end == 300000);
    assert(!cuptiPmSamplingStart(&start));
    assert(!cuptiPmSamplingDisable(&disable));
}

static int (*external_close)(uint32_t);

static void check_reenable(struct refresh_control *provider) {
    unsigned closes = provider->closes;
    PmSamplingEnable enable = {sizeof enable, NULL, REFRESH_GPU, NULL};
    assert(!cuptiPmSamplingEnable(&enable));
    PmSamplingDisable disable = {sizeof disable, NULL, enable.pPmSamplingObject};
    assert(!cuptiPmSamplingDisable(&disable));
    if (provider->generation == 2) {
        assert(provider->closes == closes); // The replacement is borrowed.
        assert(!external_close(REFRESH_GPU));
    }
}

static void check_dram_only(struct refresh_control *provider, const char *metric, U slot) {
    *provider = (struct refresh_control){.dram = 1000000};
    ProfilerHostInitialize host = {sizeof host, NULL, 1, "GH100", NULL, NULL};
    assert(!cuptiProfilerHostInitialize(&host));
    void *h = host.pHostObject;
    ProfilerHostConfigAddMetrics metrics = {sizeof metrics, NULL, h, &metric, 1};
    assert(!cuptiProfilerHostConfigAddMetrics(&metrics));
    MetricPlan plan;
    ProfilerHostGetConfigImage get = {sizeof get, NULL, h, sizeof plan, (uint8_t *)&plan};
    assert(!cuptiProfilerHostGetConfigImage(&get) && plan.mask == (1u << slot));
    ProfilerHostDeinitialize release = {sizeof release, NULL, h};
    assert(!cuptiProfilerHostDeinitialize(&release));
    void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
    struct { ImageHeader header; CounterSample samples[3]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 0, 0};
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(image.header.count == 1 && image.header.peak_dram_bps == 1000000);
    uint8_t saved[sizeof image];
    memcpy(saved, data, sizeof saved);
    decode.decodeStopReason = 7;
    decode.overflow = 1;
    provider->generation = 2;
    provider->dram = 5000000;
    for (unsigned i = 0; i < 2; ++i) {
        assert(cuptiPmSamplingDecodeData(&decode) == 27);
        assert(!memcmp(saved, data, sizeof saved) && provider->drains == 1);
        assert(decode.decodeStopReason == 7 && decode.overflow == 1);
    }
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(!provider->stops && !provider->closes);
    check_reenable(provider);
}

static void check_lost_stream(uint8_t *config, struct refresh_control *provider, int replaced) {
    *provider = (struct refresh_control){0};
    void *obj = start_peak_stream(REFRESH_GPU, config);
    if (replaced)
        provider->generation = 2;
    else
        assert(!external_close(REFRESH_GPU));
    unsigned closes = provider->closes;
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    assert(cuptiPmSamplingStop(&stop) == 27);
    assert(cuptiPmSamplingStop(&stop) == 27 && !provider->drains);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(!provider->stops && provider->closes == closes);
    check_reenable(provider);
}

static void check_stop_race(uint8_t *config, struct refresh_control *provider) {
    *provider = (struct refresh_control){.stop_error = -EIO};
    void *obj = start_peak_stream(REFRESH_GPU, config);
    PmSamplingDisable disable = {sizeof disable, NULL, obj};
    assert(cuptiPmSamplingDisable(&disable) == 27 && !provider->closes);
    provider->stop_error = -ENODEV;
    assert(!cuptiPmSamplingDisable(&disable));
    assert(provider->stops == 2 && !provider->closes);
    check_reenable(provider);

    *provider = (struct refresh_control){.stop_error = -ENODEV};
    obj = start_peak_stream(REFRESH_GPU, config);
    assert(cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}) == 27);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(provider->stops == 1 && !provider->closes && !provider->drains);
    check_reenable(provider);

    *provider = (struct refresh_control){.replace_on_stop = 1};
    obj = start_peak_stream(REFRESH_GPU, config);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(provider->stops == 1 && !provider->closes);
    check_reenable(provider);
}

static void check_idle_replacement(uint8_t *config, struct refresh_control *provider, int replaced) {
    *provider = (struct refresh_control){0};
    void *obj = start_peak_stream(REFRESH_GPU, config);
    struct { ImageHeader header; CounterSample samples[2]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 0, 0};
    assert(!cuptiPmSamplingDecodeData(&decode) && decode.decodeStopReason == 2);
    PmSamplingStart start = {sizeof start, NULL, obj};
    provider->error = -EBUSY;
    assert(cuptiPmSamplingStart(&start) == 13);
    provider->error = 0;
    provider->dram = 4000000;
    assert(cuptiPmSamplingStart(&start) == 27);
    provider->dram = 0;
    if (replaced)
        provider->generation = 2;
    else
        assert(!external_close(REFRESH_GPU));
    unsigned closes = provider->closes;
    assert(cuptiPmSamplingStart(&start) == 27 && provider->starts == 1);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(provider->stops == 1 && provider->closes == closes);
    check_reenable(provider);
}

static void check_before_start(uint8_t *config, struct refresh_control *provider) {
    *provider = (struct refresh_control){0};
    void *obj = configure_stream(REFRESH_GPU, config, 1);
    provider->generation = 2;
    assert(cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, obj}) == 27);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(!provider->starts && !provider->stops && !provider->closes);
    check_reenable(provider);
}

static void check_failed_start(uint8_t *config, struct refresh_control *provider) {
    *provider = (struct refresh_control){.error = -EBUSY, .start_error = -EIO};
    PmSamplingEnable enable = {sizeof enable, NULL, REFRESH_GPU, NULL};
    assert(cuptiPmSamplingEnable(&enable) == 13 && !enable.pPmSamplingObject);
    assert(provider->queries == 1 && provider->closes == 1);
    provider->error = 0;
    void *obj = configure_stream(REFRESH_GPU, config, 1);
    assert(provider->generation == 1 && provider->queries == 2);
    PmSamplingStart start = {sizeof start, NULL, obj};
    assert(cuptiPmSamplingStart(&start) == 27 && provider->starts == 1);
    provider->start_error = 0;
    provider->generation = 2;
    assert(cuptiPmSamplingStart(&start) == 27 && provider->starts == 1);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(!provider->stops && provider->closes == 1);
    check_reenable(provider);
}

static void check_enable_error(struct refresh_control *provider, int error, int close_busy) {
    *provider = (struct refresh_control){.error = error, .close_busy = close_busy,
                                         .missing_on_query = error == -ENODEV};
    PmSamplingEnable enable = {sizeof enable, NULL, REFRESH_GPU, NULL};
    assert(cuptiPmSamplingEnable(&enable) == (error == -EBUSY ? 13 : 27));
    assert(!enable.pPmSamplingObject && provider->queries == 1);
    assert(provider->closes == (error != -ENODEV));
    provider->error = provider->missing_on_query = 0;
    if (close_busy) {
        assert(provider->generation == 1 && !provider->close_busy);
        provider->generation = 2;
    }
    check_reenable(provider);
    assert(provider->closes == (unsigned)(1 + (error != -ENODEV)));
}

static void check_stopped_overflow_tail(uint8_t *config, struct refresh_control *provider, int persistent) {
    // Defer the first hardware read until Decode, after the trigger has stopped.
    *provider = (struct refresh_control){.after_stop = -EBUSY, .overflow_only = 1};
    void *obj = configure_stream(REFRESH_GPU, config, 1);
    PmSamplingStart start = {sizeof start, NULL, obj};
    assert(!cuptiPmSamplingStart(&start));
    struct { ImageHeader header; CounterSample samples[2]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    assert(provider->stops == 1 && !provider->drains);
    provider->error = 0;
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 0};
    assert(!cuptiPmSamplingDecodeData(&decode) && provider->drains == 1);
    assert(decode.overflow == 1 && decode.decodeStopReason == 0 && !image.header.count);
    assert(cuptiPmSamplingStart(&start) == 1);

    if (persistent) {
        assert(!cuptiPmSamplingDecodeData(&decode) && provider->drains == 2);
        assert(decode.overflow == 1 && decode.decodeStopReason == 2 && !image.header.count);
        assert(!cuptiPmSamplingDecodeData(&decode) && provider->drains == 2);
        assert(!decode.overflow && decode.decodeStopReason == 2);
        provider->overflow_only = 0;
        assert(!cuptiPmSamplingStart(&start) && provider->starts == 2);
        assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
        return;
    }

    // Two fresh snapshots fill the one-interval ring without confirming its tail.
    provider->overflow_only = 0;
    assert(!cuptiPmSamplingDecodeData(&decode) && provider->drains == 2);
    assert(!decode.overflow && decode.decodeStopReason == 0 && image.header.count == 1);
    assert(image.samples[0].start == 100000 && image.samples[0].end == 200000);
    provider->empty = 1;
    assert(!cuptiPmSamplingDecodeData(&decode) && provider->drains == 3);
    assert(!decode.overflow && decode.decodeStopReason == 2 && image.header.count == 1);
    assert(!cuptiPmSamplingDecodeData(&decode) && provider->drains == 3);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_overflow_owner(struct refresh_control *provider) {
    *provider = (struct refresh_control){.overflow_only = 1, .replace_on_drain = 1};
    MetricPlan sm = {0x52555032, 1};
    void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&sm);
    uint8_t data[sizeof(ImageHeader) + sizeof(CounterSample)];
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof data, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof data, 7, 0};
    for (unsigned i = 0; i < 2; ++i) {
        assert(cuptiPmSamplingDecodeData(&decode) == 27);
        assert(!decode.overflow && decode.decodeStopReason == 7);
        assert(provider->drains == 1 && provider->queries == 4 + i);
    }
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(!provider->closes && !provider->stops);
    check_reenable(provider);
}

static void check_round_owner(uint8_t *config, struct refresh_control *provider, int replace) {
    *provider = (struct refresh_control){.fail_second_read = 1, .replace_on_drain = replace,
                                         .after_drain = replace ? 0 : -EBUSY};
    void *obj = configure_stream(REFRESH_GPU, config, 1024);
    assert(!cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, obj}));
    struct { ImageHeader header; CounterSample samples[256]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    uint8_t saved[sizeof image];
    memcpy(saved, data, sizeof saved);
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 1};
    for (unsigned i = 0; i < 2; ++i) {
        assert(cuptiPmSamplingDecodeData(&decode) == (replace ? 27 : 13));
        assert(provider->drains == 1 && provider->queries == 4 + i);
        assert(!memcmp(saved, data, sizeof saved) && decode.decodeStopReason == 7 && decode.overflow == 1);
    }
    if (!replace) {
        provider->error = 0;
        assert(!cuptiPmSamplingDecodeData(&decode) && provider->drains == 1);
        assert(image.header.count == 255 && !decode.overflow && decode.decodeStopReason == 0);
        assert(image.samples[0].start == 100000 && image.samples[254].end == 25600000);
    }
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(provider->closes == !replace && provider->stops == !replace);
    check_reenable(provider);
}

static void check_buffered_fallback(uint8_t *config, struct refresh_control *state, int stop_first) {
    *state = (struct refresh_control){.batch_snapshots = 257};
    void *obj = configure_stream(REFRESH_GPU, config, 1024);
    assert(!cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, obj}));
    struct { ImageHeader header; CounterSample sample; } first = {0};
    struct { ImageHeader header; CounterSample samples[300]; } rest = {0};
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof first, (uint8_t *)&first};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, (uint8_t *)&first, sizeof first, 7, 1};
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(first.header.count == 1 && decode.decodeStopReason == 1 && !decode.overflow);
    assert(first.sample.start == 100000 && first.sample.end == 200000 && state->drains == 2);

    PmSamplingStop stop = {sizeof stop, NULL, obj};
    if (stop_first) {
        state->replace_on_drain = 1;
        assert(!cuptiPmSamplingStop(&stop));
        assert(state->stops == 1 && state->drains == 2 && state->generation == 1);
    }
    init.pCounterData = decode.pCounterDataImage = (uint8_t *)&rest;
    init.counterDataSize = decode.counterDataImageSize = sizeof rest;
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(rest.header.count == 255 && !decode.overflow && decode.decodeStopReason == 0);
    assert(state->drains == 2 && rest.header.session == first.header.session);
    assert(rest.header.peak_lts_sps == 2000000);
    for (unsigned i = 0; i < 255; ++i) {
        assert(rest.samples[i].start == (i + 2) * 100000);
        assert(rest.samples[i].end == (i + 3) * 100000);
    }
    if (stop_first) {
        uint8_t saved[sizeof rest];
        memcpy(saved, &rest, sizeof saved);
        decode.decodeStopReason = 7;
        decode.overflow = 1;
        assert(cuptiPmSamplingDecodeData(&decode) == 27);
        assert(state->drains == 3 && state->generation == 2);
        assert(!memcmp(saved, &rest, sizeof saved) && decode.decodeStopReason == 7 && decode.overflow == 1);
    } else {
        assert(!cuptiPmSamplingDecodeData(&decode));
        assert(state->drains == 3 && rest.header.count == 255 && !decode.overflow && decode.decodeStopReason == 2);
        assert(!cuptiPmSamplingStop(&stop));
    }
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(state->closes == !stop_first);
    check_reenable(state);
}

enum deferred_event { REPLACED, REPLACED_EMPTY, DURING_DRAIN, DURING_EMPTY, BUSY_AFTER_DRAIN };

static void check_deferred_tail(uint8_t *config, struct refresh_control *provider, enum deferred_event event) {
    *provider = (struct refresh_control){0};
    // Two snapshots fill a one-interval ring. No short read has established the tail.
    void *obj = configure_stream(REFRESH_GPU, config, 1);
    PmSamplingStart start = {sizeof start, NULL, obj};
    assert(!cuptiPmSamplingStart(&start));
    struct { ImageHeader header; CounterSample samples[3]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 0, 0};
    assert(!cuptiPmSamplingDecodeData(&decode) && decode.decodeStopReason == 0);
    assert(image.header.count == 1 && provider->drains == 1);
    uint8_t saved[sizeof image];
    memcpy(saved, data, sizeof saved);
    decode.decodeStopReason = 7;
    decode.overflow = 1;
    if (event == DURING_DRAIN || event == DURING_EMPTY) {
        provider->replace_on_drain = 1;
        provider->empty = event == DURING_EMPTY;
    } else if (event == BUSY_AFTER_DRAIN) {
        provider->after_drain = -EBUSY;
        assert(cuptiPmSamplingDecodeData(&decode) == 13 && provider->drains == 2);
        assert(!memcmp(saved, data, sizeof saved) && decode.decodeStopReason == 7 && decode.overflow == 1);
        provider->error = 0;
        assert(!cuptiPmSamplingDecodeData(&decode) && provider->drains == 2);
        assert(image.header.count == 2 && image.samples[1].start == 200000 && image.samples[1].end == 300000);
        assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
        assert(provider->closes == 1);
        return;
    } else {
        provider->error = -EBUSY;
        assert(cuptiPmSamplingDecodeData(&decode) == 13 && provider->drains == 1);
        provider->error = 0;
        provider->generation = 2;
        provider->empty = event == REPLACED_EMPTY;
    }
    for (unsigned i = 0; i < 2; ++i) {
        assert(cuptiPmSamplingDecodeData(&decode) == 27 && image.header.count == 1);
        assert(provider->drains == (provider->replace_on_drain ? 2u : 1u));
        assert(!memcmp(saved, data, sizeof saved));
        assert(decode.decodeStopReason == 7 && decode.overflow == 1);
        assert(cuptiPmSamplingStart(&start) == 1);
    }
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(provider->stops == 1 && !provider->closes);
    check_reenable(provider);
}

static void check_query_error(uint8_t *config, struct refresh_control *provider) {
    *provider = (struct refresh_control){0};
    void *obj = start_peak_stream(REFRESH_GPU, config);
    PmSamplingDisable disable = {sizeof disable, NULL, obj};
    provider->error = -EIO;
    if (provider->atomic_opens) {
        assert(cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}) == 27);
        assert(!provider->stops && !provider->closes);
    } else {
        assert(cuptiPmSamplingDisable(&disable) == 27 && !provider->stops && !provider->closes);
        provider->error = 0;
    }
    assert(!cuptiPmSamplingDisable(&disable) && provider->stops == 1 && provider->closes == 1);
    provider->error = 0;
    check_reenable(provider);

    *provider = (struct refresh_control){.after_stop = -EIO};
    disable.pPmSamplingObject = start_peak_stream(REFRESH_GPU, config);
    if (provider->atomic_opens) {
        assert(!cuptiPmSamplingDisable(&disable));
        assert(provider->error == -EIO && provider->queries == 1);
        assert(provider->stops == 1 && provider->gen_closes == 1 && provider->closes == 1);
        *provider = (struct refresh_control){0};
        disable.pPmSamplingObject = start_peak_stream(REFRESH_GPU, config);
    } else {
        assert(cuptiPmSamplingDisable(&disable) == 27 && provider->stops == 1 && !provider->closes);
        provider->error = 0;
    }
    provider->close_removed = provider->keep_on_error = 1;
    provider->after_close = -EIO;
    assert(cuptiPmSamplingDisable(&disable) == 27 && provider->closes == 1);
    provider->error = 0;
    assert(!cuptiPmSamplingDisable(&disable) && provider->stops == 1 && provider->closes == 2);
    check_reenable(provider);
}

static void check_disable_retry(uint8_t *config, struct refresh_control *provider) {
    *provider = (struct refresh_control){.stop_error = -ENODEV, .keep_on_error = 1};
    void *obj = start_peak_stream(REFRESH_GPU, config);
    PmSamplingDisable disable = {sizeof disable, NULL, obj};
    assert(cuptiPmSamplingDisable(&disable) == 27 && !provider->closes);
    assert(cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, obj}) == 1);
    struct { ImageHeader header; CounterSample samples[2]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 0, 0};
    assert(!cuptiPmSamplingDecodeData(&decode) && image.header.count == 1);
    provider->stop_error = 0;
    assert(!cuptiPmSamplingDisable(&disable));
    assert(provider->stops == 2 && provider->closes == 1);
    check_reenable(provider);

    *provider = (struct refresh_control){.after_stop = -EBUSY};
    obj = start_peak_stream(REFRESH_GPU, config);
    disable.pPmSamplingObject = obj;
    if (provider->atomic_opens) {
        assert(!cuptiPmSamplingDisable(&disable) && provider->gen_closes == 1);
    } else {
        assert(cuptiPmSamplingDisable(&disable) == 13 && !provider->closes);
        provider->error = 0;
        assert(cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, obj}) == 1);
        assert(!cuptiPmSamplingDisable(&disable));
    }
    assert(provider->stops == 1 && provider->closes == 1);
    provider->error = 0;
    check_reenable(provider);

    *provider = (struct refresh_control){.close_busy = 1};
    disable.pPmSamplingObject = start_peak_stream(REFRESH_GPU, config);
    assert(cuptiPmSamplingDisable(&disable) == 13 && provider->closes == 1);
    PmSamplingEnable enable = {sizeof enable, NULL, REFRESH_GPU, NULL};
    assert(cuptiPmSamplingEnable(&enable) == 12);
    assert(!cuptiPmSamplingDisable(&disable));
    assert(provider->stops == 1 && provider->closes == 2);
    check_reenable(provider);

    *provider = (struct refresh_control){.close_busy = 1};
    disable.pPmSamplingObject = start_peak_stream(REFRESH_GPU, config);
    assert(cuptiPmSamplingDisable(&disable) == 13 && provider->closes == 1);
    provider->generation = 2;
    provider->error = -EBUSY;
    assert(cuptiPmSamplingDisable(&disable) == 13 && provider->closes == 1);
    assert(cuptiPmSamplingEnable(&enable) == 12);
    provider->error = 0;
    assert(!cuptiPmSamplingDisable(&disable));
    assert(provider->stops == 1 && provider->closes == 1);
    check_reenable(provider);

    *provider = (struct refresh_control){.close_removed = 1, .keep_on_error = 1};
    disable.pPmSamplingObject = start_peak_stream(REFRESH_GPU, config);
    assert(cuptiPmSamplingDisable(&disable) == 27 && provider->closes == 1);
    assert(!cuptiPmSamplingDisable(&disable) && provider->closes == 2);
    check_reenable(provider);

    *provider = (struct refresh_control){.close_removed = 1, .keep_on_error = 1, .after_close = -EBUSY};
    disable.pPmSamplingObject = start_peak_stream(REFRESH_GPU, config);
    assert(cuptiPmSamplingDisable(&disable) == 13 && provider->closes == 1);
    provider->error = 0;
    provider->generation = 2;
    assert(!cuptiPmSamplingDisable(&disable) && provider->closes == 1);
    check_reenable(provider);

    *provider = (struct refresh_control){.close_removed = 1};
    disable.pPmSamplingObject = start_peak_stream(REFRESH_GPU, config);
    assert(!cuptiPmSamplingDisable(&disable) && provider->closes == 1);
    check_reenable(provider);
}

static void check_pending_close(struct refresh_control *provider);

static void check_legacy_cleanup(void) {
    void *lib = dlopen("librupti.so", RTLD_NOW);
    assert(lib && !dlsym(lib, "rupti_pm_peaks"));
    struct refresh_control *provider = dlsym(lib, "pm_refresh");
    external_close = dlsym(lib, "rupti_pm_auto_close");
    assert(provider && external_close);
    check_pending_close(provider);
    MetricPlan plan = {0x52555032, 1u << 3};
    for (int finalize = 0; finalize <= 1; ++finalize) {
        *provider = (struct refresh_control){0};
        void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
        assert(!external_close(REFRESH_GPU) && provider->closes == 1);
        PmSamplingDisable disable = {sizeof disable, NULL, obj};
        assert(!(finalize ? cuptiFinalize() : cuptiPmSamplingDisable(&disable)));
        assert(provider->stops == 1 && provider->closes == 1 && provider->snapshots == 2);
        if (finalize)
            assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
        check_reenable(provider);
    }
    for (int close = 0; close <= 1; ++close) {
        *provider = (struct refresh_control){.keep_on_error = 1, .close_removed = close,
                                             .stop_error = close ? 0 : -ENODEV};
        void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
        PmSamplingDisable disable = {sizeof disable, NULL, obj};
        assert(cuptiPmSamplingDisable(&disable) == 27);
        assert(provider->stops == 1 && provider->closes == (unsigned)close && provider->snapshots == 2);
        PmSamplingEnable same = {sizeof same, NULL, REFRESH_GPU, NULL};
        assert(cuptiPmSamplingEnable(&same) == 12);
        provider->stop_error = 0;
        assert(!cuptiPmSamplingDisable(&disable));
        assert(provider->stops == 2u - close && provider->closes == 1u + close);
        check_reenable(provider);
    }
    *provider = (struct refresh_control){.close_removed = 1};
    void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(provider->stops == 1 && provider->closes == 1 && provider->snapshots == 2);
    check_reenable(provider);
    assert(!dlclose(lib));
}

static void check_pending_close(struct refresh_control *provider) {
    // A successful probe keeps its verified or legacy reader until close succeeds.
    MetricPlan plan = {0};
    PmSamplingGetCounterAvailability avail = {sizeof avail, NULL, REFRESH_GPU, sizeof plan, (uint8_t *)&plan};
    PmSamplingEnable enable = {sizeof enable, NULL, REFRESH_GPU, NULL};
    ProfilerDeInitialize end = {sizeof end, NULL};
    for (int action = 0; action < 3; ++action) {
        *provider = (struct refresh_control){.close_busy = 1};
        assert(cuptiPmSamplingGetCounterAvailability(&avail) == 13 && plan.mask);
        assert(provider->closes == 1 && provider->snapshots == 1);
        provider->close_busy = 1;
        int rc = action == 0 ? cuptiPmSamplingEnable(&enable) :
                 action == 1 ? cuptiFinalize() : cuptiProfilerDeInitialize(&end);
        assert(rc == 13 && !enable.pPmSamplingObject);
        assert(provider->closes == 2 && provider->snapshots == 1);
        if (action) {
            PmSamplingEnable other = {sizeof other, NULL, DISCRETE_GPU, NULL};
            assert(!cuptiPmSamplingEnable(&other)); // Still initialized.
            assert(!(action == 1 ? cuptiFinalize() : cuptiProfilerDeInitialize(&end)));
            assert(provider->closes == 3);
            assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
        }
        check_reenable(provider);
        assert(provider->closes == 4 && provider->snapshots == 2);
    }
    *provider = (struct refresh_control){.close_busy = 1};
    assert(cuptiPmSamplingGetCounterAvailability(&avail) == 13);
    provider->close_removed = 1;
    check_reenable(provider);
    assert(provider->closes == 3);
}

static void check_fallback_availability(struct refresh_control *state) {
    MetricPlan plan = {0};
    PmSamplingGetCounterAvailability avail = {sizeof avail, NULL, 0, sizeof plan, (uint8_t *)&plan};
    *state = (struct refresh_control){.probe_zero = 1, .missing_on_query = 1, .error = -ENODEV};
    assert(cuptiPmSamplingGetCounterAvailability(&avail) == 27);
    assert(!plan.mask && !state->closes && state->queries == 1);
    *state = (struct refresh_control){.probe_zero = 1, .error = -EIO, .close_busy = 1};
    assert(cuptiPmSamplingGetCounterAvailability(&avail) == 27);
    assert(!plan.mask && state->closes == 1);
    assert(state->generation == 1 && !state->close_busy);
    state->generation = 2;
    state->error = 0;
    assert(!cuptiFinalize() && state->closes == 1);
    assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
    assert(!cuptiPmSamplingGetCounterAvailability(&avail) && plan.mask && state->closes == 1);
    assert(!external_close(0));

    for (int action = 0; action < 3; ++action) {
        *state = (struct refresh_control){.probe_zero = 1, .close_busy = 1};
        PmSamplingEnable enable = {sizeof enable, NULL, 0, NULL};
        assert(cuptiPmSamplingGetCounterAvailability(&avail) == 13 && plan.mask);
        assert(state->queries == 2 && state->closes == 1);
        state->generation = 2; // Same DRAM rate, different owner.
        state->error = -EIO;
        plan.mask = 0;
        assert(cuptiPmSamplingGetCounterAvailability(&avail) == 27 && !plan.mask);
        state->error = -EBUSY;
        assert(cuptiPmSamplingEnable(&enable) == 13 && !enable.pPmSamplingObject);
        assert(state->queries == 4 && state->snapshots == 1 && state->closes == 1);
        state->error = 0;
        if (action == 0) {
            assert(!cuptiPmSamplingGetCounterAvailability(&avail) && plan.mask);
        } else if (action == 1) {
            assert(!cuptiPmSamplingEnable(&enable));
            PmSamplingDisable disable = {sizeof disable, NULL, enable.pPmSamplingObject};
            assert(!cuptiPmSamplingDisable(&disable));
        } else {
            assert(!cuptiFinalize());
            assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
        }
        // A fresh probe borrows the replacement without another pending retry.
        assert(!cuptiPmSamplingGetCounterAvailability(&avail));
        assert(state->queries == 5 && state->closes == 1);
        assert(!external_close(0));
    }
    *state = (struct refresh_control){0};
}

static void check_finalize_retry(void) {
    void *lib = dlopen("librupti.so", RTLD_NOW);
    assert(lib);
    struct refresh_control *provider = dlsym(lib, "pm_refresh");
    assert(provider);
    assert(!dlsym(lib, "rupti_pm_auto_open_peaks") && !dlsym(lib, "rupti_pm_auto_close_gen"));
    assert(dlsym(lib, "rupti_pm_peaks") && !dlsym(lib, "rupti_pm_stream_stop_gen"));
    external_close = dlsym(lib, "rupti_pm_auto_close");
    assert(external_close);
    check_fallback_availability(provider);
    check_pending_close(provider);
    *provider = (struct refresh_control){.error = -EBUSY, .close_busy = 1};
    PmSamplingEnable enable = {sizeof enable, NULL, REFRESH_GPU, NULL};
    assert(cuptiPmSamplingEnable(&enable) == 13 && !enable.pPmSamplingObject);
    assert(provider->generation == 1 && provider->closes == 1 && !provider->close_busy);
    provider->generation = 2;
    provider->error = 0;
    assert(!cuptiFinalize() && provider->closes == 1);
    assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
    check_reenable(provider);

    *provider = (struct refresh_control){.stop_busy = 1};
    MetricPlan sm = {0x52555032, 1};
    void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&sm);
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    assert(cuptiPmSamplingStop(&stop) == 13 && provider->generation == 1);
    assert(provider->stops == 1 && !provider->drains);
    provider->generation = 2;
    assert(cuptiPmSamplingStop(&stop) == 27 && provider->queries == 4);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(provider->stops == 1 && !provider->drains && !provider->closes);
    check_reenable(provider);

    *provider = (struct refresh_control){.stop_busy = 1};
    MetricPlan plan = {0x52555032, 1u << 3};
    start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
    start_peak_stream(DISCRETE_GPU, (uint8_t *)&plan);
    assert(cuptiFinalize() == 13 && provider->stops == 1 && !provider->closes);
    // The later slot was released and initialization survived the failed Finalize.
    PmSamplingEnable other = {sizeof other, NULL, DISCRETE_GPU, NULL};
    assert(!cuptiPmSamplingEnable(&other));
    assert(!cuptiFinalize() && provider->stops == 2 && provider->closes == 1);
    assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
    check_reenable(provider);

    *provider = (struct refresh_control){.close_busy = 1};
    start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
    assert(cuptiFinalize() == 13);
    assert(cuptiGetLastError() == 13);
    assert(cuptiGetLastError() == 0);
    assert(provider->stops == 1 && provider->closes == 1);
    PmSamplingEnable same = {sizeof same, NULL, REFRESH_GPU, NULL};
    assert(cuptiPmSamplingEnable(&same) == 12);
    assert(!cuptiFinalize() && provider->stops == 1 && provider->closes == 2);
    assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
    check_reenable(provider);

    *provider = (struct refresh_control){0};
    start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
    provider->generation = 2;
    assert(!cuptiFinalize() && !provider->stops && !provider->closes);
    assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
    check_reenable(provider);
    assert(!dlclose(lib));
}

enum tail_event { REPLACE_ON_STOP, REPLACE_AFTER_BUSY, REPLACE_ON_DRAIN, RETRY_AFTER_BUSY };

static void check_tail_race(uint8_t *config, struct refresh_control *provider, enum tail_event event) {
    *provider = (struct refresh_control){0};
    void *obj = start_peak_stream(REFRESH_GPU, config);
    struct { ImageHeader header; CounterSample samples[2]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 1};
    uint8_t saved[sizeof image];
    memcpy(saved, data, sizeof saved);
    assert(provider->generation == 1);
    int busy = event == REPLACE_AFTER_BUSY || event == RETRY_AFTER_BUSY;
    unsigned drained = event == REPLACE_ON_DRAIN;
    provider->after_stop = busy ? -EBUSY : 0;
    provider->replace_on_stop = event == REPLACE_ON_STOP;
    provider->replace_on_drain = drained;
    provider->lts = busy ? 300000 : 2000000;
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    assert(!cuptiPmSamplingStop(&stop));
    assert(provider->drains == drained && provider->queries == 4 + 2 * drained);
    if (event == REPLACE_ON_STOP)
        assert(provider->generation == 2);
    provider->error = 0;
    if (event == RETRY_AFTER_BUSY) {
        assert(!cuptiPmSamplingDecodeData(&decode) && provider->drains == 2);
        assert(image.header.count == 1 && !decode.overflow && decode.decodeStopReason == 2);
        assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
        assert(provider->stops == 1 && provider->closes == 1);
        return;
    }
    provider->lts = 2000000;
    provider->generation = 2; // Same device and same 1,000,000 bytes/s.
    for (unsigned i = 0; i < 2; ++i) {
        assert(cuptiPmSamplingDecodeData(&decode) == 27);
        assert(!memcmp(saved, data, sizeof saved));
        assert(decode.decodeStopReason == 7 && decode.overflow == 1);
        assert(provider->drains == drained && provider->queries == 5 + 2 * drained + i);
        assert(cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, obj}) == 1);
    }
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(provider->stops == 1 && !provider->closes);
    check_reenable(provider);
}

static void check_refreshes(void *host, uint8_t *config) {
    void *provider = dlopen("librupti.so", RTLD_NOW);
    assert(provider);
    struct refresh_control *state = dlsym(provider, "pm_refresh");
    external_close = dlsym(provider, "rupti_pm_auto_close");
    assert(state && external_close);
    check_lost_stream(config, state, 0);
    check_lost_stream(config, state, 1);
    check_stop_race(config, state);
    check_idle_replacement(config, state, 0);
    check_idle_replacement(config, state, 1);
    check_before_start(config, state);
    check_failed_start(config, state);
    check_enable_error(state, -ENODEV, 0);
    check_enable_error(state, -ENOSYS, 0);
    check_enable_error(state, -EBUSY, 1);
    check_overflow_owner(state);
    check_stopped_overflow_tail(config, state, 0);
    check_stopped_overflow_tail(config, state, 1);
    check_round_owner(config, state, 1);
    check_round_owner(config, state, 0);
    check_buffered_fallback(config, state, 1);
    check_buffered_fallback(config, state, 0);
    check_deferred_tail(config, state, DURING_EMPTY);
    check_deferred_tail(config, state, REPLACED);
    check_deferred_tail(config, state, REPLACED_EMPTY);
    MetricPlan sm = {0x52555032, 1};
    check_deferred_tail((uint8_t *)&sm, state, REPLACED);
    check_deferred_tail((uint8_t *)&sm, state, DURING_DRAIN);
    check_deferred_tail((uint8_t *)&sm, state, BUSY_AFTER_DRAIN);
    check_query_error(config, state);
    check_disable_retry(config, state);
    check_dram_only(state, throughput[5], 3);
    check_dram_only(state, throughput[3], 9);
    check_dram_only(state, throughput[4], 10);
    check_busy_stop(config, state, 0);
    check_busy_stop(config, state, 1);
    assert(dlsym(provider, "rupti_pm_peaks") && !dlsym(provider, "rupti_pm_stream_drain_gen"));
    check_tail_race((uint8_t *)&sm, state, REPLACE_ON_STOP);
    check_tail_race(config, state, REPLACE_ON_STOP);
    check_tail_race(config, state, REPLACE_AFTER_BUSY);
    check_tail_race(config, state, REPLACE_ON_DRAIN);
    check_tail_race(config, state, RETRY_AFTER_BUSY);
    check_final_peak(config, 0, 0, state);
    check_final_peak(config, -EBUSY, 0, state);
    check_final_peak(config, -ENODEV, 0, state);
    check_final_peak(config, -EBUSY, 1, state);
    check_partial_drain(config, state);
    check_dma_permission(config, state);
    check_failed_refresh(config, state);
    check_sm_only(host, -ENODEV, state);
    check_sm_only(host, -EBUSY, state);
    check_sm_only(host, -EAGAIN, state);
    assert(!dlclose(provider));
}

static void check_session_peaks(void *h, uint8_t *config) {
    struct { ImageHeader header; CounterSample samples[2]; } images[2] = {0};
    for (unsigned unified = 0; unified <= 1; ++unified) {
        uint64_t dram = unified ? 0 : 1800000;
        void *obj = start_peak_stream(unified ? UNIFIED_GPU : DISCRETE_GPU, config);
        assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
        if (unified) {
            // Same plan, different session. Preserve the old image and pending sample.
            uint8_t saved[sizeof images[0]];
            memcpy(saved, &images[0], sizeof saved);
            PmSamplingDecodeData mixed = {sizeof mixed, NULL, obj, (uint8_t *)&images[0],
                                          sizeof images[0], 7, 1};
            assert(cuptiPmSamplingDecodeData(&mixed) == 1);
            assert(mixed.decodeStopReason == 7 && mixed.overflow == 1);
            assert(!memcmp(saved, &images[0], sizeof saved));
            assert(images[0].header.count == 1 && images[0].header.peak_dram_bps == 1800000);
        }
        uint8_t *data = (uint8_t *)&images[unified];
        PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof images[0], data};
        assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
        ImageHeader *header = &images[unified].header;
        assert(!header->session && !header->count);
        header->peak_dram_bps = header->peak_lts_sps = UINT64_MAX;
        PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof images[0], 0, 0};
        assert(!cuptiPmSamplingDecodeData(&decode));
        assert(header->count == 1 && header->session && header->peak_dram_bps == dram);
        if (unified)
            assert(header->session != images[0].header.session);
        assert(!cuptiPmSamplingDecodeData(&decode)); // Completed session is a no-op.
        assert(!(header->session & SESSION_UNBOUNDED));
        const char *metrics[] = {throughput[5], throughput[0]};
        double values[] = {-1, -1};
        ProfilerHostEvaluateToGpuValues eval = {sizeof eval, NULL, h, data, sizeof images[0],
                                                0, metrics, 2, values};
        assert(!cuptiProfilerHostEvaluateToGpuValues(&eval));
        // throughput[5] reads words[3] as sectors: 90 * 32 bytes in
        // 100 us against a 1.8 MB/s peak clamps to 100%; unified has
        // no DRAM peak, so it stays 0.
        assert(values[0] == (unified ? 0 : 100) && values[1] == 50);
        assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    }
}

static void check_full_image_peaks(void *h, uint8_t *config) {
    void *obj = start_peak_stream(FULL_IMAGE_GPU, config);
    struct { ImageHeader header; CounterSample sample; } image;
    _Static_assert(sizeof image == 136, "one-sample image");
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 0, 0};
    const char *metrics[] = {throughput[0], throughput[5]};
    double values[2];
    ProfilerHostEvaluateToGpuValues eval = {sizeof eval, NULL, h, data, sizeof image,
                                            0, metrics, 2, values};
    // The second drain raises LTS while the first sample still fills the image.
    uint8_t saved[sizeof image];
    for (unsigned i = 0; i < 2; ++i) {
        decode.decodeStopReason = 0;
        assert(!cuptiPmSamplingDecodeData(&decode));
        assert(decode.decodeStopReason == 1 && !decode.overflow);
        assert(image.header.count == 1 && image.header.peak_lts_sps == 300000);
        if (i == 0)
            memcpy(saved, data, sizeof image);
        else
            assert(!memcmp(saved, data, sizeof image));
        values[0] = values[1] = -1;
        assert(!cuptiProfilerHostEvaluateToGpuValues(&eval));
        // throughput[5] reads words[3] as sectors: seq*50 * 32 bytes
        // in 100 us exceeds the 1.8 MB/s DRAM peak, so it clamps.
        assert(values[0] == 50 && values[1] == 100);
    }
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(image.header.count == 1 && image.header.peak_lts_sps == 2000000);
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_stopped_dma_peaks(uint8_t *config) {
    void *obj = start_peak_stream(BACKLOG_GPU, config);
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    // Stop drains 16 batches. Only the last batch raises the LTS peak.
    static struct { ImageHeader header; CounterSample samples[BACKLOG]; } image;
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 0, 0};
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(!decode.overflow && image.header.count == 16 * 256 - 1);
    assert(decode.decodeStopReason == 0 && image.header.peak_lts_sps == 300000);
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(!decode.overflow && decode.decodeStopReason == 2 && image.header.count == BACKLOG - 1);
    assert(image.header.peak_lts_sps == 2000000);
    assert(!cuptiPmSamplingDecodeData(&decode)); // No further query after ring release.
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static pthread_barrier_t barrier;

static void *stream(void *arg) {
    uintptr_t gpu = (uintptr_t)arg;
    ProfilerHostInitialize host = {sizeof host, NULL, 1, "GB100", NULL, NULL};
    assert(!cuptiProfilerHostInitialize(&host));
    void *h = host.pHostObject;
    ProfilerHostConfigAddMetrics metrics = {sizeof metrics, NULL, h, names, 4};
    assert(!cuptiProfilerHostConfigAddMetrics(&metrics));
    ProfilerHostConfigAddMetrics peaks = {sizeof peaks, NULL, h, throughput, 9};
    assert(!cuptiProfilerHostConfigAddMetrics(&peaks));
    uint8_t config[sizeof(MetricPlan)];
    ProfilerHostGetConfigImage image = {sizeof image, NULL, h, sizeof config, config};
    assert(!cuptiProfilerHostGetConfigImage(&image));
    // The synthetic provider injects all 20 words for image evaluation.
    memcpy(config, &(MetricPlan){0x52555032, 0xfffff}, sizeof(MetricPlan));
    PmSamplingEnable enable = {sizeof enable, NULL, gpu, NULL};
    assert(!cuptiPmSamplingEnable(&enable));
    void *obj = enable.pPmSamplingObject;
    assert(cuptiPmSamplingEnable(&enable) == 12);
    PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof config, config,
                               2 * sizeof(CounterSample), 49999, 1, 0};
    assert(cuptiPmSamplingSetConfig(&set) == 1);
    set.samplingInterval = 100000001;
    assert(cuptiPmSamplingSetConfig(&set) == 1);
    set.samplingInterval = gpu ? 50000 : 1000000;
    assert(!cuptiPmSamplingSetConfig(&set));
    // Borrowed readers can size all snapshot words, including NVLink and stalls.
    PmSamplingGetCounterDataSize size = {sizeof size, NULL, obj, names, 20, 2, 0};
    assert(!cuptiPmSamplingGetCounterDataSize(&size));
    uint8_t data[sizeof(ImageHeader) + 2 * sizeof(CounterSample)];
    assert(size.counterDataSize == sizeof data && size.counterDataSize == 240);
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof data, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingStart start = {sizeof start, NULL, obj};
    assert(!cuptiPmSamplingStart(&start));
    pthread_barrier_wait(&barrier);
    if (!gpu) {
        pid_t pid = fork();
        assert(pid >= 0);
        if (!pid)
            // Start in a fork child is rejected: the parent owns the worker.
            _exit(cuptiPmSamplingStart(&start) == 1 ? 0 : 1);
        int status;
        assert(waitpid(pid, &status, 0) == pid && WIFEXITED(status) && !WEXITSTATUS(status));
    }
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof data, 0, 0};
    // Wait for the producer to wrap at least once, even on a loaded host.
    for (int i = 0; i < 50 && !decode.overflow; i++) {
        usleep(10000);
        assert(!cuptiPmSamplingDecodeData(&decode));
    }
    assert(decode.overflow);
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    assert(!cuptiPmSamplingStop(&stop));
    assert(!cuptiPmSamplingDecodeData(&decode));
    PmSamplingGetCounterDataInfo info = {sizeof info, NULL, data, sizeof data, 0, 0, 0};
    assert(!cuptiPmSamplingGetCounterDataInfo(&info));
    assert(info.numCompletedSamples == 2);
    uint64_t last = 0;
    for (unsigned i = 0; i < 2; ++i) {
        PmSamplingCounterDataGetSampleInfo sample = {sizeof sample, NULL, obj, data,
                                                     sizeof data, i, 0, 0};
        assert(!cuptiPmSamplingCounterDataGetSampleInfo(&sample));
        assert(sample.startTimestamp >= last && sample.startTimestamp % 100000 == gpu);
        assert(sample.endTimestamp - sample.startTimestamp == 100000);
        last = sample.endTimestamp;
    }
    // words[8..10] are raw 32-byte sectors: dram__bytes* evaluate at 32x.
    double x = gpu + 1, expected[] = {10*x, 20*x, 15*x, 50, 5*x, 50*x, 80*x, 75, 2880*x,
                                     1280*x, 1600*x, 11*x, 12*x, 13*x, 14*x, 15, 16, 17, 18, 19};
    double result[20] = {0};
    ProfilerHostEvaluateToGpuValues eval = {sizeof eval, NULL, h, data, sizeof data,
                                           0, names, 20, result};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&eval));
    for (unsigned i = 0; i < 20; ++i)
        assert(result[i] == expected[i]);
    // A polled interval cannot certify a throughput percentage.
    double values[9];
    for (unsigned i = 0; i < 9; ++i)
        values[i] = -1;
    ProfilerHostEvaluateToGpuValues pct = {sizeof pct, NULL, h, data, sizeof data,
                                          0, throughput, 9, values};
    assert(cuptiProfilerHostEvaluateToGpuValues(&pct) == 27);
    for (unsigned i = 0; i < 9; ++i)
        assert(values[i] == -1);
    // Disable must join a live producer even without Stop.
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(!cuptiPmSamplingEnable(&enable));
    obj = enable.pPmSamplingObject;
    set.pPmSamplingObject = start.pPmSamplingObject = obj;
    assert(!cuptiPmSamplingSetConfig(&set));
    assert(!cuptiPmSamplingStart(&start));
    // Reconfiguring or double-starting while sample_worker is live must return 1 without aliasing.
    assert(cuptiPmSamplingSetConfig(&set) == 1);
    assert(cuptiPmSamplingStart(&start) == 1);
    PmSamplingDisable disable = {sizeof disable, NULL, obj};
    assert(!cuptiPmSamplingDisable(&disable));
    assert(cuptiPmSamplingStart(&start) == 19);
    ProfilerHostDeinitialize release = {sizeof release, NULL, h};
    assert(!cuptiProfilerHostDeinitialize(&release));
    return NULL;
}

static uint64_t monotonic_ns(void) {
    struct timespec t;
    assert(!clock_gettime(CLOCK_MONOTONIC, &t));
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

static void check_missing_clock(U gpu) {
    PmSamplingEnable enable = {sizeof enable, NULL, gpu, NULL};
    assert(!cuptiPmSamplingEnable(&enable));
    void *obj = enable.pPmSamplingObject;
    MetricPlan plan = {0x52555032, 1};
    PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                               4096, 100000000, 0, 0};
    assert(cuptiPmSamplingSetConfig(&set) == 27);
    set.triggerMode = 1;
    assert(!cuptiPmSamplingSetConfig(&set));
    if (gpu == 0) {
        // A borrowed collector sleeps in the polling worker until Stop.
        PmSamplingStart start = {sizeof start, NULL, obj};
        PmSamplingStop stop = {sizeof stop, NULL, obj};
        assert(!cuptiPmSamplingStart(&start));
        usleep(10000);
        uint64_t before = monotonic_ns();
        assert(!cuptiPmSamplingStop(&stop));
        assert(monotonic_ns() - before < 50000000);
        uint8_t data[sizeof(ImageHeader) + sizeof(CounterSample)];
        PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof data, data};
        assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
        PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof data, 0, 0};
        assert(!cuptiPmSamplingDecodeData(&decode));
        PmSamplingGetCounterDataInfo info = {sizeof info, NULL, data, sizeof data, 0, 0, 0};
        assert(!cuptiPmSamplingGetCounterDataInfo(&info));
        assert(!decode.overflow && info.numCompletedSamples == 1);
    }
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_auto_dma(void) {
    void *provider = dlopen("librupti.so", RTLD_NOW | RTLD_GLOBAL);
    assert(provider);
    int (*state)(U, U) = dlsym(provider, "pm_state");
    assert(state);
    // Attribute query failure, zero rate and negative rate.
    for (U gpu = 7; gpu <= 9; ++gpu)
        check_missing_clock(gpu);
    for (U gpu = 5; gpu <= 6; ++gpu) {
        U starts = 0;
        for (U mode = 0; mode <= 1; ++mode) {
            PmSamplingEnable enable = {sizeof enable, NULL, gpu, NULL};
            assert(!cuptiPmSamplingEnable(&enable));
            void *obj = enable.pPmSamplingObject;
            MetricPlan plan = {0x52555032, 1};
            PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                                       4096, 100000, 2, 0};
            assert(cuptiPmSamplingSetConfig(&set) == 1);
            set.triggerMode = mode;
            set.samplingInterval = mode ? 100000001 : 200000002;
            assert(cuptiPmSamplingSetConfig(&set) == 1);
            // 100 ms in nanoseconds or cycles at 2 GHz.
            set.samplingInterval = mode ? 100000000 : 200000000;
            assert(!cuptiPmSamplingSetConfig(&set));
            PmSamplingStart start = {sizeof start, NULL, obj};
            PmSamplingStop stop = {sizeof stop, NULL, obj};
            if (gpu == 5) {
                assert(cuptiPmSamplingStart(&start) == 27);
                assert(state(gpu, ++starts));
                assert(cuptiPmSamplingStop(&stop) == 1);
                assert(cuptiPmSamplingStart(&start) == 27);
                assert(state(gpu, ++starts));
            } else {
                assert(!cuptiPmSamplingStart(&start));
                assert(state(gpu, ++starts));
                assert(!cuptiPmSamplingStop(&stop));
                uint8_t data[sizeof(ImageHeader) + sizeof(CounterSample)];
                PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof data, data};
                assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
                PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof data, 0, 0};
                assert(!cuptiPmSamplingDecodeData(&decode));
                PmSamplingGetCounterDataInfo info = {sizeof info, NULL, data, sizeof data, 0, 0, 0};
                assert(!cuptiPmSamplingGetCounterDataInfo(&info));
                assert(info.numCompletedSamples == 0);
            }
            PmSamplingDisable disable = {sizeof disable, NULL, obj};
            assert(!cuptiPmSamplingDisable(&disable));
            assert(!state(gpu, starts));
        }
    }
    assert(!dlclose(provider));
}

static void check_minimal_driver(void) {
    int supported = 0;
    U mode = 1;
    assert(!cuptiDeviceSupported(2, &supported) && supported);
    Handle driver = dlopen("libcuda.so.1", RTLD_NOW | RTLD_LOCAL);
    assert(driver && !dlsym(driver, "cuDeviceGetAttribute"));
    assert(!cuptiDeviceSupported(1, &supported) && supported);
    assert(cuptiDeviceSupported(2, &supported) == 2);
    assert(!cuptiDeviceVirtualizationMode(1, &mode) && !mode);
    assert(cuptiDeviceVirtualizationMode(2, &mode) == 2);
    assert(!dlclose(driver));
}

static void check_host_pool(void) {
    ProfilerHostInitialize host = {sizeof host, NULL, 1, "GB100", NULL, NULL};
    void *objects[256];
    for (size_t i = 0; i < 256; ++i) {
        assert(!cuptiProfilerHostInitialize(&host));
        objects[i] = host.pHostObject;
        for (size_t j = 0; j < i; ++j) assert(objects[i] != objects[j]);
    }
    assert(cuptiProfilerHostInitialize(&host) == 12);
    for (size_t i = 256; i; --i) {
        ProfilerHostDeinitialize close = {sizeof close, NULL, objects[i-1]};
        assert(!cuptiProfilerHostDeinitialize(&close));
        assert(cuptiProfilerHostDeinitialize(&close) == 19);
    }
}

static void check_host_plans(struct refresh_control *state) {
    ProfilerHostInitialize host = {sizeof host, NULL, 1, "unknown", NULL, NULL};
    assert(cuptiProfilerHostInitialize(&host) == 46);
    const char *invalid[] = {NULL, "", (const char *)UINTPTR_MAX, (const char *)1};
    for (size_t i = 0; i < sizeof invalid / sizeof *invalid; ++i) {
        host.pChipName = invalid[i];
        assert(cuptiProfilerHostInitialize(&host) == 1 && !host.pHostObject);
    }
    host.pChipName = "UNKNOWN_CHIP";
    assert(cuptiProfilerHostInitialize(&host) == 46 && !host.pHostObject);
    host.pChipName = "GH100";
    MetricPlan available = {0, 1};
    host.pCounterAvailabilityImage = (uint8_t *)&available;
    assert(cuptiProfilerHostInitialize(&host) == 27);
    available.signature = 0x52555032;
    assert(!cuptiProfilerHostInitialize(&host));
    void *h = host.pHostObject;
    available.mask = 0xfffff; // The mask must have been copied.
    ProfilerHostConfigAddMetrics add = {sizeof add, NULL, h, names+1, 1};
    assert(cuptiProfilerHostConfigAddMetrics(&add) == 27);
    add.ppMetricNames = names;
    assert(!cuptiProfilerHostConfigAddMetrics(&add));
    ProfilerHostDeinitialize close = {sizeof close, NULL, h};
    assert(!cuptiProfilerHostDeinitialize(&close));

    host.pChipName = "GH100";
    host.pCounterAvailabilityImage = NULL;
    MetricPlan plan = {0};
    ProfilerHostGetConfigImage image = {sizeof image, NULL, NULL, sizeof plan, (uint8_t *)&plan};
    ProfilerHostGetNumOfPasses passes = {sizeof passes, NULL, sizeof plan, (uint8_t *)&plan, 0};
    const char *duration = "gpu__time_duration.sum";
    for (unsigned i = 4; i <= 5; ++i) {
        assert(!cuptiProfilerHostInitialize(&host));
        add.pHostObject = close.pHostObject = image.pHostObject = host.pHostObject;
        add.ppMetricNames = &duration;
        assert(!cuptiProfilerHostConfigAddMetrics(&add));
        assert(!cuptiProfilerHostGetConfigImage(&image) && plan.mask == 16);
        add.ppMetricNames = names + i;
        assert(!cuptiProfilerHostConfigAddMetrics(&add));
        assert(!cuptiProfilerHostGetConfigImage(&image) && plan.mask == (i == 4 ? 2u : 128u));
        assert(!cuptiProfilerHostGetNumOfPasses(&passes) && passes.numOfPasses == 1);

        // Start on a provider without elapsed and evaluate duration alone
        // from the resulting image, which carries no slot 4.
        *state = (struct refresh_control){.supported = plan.mask};
        void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
        assert(state->required_mask == plan.mask);
        PmSamplingGetCounterDataSize size = {sizeof size, NULL, obj, &duration, 1, 2, 0};
        assert(!cuptiPmSamplingGetCounterDataSize(&size));
        assert(size.counterDataSize == sizeof(ImageHeader) + 2 * sizeof(CounterSample));
        uint8_t data[sizeof(ImageHeader) + 2 * sizeof(CounterSample)];
        PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof data, data};
        assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
        PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof data, 0, 0};
        assert(!cuptiPmSamplingDecodeData(&decode));
        double ns = -1;
        ProfilerHostEvaluateToGpuValues eval = {
            sizeof eval, NULL, host.pHostObject, data, sizeof data, 0, &duration, 1, &ns};
        assert(!cuptiProfilerHostEvaluateToGpuValues(&eval) && ns == 100000);
        assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));

        add.ppMetricNames = names;
        // names[0] (unit 0) pairs with the tensor unit 3 on opposite
        // banks via combo 6, so it now joins the i == 4 plan; the
        // l1tex unit 2 plan still conflicts on the sm0 bank.
        assert(cuptiProfilerHostConfigAddMetrics(&add) == (i == 4 ? 0 : 27));
        assert(!cuptiProfilerHostGetConfigImage(&image)
               && plan.mask == (i == 4 ? 3u : 128u));
        assert(!cuptiProfilerHostDeinitialize(&close));
    }
    assert(!cuptiProfilerHostInitialize(&host));
    add.pHostObject = close.pHostObject = host.pHostObject;
    const char *conflict[] = {names[0], names[5]};
    add.ppMetricNames = conflict;
    add.numMetrics = 2;
    assert(cuptiProfilerHostConfigAddMetrics(&add) == 27);
    const char *mixed[] = {names[11], names[6]};
    add.ppMetricNames = mixed;
    assert(cuptiProfilerHostConfigAddMetrics(&add) == 27);
    assert(!cuptiProfilerHostDeinitialize(&close));

    available.mask = 0x66ff;
    for (unsigned i = 0; i < 4; ++i) {
        host.pChipName = (i & 1) ? "GB10" : "GB20B";
        host.pCounterAvailabilityImage = i < 2 ? NULL : (uint8_t *)&available;
        assert(!cuptiProfilerHostInitialize(&host));
        add.pHostObject = close.pHostObject = image.pHostObject = host.pHostObject;
        add.ppMetricNames = names + 8; // dram__bytes.sum alone
        add.numMetrics = 1;
        assert(cuptiProfilerHostConfigAddMetrics(&add) == 27);
        add.ppMetricNames = names + 6;
        assert(!cuptiProfilerHostConfigAddMetrics(&add));
        add.ppMetricNames = names + 8;
        assert(cuptiProfilerHostConfigAddMetrics(&add) == 27);
        assert(!cuptiProfilerHostGetConfigImage(&image) && plan.mask == 4);
        assert(!cuptiProfilerHostDeinitialize(&close));
    }

    // Index 6 uses the desktop mask. Keep the old discovery spelling usable.
    const char *chips[] = {"GB203", "GB103", "GA100"};
    for (unsigned i = 0; i < 3; ++i) {
        host.pChipName = chips[i];
        host.pCounterAvailabilityImage = (uint8_t *)&available;
        assert(!cuptiProfilerHostInitialize(&host));
        add.pHostObject = close.pHostObject = host.pHostObject;
        add.ppMetricNames = names + 8;
        assert(cuptiProfilerHostConfigAddMetrics(&add) == (i == 2 ? 27 : 0));
        assert(!cuptiProfilerHostDeinitialize(&close));
    }

    PmSamplingEnable enable = {sizeof enable, NULL, REFRESH_GPU, NULL};
    const int masks[] = {0x66ff, 0xf7, 0xfffff, 0x80};
    for (unsigned i = 0; i < 4; ++i) {
        *state = (struct refresh_control){.supported = masks[i]};
        assert(!cuptiPmSamplingEnable(&enable));
        void *obj = enable.pPmSamplingObject;
        const char *unknown = "unknown__metric.sum";
        PmSamplingGetCounterDataSize size = {sizeof size, NULL, obj, &unknown, 1, 2, SIZE_MAX};
        assert(cuptiPmSamplingGetCounterDataSize(&size) == 27 && size.counterDataSize == SIZE_MAX);
        size.pMetricNames = i == 2 ? mixed : conflict;
        size.numMetrics = 2;
        assert(cuptiPmSamplingGetCounterDataSize(&size) == 27 && size.counterDataSize == SIZE_MAX);
        size.pMetricNames = &duration;
        size.numMetrics = 1;
        assert(!cuptiPmSamplingGetCounterDataSize(&size) && size.counterDataSize == 240);
        assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    }

    *state = (struct refresh_control){.supported = 0xfffff};
    enable = (PmSamplingEnable){sizeof enable, NULL, REFRESH_GPU, NULL};
    assert(!cuptiPmSamplingEnable(&enable));
    void *obj = enable.pPmSamplingObject;
    PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                               4096, 100000, 1, 0};
    for (unsigned i = 0; i < 2; ++i) {
        plan.mask = i ? 0x804 : 0x81;
        assert(cuptiProfilerHostGetNumOfPasses(&passes) == 27);
        assert(cuptiPmSamplingSetConfig(&set) == 27);
    }
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    *state = (struct refresh_control){.supported = 0xf7};
    assert(!cuptiPmSamplingEnable(&enable));
    set.pPmSamplingObject = enable.pPmSamplingObject;
    plan.mask = 8;
    assert(cuptiPmSamplingSetConfig(&set) == 27);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, enable.pPmSamplingObject}));
}

static void check_discovery(void) {
    check_host_pool();
    static const char *const expected[] = {
        "GA100", "AD102", "AD103", "GH100", "GB100", "GB110", "GB203", "GB202", "GB20B", "GB10"
    };
    ProfilerHostGetSupportedChips chips = {.structSize = sizeof chips};
    assert(!cuptiProfilerHostGetSupportedChips(&chips));
    assert(chips.numChips == sizeof expected / sizeof *expected);
    ProfilerHostGetMaxNumHardwareMetricsPerPass max = {.structSize = sizeof max, .profilerType = 2};
    assert(cuptiProfilerHostGetMaxNumHardwareMetricsPerPass(&max) == 1);
    max.profilerType = 0;
    assert(cuptiProfilerHostGetMaxNumHardwareMetricsPerPass(&max) == 27);
    max.profilerType = 1;
    assert(!cuptiProfilerHostGetMaxNumHardwareMetricsPerPass(&max) && max.maxMetricsPerPass == 20);
    for (size_t i = 0; i < chips.numChips; ++i) {
        max.pChipName = chips.ppChipNames[i];
        assert(!strcmp(max.pChipName, expected[i]));
        max.maxMetricsPerPass = 0;
        assert(!cuptiProfilerHostGetMaxNumHardwareMetricsPerPass(&max) && max.maxMetricsPerPass == 20);
    }
    max.pChipName = "unsupported";
    assert(cuptiProfilerHostGetMaxNumHardwareMetricsPerPass(&max) == 46);
    assert(cuptiGetLastError() == 46 && !cuptiGetLastError());
    max.profilerType = 3;
    assert(cuptiProfilerHostGetMaxNumHardwareMetricsPerPass(&max) == 1);

    ProfilerHostInitialize host = {sizeof host, NULL, 1, "GB100", NULL, NULL};
    assert(!cuptiProfilerHostInitialize(&host));
    void *h = host.pHostObject;
    ProfilerHostGetBaseMetrics bases = {.structSize = sizeof bases, .pHostObject = h};
    ProfilerHostGetSubMetrics sub = {.structSize = sizeof sub, .pHostObject = h};
    ProfilerHostGetMetricProperties prop = {
        .structSize = 59, .pHostObject = h, .pMetricName = "lts__t_sector_hit_rate.pct"
    };
    assert(cuptiProfilerHostGetMetricProperties(&prop) == 1);
    prop.structSize = 60; // CUDA 12.9 STRUCT_SIZE through metricType
    assert(!cuptiProfilerHostGetMetricProperties(&prop) && prop.metricType == 1);
    assert(*prop.pDescription && *prop.pHwUnit && *prop.pDimUnit);
    prop.structSize = sizeof prop;
    size_t total = 0;
    for (U type = 0; type <= 2; ++type) {
        bases.metricType = sub.metricType = type;
        assert(!cuptiProfilerHostGetBaseMetrics(&bases) && bases.numMetrics);
        if (type == 2) assert(bases.numMetrics == 9);
        for (size_t i = 0; i < bases.numMetrics; ++i) {
            prop.pMetricName = sub.pMetricName = bases.ppMetricNames[i];
            assert(!cuptiProfilerHostGetMetricProperties(&prop) && prop.metricType == type);
            assert(*prop.pDescription && *prop.pHwUnit && *prop.pDimUnit);
            assert(!cuptiProfilerHostGetSubMetrics(&sub) && sub.numOfSubmetrics);
            for (size_t j = 0; j < sub.numOfSubmetrics; ++j) {
                char full[128];
                const char *suffix = sub.ppSubMetrics[j];
                assert(*suffix == '.' && strlen(sub.pMetricName) + strlen(suffix) < sizeof full);
                strcpy(full, sub.pMetricName);
                strcat(full, suffix);
                prop.pMetricName = full;
                assert(!cuptiProfilerHostGetMetricProperties(&prop) && prop.metricType == type);
                assert(*prop.pDescription && *prop.pHwUnit && *prop.pDimUnit);
                // Provider-only words remain discoverable. Pair each with
                // LTS to catch partial coverage of a periodic request.
                ProfilerHostInitialize one = {sizeof one, NULL, 1, "GB100", NULL, NULL};
                assert(!cuptiProfilerHostInitialize(&one));
                const char *pair[] = {names[6], prop.pMetricName};
                ProfilerHostConfigAddMetrics add = {sizeof add, NULL, one.pHostObject, pair, 2};
                int provider_only = !strncmp(full, "nvl", 3) || !strncmp(full, "smsp__", 6)
                                    || !strcmp(full, names[7]);
                assert(cuptiProfilerHostConfigAddMetrics(&add) == (provider_only ? 27 : 0));
                ProfilerHostDeinitialize release = {sizeof release, NULL, one.pHostObject};
                assert(!cuptiProfilerHostDeinitialize(&release));
                ++total;
            }
        }
    }
    assert(total == 83);
    sub.metricType = 0;
    sub.pMetricName = "lts__t_sectors";
    assert(!cuptiProfilerHostGetSubMetrics(&sub) && sub.numOfSubmetrics == 3);
    assert(!strcmp(sub.ppSubMetrics[0], ".sum"));
    assert(!strcmp(sub.ppSubMetrics[1], ".avg.pct_of_peak_sustained_elapsed"));
    prop.pMetricName = "lts__t_sectors.sum";
    assert(!cuptiProfilerHostGetMetricProperties(&prop) && !strcmp(prop.pDimUnit, "sector"));
    prop.pMetricName = "lts__t_sectors.avg.pct_of_peak_sustained_elapsed";
    assert(!cuptiProfilerHostGetMetricProperties(&prop) && !strcmp(prop.pDimUnit, "percent"));
    prop.pMetricName = "dram__throughput.avg.pct_of_peak_sustained_elapsed";
    assert(!cuptiProfilerHostGetMetricProperties(&prop) && !strcmp(prop.pDimUnit, "percent"));
    // Exact dimensions for every new metric (IDs 42..=57), including the
    // deduplicated tensor avg, which is now canonical ID 5.
    {
        static const struct { const char *name; const char *dim; } dims[] = {
            {"sm__pipe_tensor_cycles_active.avg.pct_of_peak_sustained_elapsed", "percent"},
            {"sm__pipe_tensor_cycles_active_realtime.avg.pct_of_peak_sustained_elapsed", "percent"},
            {"sm__pipe_tensor_cycles_active.sum.per_second", "cycle/second"},
            {"sm__warps_active.avg.pct_of_peak_sustained_elapsed", "percent"},
            {"sm__warps_active.sum.per_second", "warp/second"},
            {"sm__cycles_elapsed.sum.per_second", "cycle/second"},
            {"sm__inst_issued.sum.per_second", "instruction/second"},
            {"l1tex__t_sectors.sum.per_second", "sector/second"},
            {"lts__t_sectors.sum.per_second", "sector/second"},
            {"dram__sectors.sum.per_second", "sector/second"},
            {"dram__sectors_read.sum.per_second", "sector/second"},
            {"dram__sectors_write.sum.per_second", "sector/second"},
            {"dramc__sectors.sum.per_second", "sector/second"},
            {"dramc__sectors_read.sum.per_second", "sector/second"},
            {"dramc__sectors_write.sum.per_second", "sector/second"},
            {"pcie__bytes.sum.per_second", "byte/second"},
            {"lts__t_bytes.sum.per_second", "byte/second"},
            {"l1tex__t_bytes.sum.per_second", "byte/second"},
            {"dram__bytes.sum.per_second", "byte/second"},
            {"dram__bytes_read.sum.per_second", "byte/second"},
            {"dram__bytes_write.sum.per_second", "byte/second"},
            {"nvlrx__bytes.sum.per_second", "byte/second"},
            {"nvltx__bytes.sum.per_second", "byte/second"},
            {"pcie__read_bytes.sum.per_second", "byte/second"},
            {"pcie__write_bytes.sum.per_second", "byte/second"},
            {"sm__cycles_active.sum.per_second", "cycle/second"},
            {"sm__cycles_active.avg.pct_of_peak_sustained_elapsed", "percent"},
            {"sm__cycles_elapsed.avg.per_second", "cycle/second"},
            {"sm__warps_active.avg.pct_of_peak_sustained_active", "percent"},
            {"sm__issue_active.avg.pct_of_peak_sustained_elapsed", "percent"},
        };
        for (size_t i = 0; i < sizeof dims / sizeof *dims; ++i) {
            prop.pMetricName = dims[i].name;
            assert(!cuptiProfilerHostGetMetricProperties(&prop) && !strcmp(prop.pDimUnit, dims[i].dim));
        }
    }
    sub.pMetricName = prop.pMetricName = NULL;
    assert(cuptiProfilerHostGetSubMetrics(&sub) == 1);
    assert(cuptiProfilerHostGetMetricProperties(&prop) == 1);
    sub.pMetricName = prop.pMetricName = "sm__cycles_active.invalid";
    assert(cuptiProfilerHostGetSubMetrics(&sub) == 17);
    assert(cuptiProfilerHostGetMetricProperties(&prop) == 17);
    sub.metricType = 1;
    sub.pMetricName = "sm__cycles_active";
    assert(cuptiProfilerHostGetSubMetrics(&sub) == 17);
    bases.metricType = sub.metricType = 3;
    assert(cuptiProfilerHostGetBaseMetrics(&bases) == 1);
    assert(cuptiProfilerHostGetSubMetrics(&sub) == 1);
    assert(!cuptiProfilerHostDeinitialize(&(ProfilerHostDeinitialize){sizeof(ProfilerHostDeinitialize), NULL, h}));
    assert(cuptiProfilerHostGetBaseMetrics(&bases) == 19);
    assert(cuptiProfilerHostGetSubMetrics(&sub) == 19);
    assert(cuptiProfilerHostGetMetricProperties(&prop) == 19);

    uint8_t image = 0;
    ProfilerHostGetRangeName range = {sizeof range, NULL, NULL, 1, 0, "/", "untouched"};
    assert(cuptiProfilerHostGetRangeName(&range) == 1);
    range.pCounterDataImage = &image;
    range.counterDataImageSize = 0;
    assert(cuptiProfilerHostGetRangeName(&range) == 1);
    range.counterDataImageSize = 1;
    assert(cuptiProfilerHostGetRangeName(&range) == 27 && !range.pRangeName);
}

enum close_path { CHECKED_STOP, CHECKED_CLOSE, RETRY_CLOSE };

static void check_external_close(struct refresh_control *state, int finalize, enum close_path path) {
    *state = (struct refresh_control){.supported = 0x66ff, .track_fds = 1};
    MetricPlan plan = {0x52555032, finalize ? 1u : 1u << 3};
    void *obj = configure_stream(REFRESH_GPU, (uint8_t *)&plan, 4);
    PmSamplingStart start = {sizeof start, NULL, obj};
    mapped = unmapped = 0;
    track_start = 1;
    assert(!cuptiPmSamplingStart(&start) && mapped == 3 && !unmapped);
    PmSamplingDisable disable = {sizeof disable, NULL, obj};
    PmSamplingGetCounterAvailability avail = {sizeof avail, NULL, REFRESH_GPU, sizeof plan, (uint8_t *)&plan};
    assert(!cuptiPmSamplingGetCounterAvailability(&avail) && plan.mask == 0x66ff);
    state->close_removed = state->keep_on_error = 1;
    state->after_close = -EBUSY;
    assert(external_close(REFRESH_GPU) == -ENODEV);
    assert(state->gen_owned && !state->stops && state->closes == 1);
    plan.mask = 0;
    assert(cuptiPmSamplingGetCounterAvailability(&avail) == 13 && !plan.mask);
    if (path == RETRY_CLOSE) {
        state->stop_error = -ENODEV;
        unsigned before = state->queries;
        assert((finalize ? cuptiFinalize() : cuptiPmSamplingDisable(&disable)) == 13);
        assert(state->queries == before + 2 && state->gen_closes == 1 && state->stops == 1);
        assert(!state->unchecked_stops && state->gen_owned && !state->stopped && !unmapped);
        assert(cuptiPmSamplingStart(&start) == 13); // The close is pending on this handle.
        for (unsigned i = 0; i < 2; ++i)
            assert(fcntl(state->fds[i], F_GETFD) >= 0);
        state->stop_error = 0;
    }
    unsigned queries = state->queries;
    assert(!(finalize ? cuptiFinalize() : cuptiPmSamplingDisable(&disable)));
    track_start = 0;
    assert(state->queries == queries + (path != CHECKED_STOP));
    assert(state->gen_closes == 1u + (path == RETRY_CLOSE) && state->stops == state->gen_closes);
    assert(!state->unchecked_stops && unmapped == 3);
    assert(!state->gen_owned && state->closes == 2);
    for (unsigned i = 0; i < 2; ++i)
        assert(fcntl(state->fds[i], F_GETFD) == -1 && errno == EBADF);
    if (finalize)
        assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
}

static void check_partial_provider(void) {
    void *lib = dlopen("librupti.so", RTLD_NOW);
    assert(lib && dlsym(lib, "rupti_pm_auto_close_gen") && dlsym(lib, "rupti_pm_stream_stop"));
    assert(!dlsym(lib, "rupti_pm_stream_stop_gen"));
    struct refresh_control *state = dlsym(lib, "pm_refresh");
    external_close = dlsym(lib, "rupti_pm_auto_close");
    assert(state && external_close);
    for (int finalize = 0; finalize <= 1; ++finalize) {
        check_external_close(state, finalize, CHECKED_CLOSE);
        check_external_close(state, finalize, RETRY_CLOSE);
    }

    // Only busy peaks permit a checked close. Loss before or during it
    // frees the local handle without touching the replacement.
    for (int replace = 0; replace <= 1; ++replace) {
        *state = (struct refresh_control){0};
        MetricPlan plan = {0x52555032, 1};
        void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
        PmSamplingDisable disable = {sizeof disable, NULL, obj};
        state->error = -EIO;
        assert(cuptiPmSamplingDisable(&disable) == 27 && !state->gen_closes);
        if (replace) {
            state->error = -EBUSY;
            state->race = CLOSE_RACE;
        } else {
            state->error = 0;
            state->generation = 2;
        }
        assert(!cuptiPmSamplingDisable(&disable));
        assert(state->gen_closes == (unsigned)replace && state->rejected == state->gen_closes);
        assert(!state->unchecked_stops && !state->stops && !state->closes && state->generation == 2);
        check_reenable(state);
    }
    assert(!dlclose(lib));
}

static void check_idle_pending_close(struct refresh_control *state, int finalize) {
    *state = (struct refresh_control){.close_busy = 1};
    MetricPlan plan = {0x52555032, 1};
    void *obj = configure_stream(REFRESH_GPU, (uint8_t *)&plan, 4);
    PmSamplingDisable disable = {sizeof disable, NULL, obj};
    assert(cuptiPmSamplingDisable(&disable) == 13 && state->gen_closes == 1);
    PmSamplingEnable enable = {sizeof enable, NULL, REFRESH_GPU, NULL};
    assert(cuptiPmSamplingEnable(&enable) == 12 && !enable.pPmSamplingObject);
    assert(cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, obj}) == 13);
    PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                               4096, 100000, 1, 0};
    assert(cuptiPmSamplingSetConfig(&set) == 13 && !state->starts && !state->queries);
    assert(!(finalize ? cuptiFinalize() : cuptiPmSamplingDisable(&disable)));
    assert(state->gen_closes == 2 && !state->stops);
    if (finalize)
        assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
}

static void check_teardown_retry(struct refresh_control *state) {
    for (int published = 0; published <= 1; ++published) {
        *state = (struct refresh_control){.close_error = -ENODEV, .error = -EBUSY};
        MetricPlan plan = {0};
        PmSamplingGetCounterAvailability avail = {sizeof avail, NULL, REFRESH_GPU, sizeof plan, (uint8_t *)&plan};
        PmSamplingEnable enable = {sizeof enable, NULL, REFRESH_GPU, NULL};
        if (published) {
            assert(!cuptiPmSamplingEnable(&enable));
            PmSamplingDisable disable = {sizeof disable, NULL, enable.pPmSamplingObject};
            assert(cuptiPmSamplingDisable(&disable) == 13);
            assert(state->gen_closes == 1 && state->queries == 1);
            assert(cuptiPmSamplingGetCounterAvailability(&avail) == 13 && !plan.mask);
            assert(cuptiPmSamplingDisable(&disable) == 13);
        } else {
            assert(cuptiPmSamplingGetCounterAvailability(&avail) == 13 && plan.mask);
            assert(state->gen_closes == 1 && state->queries == 1);
            plan.mask = 0;
            assert(cuptiPmSamplingGetCounterAvailability(&avail) == 13 && !plan.mask);
        }
        assert(state->gen_closes == 2 && state->queries == 2 && state->atomic_opens == 1);
        assert(cuptiFinalize() == 13 && state->gen_closes == 3 && state->queries == 3);
        state->close_error = 0; // Peaks stay busy until the generation-bound close succeeds.
        assert(!cuptiFinalize() && state->gen_closes == 4 && state->queries == 3);
        assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
        state->error = 0;
        check_reenable(state);
    }
}

static void check_availability_close(struct refresh_control *state) {
    MetricPlan plan = {0};
    PmSamplingGetCounterAvailability avail = {sizeof avail, NULL, REFRESH_GPU, sizeof plan, (uint8_t *)&plan};
    PmSamplingEnable enable = {sizeof enable, NULL, REFRESH_GPU, NULL};
    ProfilerDeInitialize end = {sizeof end, NULL};
    for (int probe = 0; probe <= 1; ++probe) {
        *state = (struct refresh_control){.race = OPEN_RACE};
        assert((probe ? cuptiPmSamplingGetCounterAvailability(&avail) : cuptiPmSamplingEnable(&enable)) == 13);
        assert(!enable.pPmSamplingObject && !plan.mask && !state->queries && !state->gen_closes);
        check_reenable(state); // Retry borrows generation 2 without closing it.
        assert(state->snapshots == 2 && !state->gen_closes);
    }
    for (int action = 0; action < 4; ++action) {
        *state = (struct refresh_control){.close_error = -EBUSY};
        assert(cuptiPmSamplingGetCounterAvailability(&avail) == 13 && plan.mask);
        assert(state->gen_closes == 1 && !state->queries);
        int rc = action == 0 ? cuptiPmSamplingEnable(&enable) :
                 action == 1 ? cuptiFinalize() :
                 action == 2 ? cuptiProfilerDeInitialize(&end) : cuptiPmSamplingGetCounterAvailability(&avail);
        assert(rc == 13 && !enable.pPmSamplingObject);
        assert(state->gen_closes == 2 && state->snapshots == 1 && state->atomic_opens == 1);
        state->close_error = 0;
        if (action == 1 || action == 2) {
            assert(!(action == 1 ? cuptiFinalize() : cuptiProfilerDeInitialize(&end)));
            assert(state->gen_closes == 3);
            assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
        } else if (action == 3) {
            assert(!cuptiPmSamplingGetCounterAvailability(&avail));
            assert(state->gen_closes == 4);
        }
        check_reenable(state);
        assert(state->gen_closes == 4u + (action == 3));
    }
    *state = (struct refresh_control){.close_error = -EIO};
    assert(cuptiPmSamplingGetCounterAvailability(&avail) == 27);
    state->close_error = -ENODEV;
    state->error = -EBUSY;
    assert(cuptiPmSamplingEnable(&enable) == 13 && !enable.pPmSamplingObject);
    state->error = 0;
    assert(cuptiPmSamplingEnable(&enable) == 27); // Still live.
    assert(state->gen_closes == 3 && state->queries == 2 && state->snapshots == 1);
    state->close_error = 0;
    state->generation = 2;
    check_reenable(state); // Confirm replacement and borrow it.
    assert(state->gen_closes == 4 && state->queries == 3 && state->rejected == 1);
}

static void check_missing_peak_query(void) {
    void *lib = dlopen("librupti.so", RTLD_NOW);
    assert(lib && !dlsym(lib, "rupti_pm_peaks"));
    assert(dlsym(lib, "rupti_pm_auto_open_peaks") && dlsym(lib, "rupti_pm_auto_close_gen"));
    struct refresh_control *state = dlsym(lib, "pm_refresh");
    assert(state);
    MetricPlan plan = {0x52555032, 1};
    for (int action = 0; action < 3; ++action) {
        *state = (struct refresh_control){0};
        void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
        assert(state->starts == 1 && !state->atomic_opens);
        PmSamplingDisable disable = {sizeof disable, NULL, obj};
        ProfilerDeInitialize end = {sizeof end, NULL};
        int rc = action == 0 ? cuptiPmSamplingDisable(&disable) :
                 action == 1 ? cuptiProfilerDeInitialize(&end) : cuptiFinalize();
        assert(!rc && state->stops == 1 && state->closes == 1 && !state->gen_closes);
        if (action)
            assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
    }
    assert(!dlclose(lib));
}

static void check_live_generation(void *lib, struct refresh_control *state) {
    *state = (struct refresh_control){.lts = 300000};
    MetricPlan plan = {0x52555032, 1u << 2};
    void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
    struct { ImageHeader header; CounterSample samples[3]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));

    int (*stop)(uint32_t) = dlsym(lib, "rupti_pm_stream_stop");
    int (*drain)(uint32_t, rupti_full_snapshot *, size_t, size_t *, int *) =
        dlsym(lib, "rupti_pm_stream_drain");
    int (*start)(uint32_t, uint64_t) = dlsym(lib, "rupti_pm_stream_start");
    assert(stop && drain && start && state->gen_owned && !state->stopped);
    rupti_full_snapshot other = {.time = 42};
    size_t count = 7;
    int overflow = 8;
    assert(stop(REFRESH_GPU) == -EBUSY);
    assert(drain(REFRESH_GPU, &other, 1, &count, &overflow) == -EBUSY);
    assert(count == 7 && overflow == 8 && other.time == 42);
    assert(start(REFRESH_GPU, 100000) == -EBUSY);
    assert(!state->stopped && !state->stops && !state->drains && state->starts == 1);

    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 1};
    assert(!cuptiPmSamplingDecodeData(&decode) && !decode.overflow);
    assert(image.header.count == 1 && image.header.peak_lts_sps == 300000);
    assert(image.samples[0].start == 100000 && image.samples[0].end == 200000);
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    assert(state->stopped && state->stops == 1 && state->starts == 1 && state->gen_owned);
    assert(!cuptiPmSamplingDecodeData(&decode) && decode.decodeStopReason == 2 && !decode.overflow);
    assert(image.header.count == 2 && image.header.peak_lts_sps == 300000);
    assert(image.samples[0].start == 100000 && image.samples[0].end == 200000);
    assert(image.samples[1].start == 200000 && image.samples[1].end == 300000);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(!state->gen_owned && state->closes == 1);
}

static void check_stopped_generation(void *lib, struct refresh_control *state, int busy) {
    *state = (struct refresh_control){.stop_busy = busy, .drain_error = busy ? -EBUSY : 0,
                                      .restart_after_drain = 1};
    ProfilerHostInitialize host = {sizeof host, NULL, 1, "GH100", NULL, NULL};
    assert(!cuptiProfilerHostInitialize(&host));
    ProfilerHostConfigAddMetrics metrics = {sizeof metrics, NULL, host.pHostObject, throughput, 1};
    assert(!cuptiProfilerHostConfigAddMetrics(&metrics));
    MetricPlan plan = {0x52555032, 1u << 2};
    void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
    struct { ImageHeader header; CounterSample samples[2]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 1};
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    if (busy) {
        assert(cuptiPmSamplingStop(&stop) == 13 && state->stops == 1 && !state->drains);
    }
    assert(!cuptiPmSamplingStop(&stop) && state->stops == 1u + busy);
    assert(state->gen_drain_attempts == (busy ? 1u : 2u) && state->starts == 1);
    assert(cuptiPmSamplingStop(&stop) == 1);
    if (busy) {
        // Stop has disarmed the stream but its first checked drain was busy.
        int (*drain)(uint32_t, rupti_full_snapshot *, size_t, size_t *, int *) =
            dlsym(lib, "rupti_pm_stream_drain");
        int (*start)(uint32_t, uint64_t) = dlsym(lib, "rupti_pm_stream_start");
        assert(drain && start && state->gen_owned);
        rupti_full_snapshot other = {.time = 42};
        size_t count = 7;
        int overflow = 8;
        for (size_t cap = 0; cap <= 1; ++cap) {
            assert(drain(REFRESH_GPU, &other, cap, &count, &overflow) == -EBUSY);
            assert(count == 7 && overflow == 8 && other.time == 42);
            assert(start(REFRESH_GPU, 100000) == -EBUSY);
            assert(!state->drains && state->starts == 1);
        }
        assert(cuptiPmSamplingDecodeData(&decode) == 13 && !state->drains && !image.header.count);
        assert(decode.decodeStopReason == 7 && decode.overflow == 1);
        state->drain_error = 0;
    }
    assert(!cuptiPmSamplingDecodeData(&decode) && decode.decodeStopReason == 2);
    assert(state->gen_drain_attempts == (busy ? 4u : 2u));
    assert(state->blocked_restarts == 2 && state->starts == 1 && state->drains == 2);
    assert(state->lts == 2000000 && !decode.overflow);
    assert(state->queries == 2u + busy && image.header.count == 1 && image.header.peak_lts_sps == 300000);
    assert(state->gen_owned && image.samples[0].start == 100000 && image.samples[0].end == 200000);
    double value = -1;
    ProfilerHostEvaluateToGpuValues eval = {sizeof eval, NULL, host.pHostObject, data, sizeof image,
                                            0, throughput, 1, &value};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&eval) && value == 50);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(!cuptiProfilerHostDeinitialize(&(ProfilerHostDeinitialize){sizeof(ProfilerHostDeinitialize),
                                                                     NULL, host.pHostObject}));
}

static void check_stopped_partial_tail(struct refresh_control *state) {
    *state = (struct refresh_control){.drain_error = -EAGAIN};
    MetricPlan plan = {0x52555032, 1u << 2};
    void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
    struct { ImageHeader header; CounterSample samples[2]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 1};
    PmSamplingStart start = {sizeof start, NULL, obj};
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    uint8_t before[sizeof image];
    memcpy(before, data, sizeof image);
    assert(cuptiPmSamplingDecodeData(&decode) == 13 && !memcmp(before, data, sizeof image));
    assert(decode.decodeStopReason == 7 && decode.overflow == 1);
    assert(state->gen_drain_attempts == 2 && !state->drains);
    assert(cuptiPmSamplingStart(&start) == 1 && state->starts == 1);
    state->drain_error = 0;
    assert(!cuptiPmSamplingDecodeData(&decode) && decode.decodeStopReason == 2);
    assert(!decode.overflow && image.header.count == 1 && state->drains == 2);
    assert(!cuptiPmSamplingStart(&start) && state->starts == 2);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

// Force Stop's first read to defer so Decode itself sees the short prefix
// followed by a second-round fault or overflow.
static void check_stopped_prefix(struct refresh_control *state, unsigned prefix, int error) {
    *state = (struct refresh_control){.drain_error = -EAGAIN, .batch_snapshots = prefix,
        .error_after_batch = error, .overflow_after_batch = !error};
    MetricPlan plan = {0x52555032, 1u << 2};
    void *obj = configure_stream(REFRESH_GPU, (uint8_t *)&plan, 8);
    PmSamplingStart start = {sizeof start, NULL, obj};
    assert(!cuptiPmSamplingStart(&start));
    struct { ImageHeader header; CounterSample samples[5]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    assert(state->gen_drain_attempts == 1 && !state->drains);
    state->drain_error = 0;
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 0};
    uint8_t saved[sizeof image];
    memcpy(saved, data, sizeof saved);
    int rc = cuptiPmSamplingDecodeData(&decode);
    assert(state->gen_drain_attempts == 3 && state->drains == (error ? 1u : 2u));
    if (error && prefix == 1) {
        assert(rc == (error == -EAGAIN ? 13 : 27));
        assert(!memcmp(saved, data, sizeof saved) && decode.decodeStopReason == 7 && !decode.overflow);
    } else {
        assert(!rc && decode.decodeStopReason == 0 && decode.overflow == !error);
        assert(image.header.count == prefix - 1);
        if (prefix == 2)
            assert(image.samples[0].start == 100000 && image.samples[0].end == 200000);
    }
    assert(cuptiPmSamplingStart(&start) == 1 && state->starts == 1);
    state->drain_error = state->overflow_only = 0;
    // A gap invalidates priming. Otherwise the next snapshot continues the pair.
    state->batch_snapshots = prefix + (error ? 1 : 2);
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(state->gen_drain_attempts == 5 && state->drains == (error ? 3u : 4u));
    assert(decode.decodeStopReason == 2 && !decode.overflow && image.header.count == prefix);
    assert(image.samples[prefix - 1].start == (prefix + !error) * 100000);
    assert(image.samples[prefix - 1].end == (prefix + !error + 1) * 100000);
    assert(!cuptiPmSamplingStart(&start) && state->starts == 2);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_stopped_overflow_error_retry(struct refresh_control *state) {
    *state = (struct refresh_control){.overflow_only = 1};
    MetricPlan plan = {0x52555032, 1u << 2};
    void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
    struct { ImageHeader header; CounterSample sample; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 0};
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(decode.overflow == 1 && decode.decodeStopReason == 0 && state->gen_drain_attempts == 1);
    state->drain_error = -EAGAIN;
    decode.overflow = 0;
    decode.decodeStopReason = 7;
    assert(cuptiPmSamplingDecodeData(&decode) == 13);
    assert(!decode.overflow && decode.decodeStopReason == 7 && state->gen_drain_attempts == 2);
    PmSamplingStart start = {sizeof start, NULL, obj};
    assert(cuptiPmSamplingStart(&start) == 1);
    state->drain_error = 0;
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(decode.overflow == 1 && decode.decodeStopReason == 2 && !image.header.count);
    assert(state->gen_drain_attempts == 3 && state->drains == 2);
    state->overflow_only = 0;
    assert(!cuptiPmSamplingStart(&start) && state->starts == 2);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_confirmed_batch(struct refresh_control *state, int stopped, int error) {
    *state = (struct refresh_control){.batch_snapshots = 257, .error_after_batch = error};
    MetricPlan plan = {0x52555032, 1u << 2};
    void *obj = configure_stream(REFRESH_GPU, (uint8_t *)&plan, 1024);
    PmSamplingStart start = {sizeof start, NULL, obj};
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    assert(!cuptiPmSamplingStart(&start));
    struct { ImageHeader header; CounterSample samples[257]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 1};
    if (stopped) {
        assert(!cuptiPmSamplingStop(&stop));
        assert(state->gen_drain_attempts == 2 && state->drain_error == error);
    }
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(state->gen_drain_attempts == 2 && state->drains == 1);
    assert(!decode.overflow && decode.decodeStopReason == 0 && image.header.count == 255);
    assert(image.header.peak_lts_sps == 2000000);
    for (unsigned i = 0; i < 255; ++i) {
        assert(image.samples[i].start == (i + 1) * 100000);
        assert(image.samples[i].end == (i + 2) * 100000);
    }
    assert(cuptiPmSamplingDecodeData(&decode) == 13 && image.header.count == 255);
    assert(state->gen_drain_attempts == 3 && state->drains == 1);
    if (stopped)
        assert(cuptiPmSamplingStart(&start) == 1);
    state->drain_error = 0;
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(state->gen_drain_attempts == (stopped ? 5u : 4u) && state->drains == (stopped ? 3u : 2u));
    assert(image.header.count == 256 && !decode.overflow && decode.decodeStopReason == 2);
    assert(image.samples[255].start == 25600000 && image.samples[255].end == 25700000);
    if (stopped)
        assert(!cuptiPmSamplingStart(&start));
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_terminal_gap_peak(void *lib, struct refresh_control *state) {
    *state = (struct refresh_control){.overflow_only = 2, .lts = 300000};
    MetricPlan plan = {0x52555032, 1};
    void *obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&plan);
    struct { ImageHeader header; CounterSample sample; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    assert(state->gen_drain_attempts == 1 && state->drains == 1);

    __typeof__(&rupti_pm_stream_start_gen) start = dlsym(lib, "rupti_pm_stream_start_gen");
    __typeof__(&rupti_pm_stream_drain_gen) drain = dlsym(lib, "rupti_pm_stream_drain_gen");
    assert(start && drain && !start(REFRESH_GPU, 100000, state->generation, 1));
    state->overflow_only = 0;
    state->lts = 2000000;
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 0};
    for (int i = 0; i < 2; ++i) {
        assert(!cuptiPmSamplingDecodeData(&decode));
        assert(decode.decodeStopReason == 2 && decode.overflow == (i == 0));
        assert(!image.header.count && !image.header.peak_lts_sps);
        assert(state->gen_drain_attempts == 1);
    }
    rupti_full_snapshot out[2];
    size_t count;
    int overflow;
    uint64_t peak;
    assert(!drain(REFRESH_GPU, state->generation, out, 2, &count, &overflow, &peak));
    assert(count == 2 && !overflow && peak == 2000000 && out[1].words[0] - out[0].words[0] == 10);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_confirmed_overflow(struct refresh_control *state, int replace) {
    *state = (struct refresh_control){.overflow_only = 1};
    MetricPlan plan = {0x52555032, 1u << 2};
    void *obj = configure_stream(REFRESH_GPU, (uint8_t *)&plan, 1);
    PmSamplingStart start = {sizeof start, NULL, obj};
    assert(!cuptiPmSamplingStart(&start));
    struct { ImageHeader header; CounterSample sample; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, obj}));
    assert(state->gen_drain_attempts == 1 && state->drains == 1);
    if (replace)
        state->race = DRAIN_RACE;

    // Report the confirmed loss before attempting any more hardware reads.
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 0};
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(!image.header.count && decode.overflow == 1 && decode.decodeStopReason == 0);
    assert(state->gen_drain_attempts == 1 && !state->rejected);
    assert(cuptiPmSamplingStart(&start) == 1);

    decode.overflow = 0;
    decode.decodeStopReason = 7;
    if (replace) {
        uint8_t saved[sizeof image];
        memcpy(saved, data, sizeof saved);
        assert(cuptiPmSamplingDecodeData(&decode) == 27);
        assert(!memcmp(saved, data, sizeof saved) && !decode.overflow && decode.decodeStopReason == 7);
        assert(state->gen_drain_attempts == 2 && state->drains == 1 && state->rejected == 1);
    } else {
        assert(!cuptiPmSamplingDecodeData(&decode));
        assert(!image.header.count && decode.overflow == 1 && decode.decodeStopReason == 2);
        assert(state->gen_drain_attempts == 2 && state->drains == 2);
        state->overflow_only = 0;
        assert(!cuptiPmSamplingStart(&start));
    }
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    if (replace)
        check_reenable(state);
}

static void check_borrowed_polling(struct refresh_control *state, int live) {
    *state = (struct refresh_control){0};
    PmSamplingEnable enable = {sizeof enable, NULL, 0, NULL};
    assert(!cuptiPmSamplingEnable(&enable));
    void *obj = enable.pPmSamplingObject;
    MetricPlan plan = {0x52555032, 1};
    struct { ImageHeader header; CounterSample samples[300]; } image = {0};
    PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                               sizeof image.samples, 2000000, 1, 0};
    assert(!cuptiPmSamplingSetConfig(&set));
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 1};
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    state->poll_snapshots = 0; // Exclude the Enable probe.
    const unsigned baseline = 1; // Start takes one synchronous snapshot.
    assert(!cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, obj}));
    // Entering the third worker snapshot guarantees the first two were published.
    uint64_t deadline = monotonic_ns() + 2000000000;
    while (state->poll_snapshots < baseline + 3 && monotonic_ns() < deadline)
        usleep(500);
    assert(state->poll_snapshots >= baseline + 3);
    if (live) {
        assert(!cuptiPmSamplingDecodeData(&decode));
        assert(image.header.count >= 2 && !decode.overflow && decode.decodeStopReason == 2);
    } else {
        state->snapshot_busy = 1;
        while (state->snapshot_busy && monotonic_ns() < deadline)
            usleep(500);
        assert(!state->snapshot_busy);
        unsigned before = state->poll_snapshots;
        while (state->poll_snapshots < before + 3 && monotonic_ns() < deadline)
            usleep(500);
        assert(state->poll_snapshots >= before + 3);
    }
    assert(!cuptiPmSamplingStop(&stop));
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(image.header.count == state->poll_snapshots - (live ? 1 : 2));
    assert(!decode.overflow && decode.decodeStopReason == 2);
    const U expected[20] = {10, 5, 80, 90, 20, 15, 100, 50, 60, 40,
                            50, 11, 12, 13, 14, 15, 16, 17, 18, 19};
    unsigned gaps = 0;
    for (unsigned i = 0; i < image.header.count; ++i) {
        const CounterSample *sample = &image.samples[i];
        assert(sample->end == sample->start + 100000);
        assert(!memcmp(sample->delta, expected, sizeof expected));
        if (i && sample->start != image.samples[i - 1].end) {
            assert(sample->start == (Q)state->reset_tick * 100000);
            assert(sample->start == image.samples[i - 1].end + 100000);
            ++gaps;
        }
    }
    assert(gaps == (unsigned)!live);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_busy_stop_snapshot(struct refresh_control *state) {
    *state = (struct refresh_control){0};
    PmSamplingEnable enable = {sizeof enable, NULL, 0, NULL};
    assert(!cuptiPmSamplingEnable(&enable));
    void *obj = enable.pPmSamplingObject;
    MetricPlan plan = {0x52555032, 1};
    PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                               4096, 100000000, 1, 0};
    assert(!cuptiPmSamplingSetConfig(&set));
    struct { ImageHeader header; CounterSample samples[2]; } image = {0};
    uint8_t *data = (uint8_t *)&image;
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 1};
    PmSamplingStart start = {sizeof start, NULL, obj};
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    assert(!cuptiPmSamplingStart(&start));
    unsigned before = state->poll_snapshots;
    state->snapshot_busy = 1;
    assert(!cuptiPmSamplingStop(&stop) && !state->snapshot_busy);
    assert(state->poll_snapshots == before);
    state->extra_ticks = 100; // Unrelated GPU work after Stop.
    usleep(110000);
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(state->poll_snapshots == before && !image.header.count);
    assert(decode.decodeStopReason == 2 && !decode.overflow);

    // A busy first worker tick also invalidates the synchronous baseline.
    assert(!cuptiPmSamplingStart(&start));
    state->snapshot_busy = 1;
    uint64_t deadline = monotonic_ns() + 2000000000;
    while (state->snapshot_busy && monotonic_ns() < deadline)
        usleep(500);
    assert(!state->snapshot_busy && !cuptiPmSamplingStop(&stop));
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(state->poll_snapshots == before + 1 && !image.header.count);
    assert(decode.decodeStopReason == 2 && !decode.overflow);

    assert(!cuptiPmSamplingStart(&start));
    state->snapshot_error = -ENODEV;
    assert(cuptiPmSamplingStop(&stop) == 27);
    state->snapshot_error = 0;
    assert(!cuptiPmSamplingDecodeData(&decode));
    assert(state->poll_snapshots == before + 2 && !image.header.count);
    assert(decode.decodeStopReason == 2 && !decode.overflow);
    assert(!cuptiPmSamplingStart(&start));
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
}

static void check_query_failure(struct refresh_control *state) {
    *state = (struct refresh_control){.supported = -EBUSY, .close_error = -EBUSY};
    PmSamplingEnable rejected = {sizeof rejected, NULL, REFRESH_GPU, NULL};
    assert(cuptiPmSamplingEnable(&rejected) == 13 && !rejected.pPmSamplingObject);
    assert(state->gen_closes == 1);
    state->close_error = state->supported = 0;
    check_reenable(state);
    assert(state->gen_closes == 3);
}

static void check_generation_dispatch(void) {
    void *lib = dlopen("librupti.so", RTLD_NOW);
    assert(lib && dlsym(lib, "rupti_pm_auto_open_peaks"));
    struct refresh_control *state = dlsym(lib, "pm_refresh");
    external_close = dlsym(lib, "rupti_pm_auto_close");
    assert(state && external_close);
    MetricPlan plan = {0x52555032, 1u << 3};
    for (int finalize = 0; finalize <= 1; ++finalize) {
        check_external_close(state, finalize, CHECKED_STOP);
        check_idle_pending_close(state, finalize);
    }
    check_teardown_retry(state);
    check_availability_close(state);
    check_host_plans(state);
    for (int mask = 0; mask < 3; ++mask) {
        int supported[] = {0x66ff, 0x667d, 0xf7};
        *state = (struct refresh_control){.supported = supported[mask]};
        MetricPlan plan = {0};
        PmSamplingGetCounterAvailability avail = {sizeof avail, NULL, REFRESH_GPU, sizeof plan, (uint8_t *)&plan};
        assert(!cuptiPmSamplingGetCounterAvailability(&avail));
        assert(plan.mask == (uint32_t)supported[mask] && state->gen_closes == 1);
    }
    check_query_failure(state);
    check_live_generation(lib, state);
    check_stopped_generation(lib, state, 0);
    check_stopped_generation(lib, state, 1);
    check_stopped_partial_tail(state);
    for (unsigned prefix = 1; prefix <= 2; ++prefix) {
        check_stopped_prefix(state, prefix, -EAGAIN);
        check_stopped_prefix(state, prefix, -EIO);
        check_stopped_prefix(state, prefix, 0);
    }
    check_stopped_overflow_error_retry(state);
    check_confirmed_batch(state, 1, -EAGAIN);
    check_confirmed_batch(state, 1, -EBUSY);
    check_confirmed_batch(state, 0, -EBUSY);
    check_confirmed_overflow(state, 0);
    check_confirmed_overflow(state, 1);
    check_borrowed_polling(state, 0);
    check_borrowed_polling(state, 1);
    check_busy_stop_snapshot(state);
    *state = (struct refresh_control){.zero_generation = 1};
    PmSamplingEnable enable = {sizeof enable, NULL, REFRESH_GPU, NULL};
    assert(cuptiPmSamplingEnable(&enable) == 27 && !enable.pPmSamplingObject);
    assert(state->atomic_opens == 1 && state->closes == 1 && !state->gen_closes);
    *state = (struct refresh_control){0};
    MetricPlan sm = {0x52555032, 1};
    void *sm_obj = start_peak_stream(REFRESH_GPU, (uint8_t *)&sm);
    assert(state->required_mask == sm.mask);
    state->error = -EBUSY;
    uint8_t data[sizeof(ImageHeader) + 2 * sizeof(CounterSample)];
    PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, sm_obj, sizeof data, data};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
    PmSamplingDecodeData decode = {sizeof decode, NULL, sm_obj, data, sizeof data, 0, 0};
    assert(!cuptiPmSamplingDecodeData(&decode) && state->drains == 1);
    assert(!cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, sm_obj}));
    assert(state->drains == 3);
    assert(state->queries == 1 && state->stops == 1); // Only Start queried peaks.
    state->error = 0;
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, sm_obj}));

    *state = (struct refresh_control){0};
    void *large = configure_stream(REFRESH_GPU, (uint8_t *)&sm, UINT32_MAX - 1);
    size_t bytes = sizeof(ImageHeader) + 100000 * sizeof(CounterSample);
    uint8_t *image = malloc(bytes);
    assert(image);
    PmSamplingCounterDataImageInitialize big = {sizeof big, NULL, large, bytes, image};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&big));
    mapped = unmapped = 0;
    track_start = 1;
    assert(!cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, large}));
    assert(mapped == 6 && !unmapped);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, large}));
    assert(unmapped == 6);
    track_start = 0;
    mapped = unmapped = 0;
    free(image);

    *state = (struct refresh_control){.start_error = -EOPNOTSUPP};
    void *retry = configure_stream(REFRESH_GPU, (uint8_t *)&plan, 4);
    PmSamplingStart start_retry = {sizeof start_retry, NULL, retry};
    fail_mapping = 4 * (sizeof(CounterSample) + sizeof(uint64_t));
    assert(cuptiPmSamplingStart(&start_retry) == 8 && !fail_mapping);
    assert(!state->starts && !state->stops);
    fail_mapping = 256 * sizeof(rupti_full_snapshot);
    assert(cuptiPmSamplingStart(&start_retry) == 8 && !fail_mapping);
    assert(!state->starts && !state->stops);
    track_start = 1;
    assert(cuptiPmSamplingStart(&start_retry) == 27);
    track_start = 0;
    assert(mapped == 3 && unmapped == 3 && state->required_mask == plan.mask);
    assert(state->starts == 1 && !state->stops);
    // Both retryable errors release the ring and DMA batch and leave the handle idle.
    const int retry_errors[] = {-EBUSY, -EAGAIN};
    for (unsigned i = 0; i < 2; ++i) {
        state->start_error = retry_errors[i];
        mapped = unmapped = 0;
        track_start = 1;
        assert(cuptiPmSamplingStart(&start_retry) == 13);
        track_start = 0;
        assert(mapped == 3 && unmapped == 3 && state->required_mask == plan.mask);
        assert(state->starts == 2 + i && !state->stops);
        assert(cuptiPmSamplingStop(&(PmSamplingStop){sizeof(PmSamplingStop), NULL, retry}) == 1);
    }
    state->start_error = 0;
    assert(!cuptiPmSamplingStart(&start_retry));
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, retry}));
    assert(state->starts == 4 && state->stops == 1 && state->gen_closes == 1);

    for (enum operation race = NO_RACE; race <= CLOSE_RACE; ++race) {
        *state = (struct refresh_control){.race = race, .error = -EIO};
        void *obj = configure_stream(REFRESH_GPU, (uint8_t *)&plan, 4);
        assert(state->atomic_opens == 1 && !state->queries);
        state->error = 0;
        PmSamplingStart start = {sizeof start, NULL, obj};
        assert(cuptiPmSamplingStart(&start) == (race == START_RACE ? 27 : 0));
        if (race == DRAIN_RACE || race == NO_RACE) {
            struct { ImageHeader header; CounterSample samples[2]; } image = {0};
            uint8_t *data = (uint8_t *)&image;
            PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj, sizeof image, data};
            assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
            PmSamplingDecodeData decode = {sizeof decode, NULL, obj, data, sizeof image, 7, 1};
            if (race == DRAIN_RACE) {
                assert(cuptiPmSamplingDecodeData(&decode) == 27 && !image.header.count);
                assert(decode.decodeStopReason == 7 && decode.overflow == 1);
            } else {
                assert(!cuptiPmSamplingDecodeData(&decode) && image.header.count == 1);
                assert(image.header.peak_dram_bps == 4200000);
            }
        }
        assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
        // A stale Start is followed by checked close, a stale Drain by checked stop.
        assert(state->rejected == (unsigned)(race != NO_RACE) + (race == START_RACE || race == DRAIN_RACE));
        assert(state->starts == (race != START_RACE) && state->drains == (race == NO_RACE));
        assert(state->stops == (race == CLOSE_RACE || race == NO_RACE));
        assert(state->closes == (race == NO_RACE));
        if (race != NO_RACE) {
            assert(state->generation == 2);
            check_reenable(state);
        }
    }
    // Backend ENODEV can also leave the original generation live.
    *state = (struct refresh_control){.start_error = -ENODEV};
    void *obj = configure_stream(REFRESH_GPU, (uint8_t *)&plan, 4);
    assert(cuptiPmSamplingStart(&(PmSamplingStart){sizeof(PmSamplingStart), NULL, obj}) == 27);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj}));
    assert(state->starts == 1 && state->closes == 1);

    check_query_error((uint8_t *)&plan, state);
    check_disable_retry((uint8_t *)&plan, state);
    assert(!dlclose(lib));
}

// Fork while a fallback sample_worker is live: the child inherits the
// parent's thread handle, pin and collector. Child teardown must be a
// no-op (no pthread_join, dlclose or OpenRM ioctl on parent state) and
// the parent must still Stop and Disable cleanly.
static void check_fork_poll_worker(void) {
    assert(!cuptiProfilerInitialize(&(ProfilerInitialize){sizeof(ProfilerInitialize), NULL}));
    PmSamplingEnable enable = {sizeof enable, NULL, 0, NULL};
    assert(!cuptiPmSamplingEnable(&enable));
    void *obj = enable.pPmSamplingObject;
    assert(obj);
    MetricPlan plan = {0x52555032, 1u};
    PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                               4096, 100000, 1, 0};
    assert(!cuptiPmSamplingSetConfig(&set));
    PmSamplingStart start = {sizeof start, NULL, obj};
    assert(!cuptiPmSamplingStart(&start));
    usleep(50000);
    pid_t pid = fork();
    assert(pid >= 0);
    if (!pid) {
        // Child: inherited worker is not this process's thread. Every
        // profiler API call is rejected by check_params_header with 1
        // (CUPTI_ERROR_INVALID_PARAMETER), without joining, dlclosing
        // or ioctling.
        PmSamplingStop stop = {sizeof stop, NULL, obj};
        assert(cuptiPmSamplingStop(&stop) == 1);
        PmSamplingDisable disable = {sizeof disable, NULL, obj};
        assert(cuptiPmSamplingDisable(&disable) == 1);
        // Finalize is rejected in a fork child by design; the child
        // exits without touching parent state.
        assert(cuptiFinalize() == 12);
        // exit(0), not _exit(0): the ELF destructor profiler_shutdown()
        // must run in the child and return without pthread_join on the
        // inherited parent worker.
        exit(0);
    }
    int status;
    assert(waitpid(pid, &status, 0) == pid && WIFEXITED(status) && !WEXITSTATUS(status));
    PmSamplingStop stop = {sizeof stop, NULL, obj};
    assert(!cuptiPmSamplingStop(&stop));
    PmSamplingDisable disable = {sizeof disable, NULL, obj};
    assert(!cuptiPmSamplingDisable(&disable));
    assert(!cuptiProfilerDeInitialize(&(ProfilerDeInitialize){sizeof(ProfilerDeInitialize), NULL}));
}

int main(int argc, char **argv) {
    const char *name = NULL;
    assert(!cuptiGetResultString(13, &name) && !strcmp(name, "CUPTI_ERROR_NOT_READY"));
    assert(!cuptiGetResultString(12, &name) && !strcmp(name, "CUPTI_ERROR_MAX_LIMIT_REACHED"));
    ProfilerInitialize init = {sizeof init, NULL};
    assert(!cuptiProfilerInitialize(&init));
    if (argc == 2 && !strcmp(argv[1], "fork-poll")) {
        check_fork_poll_worker();
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "missing-peaks")) {
        check_missing_peak_query();
        return cuptiProfilerDeInitialize(&(ProfilerDeInitialize){sizeof(ProfilerDeInitialize), NULL});
    }
    if (argc == 2 && !strcmp(argv[1], "gen-only")) {
        void *lib = dlopen("librupti.so", RTLD_NOW);
        assert(lib && !dlsym(lib, "rupti_pm_auto_close") && dlsym(lib, "rupti_pm_auto_close_gen"));
        struct refresh_control *state = dlsym(lib, "pm_refresh");
        assert(state);
        check_terminal_gap_peak(lib, state);
        check_query_failure(state);
        assert(!dlclose(lib));
        return cuptiProfilerDeInitialize(&(ProfilerDeInitialize){sizeof(ProfilerDeInitialize), NULL});
    }
    if (argc == 2 && !strcmp(argv[1], "partial")) {
        check_partial_provider();
        return cuptiProfilerDeInitialize(&(ProfilerDeInitialize){sizeof(ProfilerDeInitialize), NULL});
    }
    if (argc == 2 && !strcmp(argv[1], "generation")) {
        check_generation_dispatch();
        return cuptiProfilerDeInitialize(&(ProfilerDeInitialize){sizeof(ProfilerDeInitialize), NULL});
    }
    if (argc == 2) {
        check_legacy_cleanup();
        check_late_peaks(argv[1]);
        return cuptiProfilerDeInitialize(&(ProfilerDeInitialize){sizeof(ProfilerDeInitialize), NULL});
    }
    check_minimal_driver();
    check_discovery();
    PmSamplingEnable enable = {sizeof enable, NULL, 16, NULL};
    assert(cuptiPmSamplingEnable(&enable) == 1);
    enable.deviceIndex = 2;
    assert(cuptiPmSamplingEnable(&enable) == 35);
    enable.deviceIndex = 3;
    assert(cuptiPmSamplingEnable(&enable) == 27);
    assert(!pthread_barrier_init(&barrier, NULL, 2));
    pthread_t thread;
    assert(!pthread_create(&thread, NULL, stream, (void *)1));
    stream(NULL);
    assert(!pthread_join(thread, NULL));
    pthread_barrier_destroy(&barrier);
    // The provider's clock symbol is still local until check_auto_dma opens it globally.
    check_missing_clock(0);
    check_auto_dma();
    ProfilerDeInitialize end = {sizeof end, NULL};
    enable.deviceIndex = 1;
    for (int round = 0; round < 2; ++round) {
        assert(!cuptiProfilerInitialize(&init));
        assert(!cuptiPmSamplingEnable(&enable));
        void *obj = enable.pPmSamplingObject;
        MetricPlan plan = {0x52555032, 1};
        PmSamplingSetConfig set = {sizeof set, NULL, obj, sizeof plan, (uint8_t *)&plan,
                                   4096, 100000, 0, 0};
        assert(!cuptiPmSamplingSetConfig(&set));
        PmSamplingStart start = {sizeof start, NULL, obj};
        assert(!cuptiPmSamplingStart(&start));
        assert(!(round ? cuptiFinalize() : cuptiProfilerDeInitialize(&end)));
        assert(cuptiPmSamplingStart(&start) == 19);
    }

    // DMA mode test on GPU 4: 256-sample batching + stop_pm() overflow latch + all 20 core metrics.
    assert(!cuptiProfilerInitialize(&init));
    check_finalize_retry();
    ProfilerHostInitialize host4 = {sizeof host4, NULL, 1, "GH100", NULL, NULL};
    assert(!cuptiProfilerHostInitialize(&host4));
    void *h4 = host4.pHostObject;
    const char *unsupported_tensor[] = {
        "sm__pipe_tensor_cycles_active.avg.pct_of_peak_sustained_elapsed",
        "sm__pipe_tensor_cycles_active_realtime.avg.pct_of_peak_sustained_elapsed"
    };
    // Metric 5 is single-pass (slot 0 + slot 3), so both spellings
    // now configure. Use a separate host: the tensor plan's unit 3
    // shares the sm1 bank with unit 1, which names[2] requires.
    {
        ProfilerHostInitialize thost = {sizeof thost, NULL, 1, "GH100", NULL, NULL};
        assert(!cuptiProfilerHostInitialize(&thost));
        void *th = thost.pHostObject;
        for (unsigned i = 0; i < 2; ++i) {
            ProfilerHostConfigAddMetrics ok = {sizeof ok, NULL, th, unsupported_tensor + i, 1};
            assert(!cuptiProfilerHostConfigAddMetrics(&ok));
        }
        const char *nope[] = {"sm__throughput.avg.pct_of_peak_sustained_elapsed"};
        ProfilerHostConfigAddMetrics bad = {sizeof bad, NULL, th, nope, 1};
        assert(cuptiProfilerHostConfigAddMetrics(&bad) == 27);
        assert(!cuptiProfilerHostDeinitialize(&(ProfilerHostDeinitialize){sizeof(ProfilerHostDeinitialize), NULL, th}));
    }
    ProfilerHostConfigAddMetrics m4 = {sizeof m4, NULL, h4, names, 4};
    assert(!cuptiProfilerHostConfigAddMetrics(&m4));
    ProfilerHostConfigAddMetrics peaks = {sizeof peaks, NULL, h4, throughput, 9};
    assert(!cuptiProfilerHostConfigAddMetrics(&peaks));
    uint8_t cfg4[sizeof(MetricPlan)];
    ProfilerHostGetConfigImage img4 = {sizeof img4, NULL, h4, sizeof cfg4, cfg4};
    assert(!cuptiProfilerHostGetConfigImage(&img4));
    // Use the host's compatible periodic plan for all owned DMA reads.
    check_refreshes(h4, cfg4);
    check_stopped_peaks(h4, cfg4);
    check_session_peaks(h4, cfg4);
    check_busy_ring(cfg4, 0);
    check_busy_ring(cfg4, 1);
    check_stopped_backlog(cfg4);
    check_backlog_images(cfg4, BEFORE_RETRY);
    check_backlog_images(cfg4, AFTER_FIRST_IMAGE);
    check_backlog_images(cfg4, AFTER_SWITCH);
    check_stopped_dma_peaks(cfg4);
    check_full_image_peaks(h4, cfg4);
    enable.deviceIndex = 4;
    assert(!cuptiPmSamplingEnable(&enable));
    void *obj4 = enable.pPmSamplingObject;
    PmSamplingSetConfig set4 = {sizeof set4, NULL, obj4, sizeof cfg4, cfg4,
                                512 * sizeof(CounterSample), 200000, 0, 0};
    assert(!cuptiPmSamplingSetConfig(&set4));
    PmSamplingGetCounterDataSize big = {sizeof big, NULL, obj4, names, 1, UINT32_MAX, 0};
    assert(cuptiPmSamplingGetCounterDataSize(&big) == 1);
    for (uint32_t n = 100000; n <= 1000000; n *= 10) {
        big.maxSamples = n;
        assert(!cuptiPmSamplingGetCounterDataSize(&big));
        assert(big.counterDataSize == sizeof(ImageHeader) + n * sizeof(CounterSample));
        uint8_t *buf = malloc(big.counterDataSize);
        assert(buf);
        PmSamplingCounterDataImageInitialize init = {sizeof init, NULL, obj4, big.counterDataSize, buf};
        assert(!cuptiPmSamplingCounterDataImageInitialize(&init));
        PmSamplingGetCounterDataInfo info = {sizeof info, NULL, buf, big.counterDataSize, 0, 0, 0};
        assert(!cuptiPmSamplingGetCounterDataInfo(&info));
        assert(info.numTotalSamples == n && !info.numPopulatedSamples);
        ((ImageHeader *)buf)->count = n;
        CounterSample last = {.start = 123, .end = 789};
        memcpy(buf + big.counterDataSize - sizeof last, &last, sizeof last);
        PmSamplingCounterDataGetSampleInfo get = {sizeof get, NULL, obj4, buf, big.counterDataSize, n-1, 0, 0};
        assert(!cuptiPmSamplingCounterDataGetSampleInfo(&get));
        assert(get.startTimestamp == 123 && get.endTimestamp == 789);
        get.sampleIndex = n;
        assert(cuptiPmSamplingCounterDataGetSampleInfo(&get) == 1);
        --init.counterDataSize;
        assert(cuptiPmSamplingCounterDataImageInitialize(&init) == 1);
        free(buf);
    }
    PmSamplingStart start4 = {sizeof start4, NULL, obj4};
    assert(!cuptiPmSamplingStart(&start4));
    uint8_t data4[sizeof(ImageHeader) + 512 * sizeof(CounterSample)];
    PmSamplingCounterDataImageInitialize init4 = {sizeof init4, NULL, obj4, sizeof data4, data4};
    assert(!cuptiPmSamplingCounterDataImageInitialize(&init4));
    PmSamplingDecodeData dec4 = {sizeof dec4, NULL, obj4, data4, sizeof data4, 0, 0};
    assert(!cuptiPmSamplingDecodeData(&dec4));
    assert(!dec4.overflow);
    // 300 snapshots (1 priming + 299 intervals) must drain in exactly 2 calls (256 + 44)!
    PmSamplingGetCounterDataInfo info4 = {sizeof info4, NULL, data4, sizeof data4, 0, 0, 0};
    assert(!cuptiPmSamplingGetCounterDataInfo(&info4));
    assert(info4.numCompletedSamples == 299);
    ImageHeader current;
    memcpy(&current, data4, sizeof current);
    check_gb110_windows(h4, current.plan);
    assert(current.peak_dram_bps == 1000000 && current.peak_lts_sps == 300000);
    // A matching tag alone must not allow a different DRAM denominator.
    ImageHeader wrong = current;
    wrong.peak_dram_bps++;
    memcpy(data4, &wrong, sizeof wrong);
    uint8_t saved[sizeof data4];
    memcpy(saved, data4, sizeof saved);
    assert(cuptiPmSamplingDecodeData(&dec4) == 1 && !memcmp(saved, data4, sizeof saved));
    memcpy(data4, &current, sizeof current);
    assert(!cuptiPmSamplingDecodeData(&dec4));
    memcpy(&current, data4, sizeof current);
    assert(current.count == 300 && !dec4.overflow);
    assert(current.peak_dram_bps == 1000000 && current.peak_lts_sps == 1000000);

    memcpy(saved, data4, sizeof saved);
    dec4.decodeStopReason = 7;
    assert(cuptiPmSamplingDecodeData(&dec4) == 13);
    assert(!memcmp(saved, data4, sizeof saved) && dec4.decodeStopReason == 7 && !dec4.overflow);
    assert(!cuptiPmSamplingDecodeData(&dec4));
    memcpy(&current, data4, sizeof current);
    assert(current.count == 301 && dec4.overflow == 1);
    assert(current.peak_dram_bps == 1000000 && current.peak_lts_sps == 2000000);
    CounterSample pending;
    memcpy(&pending, data4 + sizeof current + 300 * sizeof pending, sizeof pending);
    assert(pending.start == 30200000 && pending.end == 30300000);
    // The synthetic provider supplies all 20 words. Use a separate image
    // for formula tests so Decode keeps its original periodic plan.
    uint8_t full_data[sizeof data4];
    memcpy(full_data, data4, sizeof data4);
    ImageHeader full = current;
    full.plan.mask = 0xfffff;
    memcpy(full_data, &full, sizeof full);
    // Verify all 20 original metrics evaluate cleanly from the DMA samples.
    double res4[20] = {0};
    // delta[8..10] are raw 32-byte sectors: dram__bytes* evaluate at 32x.
    double exp4[20] = {10, 20, 15, 50, 5, 50, 80, 75, 2880, 1280,
                       1600, 11, 12, 13, 14, 15, 16, 17, 18, 19};
    ProfilerHostEvaluateToGpuValues ev4 = {sizeof ev4, NULL, h4, full_data, sizeof full_data,
                                           0, names, 20, res4};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&ev4));
    for (unsigned i = 0; i < 20; ++i)
        assert(res4[i] == exp4[i]);

    // The full image carries slot 0 (elapsed) and slot 1 (tensor) too,
    // so metric 5 evaluates: 5 / (20 * 4 SMSP) = 6.25%.
    for (unsigned i = 0; i < 2; ++i) {
        double value = -1;
        ProfilerHostEvaluateToGpuValues ok = {sizeof ok, NULL, h4, full_data, sizeof full_data,
                                              0, unsupported_tensor + i, 1, &value};
        assert(!cuptiProfilerHostEvaluateToGpuValues(&ok) && value == 6.25);
    }

    // Verify all 22 derived spellings and aliases.
    // CounterSample delta = {10, 5, 80, 90, 20, 15, 100, 50, 60, 40, 50, 11, 12, 13, 14, ...},
    // elapsed_ns = 100_000 (1e-4 s -> sum rate = delta * 1e4), reserved = 2 SM0 partitions
    // (so {gpc,sm}__cycles_elapsed.avg.per_second = 20 / 2 / 1e-4 = 100_000 Hz, NOT 200_000 Hz).
    static const char *derived_names[22] = {
        "sm__cycles_active.avg.pct_of_peak_sustained_elapsed",
        "sm__pipe_tensor_cycles_active_realtime.sum",
        "sm__issue_active.avg.pct_of_peak_sustained_elapsed",
        "dramc__bytes.sum",
        "dramc__bytes_read.sum",
        "dramc__bytes_write.sum",
        "gpc__cycles_elapsed.avg.per_second",
        "sm__cycles_elapsed.avg.per_second",
        "dram__bytes.sum.per_second",
        "dramc__bytes.sum.per_second",
        "dram__bytes_read.sum.per_second",
        "dramc__bytes_read.sum.per_second",
        "dram__bytes_write.sum.per_second",
        "dramc__bytes_write.sum.per_second",
        "nvlrx__bytes.sum.per_second",
        "nvltx__bytes.sum.per_second",
        "pcie__read_bytes.sum.per_second",
        "PCI.TriageCompute.pcie__read_bytes.sum",
        "PCI.TriageCompute.pcie__read_bytes.sum.per_second",
        "pcie__write_bytes.sum.per_second",
        "PCI.TriageCompute.pcie__write_bytes.sum",
        "PCI.TriageCompute.pcie__write_bytes.sum.per_second",
    };
    // dram__bytes* are sector counts scaled by 32 bytes.
    double derived_exp[22] = {
        50.0, 5.0, 18.75, 2880.0, 1280.0, 1600.0, 100000.0, 100000.0, 28800000.0,
        28800000.0, 12800000.0, 12800000.0, 16000000.0, 16000000.0, 110000.0, 120000.0,
        130000.0, 13.0, 130000.0, 140000.0, 14.0, 140000.0,
    };
    double derived_res[22] = {0};
    ProfilerHostConfigAddMetrics md = {sizeof md, NULL, h4, derived_names, 22};
    assert(cuptiProfilerHostConfigAddMetrics(&md) == 27);
    PmSamplingGetCounterDataSize szd = {sizeof szd, NULL, obj4, derived_names, 22, 2, SIZE_MAX};
    assert(cuptiPmSamplingGetCounterDataSize(&szd) == 27 && szd.counterDataSize == SIZE_MAX);
    ProfilerHostEvaluateToGpuValues evd = {sizeof evd, NULL, h4, full_data, sizeof full_data,
                                           0, derived_names, 22, derived_res};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&evd));
    for (unsigned i = 0; i < 22; ++i)
        assert(derived_res[i] == derived_exp[i]);

    // Verify reserved == 0 (legacy/polled single-partition sample) defaults to 1 partition (200_000 Hz).
    uint8_t single_part[sizeof(ImageHeader) + sizeof(CounterSample)];
    memcpy(single_part, full_data, sizeof single_part);
    ((ImageHeader *)single_part)->count = 1;
    ((CounterSample *)(single_part + sizeof(ImageHeader)))->reserved = 0;
    const char *clk_only[2] = {
        "gpc__cycles_elapsed.avg.per_second",
        "sm__cycles_elapsed.avg.per_second",
    };
    double clk_vals[2] = {0};
    ProfilerHostEvaluateToGpuValues ev_clk = {sizeof ev_clk, NULL, h4, single_part,
                                              sizeof single_part, 0, clk_only, 2, clk_vals};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&ev_clk));
    assert(clk_vals[0] == 200000.0 && clk_vals[1] == 200000.0);

    // DRAM throughput reads sector counts at 32 bytes each: the total
    // and read/write splits saturate at 100% for this synthetic delta.
    double expected_pct[9] = {40, 40, 40, 100, 100, 100, 100, 100, 100};
    double values[9] = {0};
    ProfilerHostEvaluateToGpuValues pct = {sizeof pct, NULL, h4, full_data,
                                          sizeof full_data, 0, throughput, 9, values};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&pct));
    for (unsigned i = 0; i < 9; ++i)
        assert(values[i] == expected_pct[i]);

    const char *extra[] = {
        "gpu__time_duration.sum", "pcie__bytes.sum", "sm__warps_active.sum",
        "sm__cycles_active.sum.per_second", "sm__inst_issued.sum.per_second",
        "l1tex__t_sectors.sum.per_second", "lts__t_sectors.sum.per_second"
    };
    const double extra_values[] = {100000, 27, 100, 100000, 150000, 500000, 800000};
    ProfilerHostConfigAddMetrics add_extra = {sizeof add_extra, NULL, h4, extra, 7};
    assert(cuptiProfilerHostConfigAddMetrics(&add_extra) == 27);
    const char *missing[] = {
        "sm__throughput.avg.pct_of_peak_sustained_elapsed",
        "lts__t_sectors_op_read.sum", "lts__t_sectors_op_write.sum",
        "nvlrx__throughput.avg.pct_of_peak_sustained_elapsed",
        "nvltx__throughput.avg.pct_of_peak_sustained_elapsed"
    };
    for (unsigned i = 0; i < sizeof missing / sizeof *missing; ++i) {
        ProfilerHostConfigAddMetrics bad = {sizeof bad, NULL, h4, missing+i, 1};
        assert(cuptiProfilerHostConfigAddMetrics(&bad) == 27);
        double untouched = -1;
        ProfilerHostEvaluateToGpuValues ev = {sizeof ev, NULL, h4, full_data, sizeof full_data,
                                              0, missing+i, 1, &untouched};
        assert(cuptiProfilerHostEvaluateToGpuValues(&ev) == 27 && untouched == -1);
    }
    // All spellings share the same 20 physical slots.
    const char *all[58];
    double results[58] = {0};
    for (unsigned i = 0; i < 20; ++i)
        all[i] = names[i];
    for (unsigned i = 0; i < 22; ++i)
        all[20 + i] = derived_names[i];
    for (unsigned i = 0; i < 9; ++i)
        all[42 + i] = throughput[i];
    memcpy(all + 51, extra, sizeof extra);
    ProfilerHostEvaluateToGpuValues batch = {sizeof batch, NULL, h4, full_data, sizeof full_data,
                                             0, all, 58, results};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&batch));
    for (unsigned i = 0; i < 20; ++i)
        assert(results[i] == exp4[i]);
    for (unsigned i = 0; i < 22; ++i)
        assert(results[20 + i] == derived_exp[i]);
    for (unsigned i = 0; i < 9; ++i)
        assert(results[42 + i] == expected_pct[i]);
    for (unsigned i = 0; i < 7; ++i)
        assert(results[51 + i] == extra_values[i]);

    // New NVPW single-pass metrics over the same delta. The tensor avg
    // uses the 4-SMSP watchbus exposure; dram__sectors stay 1x while
    // dram__bytes and lts/l1tex__t_bytes scale by 32.
    {
        static const char *parity[] = {
            "sm__pipe_tensor_cycles_active.avg.pct_of_peak_sustained_elapsed",
            "sm__pipe_tensor_cycles_active_realtime.avg.pct_of_peak_sustained_elapsed",
            "sm__pipe_tensor_cycles_active.sum.per_second",
            "sm__pipe_tensor_cycles_active_realtime.sum.per_second",
            "sm__warps_active.avg.pct_of_peak_sustained_elapsed",
            "sm__warps_active.sum.per_second",
            "sm__cycles_elapsed.sum.per_second",
            "pcie__bytes.sum.per_second",
            "gpu__time_duration.avg",
            "dram__sectors.sum",
            "dram__sectors_read.sum",
            "dram__sectors_write.sum",
            "dram__sectors.sum.per_second",
            "dram__sectors_read.sum.per_second",
            "dram__sectors_write.sum.per_second",
            "dramc__sectors.sum",
            "dramc__sectors_read.sum.per_second",
            "lts__t_bytes.sum",
            "lts__t_bytes.sum.per_second",
            "l1tex__t_bytes.sum",
            "l1tex__t_bytes.sum.per_second",
        };
        // WarpsAvgElapsed (ID 44) normalizes by d[4] * peak_warps
        // = 20 * 20, so 100 / 400 = 25.0, unlike the tensor 6.25.
        static const double parity_exp[] = {
            6.25, 6.25, 50000.0, 50000.0, 25.0, 1000000.0, 200000.0, 270000.0,
            100000.0, 90.0, 40.0, 50.0, 900000.0, 400000.0, 500000.0, 90.0,
            400000.0, 2560.0, 25600000.0, 1600.0, 16000000.0,
        };
        double parity_res[sizeof parity / sizeof *parity] = {0};
        ProfilerHostEvaluateToGpuValues pev = {sizeof pev, NULL, h4, full_data, sizeof full_data,
                                               0, parity, sizeof parity / sizeof *parity, parity_res};
        assert(!cuptiProfilerHostEvaluateToGpuValues(&pev));
        for (unsigned i = 0; i < sizeof parity / sizeof *parity; ++i)
            assert(parity_res[i] == parity_exp[i]);
        // Fresh host: h4's plan already carries unit 1, which shares
        // the sm1 bank with the tensor plan's unit 3. The l1tex pair
        // (unit 2) shares the sm0 bank with the tensor plan's unit 0,
        // so it configures on its own host too.
        {
            ProfilerHostInitialize phost = {sizeof phost, NULL, 1, "GH100", NULL, NULL};
            assert(!cuptiProfilerHostInitialize(&phost));
            ProfilerHostConfigAddMetrics pcm = {sizeof pcm, NULL, phost.pHostObject, parity, 19};
            assert(!cuptiProfilerHostConfigAddMetrics(&pcm));
            assert(!cuptiProfilerHostDeinitialize(&(ProfilerHostDeinitialize){sizeof(ProfilerHostDeinitialize), NULL, phost.pHostObject}));
            ProfilerHostInitialize lhost = {sizeof lhost, NULL, 1, "GH100", NULL, NULL};
            assert(!cuptiProfilerHostInitialize(&lhost));
            ProfilerHostConfigAddMetrics lcm = {sizeof lcm, NULL, lhost.pHostObject, parity + 19, 2};
            assert(!cuptiProfilerHostConfigAddMetrics(&lcm));
            assert(!cuptiProfilerHostDeinitialize(&(ProfilerHostDeinitialize){sizeof(ProfilerHostDeinitialize), NULL, lhost.pHostObject}));
        }
        // A plan carrying only slot 0 rejects the tensor percentage
        // (needs slot 1 too) and the warps average (needs peak warps
        // but no slot dependency), cleanly.
        uint8_t narrow_parity[sizeof(ImageHeader) + sizeof(CounterSample)];
        memcpy(narrow_parity, full_data, sizeof narrow_parity);
        ((ImageHeader *)narrow_parity)->plan.mask = 1u;
        ((ImageHeader *)narrow_parity)->count = 1;
        const char *need_tensor[1] = {parity[0]};
        double untouched = -3.0;
        ProfilerHostEvaluateToGpuValues deny = {sizeof deny, NULL, h4, narrow_parity,
                                                sizeof narrow_parity, 0, need_tensor, 1, &untouched};
        assert(cuptiProfilerHostEvaluateToGpuValues(&deny) == 27 && untouched == -3.0);
    }

    // Legacy samples start immediately after the plan and count.
    MetricPlan config;
    memcpy(&config, cfg4, sizeof config);
    assert(config.signature == 0x52555032 && config.mask == current.plan.mask);
    config.mask = full.plan.mask;
    struct { ImageHeaderV1 header; CounterSample sample; } legacy = {{config, 1}, {0}};
    _Static_assert(sizeof(ImageHeaderV1) == 16 && sizeof legacy == 120, "legacy layout");
    memcpy(&legacy.sample, full_data + sizeof current, sizeof legacy.sample);
    uint8_t *old = (uint8_t *)&legacy;
    PmSamplingGetCounterDataInfo old_info = {sizeof old_info, NULL, old, sizeof legacy, 0, 0, 0};
    assert(!cuptiPmSamplingGetCounterDataInfo(&old_info));
    assert(old_info.numTotalSamples == 1 && old_info.numCompletedSamples == 1);
    PmSamplingCounterDataGetSampleInfo old_sample = {sizeof old_sample, NULL, obj4, old,
                                                     sizeof legacy, 0, 0, 0};
    assert(!cuptiPmSamplingCounterDataGetSampleInfo(&old_sample));
    assert(old_sample.startTimestamp == 100000 && old_sample.endTimestamp == 200000);
    batch.pCounterDataImage = old;
    batch.counterDataImageSize = sizeof legacy;
    for (unsigned i = 0; i < 58; ++i)
        results[i] = -1;
    // ID 41 needs a wrap bound even when every other formula is valid.
    assert(cuptiProfilerHostEvaluateToGpuValues(&batch) == 27);
    for (unsigned i = 0; i < 58; ++i)
        assert(results[i] == -1);
    batch.numMetrics = 57;
    assert(!cuptiProfilerHostEvaluateToGpuValues(&batch));
    for (unsigned i = 0; i < 20; ++i)
        assert(results[i] == exp4[i]);
    for (unsigned i = 0; i < 22; ++i)
        assert(results[20 + i] == derived_exp[i]);
    for (unsigned i = 42; i < 51; ++i)
        assert(results[i] == 0.0);
    for (unsigned i = 0; i < 6; ++i)
        assert(results[51 + i] == extra_values[i]);
    PmSamplingCounterDataImageInitialize old_init = {sizeof old_init, NULL, obj4, sizeof legacy, old};
    PmSamplingDecodeData old_decode = {sizeof old_decode, NULL, obj4, old, sizeof legacy, 0, 0};
    assert(cuptiPmSamplingCounterDataImageInitialize(&old_init) == 1);
    assert(cuptiPmSamplingDecodeData(&old_decode) == 1);
    legacy.header.count = (1ULL << 32) + 1;
    assert(cuptiProfilerHostEvaluateToGpuValues(&batch) == 1);
    legacy.header.count = 2;
    assert(cuptiProfilerHostEvaluateToGpuValues(&batch) == 1);

    // Overlong (>=128 byte) metric name must fail cleanly with CUPTI_ERROR_NOT_SUPPORTED (27).
    const char *overlong[1] = {
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
        "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
    };
    double sentinel = -1.0;
    ProfilerHostEvaluateToGpuValues ev_bad = {sizeof ev_bad, NULL, h4, full_data, sizeof full_data,
                                              0, overlong, 1, &sentinel};
    assert(cuptiProfilerHostEvaluateToGpuValues(&ev_bad) == 27);
    assert(sentinel == -1.0);

    // Narrow slot-mask enforcement: plan with only slot 0 rejects evaluating slot 1 (tensor) cleanly.
    uint8_t narrow_data[sizeof(ImageHeader) + sizeof(CounterSample)];
    memcpy(narrow_data, full_data, sizeof narrow_data);
    ((ImageHeader *)narrow_data)->plan.mask = 1u;
    ((ImageHeader *)narrow_data)->count = 1;
    const char *only_active[1] = {"sm__cycles_active.sum"};
    double active_val = 0.0;
    ProfilerHostEvaluateToGpuValues ev_ok = {sizeof ev_ok, NULL, h4, narrow_data,
                                             sizeof narrow_data, 0, only_active, 1, &active_val};
    assert(!cuptiProfilerHostEvaluateToGpuValues(&ev_ok));
    assert(active_val == 10.0);
    const char *need_tensor[1] = {
        "sm__pipe_tensor_cycles_active_realtime.avg.pct_of_peak_sustained_elapsed"
    };
    double untouched = -2.0;
    ProfilerHostEvaluateToGpuValues ev_deny = {sizeof ev_deny, NULL, h4, narrow_data,
                                               sizeof narrow_data, 0, need_tensor, 1, &untouched};
    assert(cuptiProfilerHostEvaluateToGpuValues(&ev_deny) == 27);
    assert(untouched == -2.0);
    // Stop triggers a hardware PMA overflow during stop_pm(); the next decode() MUST report it!
    PmSamplingStop stop4 = {sizeof stop4, NULL, obj4};
    assert(!cuptiPmSamplingStop(&stop4));
    assert(!cuptiPmSamplingDecodeData(&dec4));
    assert(dec4.overflow == 1);
    // Subsequent decode() clears the latched overflow.
    assert(!cuptiPmSamplingDecodeData(&dec4));
    assert(dec4.overflow == 0);
    assert(!cuptiPmSamplingDisable(&(PmSamplingDisable){sizeof(PmSamplingDisable), NULL, obj4}));
    // The saved image must still be sufficient after the collector has closed.
    memset(values, 0, sizeof values);
    assert(!cuptiProfilerHostEvaluateToGpuValues(&pct));
    for (unsigned i = 0; i < 9; ++i)
        assert(values[i] == expected_pct[i]);
    assert(!cuptiProfilerHostDeinitialize(&(ProfilerHostDeinitialize){sizeof(ProfilerHostDeinitialize), NULL, h4}));
    assert(!cuptiProfilerDeInitialize(&end));
    return 0;
}
#endif
#endif
