#define _GNU_SOURCE
#include "cupti_test.h"
#include "profiler_params.h"
#include <dlfcn.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef PC_PROVIDER

#define MAX_FEED 64

static int g_open[16];
static int g_running[16];
static size_t g_last_hw_buf[16];
static int g_open_calls;
static int g_start_calls;
static int g_stop_calls;
static int g_close_calls;
static int g_next_open_rc;
static int g_next_overflow;
static uint64_t g_next_dropped;
static int g_full_rounds;
static uint64_t g_full_idx;
static rupti_pc g_feed[MAX_FEED];
static size_t g_feed_len;
static size_t g_feed_pos;

void pc_mock_reset(void) {
    memset(g_open, 0, sizeof g_open);
    memset(g_running, 0, sizeof g_running);
    memset(g_last_hw_buf, 0, sizeof g_last_hw_buf);
    g_open_calls = g_start_calls = g_stop_calls = g_close_calls = 0;
    g_next_open_rc = 0;
    g_next_overflow = 0;
    g_next_dropped = 0;
    g_full_rounds = 0;
    g_full_idx = 0;
    g_feed_len = g_feed_pos = 0;
}

void pc_mock_set_open_rc(int rc) { g_next_open_rc = rc; }
void pc_mock_set_overflow(int ov, uint64_t dropped) {
    g_next_overflow = ov;
    g_next_dropped = dropped;
}
// Make the next `n` backend drains return a full `max_out` batch of
// distinct synthetic PCs, so the session drain hits the round cap and
// sets hw_pending exactly as a saturated hardware ring would.
void pc_mock_set_full_rounds(int n) { g_full_rounds = n; }

void pc_mock_push(uint64_t pc, uint8_t key, uint8_t wave, uint8_t active, uint8_t reason) {
    assert(g_feed_len < MAX_FEED);
    g_feed[g_feed_len++] = (rupti_pc){
        .pc = pc, .key = key, .wave = wave, .active = active, .reason = reason
    };
}

void pc_mock_stats(int *opens, int *starts, int *stops, int *closes, size_t *last_buf) {
    if (opens) *opens = g_open_calls;
    if (starts) *starts = g_start_calls;
    if (stops) *stops = g_stop_calls;
    if (closes) *closes = g_close_calls;
    if (last_buf) *last_buf = g_last_hw_buf[0];
}

int rupti_pc_stream_open(uint32_t ordinal, size_t hw_buffer_bytes) {
    if (g_next_open_rc != 0) {
        int rc = g_next_open_rc;
        g_next_open_rc = 0;
        return rc;
    }
    ++g_open_calls;
    if (ordinal >= 16) return -EINVAL;
    if (g_open[ordinal]) return -EBUSY;
    g_open[ordinal] = 1;
    g_running[ordinal] = 0;
    g_last_hw_buf[ordinal] = hw_buffer_bytes;
    return 0;
}

int rupti_pc_stream_start(uint32_t ordinal) {
    ++g_start_calls;
    if (ordinal >= 16) return -EINVAL;
    if (!g_open[ordinal]) return -ENODEV;
    if (g_running[ordinal]) return -EBUSY;
    g_running[ordinal] = 1;
    return 0;
}

int rupti_pc_stream_drain(uint32_t ordinal, rupti_pc *out, size_t max_out, size_t *count_out,
                          uint64_t *dropped_out, int *overflow_out) {
    if (ordinal >= 16 || !count_out || !dropped_out || !overflow_out || (max_out && !out))
        return -EINVAL;
    if (!g_open[ordinal]) return -ENODEV;
    if (g_full_rounds > 0) {
        --g_full_rounds;
        for (size_t i = 0; i < max_out; ++i)
            out[i] = (rupti_pc){.pc = 0x10000ULL + (g_full_idx++), .key = 18,
                                .wave = 1, .active = 1, .reason = 1};
        *count_out = max_out;
        *dropped_out = 0;
        *overflow_out = 0;
        return 0;
    }
    if (g_next_overflow) {
        g_next_overflow = 0;
        *count_out = 0;
        *dropped_out = g_next_dropped ? g_next_dropped : 1;
        g_next_dropped = 0;
        *overflow_out = 1;
        g_feed_pos = g_feed_len;
        return 0;
    }
    size_t avail = g_feed_len - g_feed_pos;
    size_t n = avail < max_out ? avail : max_out;
    for (size_t i = 0; i < n; ++i)
        out[i] = g_feed[g_feed_pos + i];
    g_feed_pos += n;
    *count_out = n;
    *dropped_out = g_next_dropped;
    g_next_dropped = 0;
    *overflow_out = 0;
    return 0;
}

int rupti_pc_stream_stop(uint32_t ordinal) {
    ++g_stop_calls;
    if (ordinal >= 16) return -EINVAL;
    if (!g_open[ordinal]) return -ENODEV;
    g_running[ordinal] = 0;
    return 0;
}

int rupti_pc_stream_close(uint32_t ordinal) {
    ++g_close_calls;
    if (ordinal >= 16) return -EINVAL;
    if (!g_open[ordinal]) return -ENODEV;
    g_open[ordinal] = 0;
    g_running[ordinal] = 0;
    return 0;
}

#else

typedef void (*mock_reset_fn)(void);
typedef void (*mock_set_open_rc_fn)(int);
typedef void (*mock_set_overflow_fn)(int, uint64_t);
typedef void (*mock_set_full_rounds_fn)(int);
typedef void (*mock_push_fn)(uint64_t, uint8_t, uint8_t, uint8_t, uint8_t);
typedef void (*mock_stats_fn)(int *, int *, int *, int *, size_t *);

static mock_reset_fn mock_reset;
static mock_set_open_rc_fn mock_set_open_rc;
static mock_set_overflow_fn mock_set_overflow;
static mock_set_full_rounds_fn mock_set_full_rounds;
static mock_push_fn mock_push;
static mock_stats_fn mock_stats;

static uint64_t g_custom_crc_calls;
static void custom_crc_cb(const void *cubin, size_t cubin_size, uint64_t *crc) {
    ++g_custom_crc_calls;
    const uint8_t *b = (const uint8_t *)cubin;
    *crc = 0xCAFE000000000000ULL | ((uint64_t)cubin_size << 8) | (uint64_t)b[0];
}

static void load_mock(void) {
    void *h = dlopen("librupti.so", RTLD_NOW | RTLD_GLOBAL);
    assert(h != NULL);
    mock_reset = (mock_reset_fn)dlsym(h, "pc_mock_reset");
    mock_set_open_rc = (mock_set_open_rc_fn)dlsym(h, "pc_mock_set_open_rc");
    mock_set_overflow = (mock_set_overflow_fn)dlsym(h, "pc_mock_set_overflow");
    mock_set_full_rounds = (mock_set_full_rounds_fn)dlsym(h, "pc_mock_set_full_rounds");
    mock_push = (mock_push_fn)dlsym(h, "pc_mock_push");
    mock_stats = (mock_stats_fn)dlsym(h, "pc_mock_stats");
    assert(mock_reset && mock_set_open_rc && mock_set_overflow && mock_set_full_rounds &&
           mock_push && mock_stats);
}

static void test_stall_reasons(void) {
    size_t count = 0;
    PcSamplingGetNumStallReasonsParams np = {sizeof np, NULL, NULL, &count};
    assert(cuptiPCSamplingGetNumStallReasons(&np) == 0);
    assert(count == 12);

    uint32_t idxs[12] = {0};
    char buf[12][128];
    char *ptrs[12];
    for (int i = 0; i < 12; ++i) {
        memset(buf[i], 0xaa, sizeof buf[i]);
        ptrs[i] = buf[i];
    }
    PcSamplingGetStallReasonsParams sp = {sizeof sp, NULL, NULL, 12, idxs, ptrs};
    assert(cuptiPCSamplingGetStallReasons(&sp) == 0);
    for (int i = 0; i < 12; ++i) {
        assert(idxs[i] == (uint32_t)(i + 1));
        assert(strncmp(buf[i], "smsp__pcsamp_warps_issue_stalled_", 33) == 0);
        assert(strlen(buf[i]) < 128);
    }

    // Too small count rejected.
    sp.numStallReasons = 11;
    assert(cuptiPCSamplingGetStallReasons(&sp) == 1);
}

static void test_continuous_pagination_and_disable_drain(void) {
    mock_reset();
    void *ctx = (void *)0x11110;
    PcSamplingCtxParams cp = {sizeof cp, NULL, ctx};

    // Operations before Enable must fail with 7 (INVALID_OPERATION).
    assert(cuptiPCSamplingDisable(&cp) == 7);
    assert(cuptiPCSamplingStart(&cp) == 7);
    assert(cuptiPCSamplingStop(&cp) == 7);

    // Backend errno mapping: -EACCES -> 35, -EBUSY -> 26.
    mock_set_open_rc(-EACCES);
    assert(cuptiPCSamplingEnable(&cp) == 35);
    mock_set_open_rc(-EBUSY);
    assert(cuptiPCSamplingEnable(&cp) == 26);

    assert(cuptiPCSamplingEnable(&cp) == 0);
    // Double Enable fails with 7.
    assert(cuptiPCSamplingEnable(&cp) == 7);

    // Verify default config attributes & write-only rejections.
    PcSamplingConfigInfo get_attrs[9];
    memset(get_attrs, 0, sizeof get_attrs);
    get_attrs[0].attributeType = 1; // period
    get_attrs[1].attributeType = 3; // scratch
    get_attrs[2].attributeType = 4; // hw_buf
    get_attrs[3].attributeType = 5; // mode
    get_attrs[4].attributeType = 6; // start_stop
    get_attrs[5].attributeType = 9; // sleep
    PcSamplingConfigParams gp = {sizeof gp, NULL, ctx, 6, get_attrs};
    assert(cuptiPCSamplingGetConfigurationAttribute(&gp) == 0);
    assert((uint32_t)get_attrs[0].data[0] == 12);
    assert((size_t)get_attrs[1].data[0] == (1ULL << 20));
    assert((size_t)get_attrs[2].data[0] == (32ULL << 20));
    assert((uint32_t)get_attrs[3].data[0] == 1);
    assert((uint32_t)get_attrs[4].data[0] == 0);
    assert((uint32_t)get_attrs[5].data[0] == 100);

    // Write-only attr 2 (STALL_REASON) returns 7; invalid attr 99 returns 1.
    PcSamplingConfigInfo wo = {.attributeType = 2};
    gp.numAttributes = 1;
    gp.pPCSamplingConfigurationInfo = &wo;
    assert(cuptiPCSamplingGetConfigurationAttribute(&gp) == 7 && wo.attributeStatus == 7);
    wo.attributeType = 99;
    assert(cuptiPCSamplingGetConfigurationAttribute(&gp) == 1 && wo.attributeStatus == 1);

    // Configure via sequential SetConfigurationAttribute calls.
    PcSamplingConfigInfo set1 = {.attributeType = 1, .data = {10, 0, 0}};
    PcSamplingConfigParams sp = {sizeof sp, NULL, ctx, 1, &set1};
    assert(cuptiPCSamplingSetConfigurationAttribute(&sp) == 0 && set1.attributeStatus == 0);

    uint32_t bad_stalls[2] = {1, 13};
    PcSamplingConfigInfo set_bad = {.attributeType = 2, .data = {2, (uintptr_t)bad_stalls, 0}};
    sp.pPCSamplingConfigurationInfo = &set_bad;
    assert(cuptiPCSamplingSetConfigurationAttribute(&sp) == 1 && set_bad.attributeStatus == 1);

    uint32_t stalls[3] = {1, 4, 8};
    PcSamplingStallReason final_stalls[4][3];
    PcSamplingPCData final_pcs[4];
    memset(final_pcs, 0, sizeof final_pcs);
    for (int i = 0; i < 4; ++i) {
        final_pcs[i].size = sizeof final_pcs[i];
        final_pcs[i].stallReason = final_stalls[i];
    }
    PcSamplingData final_buf = {
        .size = sizeof final_buf,
        .collectNumPcs = 4,
        .pPcData = final_pcs,
    };

    PcSamplingConfigInfo set_batch[3];
    memset(set_batch, 0, sizeof set_batch);
    set_batch[0].attributeType = 2; // STALL_REASON
    set_batch[0].data[0] = 3;
    set_batch[0].data[1] = (uintptr_t)stalls;
    set_batch[1].attributeType = 4; // HW_BUF_SIZE = 8 MiB
    set_batch[1].data[0] = 8ULL << 20;
    set_batch[2].attributeType = 8; // SAMPLING_DATA_BUFFER
    set_batch[2].data[0] = (uintptr_t)&final_buf;
    sp.numAttributes = 3;
    sp.pPCSamplingConfigurationInfo = set_batch;
    assert(cuptiPCSamplingSetConfigurationAttribute(&sp) == 0);

    int opens = 0, starts = 0, stops = 0, closes = 0;
    size_t last_buf = 0;
    mock_stats(&opens, &starts, &stops, &closes, &last_buf);
    assert(last_buf == (8ULL << 20) && opens >= 2 && starts >= 1);

    // Start/Stop disallowed in continuous mode.
    assert(cuptiPCSamplingStart(&cp) == 7);
    assert(cuptiPCSamplingStop(&cp) == 7);

    // Feed 6 samples: 3 distinct matching PCs + 1 filtered-out stall reason (2).
    mock_push(0x1000, 18, 1, 1, 1);
    mock_push(0x1000, 9, 2, 1, 4);
    mock_push(0x1000, 9, 3, 1, 4);
    mock_push(0x2000, 12, 4, 1, 8);
    mock_push(0x3000, 18, 5, 1, 1);
    mock_push(0x4000, 6, 6, 1, 2); // filtered out by stall mask {1,4,8}!

    PcSamplingStallReason page_stalls[2][3];
    PcSamplingPCData page_pcs[2];
    memset(page_pcs, 0, sizeof page_pcs);
    for (int i = 0; i < 2; ++i) {
        page_pcs[i].size = sizeof page_pcs[i];
        page_pcs[i].stallReason = page_stalls[i];
    }
    PcSamplingData data = {
        .size = sizeof data,
        .collectNumPcs = 2,
        .pPcData = page_pcs,
    };
    PcSamplingGetDataParams gdp = {sizeof gdp, NULL, ctx, &data};

    // Page 1: 2 of 3 unique PCs emitted. totalNumPcs counts only the
    // records populated by THIS call (2 <= collectNumPcs), and
    // remaining = 1. Iterating 0..totalNumPcs must stay inside pPcData.
    assert(cuptiPCSamplingGetData(&gdp) == 0);
    assert(data.totalSamples == 6);
    assert(data.totalNumPcs == 2);
    assert(data.remainingNumPcs == 1);
    assert(data.hardwareBufferFull == 0);

    uint64_t seen_pcs[3] = {0};
    uint32_t seen_totals[3] = {0};
    for (size_t i = 0; i < data.totalNumPcs; ++i) {
        seen_pcs[i] = page_pcs[i].pcOffset;
        assert(page_pcs[i].functionName && strcmp(page_pcs[i].functionName, "<gpu_pc>") == 0);
        for (size_t s = 0; s < page_pcs[i].stallReasonCount; ++s)
            seen_totals[i] += page_stalls[i][s].samples;
    }

    // Page 2: remaining 1 PC emitted by this call, remaining = 0.
    assert(cuptiPCSamplingGetData(&gdp) == 0);
    assert(data.totalNumPcs == 1);
    assert(data.remainingNumPcs == 0);
    seen_pcs[2] = page_pcs[0].pcOffset;
    for (size_t s = 0; s < page_pcs[0].stallReasonCount; ++s)
        seen_totals[2] += page_stalls[0][s].samples;

    // Verify all 3 PCs {0x1000: 3, 0x2000: 1, 0x3000: 1} arrived, 0x4000 filtered out.
    int found1 = 0, found2 = 0, found3 = 0;
    for (int i = 0; i < 3; ++i) {
        if (seen_pcs[i] == 0x1000) { assert(seen_totals[i] == 3); ++found1; }
        else if (seen_pcs[i] == 0x2000) { assert(seen_totals[i] == 1); ++found2; }
        else if (seen_pcs[i] == 0x3000) { assert(seen_totals[i] == 1); ++found3; }
        else assert(0);
    }
    assert(found1 == 1 && found2 == 1 && found3 == 1);

    // Continuous batch 2: new sample on previously-seen PC 0x1000 must report 1 (no double-count!).
    mock_push(0x1000, 18, 1, 1, 1);
    assert(cuptiPCSamplingGetData(&gdp) == 0);
    assert(data.totalSamples == 1 && data.totalNumPcs == 1 && data.remainingNumPcs == 0);
    assert(page_pcs[0].pcOffset == 0x1000 && page_pcs[0].stallReasonCount == 1);
    assert(page_stalls[0][0].pcSamplingStallReasonIndex == 1 && page_stalls[0][0].samples == 1);

    // Overflow reporting & clean recovery.
    mock_set_overflow(1, 5);
    assert(cuptiPCSamplingGetData(&gdp) == 8);
    assert(data.hardwareBufferFull == 1 && data.totalNumPcs == 0 && data.droppedSamples == 5);
    mock_push(0x5000, 12, 1, 1, 8);
    assert(cuptiPCSamplingGetData(&gdp) == 0);
    assert(data.hardwareBufferFull == 0 && data.totalNumPcs == 1 && page_pcs[0].pcOffset == 0x5000);

    // Re-pagination after a full reset: 3 new distinct PCs paginate
    // 2 + 1 exactly, with no duplicate or skipped PC.
    mock_push(0x7000, 18, 1, 1, 1);
    mock_push(0x7001, 18, 1, 1, 1);
    mock_push(0x7002, 18, 1, 1, 1);
    assert(cuptiPCSamplingGetData(&gdp) == 0);
    assert(data.totalNumPcs == 2 && data.remainingNumPcs == 1);
    assert(page_pcs[0].pcOffset != page_pcs[1].pcOffset);
    assert(cuptiPCSamplingGetData(&gdp) == 0);
    assert(data.totalNumPcs == 1 && data.remainingNumPcs == 0);

    // Final samples drained into SAMPLING_DATA_BUFFER on Disable.
    mock_push(0x6000, 18, 1, 1, 1);
    assert(cuptiPCSamplingDisable(&cp) == 0);
    assert(final_buf.totalNumPcs == 1 && final_pcs[0].pcOffset == 0x6000);
    mock_stats(&opens, &starts, &stops, &closes, &last_buf);
    assert(closes == opens);
}

static void test_enable_failure_no_poison_and_null_ctx(void) {
    mock_reset();
    void *ctx = (void *)0x44440;
    PcSamplingCtxParams cp = {sizeof cp, NULL, ctx};

    // Backend open failure must not claim a slot: a following Enable
    // on the same ctx succeeds instead of failing with INVALID_OPERATION.
    mock_set_open_rc(-EACCES);
    assert(cuptiPCSamplingEnable(&cp) == 35);
    assert(cuptiPCSamplingEnable(&cp) == 0);
    assert(cuptiPCSamplingDisable(&cp) == 0);

    // Null ctx resolves through current_context() (no registered
    // context in the harness) to a non-zero dangling key: Enable
    // succeeds with ordinal 0, and a second distinct Enable on the
    // same resolved key is a duplicate.
    PcSamplingCtxParams null_cp = {sizeof null_cp, NULL, NULL};
    assert(cuptiPCSamplingEnable(&null_cp) == 0);
    assert(cuptiPCSamplingEnable(&null_cp) == 7);
    assert(cuptiPCSamplingDisable(&null_cp) == 0);
}

static void test_set_config_atomic_rollback(void) {
    mock_reset();
    void *ctx = (void *)0x55550;
    PcSamplingCtxParams cp = {sizeof cp, NULL, ctx};
    assert(cuptiPCSamplingEnable(&cp) == 0);

    // Batch: valid period change followed by an invalid attribute.
    PcSamplingConfigInfo batch[2];
    memset(batch, 0, sizeof batch);
    batch[0].attributeType = 1;
    batch[0].data[0] = 20;
    batch[1].attributeType = 1;
    batch[1].data[0] = 4; // period below the valid range
    PcSamplingConfigParams sp = {sizeof sp, NULL, ctx, 2, batch};
    assert(cuptiPCSamplingSetConfigurationAttribute(&sp) == 1);
    assert(batch[0].attributeStatus == 0);
    assert(batch[1].attributeStatus == 1);

    // The valid first attribute must NOT have been committed.
    PcSamplingConfigInfo q = {.attributeType = 1};
    PcSamplingConfigParams qp = {sizeof qp, NULL, ctx, 1, &q};
    assert(cuptiPCSamplingGetConfigurationAttribute(&qp) == 0);
    assert((uint32_t)q.data[0] == 12);

    // The rejected batch must not have stopped, restarted, or
    // reopened the stream (Enable opens it; start is lazy).
    int opens = 0, starts = 0, stops = 0, closes = 0;
    size_t last_buf = 0;
    mock_stats(&opens, &starts, &stops, &closes, &last_buf);
    assert(opens == 1 && starts == 0 && stops == 0 && closes == 0);

    assert(cuptiPCSamplingDisable(&cp) == 0);
}

static void test_stall_mask_change_clears_stale_reasons(void) {
    mock_reset();
    void *ctx = (void *)0x66660;
    PcSamplingCtxParams cp = {sizeof cp, NULL, ctx};
    assert(cuptiPCSamplingEnable(&cp) == 0);

    uint32_t reasons1[3] = {1, 4, 8};
    PcSamplingConfigInfo set1 = {.attributeType = 2,
                                .data = {3, (uintptr_t)reasons1, 0}};
    PcSamplingConfigParams sp = {sizeof sp, NULL, ctx, 1, &set1};
    assert(cuptiPCSamplingSetConfigurationAttribute(&sp) == 0);

    PcSamplingStallReason sr[1][12];
    PcSamplingPCData pcs[1];
    memset(pcs, 0, sizeof pcs);
    pcs[0].size = sizeof pcs[0];
    pcs[0].stallReason = sr[0];
    PcSamplingData data = {.size = sizeof data, .collectNumPcs = 1, .pPcData = pcs};
    PcSamplingGetDataParams gdp = {sizeof gdp, NULL, ctx, &data};

    mock_push(0x9000, 18, 1, 1, 1);
    mock_push(0x9000, 9, 2, 1, 4);
    assert(cuptiPCSamplingGetData(&gdp) == 0);
    assert(data.totalNumPcs == 1 && pcs[0].stallReasonCount == 2);

    // Narrow the mask to reason 1 only: previously collected reason-4
    // counts must not leak into the next GetData.
    uint32_t reasons2[1] = {1};
    PcSamplingConfigInfo set2 = {.attributeType = 2,
                                .data = {1, (uintptr_t)reasons2, 0}};
    sp.pPCSamplingConfigurationInfo = &set2;
    assert(cuptiPCSamplingSetConfigurationAttribute(&sp) == 0);
    assert(cuptiPCSamplingGetData(&gdp) == 0);
    assert(data.totalNumPcs == 0);

    assert(cuptiPCSamplingDisable(&cp) == 0);
}

static void test_finalize_does_not_write_freed_data_buf(void) {
    mock_reset();
    void *ctx = (void *)0x77770;
    PcSamplingCtxParams cp = {sizeof cp, NULL, ctx};
    assert(cuptiPCSamplingEnable(&cp) == 0);

    PcSamplingStallReason *sr = malloc(sizeof *sr * 12);
    PcSamplingPCData *pcs = malloc(sizeof *pcs);
    assert(sr && pcs);
    memset(pcs, 0, sizeof *pcs);
    pcs->size = sizeof *pcs;
    pcs->stallReason = sr;
    PcSamplingData *buf = malloc(sizeof *buf);
    assert(buf);
    *buf = (PcSamplingData){.size = sizeof *buf, .collectNumPcs = 1, .pPcData = pcs};

    PcSamplingConfigInfo set8 = {.attributeType = 8, .data = {(uintptr_t)buf, 0, 0}};
    PcSamplingConfigParams sp = {sizeof sp, NULL, ctx, 1, &set8};
    assert(cuptiPCSamplingSetConfigurationAttribute(&sp) == 0);

    mock_push(0xA000, 18, 1, 1, 1);
    // Free the caller buffer before cuptiFinalize: teardown must not
    // write into it (would segfault or corrupt the heap).
    free(buf);
    free(pcs);
    free(sr);
    assert(cuptiFinalize() == 0);
}

static void test_start_stop_ranges(void) {
    mock_reset();
    void *ctx = (void *)0x22220;
    PcSamplingCtxParams cp = {sizeof cp, NULL, ctx};
    assert(cuptiPCSamplingEnable(&cp) == 0);

    PcSamplingConfigInfo ss = {.attributeType = 6, .data = {1, 0, 0}};
    PcSamplingConfigParams sp = {sizeof sp, NULL, ctx, 1, &ss};
    assert(cuptiPCSamplingSetConfigurationAttribute(&sp) == 0);

    // Stop before Start rejected with 7.
    assert(cuptiPCSamplingStop(&cp) == 7);

    // Range 1.
    assert(cuptiPCSamplingStart(&cp) == 0);
    // Double Start and SetConfig while running rejected with 7.
    assert(cuptiPCSamplingStart(&cp) == 7);
    PcSamplingConfigInfo per = {.attributeType = 1, .data = {14, 0, 0}};
    sp.pPCSamplingConfigurationInfo = &per;
    assert(cuptiPCSamplingSetConfigurationAttribute(&sp) == 7);

    mock_push(0x7000, 18, 1, 1, 1);
    assert(cuptiPCSamplingStop(&cp) == 0);

    PcSamplingStallReason sr[2][12];
    PcSamplingPCData pcs[2];
    memset(pcs, 0, sizeof pcs);
    for (int i = 0; i < 2; ++i) {
        pcs[i].size = sizeof pcs[i];
        pcs[i].stallReason = sr[i];
    }
    PcSamplingData data = {.size = sizeof data, .collectNumPcs = 2, .pPcData = pcs};
    PcSamplingGetDataParams gdp = {sizeof gdp, NULL, ctx, &data};
    assert(cuptiPCSamplingGetData(&gdp) == 0);
    assert(data.rangeId == 1 && data.totalNumPcs == 1 && pcs[0].pcOffset == 0x7000);

    // Range 2 starts with fresh buckets and incremented rangeId.
    assert(cuptiPCSamplingStart(&cp) == 0);
    mock_push(0x8000, 9, 2, 1, 4);
    assert(cuptiPCSamplingStop(&cp) == 0);
    assert(cuptiPCSamplingGetData(&gdp) == 0);
    assert(data.rangeId == 2 && data.totalNumPcs == 1 && pcs[0].pcOffset == 0x8000);

    assert(cuptiPCSamplingDisable(&cp) == 0);
}

static void test_cubin_crc_legacy_and_finalize(void) {
    mock_reset();
    const char payload[] = "123456789";
    GetCubinCrcParams crcp = {sizeof crcp, 9, payload, 0};
    assert(cuptiGetCubinCrc(&crcp) == 0);
    assert(crcp.cubinCrc == 0x06d5573923c6cdfcULL);

    // Custom callback overrides default FNV-1a.
    assert(cuptiRegisterComputeCrcCallback(NULL) == 1);
    assert(cuptiRegisterComputeCrcCallback(custom_crc_cb) == 0);
    crcp.cubinCrc = 0;
    assert(cuptiGetCubinCrc(&crcp) == 0);
    assert(g_custom_crc_calls == 1);
    assert(crcp.cubinCrc == (0xCAFE000000000000ULL | (9ULL << 8) | (uint64_t)'1'));

    // Legacy cuptiActivityConfigurePCSampling: CUDA 12 returns 0, CUDA 13 returns 38.
    ActivityPcSamplingConfig acfg = {.size = sizeof acfg, .samplingPeriod = 3, .samplingPeriod2 = 0};
    int expected_legacy = (PROFILE >= 13) ? 38 : 0;
    assert(cuptiActivityConfigurePCSampling(NULL, &acfg) == expected_legacy);
    acfg.samplingPeriod = 0;
    acfg.samplingPeriod2 = 14;
    assert(cuptiActivityConfigurePCSampling(NULL, &acfg) == expected_legacy);
    acfg.samplingPeriod2 = 4; // out of 5..=31
    assert(cuptiActivityConfigurePCSampling(NULL, &acfg) == 1);
    acfg.size = 8; // too small
    acfg.samplingPeriod2 = 12;
    assert(cuptiActivityConfigurePCSampling(NULL, &acfg) == 1);

    // Open session + call cuptiFinalize -> tears down stream AND resets CRC callback!
    void *ctx = (void *)0x33330;
    PcSamplingCtxParams cp = {sizeof cp, NULL, ctx};
    assert(cuptiPCSamplingEnable(&cp) == 0);
    PcSamplingConfigInfo set1 = {.attributeType = 1, .data = {12, 0, 0}};
    PcSamplingConfigParams sp = {sizeof sp, NULL, ctx, 1, &set1};
    assert(cuptiPCSamplingSetConfigurationAttribute(&sp) == 0);
    assert(cuptiFinalize() == 0);

    int opens = 0, starts = 0, stops = 0, closes = 0;
    mock_stats(&opens, &starts, &stops, &closes, NULL);
    assert(opens == 1 && starts == 1 && stops == 1 && closes == 1);

    // After finalize, CRC callback is reset back to default FNV-1a.
    crcp.cubinCrc = 0;
    assert(cuptiGetCubinCrc(&crcp) == 0);
    assert(g_custom_crc_calls == 1);
    assert(crcp.cubinCrc == 0x06d5573923c6cdfcULL);

    // Non-null pPriv / tiny structSize rejected with 1.
    PcSamplingCtxParams bad_priv = {sizeof bad_priv, (void *)1, ctx};
    assert(cuptiPCSamplingEnable(&bad_priv) == 1);
    PcSamplingCtxParams bad_sz = {8, NULL, ctx};
    assert(cuptiPCSamplingEnable(&bad_sz) == 1);
}

static void test_hw_pending_tail(void) {
    mock_reset();
    void *ctx = (void *)0x88880;
    PcSamplingCtxParams cp = {sizeof cp, NULL, ctx};
    assert(cuptiPCSamplingEnable(&cp) == 0);

    // 17 full hardware rounds of 1024 distinct PCs each. The first
    // session drain hits the 16-round cap, sets hw_pending, and
    // leaves the 17th round unread in the ring; batch-1 PCs are
    // 0x10000..0x13FFF and the tail round is 0x14000..0x147FF.
    mock_set_full_rounds(17);
    // Paginate with cap < unique_pcs so batch 1 needs several pages.
    const size_t cap = 512;
    PcSamplingStallReason *sr = malloc(sizeof *sr * cap * 12);
    PcSamplingPCData *pcs = malloc(sizeof *pcs * cap);
    assert(sr && pcs);
    for (size_t i = 0; i < cap; ++i) {
        memset(&pcs[i], 0, sizeof pcs[i]);
        pcs[i].size = sizeof pcs[i];
        pcs[i].stallReason = &sr[i * 12];
    }
    PcSamplingData data = {.size = sizeof data, .collectNumPcs = cap, .pPcData = pcs};
    PcSamplingGetDataParams gdp = {sizeof gdp, NULL, ctx, &data};

    // Batch 1: paginate until the final page reports the synthetic
    // remaining == 1 that signals the unread hardware tail. Every
    // page before the last must be full (cap PCs) and must not
    // re-drain (totalSamples stays at the 16-round count), and no
    // PC may be emitted twice.
    uint64_t seen[4096];
    size_t seen_len = 0;
    size_t pages = 0;
    do {
        assert(cuptiPCSamplingGetData(&gdp) == 0);
        assert(data.totalSamples == 16 * 1024);
        assert(data.totalNumPcs > 0 && data.totalNumPcs <= cap);
        if (data.remainingNumPcs > 1) {
            assert(data.totalNumPcs == cap);
        }
        ++pages;
        for (size_t i = 0; i < data.totalNumPcs; ++i) {
            assert(pcs[i].pcOffset >= 0x10000ULL && pcs[i].pcOffset < 0x14000ULL);
            for (size_t j = 0; j < seen_len; ++j) {
                assert(seen[j] != pcs[i].pcOffset);
            }
            assert(seen_len < sizeof seen / sizeof *seen);
            seen[seen_len++] = pcs[i].pcOffset;
        }
    } while (data.remainingNumPcs > 1);
    assert(pages >= 2);
    assert(data.remainingNumPcs == 1);
    assert(seen_len > cap);

    // Batch 2: the next GetData drains the 17th round and delivers
    // only tail PCs, paginated, ending at remaining == 0.
    size_t tail_len = 0;
    do {
        assert(cuptiPCSamplingGetData(&gdp) == 0);
        assert(data.totalNumPcs > 0 && data.totalNumPcs <= cap);
        if (data.remainingNumPcs > 0) {
            assert(data.totalNumPcs == cap);
        }
        for (size_t i = 0; i < data.totalNumPcs; ++i) {
            assert(pcs[i].pcOffset >= 0x14000ULL && pcs[i].pcOffset < 0x14800ULL);
            for (size_t j = 0; j < seen_len; ++j) {
                assert(seen[j] != pcs[i].pcOffset);
            }
            assert(seen_len < sizeof seen / sizeof *seen);
            seen[seen_len++] = pcs[i].pcOffset;
        }
        ++tail_len;
    } while (data.remainingNumPcs > 0);
    assert(tail_len > 0);
    assert(data.remainingNumPcs == 0);
    // The ring is now empty: one more GetData emits nothing.
    assert(cuptiPCSamplingGetData(&gdp) == 0);
    assert(data.totalNumPcs == 0 && data.remainingNumPcs == 0);
    free(sr);
    free(pcs);
    assert(cuptiPCSamplingDisable(&cp) == 0);
}

int main(void) {
    load_mock();
    test_stall_reasons();
    test_hw_pending_tail();
    test_continuous_pagination_and_disable_drain();
    test_enable_failure_no_poison_and_null_ctx();
    test_set_config_atomic_rollback();
    test_stall_mask_change_clears_stale_reasons();
    test_finalize_does_not_write_freed_data_buf();
    test_start_stop_ranges();
    test_cubin_crc_legacy_and_finalize();
    printf("CUPTI PC Sampling (CUDA %d): ALL PASSED\n", PROFILE);
    return 0;
}
#endif
