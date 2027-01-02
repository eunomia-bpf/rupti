#ifndef RUPTI_H
#define RUPTI_H
#include <stddef.h>
#include <stdint.h>
typedef struct {
    uint64_t kind, time, object, stream, a, b, c, d;
} rupti_record;
typedef struct {
    uint64_t (*now)(void);
    int (*create)(uint64_t *);
    int (*destroy)(uint64_t);
    int (*record)(uint64_t, uint64_t);
    int (*query)(uint64_t);
    int (*elapsed)(float *, uint64_t, uint64_t);
} rupti_callbacks;
/* Public Driver API adapters. Pass handles through uintptr_t wrappers.
 * params extracts CUfunction with cuGraphKernelNodeGetParams. */
typedef struct {
    rupti_callbacks events;
    int (*nodes)(uint64_t, uint64_t *, size_t *);
    int (*type)(uint64_t, int *);
    int (*params)(uint64_t, uint64_t *);
    int (*edges)(uint64_t, uint64_t *, uint64_t *, size_t *);
    int (*event_node)(uint64_t *, uint64_t, const uint64_t *, size_t, uint64_t);
    int (*depend)(uint64_t, const uint64_t *, const uint64_t *, size_t);
    int (*destroy_node)(uint64_t);
} rupti_graph_api;
typedef struct {
    uint64_t node, function, start, end;
} rupti_graph_slot;
/* Zero before use. One per executable, externally serialized. */
typedef struct {
    rupti_graph_api api;
    uint64_t owner, exec, pending, lost, completion, stream, correlation, epoch, ptimer,
        pending_time, reference;
    rupti_graph_slot slots[32];
    uint64_t nodes[32], from[128], to[128], plan[96];
    uint32_t incoming[32];
} rupti_graph;
typedef int (*rupti_instantiate_fn)(void **, void *, void **, char *, size_t);
int rupti_graph_instantiate(rupti_graph *, size_t, rupti_instantiate_fn, void **, void *, void **,
                            char *, size_t);
int rupti_graph_launch(rupti_graph *, uint64_t, int (*)(void *, void *), void *, void *);
int rupti_graph_poll(rupti_graph *);
int rupti_graph_destroy(rupti_graph *, int (*)(void *), void *);
int rupti_graph_release(rupti_graph *);
int rupti_observe(rupti_record);
size_t rupti_ring_bytes(void);
int rupti_ring_attach(void *, size_t, int initialize);
int rupti_ring_pop(rupti_record *);
int rupti_calibrate(uint64_t, uint64_t, uint64_t, uint64_t);
int rupti_gpu_to_cpu(uint64_t, uint64_t *);
typedef struct {
    uint64_t cpu, gpu;
} rupti_sample;
typedef struct {
    uint8_t clock, count, pad[6];
    rupti_sample samples[16];
} rupti_correlation;
int rupti_rm_sample(int, uint32_t, uint32_t, uint64_t (*)(void), rupti_sample *, uint64_t *);
typedef struct {
    int fd;
    uint32_t client, parent, object;
} rupti_rm;
typedef struct {
    uint32_t memory, pad;
    uint64_t offset, size;
    uint32_t available, reserved;
    uint64_t available_offset;
    uint8_t ctxsw, padding[3];
    uint32_t channel;
    uint64_t va;
} rupti_pma;
typedef struct {
    uint64_t consumed;
    uint8_t update, wait, pad[6];
    uint64_t available;
    uint8_t return_put, reserved[7];
    uint64_t put;
    uint32_t channel;
    uint8_t overflow, padding[3];
} rupti_cursor;
typedef struct {
    uint32_t first, read_end, write_end;
} rupti_profile;
typedef struct {
    uint8_t op, kind, status, quad;
    uint32_t group, subgroup, offset, hi, value, mask_hi, mask;
} rupti_reg;
typedef struct {
    uint32_t count, mode;
    uint8_t passed, direct, pad[2];
    rupti_reg ops[124];
} rupti_batch;
/* Supply fresh object handles, a subdevice parent for device mode or a
 * channel/group parent for context mode. Zero-initialize request structs. */
typedef struct {
    uint32_t architecture, implementation, blackwell, gpcs, max_tpc, sms;
    uint16_t counts[32];
    uint32_t masks[32];
} rupti_topology;
int rupti_rm_topology(const rupti_rm *subdevice, rupti_topology *out);
/* Borrow a programmed session until detach (NULL). Registers are aligned
 * byte offsets in SM, tensor, L2, DRAM and elapsed-cycle order. */
typedef struct {
    rupti_rm profiler;
    uint32_t subdevice, ordinal, registers[5], read_end;
} rupti_counter_source;
typedef struct {
    uint64_t time;
    uint32_t words[5], reserved;
} rupti_counter_snapshot;
int rupti_pm_attach(const rupti_counter_source *);
/* Optional extended collector. Extra register order is issued instructions,
 * active warps, L1 sectors, L2 hits, DRAM read/write bytes, NVLink RX/TX bytes,
 * PCIe read/write bytes and stalled warps (long scoreboard, wait, barrier,
 * short scoreboard, math pipe throttle). Supply peak warps per active SM. */
typedef struct {
    uint64_t time;
    uint32_t words[20], peak_warps, reserved;
} rupti_full_snapshot;
int rupti_pm_attach_full(const rupti_counter_source *, const uint32_t extra[15], uint32_t peak_warps);
/* Both snapshot calls require a borrowed collector. Auto-open sessions
 * return -ENOTSUP and supply counters only through the DMA stream. */
int rupti_pm_snapshot_full(uint32_t ordinal, uint64_t (*now)(void), rupti_full_snapshot *);
int rupti_pm_detach(uint32_t ordinal);
int rupti_pm_auto_open(uint32_t ordinal);
/* Both opens, Start, drain and peaks return -EBUSY during teardown.
 * Capabilities and snapshots return -ENODEV. Keep the original generation
 * for a checked close retry. On a live slot auto_open returns 0 and
 * auto_open_peaks returns -EEXIST. */
int rupti_pm_auto_close(uint32_t ordinal);
/* out[0] DRAM bytes/s, out[1] LTS sectors/s (zero rates mean unavailable),
 * out[2] nonzero collector generation. All three belong to one publication. */
int rupti_pm_peaks(uint32_t ordinal, uint64_t out[3]);
int rupti_pm_snapshot(uint32_t ordinal, uint64_t (*now)(void), rupti_counter_snapshot *);
int rupti_pm_stream_start(uint32_t ordinal, uint64_t interval_ns);
int rupti_pm_stream_stop(uint32_t ordinal);
int rupti_pm_stream_drain(uint32_t ordinal, rupti_full_snapshot *out, size_t max_out,
                          size_t *count_out, int *overflow_out);
/* Open and return the same triple under one slot lock. The _gen calls
 * compare under that lock before touching the collector or outputs.
 * A zero generation returns -EINVAL, a stale generation returns -ENODEV. */
int rupti_pm_auto_open_peaks(uint32_t ordinal, uint64_t out[3]);
int rupti_pm_auto_close_gen(uint32_t ordinal, uint64_t expected_gen);
/* required_mask selects FullSnapshot slots 0..19. Unsupported slots return
 * -EOPNOTSUPP. Zero accepts any nonempty set of armed units. */
int rupti_pm_stream_start_gen(uint32_t ordinal, uint64_t interval_ns, uint64_t expected_gen,
                              uint32_t required_mask);
int rupti_pm_stream_stop_gen(uint32_t ordinal, uint64_t expected_gen);
/* On success, optional lts_peak_out receives this stream's sectors/s under
 * the drain lock, or zero if its clock is unavailable. */
int rupti_pm_stream_drain_gen(uint32_t ordinal, uint64_t expected_gen, rupti_full_snapshot *out,
                              size_t max_out, size_t *count_out, int *overflow_out, uint64_t *lts_peak_out);
/* Same lock and peak contract as drain_gen. Status is 0 for no loss,
 * 1 for a gap or 2 for a terminal stopped gap. After 2 the consumer must
 * finish locally because another stream may already own the collector. */
int rupti_pm_stream_drain_status_gen(uint32_t ordinal, uint64_t expected_gen, rupti_full_snapshot *out,
                                     size_t max_out, size_t *count_out, int *status, uint64_t *lts_peak_out);
int rupti_pm_open(const rupti_rm *, uint32_t context_subdevice, uint32_t target_client,
                  uint32_t target_context);
int rupti_rm_free(const rupti_rm *);
int rupti_pm_permission(const rupti_rm *, uint8_t out[3]);
int rupti_pm_start(const rupti_rm *, rupti_pma *, int pc_window);
int rupti_pm_stop(const rupti_rm *, uint32_t channel, int pc_window);
int rupti_pm_update(const rupti_rm *, rupti_cursor *);
int rupti_pm_credits(const rupti_rm *, uint32_t channel, const uint16_t *, size_t);
int rupti_pm_stream_enable(const rupti_rm *, const rupti_profile *, const rupti_topology *);
/* Mask bits select snapshot words. Bit 5 is issued instructions.
 * A single pass programs compatible banks across all active TPCs.
 * Tensor cycles (bit 1) and elapsed cycles (bit 4) require separate passes. */
int rupti_pm_supported_counters(uint32_t ordinal, uint64_t generation);
int rupti_pm_stream_credits(const rupti_rm *, uint32_t channel, const rupti_topology *);
int rupti_pm_topology_credits(const rupti_rm *, uint32_t channel, const rupti_topology *);
int rupti_pm_exec(const rupti_rm *, const rupti_profile *, rupti_batch *);
int rupti_pc_program(const rupti_rm *, const rupti_profile *, rupti_batch *, uint32_t channel,
                     int blackwell, uint32_t max_tpc, const uint16_t *tpc_counts, size_t gpcs);
/* Credits are configured separately, before programming the topology. */
int rupti_pc_program_topology(const rupti_rm *, const rupti_profile *, const rupti_topology *);
int rupti_pm_program(const rupti_rm *, const rupti_profile *, const rupti_topology *,
                      uint32_t out_profile[9]);
int rupti_pm_span(const rupti_cursor *, uint64_t get, uint64_t size, uint64_t out[3]);
int rupti_counter_deltas(const uint32_t *, size_t, uint32_t previous[4], const uint32_t offsets[4],
                         uint32_t out[4]);
typedef struct {
    uint64_t bits;
    uint8_t used, pad[7];
} rupti_partial;
typedef struct {
    uint64_t pc;
    uint8_t key, wave, active, reason, pad[4];
} rupti_pc;
typedef struct {
    uint64_t pc, key, samples, error, active_lanes, issued_lanes;
} rupti_hot;
int rupti_pc_packet(const uint8_t data[32], rupti_partial states[2048], int blackwell,
                    rupti_pc out[4], uint32_t *tpc, uint32_t *dropped);
/* Optional host-supplied classifications, distinct from raw stall keys. */
typedef enum {
    RUPTI_OTHER = 256,
    RUPTI_LONG_SCOREBOARD,
    RUPTI_SHORT_SCOREBOARD,
    RUPTI_BARRIER,
    RUPTI_WAIT,
    RUPTI_MATH_PIPE_THROTTLE,
    RUPTI_NOT_SELECTED,
    RUPTI_IMC_MISS,
    RUPTI_DRAIN,
    RUPTI_SELECTED
} rupti_stall;
int rupti_pc_add(rupti_hot *, size_t, uint64_t pc, uint64_t key, uint64_t samples, uint64_t active,
                 uint64_t issued);
int rupti_pc_stream_open(uint32_t ordinal, size_t hw_buffer_bytes);
int rupti_pc_stream_start(uint32_t ordinal);
int rupti_pc_stream_drain(uint32_t ordinal, rupti_pc *out, size_t max_out, size_t *count_out,
                          uint64_t *dropped_out, int *overflow_out);
int rupti_pc_stream_stop(uint32_t ordinal);
int rupti_pc_stream_close(uint32_t ordinal);
typedef struct {
    uint32_t get, put;
    uint64_t count, dropped, var_dropped;
} rupti_fecs_header;
typedef struct {
    uint16_t kind, subtype;
    uint32_t var_data;
    uint8_t tag, vm;
    uint16_t seq;
    uint32_t context;
    uint64_t pid_mig, timestamp;
} rupti_fecs_record;
typedef struct {
    uint64_t active, request, save, restore, resets;
    uint32_t flags, pad;
} rupti_fecs_state;
int rupti_fecs_open(const rupti_rm *, uint32_t subdevice, uint32_t header_mem, uint32_t records_mem,
                    uint32_t count);
int rupti_fecs_enable(const rupti_rm *, int);
int rupti_fecs_pop(const rupti_rm *, const rupti_fecs_header *, const rupti_fecs_record *, uint32_t,
                   rupti_fecs_record *, int *ready, rupti_fecs_header *snapshot);
void rupti_fecs_step(rupti_fecs_state *, const rupti_fecs_record *, uint64_t durations[2]);
typedef struct {
    uint32_t device, memory;
    uint64_t size, linear;
    void *address;
} rupti_mapping;
int rupti_rm_map(const rupti_rm *, int map_fd, rupti_mapping *);
int rupti_rm_unmap(const rupti_rm *, rupti_mapping *);
int rupti_report_pop(const uint64_t (*)[2], uint32_t, uint32_t *, uint32_t, uint32_t, uint64_t,
                     rupti_record *);
int rupti_rm_correlation(int, uint32_t, uint32_t, rupti_correlation *);
#endif
