-- Machine-checked MIR call-ordering proofs on every unsafe OS/FFI/ioctl/atomic/DMA boundary.
-- Complements the Aeneas value-semantics proofs with full-crate Charon ULLBC CFG
-- coverage across all production Rust files under src/ and cupti/src/ (zero unmodeled files).
import Rupti.Runtime

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

private theorem requires_of_cut (f : Body) (pc : Nat) (ev req : String) (region : List Nat)
    (hev : (f.code[pc]?).map Block.event = some ev)
    (hcut : cut f req pc region = true) : Requires f pc ev req :=
  ⟨hev, fun _ path => Flow.precedes f req pc region hcut path⟩

theorem ring_pop_validates_before_ref :
    Requires «rupti_ring_pop» 2 "rupti::ring_ref" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem ring_pop_refs_before_pop :
    Requires «rupti_ring_pop» 3 "rupti::atomic::pop" "rupti::ring_ref" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 8, 9, 10] (by decide +kernel) (by decide +kernel)

theorem ring_pop_pops_before_write :
    Requires «rupti_ring_pop» 5 "core::ptr::mut_ptr::write" "rupti::atomic::pop" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 8, 9, 10] (by decide +kernel) (by decide +kernel)

theorem gpu_to_cpu_validates_before_convert :
    Requires «rupti_gpu_to_cpu» 1 "rupti::clock::clock_convert_ops" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem gpu_to_cpu_converts_before_write :
    Requires «rupti_gpu_to_cpu» 4 "core::ptr::mut_ptr::write" "rupti::clock::clock_convert_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 8] (by decide +kernel) (by decide +kernel)

theorem observe_refs_before_push :
    Requires «rupti_observe» 1 "rupti::atomic::push" "rupti::ring_ref" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem ring_attach_sizes_before_attach :
    Requires «rupti_ring_attach» 3 "rupti::ring::ring_attach_ops" "rupti::rupti_ring_bytes" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 5] (by decide +kernel) (by decide +kernel)

theorem try_lock_swaps_before_cell_get :
    Requires «try_lock» 3 "core::cell::get" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem unlock_cell_get_before_store :
    Requires «unlock» 1 "core::sync::atomic::store" "core::cell::get" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem init_ring_constructs_before_write :
    Requires «init_ring» 1 "core::ptr::mut_ptr::write" "rupti::atomic::new" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cas_head_orders_before_cmpxchg :
    Requires «atomic_cas_head» 1 "core::sync::atomic::compare_exchange" "rupti::atomic::order" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cas_tail_orders_before_cmpxchg :
    Requires «atomic_cas_tail» 1 "core::sync::atomic::compare_exchange" "rupti::atomic::order" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem store_seq_bounds_checks_before_order :
    Requires «atomic_store_seq» 2 "rupti::atomic::order" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem store_seq_orders_before_store :
    Requires «atomic_store_seq» 3 "core::sync::atomic::store" "rupti::atomic::order" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 5, 6, 7] (by decide +kernel) (by decide +kernel)

theorem store_word_bounds_checks_before_order :
    Requires «atomic_store_word» 3 "rupti::atomic::order" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem store_word_orders_before_store :
    Requires «atomic_store_word» 4 "core::sync::atomic::store" "rupti::atomic::order" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 6, 7, 8] (by decide +kernel) (by decide +kernel)

theorem graph_destroy_saves_errno_before_valid :
    Requires «graph_ffi_rupti_graph_destroy» 1 "rupti::common::valid" "rupti::common::new" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graph_destroy_validates_before_ops :
    Requires «graph_ffi_rupti_graph_destroy» 7 "rupti::graph::destroy_ops" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 18] (by decide +kernel) (by decide +kernel)

theorem graph_instantiate_validates_before_errno :
    Requires «graph_ffi_rupti_graph_instantiate» 6 "rupti::common::new" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graph_instantiate_saves_errno_before_null :
    Requires «graph_ffi_rupti_graph_instantiate» 8 "core::ptr::mut_ptr::is_null" "rupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem graph_instantiate_null_checks_before_ops :
    Requires «graph_ffi_rupti_graph_instantiate» 17 "rupti::graph::instantiate_ops" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 20, 21, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem graph_launch_validates_before_errno :
    Requires «graph_ffi_rupti_graph_launch» 6 "rupti::common::new" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graph_launch_saves_errno_before_ops :
    Requires «graph_ffi_rupti_graph_launch» 7 "rupti::graph::launch_ops" "rupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16] (by decide +kernel) (by decide +kernel)

theorem graph_poll_validates_before_errno :
    Requires «graph_ffi_rupti_graph_poll» 5 "rupti::common::new" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graph_poll_saves_errno_before_ops :
    Requires «graph_ffi_rupti_graph_poll» 7 "rupti::graph::poll_ops" "rupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 12, 13, 14, 15] (by decide +kernel) (by decide +kernel)

theorem graph_release_validates_before_errno :
    Requires «graph_ffi_rupti_graph_release» 5 "rupti::common::new" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graph_release_saves_errno_before_ops :
    Requires «graph_ffi_rupti_graph_release» 7 "rupti::graph::release_ops" "rupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 12, 13, 14, 15] (by decide +kernel) (by decide +kernel)

theorem profiler_io_syscalls_before_status :
    Requires «profiler_io» 4 "rupti::rm_proto::status" "rupti::rm::syscall" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 6] (by decide +kernel) (by decide +kernel)

theorem counter_deltas_validates_before_slice :
    Requires «profiler_rupti_counter_deltas» 9 "core::slice::raw::from_raw_parts" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 19, 20] (by decide +kernel) (by decide +kernel)

theorem counter_deltas_slices_before_ops :
    Requires «profiler_rupti_counter_deltas» 10 "rupti::profiler_ops::counter_deltas_ops" "core::slice::raw::from_raw_parts" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21] (by decide +kernel) (by decide +kernel)

theorem pm_credits_validates_before_slice :
    Requires «profiler_rupti_pm_credits» 9 "core::slice::raw::from_raw_parts" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 16, 17] (by decide +kernel) (by decide +kernel)

theorem pm_credits_slices_before_ops :
    Requires «profiler_rupti_pm_credits» 11 "rupti::profiler_ops::pm_credits_ops" "core::slice::raw::from_raw_parts" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18] (by decide +kernel) (by decide +kernel)

theorem pm_exec_validates_before_ops :
    Requires «profiler_rupti_pm_exec» 8 "rupti::profiler_ops::pm_exec_ops" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 13, 14] (by decide +kernel) (by decide +kernel)

theorem pm_start_validates_before_ops :
    Requires «profiler_rupti_pm_start» 6 "rupti::profiler_ops::pm_start_ops" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 10, 11] (by decide +kernel) (by decide +kernel)

theorem fecs_pop_precheck_before_bounds :
    Requires «profiler_rupti_fecs_pop» 16 "rupti::profiler_ops::fecs_pop_bounds_check" "rupti::profiler_ops::fecs_pop_precheck" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 38, 39, 40, 41, 42, 43, 44] (by decide +kernel) (by decide +kernel)

theorem fecs_pop_bounds_before_poll :
    Requires «profiler_rupti_fecs_pop» 24 "rupti::fecs::profiler_poll_step" "rupti::profiler_ops::fecs_pop_bounds_check" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 37, 38, 39, 40, 41, 42, 43, 44] (by decide +kernel) (by decide +kernel)

theorem fecs_pop_poll_before_fence :
    Requires «profiler_rupti_fecs_pop» 26 "core::sync::atomic::fence" "rupti::fecs::profiler_poll_step" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 36, 37, 38, 39, 40, 41, 42, 43, 44] (by decide +kernel) (by decide +kernel)

theorem fecs_pop_fence_before_volatile_read :
    Requires «profiler_rupti_fecs_pop» 28 "core::ptr::const_ptr::read_volatile" "core::sync::atomic::fence" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44] (by decide +kernel) (by decide +kernel)

theorem fecs_pop_fence_before_publish :
    Requires «profiler_rupti_fecs_pop» 30 "rupti::fecs::publish" "core::sync::atomic::fence" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44] (by decide +kernel) (by decide +kernel)

theorem report_pop_precheck_before_poll :
    Requires «profiler_rupti_report_pop» 9 "rupti::fecs::profiler_poll_step" "rupti::profiler_ops::report_pop_precheck" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 21, 22, 23, 24, 25] (by decide +kernel) (by decide +kernel)

theorem report_pop_poll_before_fence :
    Requires «profiler_rupti_report_pop» 11 "core::sync::atomic::fence" "rupti::fecs::profiler_poll_step" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 20, 21, 22, 23, 24, 25] (by decide +kernel) (by decide +kernel)

theorem report_pop_fence_before_volatile_read :
    Requires «profiler_rupti_report_pop» 13 "core::ptr::const_ptr::read_volatile" "core::sync::atomic::fence" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 20, 21, 22, 23, 24, 25] (by decide +kernel) (by decide +kernel)

theorem report_pop_fence_before_publish :
    Requires «profiler_rupti_report_pop» 14 "rupti::report::publish" "core::sync::atomic::fence" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 19, 20, 21, 22, 23, 24, 25] (by decide +kernel) (by decide +kernel)

theorem rm_map_validates_before_errno :
    Requires «profiler_rupti_rm_map» 5 "rupti::common::new" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 14, 15] (by decide +kernel) (by decide +kernel)

theorem rm_map_saves_errno_before_ops :
    Requires «profiler_rupti_rm_map» 7 "rupti::profiler_ops::rm_map_ops" "rupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 16] (by decide +kernel) (by decide +kernel)

theorem rm_unmap_validates_before_errno :
    Requires «profiler_rupti_rm_unmap» 5 "rupti::common::new" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 14, 15] (by decide +kernel) (by decide +kernel)

theorem rm_unmap_saves_errno_before_ops :
    Requires «profiler_rupti_rm_unmap» 7 "rupti::profiler_ops::rm_unmap_ops" "rupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 16] (by decide +kernel) (by decide +kernel)

theorem pc_add_validates_before_slice :
    Requires «profiler_rupti_pc_add» 2 "core::slice::raw::from_raw_parts_mut" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem pc_add_slices_before_ops :
    Requires «profiler_rupti_pc_add» 3 "rupti::profiler_ops::pc_add_ops" "core::slice::raw::from_raw_parts_mut" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 5, 6, 7] (by decide +kernel) (by decide +kernel)

theorem pc_packet_validates_before_ops :
    Requires «profiler_rupti_pc_packet» 11 "rupti::profiler_ops::pc_packet_ops" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 22, 23] (by decide +kernel) (by decide +kernel)

theorem pc_packet_ops_before_write :
    Requires «profiler_rupti_pc_packet» 13 "core::ptr::mut_ptr::write" "rupti::profiler_ops::pc_packet_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 18, 19, 20, 21, 22, 23, 24] (by decide +kernel) (by decide +kernel)

theorem counters_access_bounds_before_errno :
    Requires «counters_access» 2 "rupti::common::new" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem counters_access_errno_before_lock :
    Requires «counters_access» 3 "core::sync::atomic::swap" "rupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 21, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem counters_access_locks_before_cell :
    Requires «counters_access» 7 "core::cell::get" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 21, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem counters_access_getpid_before_match :
    Requires «counters_access» 9 "rupti::counter_ops::slot_pid_matches" "rupti::counters::getpid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 20, 21, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem counters_access_pid_match_before_dispatch :
    Requires «counters_access» 11 "Indirect" "rupti::counter_ops::slot_pid_matches" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19, 20, 21, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem counters_attach_validates_before_access :
    Requires «counters_attach» 2 "rupti::counters::access" "rupti::counter_ops::validate_source" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem pm_attach_null_checks_before_valid :
    Requires «counters_rupti_pm_attach» 13 "rupti::common::valid" "core::ptr::const_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem pm_attach_validates_before_attach :
    Requires «counters_rupti_pm_attach» 15 "rupti::counters::attach" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19] (by decide +kernel) (by decide +kernel)

theorem pm_snapshot_validates_before_full :
    Requires «counters_rupti_pm_snapshot» 3 "rupti::counters::rupti_pm_snapshot_full" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem pm_snapshot_full_before_truncate :
    Requires «counters_rupti_pm_snapshot» 5 "rupti::counter_ops::truncate_snapshot" "rupti::counters::rupti_pm_snapshot_full" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 10, 11, 12] (by decide +kernel) (by decide +kernel)

theorem pm_snapshot_truncates_before_write :
    Requires «counters_rupti_pm_snapshot» 6 "core::ptr::mut_ptr::write" "rupti::counter_ops::truncate_snapshot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12] (by decide +kernel) (by decide +kernel)

theorem pm_snapshot_full_validates_before_access :
    Requires «counters_rupti_pm_snapshot_full» 5 "rupti::counters::access" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 8, 9, 10] (by decide +kernel) (by decide +kernel)

theorem pm_stream_drain_length_before_slice :
    Requires counters_stream_drain_inner_call_once 3 "core::slice::raw::from_raw_parts_mut" "Switch" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem pm_stream_drain_validates_before_access :
    Requires counters_stream_drain_inner 16 "rupti::counters::access_gen" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem common_valid_align_before_span :
    Requires «common_valid» 2 "rupti::ring::valid_span" "core::mem::align_of" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem common_valid_size_before_span :
    Requires «common_valid» 2 "rupti::ring::valid_span" "core::mem::size_of" :=
  requires_of_cut _ _ _ _ [0, 1, 4] (by decide +kernel) (by decide +kernel)

theorem rm_control_sizes_before_ops :
    Requires «rm_control» 1 "rupti::rm_proto::rm_control_ops" "core::mem::size_of" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem rm_correlation_validates_before_ops :
    Requires «rm_rupti_rm_correlation» 1 "rupti::rm_proto::rm_correlation_ops" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem rm_correlation_ops_before_write :
    Requires «rm_rupti_rm_correlation» 3 "core::ptr::mut_ptr::write" "rupti::rm_proto::rm_correlation_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 6] (by decide +kernel) (by decide +kernel)

theorem rm_sample_saves_errno_before_valid :
    Requires «rm_rupti_rm_sample» 1 "rupti::common::valid" "rupti::common::new" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem rm_sample_validates_before_ops :
    Requires «rm_rupti_rm_sample» 4 "rupti::rm_proto::rm_sample_ops" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 13] (by decide +kernel) (by decide +kernel)

theorem rm_sample_ops_before_write_out :
    Requires «rm_rupti_rm_sample» 6 "core::ptr::mut_ptr::write" "rupti::rm_proto::rm_sample_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 11, 12, 13] (by decide +kernel) (by decide +kernel)


theorem cupti_emit_work_encodes_before_size :
    Requires «cupti_emit_work_rs» 12 "rupti::activity::size" "rupti::activity::encode_work" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16] (by decide +kernel) (by decide +kernel)

theorem cupti_emit_work_sizes_before_ordered :
    Requires «cupti_emit_work_rs» 13 "rupti::activity::buffer_is_ordered_kind" "rupti::activity::size" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16] (by decide +kernel) (by decide +kernel)

theorem cupti_emit_work_ordered_before_append :
    Requires «cupti_emit_work_rs» 14 "rupti_cupti::buffers::append_record_rs" "rupti::activity::buffer_is_ordered_kind" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16] (by decide +kernel) (by decide +kernel)

theorem cupti_graph_work_before_cluster :
    Requires «cupti_graph_work_rs» 1 "rupti_cupti::symbols::graph_cluster_rs" "rupti::activity::graph_work" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_next_record_validates_out_before_region :
    Requires «cupti_next_record» 2 "rupti::activity::region" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_next_record_checks_region_before_cursor :
    Requires «cupti_next_record» 10 "rupti::activity::check" "rupti::activity::region" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 26, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem cupti_next_record_cursor_check_before_read :
    Requires «cupti_next_record» 15 "core::ptr::mut_ptr::read" "rupti::activity::check" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem cupti_next_record_reads_before_consume :
    Requires «cupti_next_record» 16 "rupti::activity::consume" "core::ptr::mut_ptr::read" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 23, 25, 26, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem cupti_next_record_consumes_before_write_ptr :
    Requires «cupti_next_record» 18 "core::ptr::mut_ptr::add" "rupti::activity::consume" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 25, 26, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem cupti_emit_api_packs_before_append :
    Requires «cupti_emit_api_rs» 4 "rupti_cupti::buffers::append_record_rs" "rupti::activity::pack_api_records" :=
  requires_of_cut _ _ _ _ [0, 1, 6, 7, 8, 9, 10, 11] (by decide +kernel) (by decide +kernel)

theorem cupti_gpu_anchor_cas_before_cell :
    Requires «cupti_timing_gpu_anchor» 12 "core::cell::get" "core::sync::atomic::compare_exchange" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 24, 26, 27] (by decide +kernel) (by decide +kernel)

theorem cupti_gpu_anchor_accepts_before_calibrate :
    Requires «cupti_timing_gpu_anchor» 15 "rupti::timeline::calibrate_ops" "rupti::timeline::accepts" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 24, 26, 27] (by decide +kernel) (by decide +kernel)

theorem cupti_gpu_anchor_cell_before_release :
    Requires «cupti_timing_gpu_anchor» 21 "core::sync::atomic::store" "core::cell::get" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 24, 26, 27] (by decide +kernel) (by decide +kernel)

theorem cupti_gpu_begin_bounds_before_cas :
    Requires «cupti_timing_gpu_begin» 11 "core::sync::atomic::compare_exchange" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 29, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem cupti_gpu_begin_cas_before_cell :
    Requires «cupti_timing_gpu_begin» 15 "core::cell::get" "core::sync::atomic::compare_exchange" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem cupti_gpu_begin_accepts_before_begin_ops :
    Requires «cupti_timing_gpu_begin» 18 "rupti::timeline::begin_ops" "rupti::timeline::accepts" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem cupti_gpu_end_bounds_before_cell :
    Requires «cupti_timing_gpu_end_rs» 3 "core::cell::get" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0, 1, 9] (by decide +kernel) (by decide +kernel)

theorem cupti_gpu_end_finish_before_release :
    Requires «cupti_timing_gpu_end_rs» 5 "core::sync::atomic::store" "rupti::timeline::finish_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 7, 8, 9] (by decide +kernel) (by decide +kernel)

theorem cupti_gpu_flush_cas_before_cell :
    Requires «cupti_timing_gpu_flush» 8 "core::cell::get" "core::sync::atomic::compare_exchange" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 17, 18] (by decide +kernel) (by decide +kernel)

theorem cupti_gpu_flush_poll_before_release_ops :
    Requires «cupti_timing_gpu_flush» 11 "rupti::timeline::release_ops" "rupti::timeline::poll_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18] (by decide +kernel) (by decide +kernel)

theorem cupti_gpu_flush_poll_before_unlock :
    Requires «cupti_timing_gpu_flush» 13 "core::sync::atomic::store" "rupti::timeline::poll_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18] (by decide +kernel) (by decide +kernel)

theorem cupti_stamp_decode_decodes_before_emit :
    Requires «cupti_timing_stamp_decode_rs» 4 "rupti_cupti::emit_work_rs" "rupti::graph::decode_slot" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_cal_bounds_before_lock :
    Requires «cupti_timing_hw_clock_calibrate» 2 "rupti_cupti::timing::acquire_hw_clock" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_cal_locks_before_cell :
    Requires «cupti_timing_hw_clock_calibrate» 3 "core::cell::get" "rupti_cupti::timing::acquire_hw_clock" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 7, 8, 9] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_cal_calibrates_before_unlock :
    Requires «cupti_timing_hw_clock_calibrate» 5 "core::sync::atomic::store" "rupti::clock::calibrate" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 7, 8, 9] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_emit_raw_bounds_before_lock :
    Requires «cupti_timing_hw_emit_raw_rs» 2 "rupti_cupti::timing::acquire_hw_clock" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_emit_raw_locks_before_cell :
    Requires «cupti_timing_hw_emit_raw_rs» 3 "core::cell::get" "rupti_cupti::timing::acquire_hw_clock" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 10, 11, 12] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_emit_raw_unlocks_before_calibrate :
    Requires «cupti_timing_hw_emit_raw_rs» 5 "rupti::hw_stamp::calibrate_pair" "core::sync::atomic::store" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 10, 11, 12] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_emit_raw_calibrates_before_emit :
    Requires «cupti_timing_hw_emit_raw_rs» 7 "rupti_cupti::emit_work_rs" "rupti::hw_stamp::calibrate_pair" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 10, 11, 12] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_emit_pair_decodes_before_raw :
    Requires «cupti_timing_hw_emit_pair» 2 "rupti_cupti::timing::hw_emit_raw_rs" "rupti::hw_stamp::decode_pair" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_emit_qmd_pair_decodes_before_raw :
    Requires «cupti_timing_hw_emit_qmd_pair» 2 "rupti_cupti::timing::hw_emit_raw_rs" "rupti::hw_stamp::decode_qmd_pair" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_dom3_calibrate_before_store :
    Requires «cupti_etbl_on_kernel_enter» 12 "core::sync::atomic::store" "rupti::hw_stamp::dom3_calibrate" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] (by decide +kernel) (by decide +kernel)

theorem cupti_dom3_loads_layout_before_decode :
    Requires «cupti_etbl_on_kernel_enter» 24 "rupti::hw_stamp::dom3_decode_dims" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 18, 19, 20, 36] (by decide +kernel) (by decide +kernel)

theorem cupti_dom3_decode_before_shared_bytes :
    Requires «cupti_etbl_on_kernel_enter» 32 "rupti_cupti::ffi::dispatch_shared_bytes" "rupti::hw_stamp::dom3_decode_dims" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 35, 36] (by decide +kernel) (by decide +kernel)

-- PR C: verified CUPTI C-to-Rust Batch 1 modules
theorem cupti_cbid_static_name_bounds_before_driver :
    Requires «cupti_cbid_names_cbid_static_name» 3 "rupti_cupti::cbid_names::cstr_at" "rupti::cupti_ops::cbid_table_index" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_cbid_static_name_bounds_before_runtime :
    Requires «cupti_cbid_names_cbid_static_name» 5 "rupti_cupti::cbid_names::cstr_at" "rupti::cupti_ops::cbid_table_index" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_scopes_set_context_validates_before_slot :
    Requires «cupti_scopes_set_context» 12 "rupti::cupti_ops::scope_slot" "rupti::cupti_ops::validate_scope_kind" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 39] (by decide +kernel) (by decide +kernel)

theorem cupti_scopes_set_context_validates_before_cas :
    Requires «cupti_scopes_set_context» 16 "core::sync::atomic::compare_exchange" "rupti::cupti_ops::validate_scope_kind" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 39] (by decide +kernel) (by decide +kernel)

theorem cupti_scopes_set_context_cas_before_refresh :
    Requires «cupti_scopes_set_context» 32 "rupti_cupti::ffi::refresh" "core::sync::atomic::compare_exchange" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 34, 35, 36, 37, 38, 39] (by decide +kernel) (by decide +kernel)

theorem cupti_scopes_scoped_mask_slot_before_apply :
    Requires «cupti_scopes_scoped_mask» 20 "rupti::cupti_ops::apply_scope_mask" "rupti::cupti_ops::scope_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem cupti_scopes_emit_callback_index_before_active :
    Requires «cupti_scopes_emit_callback» 4 "rupti::cupti_ops::domain_callback_active" "rupti::cupti_ops::domain_mask_index" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_scopes_emit_callback_active_before_enter :
    Requires «cupti_scopes_emit_callback» 6 "rupti_cupti::ffi::callback_enter" "rupti::cupti_ops::domain_callback_active" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 14, 15, 16] (by decide +kernel) (by decide +kernel)

theorem cupti_scopes_emit_callback_enter_before_dispatch :
    Requires «cupti_scopes_emit_callback» 8 "rupti_cupti::ffi::dispatch_cb" "rupti_cupti::ffi::callback_enter" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 13, 14, 15, 16] (by decide +kernel) (by decide +kernel)

theorem cupti_scopes_emit_callback_dispatch_before_leave :
    Requires «cupti_scopes_emit_callback» 9 "rupti_cupti::ffi::callback_leave" "rupti_cupti::ffi::dispatch_cb" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16] (by decide +kernel) (by decide +kernel)

theorem cupti_metadata_chip_name_validates_before_query :
    Requires «cupti_metadata_rs_cupti_device_get_chip_name» 22 "rupti_cupti::metadata::query_chip" "rupti::cupti_ops::chip_query_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 50] (by decide +kernel) (by decide +kernel)

theorem cupti_metadata_chip_name_index_before_cstr :
    Requires «cupti_metadata_rs_cupti_device_get_chip_name» 39 "rupti_cupti::cbid_names::cstr_at" "rupti::cupti_ops::chip_name_index" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 34, 35, 36, 37, 47, 48, 49, 50] (by decide +kernel) (by decide +kernel)

theorem cupti_metadata_device_id_validates_before_begin :
    Requires «cupti_metadata_rs_cupti_get_device_id» 28 "rupti_cupti::ffi::begin" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 54, 55, 56, 57] (by decide +kernel) (by decide +kernel)

theorem cupti_metadata_device_id_begin_before_finish :
    Requires «cupti_metadata_rs_cupti_get_device_id» 46 "rupti_cupti::ffi::finish" "rupti_cupti::ffi::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 51, 52, 53, 54, 55, 56, 57] (by decide +kernel) (by decide +kernel)

theorem cupti_metadata_device_id_pop_before_clear_ctx :
    Requires «cupti_metadata_rs_cupti_get_device_id» 43 "rupti_cupti::ffi::clear_cached_ctx" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 49, 50, 51, 52, 53, 54, 55, 56, 57] (by decide +kernel) (by decide +kernel)

theorem cupti_metadata_stream_id_validates_before_route :
    Requires «cupti_metadata_rs_cupti_get_stream_id_ex» 10 "rupti::cupti_ops::stream_id_route" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_metadata_graph_id_validates_before_status :
    Requires «cupti_metadata_rs_cupti_get_graph_id» 11 "rupti::cupti_ops::metadata_handle_status" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 17] (by decide +kernel) (by decide +kernel)

theorem cupti_activities_probe_slot_before_lock :
    Requires «cupti_activities_probe_allocation» 9 "core::sync::atomic::swap" "rupti::cupti_ops::alloc_probe_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 26, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem cupti_activities_probe_lock_before_cell :
    Requires «cupti_activities_probe_allocation» 13 "core::cell::get" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 25, 26, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem cupti_activities_probe_cell_before_match :
    Requires «cupti_activities_probe_allocation» 14 "rupti::cupti_ops::alloc_match_entry" "core::cell::get" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 25, 26, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem cupti_activities_probe_match_before_unlock :
    Requires «cupti_activities_probe_allocation» 21 "core::sync::atomic::store" "rupti::cupti_ops::alloc_match_entry" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 25, 26, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem cupti_activities_alloc_event_probes_before_emit_gate :
    Requires «cupti_activities_allocation_event_rs» 21 "rupti::cupti_ops::should_emit_memory_record" "rupti_cupti::activities::probe_allocation" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 33, 34] (by decide +kernel) (by decide +kernel)

theorem cupti_activities_alloc_event_gate_before_emit :
    Requires «cupti_activities_allocation_event_rs» 23 "rupti_cupti::emit_work_rs" "rupti::cupti_ops::should_emit_memory_record" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 33, 34] (by decide +kernel) (by decide +kernel)

theorem cupti_activities_alloc_event_gate_before_emit_2 :
    Requires «cupti_activities_allocation_event_rs» 29 "rupti_cupti::emit_work_rs" "rupti::cupti_ops::should_emit_memory_record" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 33, 34] (by decide +kernel) (by decide +kernel)

theorem cupti_activities_cloned_mmaps_before_munmap :
    Requires «cupti_activities_cloned» 31 "rupti_cupti::ffi::munmap_anon" "rupti_cupti::ffi::mmap_anon" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 35, 51, 52, 53, 54, 55] (by decide +kernel) (by decide +kernel)

theorem cupti_activities_cloned_mmaps_before_munmap_2 :
    Requires «cupti_activities_cloned» 40 "rupti_cupti::ffi::munmap_anon" "rupti_cupti::ffi::mmap_anon" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 35, 51, 52, 53, 54, 55] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_alloc_arena_checks_fits_before_cas :
    Requires «cupti_nvtx_alloc_arena» 6 "core::sync::atomic::compare_exchange_weak" "rupti::cupti_ops::nvtx_intern_fits" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 13] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_intern_probe_load_before_cstr_eq :
    Requires «cupti_nvtx_intern_slot_probe» 16 "rupti_cupti::nvtx::cstr_eq_bytes" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_intern_probe_action_before_cas :
    Requires «cupti_nvtx_intern_slot_probe» 24 "core::sync::atomic::compare_exchange" "rupti::activity::intern_action" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 28, 47] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_intern_probe_cas_before_alloc :
    Requires «cupti_nvtx_intern_slot_probe» 30 "rupti_cupti::nvtx::alloc_arena" "core::sync::atomic::compare_exchange" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 46, 47] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_intern_probe_alloc_before_copy :
    Requires «cupti_nvtx_intern_slot_probe» 35 "core::ptr::copy_nonoverlapping" "rupti_cupti::nvtx::alloc_arena" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 46, 47] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_marker_name_bounds_before_hash :
    Requires «cupti_nvtx_marker_name» 21 "rupti::cupti_ops::fnv1a_bytes" "rupti_cupti::nvtx::cstr_len_bounded" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 35, 36, 39] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_marker_name_slot_before_probe :
    Requires «cupti_nvtx_marker_name» 31 "rupti_cupti::nvtx::intern_slot_probe" "rupti::activity::intern_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36, 38, 39] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_marker_domain_begin_before_callback :
    Requires «cupti_nvtx_marker_in_domain» 13 "rupti_cupti::scopes::emit_callback" "rupti_cupti::ffi::begin" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_marker_domain_begin_before_activity :
    Requires «cupti_nvtx_marker_in_domain» 16 "rupti_cupti::nvtx::emit_nvtx_activity" "rupti_cupti::ffi::begin" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_marker_domain_callback_before_finish :
    Requires «cupti_nvtx_marker_in_domain» 19 "rupti_cupti::ffi::finish" "rupti_cupti::scopes::emit_callback" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_with_shard_home_before_lock :
    Requires «cupti_nvtx_with_start_shard» 16 "core::sync::atomic::swap" "rupti::cupti_ops::nvtx_range_shard_home" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 37, 38, 39, 41, 42, 43] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_with_shard_lock_before_slice :
    Requires «cupti_nvtx_with_start_shard» 25 "core::slice::raw::from_raw_parts_mut" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 35, 36, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_with_shard_slice_before_unlock :
    Requires «cupti_nvtx_with_start_shard» 27 "core::sync::atomic::store" "core::slice::raw::from_raw_parts_mut" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 35, 36, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_init_validates_before_fn_ptr :
    Requires «cupti_nvtx_rs_init_injection_nvtx2» 6 "rupti_cupti::fn_from_ptr" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 36, 37, 38] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_init_validates_before_slots :
    Requires «cupti_nvtx_rs_init_injection_nvtx2» 20 "rupti_cupti::nvtx::set_slots" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 36, 37, 38] (by decide +kernel) (by decide +kernel)

theorem cupti_nvtx_init_validates_before_slots_2 :
    Requires «cupti_nvtx_rs_init_injection_nvtx2» 26 "rupti_cupti::nvtx::set_slots" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 36, 37, 38] (by decide +kernel) (by decide +kernel)


-- Batch 2 (PR D): Verified CUPTI Profiler & PM Sampling (`cupti/src/domains/profiler.rs`, 62 theorems)

theorem profiler_check_header_fork_before_span :
    Requires «cupti_profiler_check_params_header» 2 "rupti::ring::valid_span" "rupti_cupti::ffi::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem profiler_check_header_span_before_read_sz :
    Requires «cupti_profiler_check_params_header» 5 "core::ptr::const_ptr::read" "rupti::ring::valid_span" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 13, 14, 15] (by decide +kernel) (by decide +kernel)

theorem profiler_check_header_span_before_read_priv :
    Requires «cupti_profiler_check_params_header» 6 "core::ptr::const_ptr::read" "rupti::ring::valid_span" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 13, 14, 15] (by decide +kernel) (by decide +kernel)

theorem profiler_run_entry_header_before_begin :
    Requires «cupti_profiler_run_entry» 2 "rupti_cupti::ffi::begin" "rupti_cupti::profiler::check_params_header" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem profiler_run_entry_begin_before_saved_errno :
    Requires «cupti_profiler_run_entry» 4 "rupti_cupti::common::new" "rupti_cupti::ffi::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem profiler_run_entry_saved_errno_before_reserve_host :
    Requires «cupti_profiler_run_entry» 8 "rupti_cupti::profiler::reserve_host" "rupti_cupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem profiler_run_entry_saved_errno_before_claim_host :
    Requires «cupti_profiler_run_entry» 13 "rupti_cupti::profiler::claim_object" "rupti_cupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem profiler_run_entry_saved_errno_before_claim_sampler :
    Requires «cupti_profiler_run_entry» 19 "rupti_cupti::profiler::claim_object" "rupti_cupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem profiler_run_entry_saved_errno_before_claim_device :
    Requires «cupti_profiler_run_entry» 25 "rupti_cupti::profiler::claim_device" "rupti_cupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem profiler_run_entry_begin_before_op :
    Requires «cupti_profiler_run_entry» 28 "Indirect" "rupti_cupti::ffi::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem profiler_run_entry_op_before_release_busy :
    Requires «cupti_profiler_run_entry» 32 "core::sync::atomic::store" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem profiler_run_entry_begin_before_finish :
    Requires «cupti_profiler_run_entry» 36 "rupti_cupti::ffi::finish" "rupti_cupti::ffi::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem profiler_image_valid_before_layout :
    Requires «cupti_profiler_image_info» 2 "rupti::cupti_ops::profiler_image_layout" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem profiler_layout_before_v1_read :
    Requires «cupti_profiler_image_info» 7 "core::ptr::const_ptr::read_unaligned" "rupti::cupti_ops::profiler_image_layout" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem profiler_layout_before_v2_read :
    Requires «cupti_profiler_image_info» 17 "core::ptr::const_ptr::read_unaligned" "rupti::cupti_ops::profiler_image_layout" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem profiler_image_info_read_before_valid :
    Requires «cupti_profiler_image_info» 19 "rupti::cupti_ops::profiler_image_header_valid_for" "core::ptr::const_ptr::read_unaligned" :=
  requires_of_cut _ _ _ _ (List.range 8 ++ [16, 17] ++ List.range' 22 6) (by decide +kernel) (by decide +kernel)

theorem profiler_image_checked_before_acceptance :
    Requires «cupti_profiler_image_info» 20 "core::bool::then_some" "rupti::cupti_ops::profiler_image_header_valid_for" :=
  requires_of_cut _ _ _ _ (List.range 20 ++ List.range' 22 6) (by decide +kernel) (by decide +kernel)

theorem profiler_read_sample_info_before_offset :
    Requires «cupti_profiler_read_sample» 5 "rupti::cupti_ops::profiler_sample_offset_in" "rupti_cupti::profiler::image_info" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem profiler_read_sample_offset_before_read :
    Requires «cupti_profiler_read_sample» 10 "core::ptr::const_ptr::read_unaligned" "rupti::cupti_ops::profiler_sample_offset_in" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 14, 16, 17, 18, 19, 20] (by decide +kernel) (by decide +kernel)

theorem profiler_select_metrics_valid_before_read_cstr :
    Requires «cupti_profiler_select_metrics» 19 "rupti_cupti::profiler::read_cstr_bounded" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 74, 75] (by decide +kernel) (by decide +kernel)

theorem profiler_select_metrics_valid_before_slot_mask :
    Requires «cupti_profiler_select_metrics» 24 "rupti::pma::periodic_metric_slot_mask" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 74, 75] (by decide +kernel) (by decide +kernel)

theorem profiler_select_metrics_slot_mask_before_eval :
    Requires «cupti_profiler_select_metrics» 51 "rupti::pma::eval_metric_with_peaks" "rupti::pma::periodic_metric_slot_mask" :=
  requires_of_cut _ _ _ _ (List.range 25 ++ List.range' 57 20) (by decide +kernel) (by decide +kernel)

theorem profiler_select_metrics_valid_before_eval :
    Requires «cupti_profiler_select_metrics» 51 "rupti::pma::eval_metric_with_peaks" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 74, 75] (by decide +kernel) (by decide +kernel)

theorem profiler_select_metrics_valid_before_copy_out :
    Requires «cupti_profiler_select_metrics» 69 "core::ptr::copy_nonoverlapping" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 74, 75] (by decide +kernel) (by decide +kernel)

theorem profiler_host_init_valid_before_serial :
    Requires «cupti_profiler_op_host_init» 11 "rupti_cupti::ffi::next_serial" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 18, 19, 20] (by decide +kernel) (by decide +kernel)

theorem profiler_config_image_valid_before_write :
    Requires «cupti_profiler_op_config_image» 11 "core::ptr::mut_ptr::write_unaligned" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16] (by decide +kernel) (by decide +kernel)

theorem profiler_passes_valid_before_read :
    Requires «cupti_profiler_op_passes» 8 "core::ptr::mut_ptr::read_unaligned" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 14, 15, 16, 17] (by decide +kernel) (by decide +kernel)

theorem profiler_passes_read_before_valid_plan :
    Requires «cupti_profiler_op_passes» 9 "rupti::cupti_ops::profiler_valid_plan" "core::ptr::mut_ptr::read_unaligned" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 17] (by decide +kernel) (by decide +kernel)

theorem profiler_data_size_checks_size_before_metrics :
    Requires «cupti_profiler_op_data_size» 5 "rupti_cupti::profiler::select_metrics" "rupti::cupti_ops::profiler_data_size" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 15] (by decide +kernel) (by decide +kernel)

theorem profiler_init_data_valid_plan_before_cap :
    Requires «cupti_profiler_op_init_data» 4 "rupti_cupti::profiler::capacity_of" "rupti::cupti_ops::profiler_valid_plan" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 14] (by decide +kernel) (by decide +kernel)

theorem profiler_init_data_cap_before_write :
    Requires «cupti_profiler_op_init_data» 9 "core::ptr::mut_ptr::write_unaligned" "rupti_cupti::profiler::capacity_of" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 11, 12, 13, 14] (by decide +kernel) (by decide +kernel)

theorem profiler_availability_retry_before_open :
    Requires cupti_profiler_op_availability 9 "rupti_cupti::profiler::open_reader" "rupti_cupti::profiler::retry_pending_close" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) (by decide +kernel)

theorem profiler_availability_open_before_close :
    Requires cupti_profiler_op_availability 24 "rupti_cupti::profiler::retry_pending_close" "rupti_cupti::profiler::open_reader" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) (by decide +kernel)

theorem profiler_availability_identity_before_write :
    Requires cupti_profiler_op_availability 23 "rupti_cupti::profiler::write_availability" "rupti_cupti::profiler::capture_owned_peaks" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) (by decide +kernel)

theorem profiler_availability_write_before_close :
    Requires cupti_profiler_op_availability 24 "rupti_cupti::profiler::retry_pending_close" "rupti_cupti::profiler::write_availability" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) (by decide +kernel)

theorem profiler_availability_valid_before_write :
    Requires cupti_profiler_write_availability 10 "core::ptr::mut_ptr::write_unaligned" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ (List.range 8 ++ List.range' 12 6) (by decide +kernel) (by decide +kernel)

theorem profiler_enable_open_before_serial :
    Requires cupti_profiler_op_enable_pm 23 "rupti_cupti::ffi::next_serial" "rupti_cupti::profiler::open_reader" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 26, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

-- Check every successor from a selected branch, including unwind paths.
private def regionAll (f : Body) (region : List Nat) (test : Block → Bool) : Bool :=
  region.all fun i =>
    match f.code[i]? with
    | none => false
    | some b => test b && b.next.all region.contains

private theorem regionAll_walk {f : Body} {test : Block → Bool} (region : List Nat)
    (checked : regionAll f region test = true) {i trace k}
    (path : Walk f i trace k) (start : i ∈ region) :
    ∀ b ∈ trace, test b = true := by
  simp only [regionAll, List.all_eq_true] at checked
  induction path with
  | nil => simp
  | @step i j k b t atBlock edge _ ih =>
    have h := checked i start
    simp [atBlock] at h
    exact List.forall_mem_cons.mpr ⟨h.1, ih (h.2 j edge)⟩

private theorem excludes_walk {f : Body} {event : String} (region : List Nat)
    (checked : regionAll f region (fun b => b.event != event) = true) {i trace k}
    (path : Walk f i trace k) (start : i ∈ region) :
    ∀ b ∈ trace, b.event ≠ event := by
  simpa using regionAll_walk region checked path start

theorem profiler_auto_open_no_snapshot {trace k}
    (path : Walk «cupti_profiler_try_auto_open» 0 trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::take_snapshot" :=
  excludes_walk (List.range 54) (by decide +kernel) path (by decide +kernel)

-- Binary branches list the matching target first, then the alternative.
-- For Boolean tests this is [true, false], for Option here it is [Some, None].
private def branchTarget (f : Body) (pc : Nat) (condition : Bool) : Nat :=
  match f.code[pc]? with
  | some ⟨"Switch", [yes, no], _⟩ => if condition then yes else no
  | _ => f.code.length

theorem chip_save_errno_before_probe :
    Requires «cupti_metadata_rs_cupti_device_get_chip_name» 22 "rupti_cupti::metadata::query_chip" "rupti_cupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50] (by decide +kernel) (by decide +kernel)

theorem chip_validate_before_cache :
    Requires «cupti_metadata_rs_cupti_device_get_chip_name» 30 "core::sync::atomic::store" "rupti::cupti_ops::chip_name_index" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 34, 35, 36, 37, 47, 48, 49, 50] (by decide +kernel) (by decide +kernel)

theorem chip_driver_lookup_before_rm :
    Requires «cupti_metadata_query_chip» 10 "rupti_cupti::metadata::probe_nvidiactl_chip" "rupti_cupti::metadata::load_dev_attr" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_pci_error_before_cc :
    Requires «cupti_metadata_query_chip» 25 "rupti_cupti::metadata::cuda_chip" "rupti_cupti::metadata::cuda_pci" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 29, 30, 32, 33] (by decide +kernel) (by decide +kernel)

theorem chip_rm_before_pci_cc_fallback :
    Requires «cupti_metadata_query_chip» 19 "core::option::map" "rupti_cupti::metadata::probe_nvidiactl_chip" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem chip_attribute_before_conversion :
    Requires «cupti_metadata_attribute» 3 "core::convert::num::try_from" "Indirect" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_domain_before_bus :
    Requires «cupti_metadata_cuda_pci» 3 "rupti_cupti::metadata::attribute" "rupti_cupti::metadata::attribute" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_cc_attributes_before_decode :
    Requires «cupti_metadata_cuda_chip» 6 "rupti::activity::chip_id_from_cc" "rupti_cupti::metadata::attribute" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_open_before_fstat :
    Requires «cupti_metadata_open_nvidiactl» 3 "rupti_cupti::gpu::fd_stat" "rupti_cupti::metadata::open_node" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_fstat_before_reject_close :
    Requires «cupti_metadata_open_nvidiactl» 12 "rupti_cupti::metadata::close_fd" "rupti_cupti::gpu::fd_stat" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11, 14, 15] (by decide +kernel) (by decide +kernel)

theorem chip_duplicate_before_low_close :
    Requires «cupti_metadata_open_node» 11 "rupti_cupti::metadata::close" "rupti_cupti::metadata::fcntl" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 19, 20, 21, 22] (by decide +kernel) (by decide +kernel)

theorem counter_check_before_duplicate :
    Requires «counters_raw_open_node» 4 "rupti::rm::syscall" "core::ops::range::contains" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 9] (by decide +kernel) (by decide +kernel)

theorem counter_check_before_low_close :
    Requires «counters_raw_open_node» 5 "rupti::rm::close" "core::ops::range::contains" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 9] (by decide +kernel) (by decide +kernel)

theorem local_stamp_load_before_decode :
    Requires «atomic_load_seq_call_once» 2 "rupti::ring::decode_sequence" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 4] (by decide +kernel) (by decide +kernel)

theorem chip_control_open_before_root :
    Requires «counter_ops_client_create_ops» 4 "Trait::rm_alloc_root" "Trait::open_nvidiactl" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_root_retry_after_first_attempt :
    Requires «counter_ops_client_create_ops» 7 "Trait::rm_alloc_root" "Trait::rm_alloc_root" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 16, 19, 20] (by decide +kernel) (by decide +kernel)

theorem chip_root_before_selection :
    Requires «cupti_metadata_probe_nvidiactl_chip» 2 "rupti::counter_ops::client_subdevice_ops" "rupti::counter_ops::client_create_ops" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_cuda_pci_before_cards :
    Requires «counter_ops_resolve_gpu_ops» 3 "Trait::rm_card_info" "Trait::cuda_device_pci" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_cards_before_match :
    Requires «counter_ops_resolve_gpu_ops» 5 "rupti::counter_ops::resolve_card_ops" "Trait::rm_card_info" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem chip_cards_before_legacy_ids :
    Requires «counter_ops_resolve_gpu_ops» 13 "Trait::rm_gpu_ids" "Trait::rm_card_info" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem chip_legacy_ids_require_unsupported_check :
    Requires «counter_ops_resolve_gpu_ops» 13 "Trait::rm_gpu_ids" "rupti::counter_ops::card_info_unsupported" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem chip_cuda_pci_before_match :
    Requires «counter_ops_resolve_gpu_ops» 16 "rupti::counter_ops::resolve_gpu_by_pci_ops" "Trait::cuda_device_pci" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_legacy_ids_before_match :
    Requires «counter_ops_resolve_gpu_ops» 16 "rupti::counter_ops::resolve_gpu_by_pci_ops" "Trait::rm_gpu_ids" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem chip_card_open_before_info :
    Requires «counter_ops_open_card» 3 "Trait::rm_gpu_info" "rupti::counter_ops::open_gpu_minor_ops" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_info_before_failure_close :
    Requires «counter_ops_open_card» 5 "Trait::close_fd" "Trait::rm_gpu_info" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 7, 9, 10] (by decide +kernel) (by decide +kernel)

theorem chip_card_translation_before_open :
    Requires «counter_ops_resolve_card_ops» 66 "rupti::counter_ops::open_card" "rupti::counter_ops::visible_target" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 64, 68, 69] (by decide +kernel) (by decide +kernel)

theorem chip_order_before_sort :
    Requires «counter_ops_resolve_card_ops» 49 "rupti::counter_ops::sort_cards_by_pci" "Trait::cuda_pci_bus_order" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69] (by decide +kernel) (by decide +kernel)

theorem chip_minor_format_before_stat :
    Requires «counter_ops_minor_present» 3 "Trait::nvidia_minor_exists" "rupti::counter_ops::format_nvidia_path" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_card_ioctl_before_result :
    Requires «cupti_metadata_rm_card_info» 9 "Switch" "rupti_cupti::metadata::ioctl" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem counter_card_ioctl_before_result :
    Requires «counters_rm_card_info» 9 "Switch" "rupti::rm::syscall" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 18, 20, 21] (by decide +kernel) (by decide +kernel)

theorem chip_resolve_before_device :
    Requires «counter_ops_client_subdevice_ops» 6 "Trait::rm_alloc_dev" "rupti::counter_ops::resolve_gpu_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 25] (by decide +kernel) (by decide +kernel)

theorem chip_format_before_minor_open :
    Requires «counter_ops_open_gpu_minor_ops» 4 "Trait::open_nvidia_minor" "rupti::counter_ops::format_nvidia_path" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 8] (by decide +kernel) (by decide +kernel)

theorem chip_minor_open_before_validation :
    Requires «counter_ops_open_gpu_minor_ops» 5 "rupti::counter_ops::validate_opened_fd" "Trait::open_nvidia_minor" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 7, 8, 9] (by decide +kernel) (by decide +kernel)

theorem chip_device_before_subdevice :
    Requires «counter_ops_client_subdevice_ops» 14 "Trait::rm_alloc_sub" "Trait::rm_alloc_dev" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 23, 25, 26] (by decide +kernel) (by decide +kernel)

theorem chip_device_free_before_failure_close :
    Requires «counter_ops_client_subdevice_ops» 18 "Trait::close_fd" "Trait::rm_free" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem chip_subdevice_before_arch_control :
    Requires «cupti_metadata_probe_nvidiactl_chip» 4 "rupti_cupti::metadata::rm_control" "rupti::counter_ops::client_subdevice_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 19, 20, 21] (by decide +kernel) (by decide +kernel)

theorem chip_arch_control_before_decode :
    Requires «cupti_metadata_probe_nvidiactl_chip» 8 "rupti::activity::chip_id_from_rm" "rupti_cupti::metadata::rm_control" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] (by decide +kernel) (by decide +kernel)

theorem chip_control_frame_before_ioctl :
    Requires «cupti_metadata_rm_control» 2 "rupti_cupti::metadata::ioctl" "rupti::rm_proto::command" :=
  requires_of_cut _ _ _ _ [0, 1, 5] (by decide +kernel) (by decide +kernel)

theorem chip_control_ioctl_before_status :
    Requires «cupti_metadata_rm_control» 3 "rupti::rm_proto::status" "rupti_cupti::metadata::ioctl" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 5] (by decide +kernel) (by decide +kernel)

theorem chip_alloc_ioctl_before_status :
    Requires «cupti_metadata_rm_alloc» 1 "rupti::rm_proto::status" "rupti_cupti::metadata::ioctl" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_release_before_gpu_close :
    Requires «cupti_metadata_probe_nvidiactl_chip» 14 "rupti_cupti::metadata::close_fd" "rupti_cupti::metadata::rm_free" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21] (by decide +kernel) (by decide +kernel)

theorem chip_release_before_control_close :
    Requires «cupti_metadata_probe_nvidiactl_chip» 17 "rupti_cupti::metadata::close_fd" "rupti_cupti::metadata::rm_free" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21] (by decide +kernel) (by decide +kernel)

-- Every normal return from the indicated arm crosses the cleanup or
-- resolution call. For Option, Charon tests discriminant 1 (Some) first.
theorem chip_invalid_node_closed {trace}
    (path : Walk cupti_metadata_open_nvidiactl (branchTarget cupti_metadata_open_nvidiactl 9 false) trace 14) :
    ∃ b ∈ trace, b.event = "rupti_cupti::metadata::close_fd" :=
  Flow.precedes _ _ _ [12] (by decide +kernel) path

theorem chip_promote_closes_original {trace}
    (path : Walk cupti_metadata_open_node (branchTarget cupti_metadata_open_node 8 true) trace 21) :
    ∃ b ∈ trace, b.event = "rupti_cupti::metadata::close" :=
  Flow.precedes _ _ _ [9, 10, 11, 22] (by decide +kernel) path

theorem counter_promote_closes_original {trace}
    (path : Walk counters_raw_open_node (branchTarget counters_raw_open_node 3 true) trace 8) :
    ∃ b ∈ trace, b.event = "rupti::rm::close" :=
  Flow.precedes _ _ _ [4, 5, 9] (by decide +kernel) path

theorem chip_failed_dup_no_stat {trace k}
    (path : Walk cupti_metadata_open_nvidiactl (branchTarget cupti_metadata_open_nvidiactl 1 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::gpu::fd_stat" :=
  excludes_walk [2, 11, 14] (by decide +kernel) path (by decide +kernel)

theorem chip_failed_root_closes_control {trace}
    (path : Walk «counter_ops_client_create_ops» (branchTarget «counter_ops_client_create_ops» 9 true) trace 19) :
    ∃ b ∈ trace, b.event = "Trait::close_fd" :=
  Flow.precedes _ _ _ [10] (by decide +kernel) path

theorem chip_null_root_closes_control {trace}
    (path : Walk «counter_ops_client_create_ops» (branchTarget «counter_ops_client_create_ops» 12 true) trace 19) :
    ∃ b ∈ trace, b.event = "Trait::close_fd" :=
  Flow.precedes _ _ _ [13] (by decide +kernel) path

-- These branches contain only jumps to the return block. No discovery,
-- allocation, close or other call can follow either rejection.
theorem counter_invalid_cuda_no_rm {trace k}
    (path : Walk counter_ops_resolve_gpu_ops (branchTarget counter_ops_resolve_gpu_ops 1 true) trace k) :
    ∀ b ∈ trace, (b.event == "Goto" || b.event == "Return") = true :=
  regionAll_walk (test := fun b => b.event == "Goto" || b.event == "Return")
    [2, 21, 22] (by decide +kernel) path (by decide +kernel)

theorem counter_operational_card_error_no_fallback {trace k}
    (path : Walk counter_ops_resolve_gpu_ops (branchTarget counter_ops_resolve_gpu_ops 11 false) trace k) :
    ∀ b ∈ trace, (b.event == "Goto" || b.event == "Return") = true :=
  regionAll_walk (test := fun b => b.event == "Goto" || b.event == "Return")
    [19, 20, 21, 22] (by decide +kernel) path (by decide +kernel)

theorem counter_cuda_library_closed {trace}
    (path : Walk counters_with_cuda (branchTarget counters_with_cuda 3 false) trace 12) :
    ∃ b ∈ trace, b.event = "rupti::rm::dlclose" :=
  Flow.precedes _ _ _ [8, 9, 10, 13, 14, 15, 16, 17] (by decide +kernel) path

theorem chip_card_success_uses_cards {trace}
    (path : Walk counter_ops_resolve_gpu_ops (branchTarget counter_ops_resolve_gpu_ops 4 true) trace 22) :
    ∃ b ∈ trace, b.event = "rupti::counter_ops::resolve_card_ops" :=
  Flow.precedes _ _ _ [5] (by decide +kernel) path

theorem chip_legacy_pci_uses_attached_ids {trace}
    (path : Walk counter_ops_resolve_gpu_ops (branchTarget counter_ops_resolve_gpu_ops 12 true) trace 22) :
    ∃ b ∈ trace, b.event = "Trait::rm_gpu_ids" :=
  Flow.precedes _ _ _ [13] (by decide +kernel) path

theorem chip_legacy_no_identity_no_query {trace k}
    (path : Walk counter_ops_resolve_gpu_ops (branchTarget counter_ops_resolve_gpu_ops 12 false) trace k) :
    ∀ b ∈ trace, (b.event == "Goto" || b.event == "Return") = true :=
  regionAll_walk (test := fun b => b.event == "Goto" || b.event == "Return")
    [18, 20, 21, 22] (by decide +kernel) path (by decide +kernel)

theorem chip_cuda_pci_selection_before_return {trace}
    (path : Walk counter_ops_resolve_gpu_ops (branchTarget counter_ops_resolve_gpu_ops 14 false) trace 22) :
    ∃ b ∈ trace, b.event = "rupti::counter_ops::resolve_gpu_by_pci_ops" :=
  Flow.precedes _ _ _ [16] (by decide +kernel) path

theorem chip_legacy_ids_error_no_open {trace k}
    (path : Walk counter_ops_resolve_gpu_ops (branchTarget counter_ops_resolve_gpu_ops 14 true) trace k) :
    ∀ b ∈ trace, (b.event == "Goto" || b.event == "Return") = true :=
  regionAll_walk (test := fun b => b.event == "Goto" || b.event == "Return")
    [15, 20, 21, 22] (by decide +kernel) path (by decide +kernel)

theorem chip_failed_info_closes_minor {trace}
    (path : Walk counter_ops_open_card (branchTarget counter_ops_open_card 4 true) trace 9) :
    ∃ b ∈ trace, b.event = "Trait::close_fd" :=
  Flow.precedes _ _ _ [5] (by decide +kernel) path

theorem chip_pci_no_stat {trace k}
    (path : Walk counter_ops_resolve_card_ops (branchTarget counter_ops_resolve_card_ops 0 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::minor_present" :=
  excludes_walk [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 68, 69] (by decide +kernel) path (by decide +kernel)

theorem chip_pci_no_translation {trace k}
    (path : Walk counter_ops_resolve_card_ops (branchTarget counter_ops_resolve_card_ops 0 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::visible_target" :=
  excludes_walk [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 68, 69] (by decide +kernel) path (by decide +kernel)

theorem chip_card_nonunique_no_open {trace k}
    (path : Walk counter_ops_resolve_card_ops (branchTarget counter_ops_resolve_card_ops 15 true) trace k) :
    ∀ b ∈ trace, (b.event == "Goto" || b.event == "Return") = true :=
  regionAll_walk (test := fun b => b.event == "Goto" || b.event == "Return")
    [16, 19, 23, 68] (by decide +kernel) path (by decide +kernel)

theorem chip_pci_hit_opens_card {trace}
    (path : Walk counter_ops_resolve_card_ops (branchTarget counter_ops_resolve_card_ops 17 false) trace 68) :
    ∃ b ∈ trace, b.event = "rupti::counter_ops::open_card" :=
  Flow.precedes _ _ _ [20, 21, 69] (by decide +kernel) path

theorem chip_pci_order_sorts_before_index {trace}
    (path : Walk counter_ops_resolve_card_ops (branchTarget counter_ops_resolve_card_ops 48 true) trace 57) :
    ∃ b ∈ trace, b.event = "rupti::counter_ops::sort_cards_by_pci" :=
  Flow.precedes _ _ _ [49] (by decide +kernel) path

theorem chip_pci_order_checks_keys_before_index {trace}
    (path : Walk counter_ops_resolve_card_ops (branchTarget counter_ops_resolve_card_ops 48 true) trace 57) :
    ∃ b ∈ trace, b.event = "rupti::counter_ops::unique_pci_keys" :=
  Flow.precedes _ _ _ [49, 50, 69] (by decide +kernel) path

theorem duplicate_pci_key_no_open {trace k}
    (path : Walk counter_ops_resolve_card_ops (branchTarget counter_ops_resolve_card_ops 51 false) trace k) :
    ∀ b ∈ trace, (b.event == "Goto" || b.event == "Return") = true :=
  regionAll_walk (test := fun b => b.event == "Goto" || b.event == "Return")
    [53, 55, 64, 68] (by decide +kernel) path (by decide +kernel)

theorem card_ambiguous_order_no_open {trace k}
    (path : Walk counter_ops_resolve_card_ops (branchTarget counter_ops_resolve_card_ops 48 false) trace k) :
    ∀ b ∈ trace, (b.event == "Goto" || b.event == "Return") = true :=
  regionAll_walk (test := fun b => b.event == "Goto" || b.event == "Return")
    [54, 55, 64, 68] (by decide +kernel) path (by decide +kernel)

theorem chip_masked_no_open {trace k}
    (path : Walk counter_ops_resolve_card_ops (branchTarget counter_ops_resolve_card_ops 58 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::open_card" :=
  excludes_walk [59, 63, 64, 68] (by decide +kernel) path (by decide +kernel)

theorem card_probe_error_no_open {trace k}
    (path : Walk counter_ops_resolve_card_ops (branchTarget counter_ops_resolve_card_ops 29 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::open_card" :=
  excludes_walk [30, 64, 68] (by decide +kernel) path (by decide +kernel)

theorem legacy_pci_error_no_open {trace k}
    (path : Walk counter_ops_resolve_gpu_by_pci_ops (branchTarget counter_ops_resolve_gpu_by_pci_ops 5 true) trace k) :
    ∀ b ∈ trace, (b.event == "Goto" || b.event == "Return") = true :=
  regionAll_walk (test := fun b => b.event == "Goto" || b.event == "Return")
    [6, 28, 30] (by decide +kernel) path (by decide +kernel)

theorem legacy_nonunique_no_open {trace k}
    (path : Walk counter_ops_resolve_gpu_by_pci_ops (branchTarget counter_ops_resolve_gpu_by_pci_ops 23 true) trace k) :
    ∀ b ∈ trace, (b.event == "Goto" || b.event == "Return") = true :=
  regionAll_walk (test := fun b => b.event == "Goto" || b.event == "Return")
    [24, 28, 30] (by decide +kernel) path (by decide +kernel)

theorem legacy_unique_queries_info {trace}
    (path : Walk counter_ops_resolve_gpu_by_pci_ops (branchTarget counter_ops_resolve_gpu_by_pci_ops 23 false) trace 30) :
    ∃ b ∈ trace, b.event = "Trait::rm_gpu_info" :=
  Flow.precedes _ _ _ [25] (by decide +kernel) path

theorem legacy_info_error_no_open {trace k}
    (path : Walk counter_ops_resolve_gpu_by_pci_ops (branchTarget counter_ops_resolve_gpu_by_pci_ops 26 true) trace k) :
    ∀ b ∈ trace, (b.event == "Goto" || b.event == "Return") = true :=
  regionAll_walk (test := fun b => b.event == "Goto" || b.event == "Return")
    [27, 28, 30] (by decide +kernel) path (by decide +kernel)

theorem empty_table_no_translation {trace k}
    (path : Walk counter_ops_visible_target (branchTarget counter_ops_visible_target 0 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "Trait::cuda_visible_ordinal" :=
  excludes_walk [1, 15] (by decide +kernel) path (by decide +kernel)

theorem legacy_pci_success_no_open {trace k}
    (path : Walk counter_ops_resolve_gpu_by_pci_ops (branchTarget counter_ops_resolve_gpu_by_pci_ops 26 false) trace k) :
    ∀ b ∈ trace, (b.event == "Goto" || b.event == "Return") = true :=
  regionAll_walk (test := fun b => b.event == "Goto" || b.event == "Return")
    [29, 30] (by decide +kernel) path (by decide +kernel)

theorem chip_legacy_pci_no_reselection {trace k}
    (path : Walk counter_ops_resolve_gpu_ops (branchTarget counter_ops_resolve_gpu_ops 12 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::resolve_card_ops" :=
  excludes_walk [13, 14, 15, 16, 17, 20, 21, 22, 23] (by decide +kernel) path (by decide +kernel)

theorem chip_cards_never_fall_back_to_ids {trace k}
    (path : Walk counter_ops_resolve_gpu_ops (branchTarget counter_ops_resolve_gpu_ops 4 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "Trait::rm_gpu_ids" :=
  excludes_walk [5, 6, 7, 8, 9, 20, 21, 22, 23] (by decide +kernel) path (by decide +kernel)

theorem chip_busy_client_no_calls {trace k}
    (path : Walk counter_ops_client_subdevice_ops (branchTarget counter_ops_client_subdevice_ops 0 true) trace k) :
    ∀ b ∈ trace, (b.event == "Goto" || b.event == "Return") = true :=
  regionAll_walk (test := fun b => b.event == "Goto" || b.event == "Return")
    [1, 25] (by decide +kernel) path (by decide +kernel)

theorem chip_failed_alloc_closes_gpu {trace} (pc : Nat) (h : pc = 8 ∨ pc = 17)
    (path : Walk counter_ops_client_subdevice_ops (branchTarget counter_ops_client_subdevice_ops pc true) trace 25) :
    ∃ b ∈ trace, b.event = "Trait::close_fd" := by
  rcases h with rfl | rfl
  · exact Flow.precedes _ _ _ [9] (by decide +kernel) path
  · exact Flow.precedes _ _ _ [18] (by decide +kernel) path

theorem chip_failed_subdevice_frees_device {trace}
    (path : Walk counter_ops_client_subdevice_ops
      (branchTarget counter_ops_client_subdevice_ops 15 true) trace 25) :
    ∃ b ∈ trace, b.event = "Trait::rm_free" :=
  Flow.precedes _ _ _ [16] (by decide +kernel) path

theorem chip_failed_resolution_no_device_alloc {trace k}
    (path : Walk «counter_ops_client_subdevice_ops» (branchTarget «counter_ops_client_subdevice_ops» 3 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "Trait::rm_alloc_dev" :=
  excludes_walk [4, 23, 25] (by decide +kernel) path (by decide +kernel)

theorem chip_denied_minor_no_info {trace k}
    (path : Walk counter_ops_open_card (branchTarget counter_ops_open_card 1 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "Trait::rm_gpu_info" :=
  excludes_walk [2, 7, 9] (by decide +kernel) path (by decide +kernel)

theorem chip_provisional_never_cached {trace k}
    (path : Walk «cupti_metadata_rs_cupti_device_get_chip_name» (branchTarget «cupti_metadata_rs_cupti_device_get_chip_name» 29 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "core::sync::atomic::store" :=
  excludes_walk [32, 33, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50] (by decide +kernel) path (by decide +kernel)

theorem chip_failed_open_never_closes {trace k}
    (path : Walk cupti_metadata_open_node (branchTarget cupti_metadata_open_node 2 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::metadata::close" :=
  excludes_walk [3, 4, 5, 6, 7, 17, 21, 22] (by decide +kernel) path (by decide +kernel)

-- Match the exact operand bytes, so closing one descriptor cannot certify
-- the other. MIR operand tokens are ASCII and need no Unicode decoding.
private def hasOperand (operand : List UInt8) : List UInt8 → Bool
  | [] => false
  | c :: cs => operand.isPrefixOf (c :: cs) || hasOperand operand cs

private def containsOperand (operand : String) (b : Block) : Bool :=
  hasOperand operand.toByteArray.data.toList b.operations.toByteArray.data.toList

private def chipCall (event operand : String) (b : Block) : Bool :=
  b.event == event && containsOperand operand b

-- Bind the three-way CUDA error dispatch to its actual discriminants.
theorem chip_pci_error_dispatch :
    (cupti_metadata_query_chip.code[6]?).map (fun b =>
      (b.next, chipCall "Switch" "101i32: bb7, 3i32: bb8, 4i32: bb8, otherwise: bb25" b)) =
      some ([7, 8, 25], true) := by decide +kernel

theorem chip_invalid_device_no_probe {trace k}
    (path : Walk cupti_metadata_query_chip 7 trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::metadata::probe_nvidiactl_chip" :=
  excludes_walk [7, 28, 29, 30] (by decide +kernel) path (by decide +kernel)

theorem chip_unsupported_pci_no_probe {trace k}
    (path : Walk cupti_metadata_query_chip 25 trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::metadata::probe_nvidiactl_chip" :=
  excludes_walk [25, 26, 27, 28, 29, 30, 33] (by decide +kernel) path (by decide +kernel)

-- With CUDA PCI identity, either a missing chip or unverified RM PCI
-- requires the compute capability fallback before any normal return.
theorem chip_unverified_rm_requires_cc {trace} (pc : Nat) (h : pc = 14 ∨ pc = 15)
    (path : Walk cupti_metadata_query_chip (branchTarget cupti_metadata_query_chip pc false) trace 30) :
    ∃ b ∈ trace, b.event = "core::option::map" := by
  rcases h with rfl | rfl <;> exact Flow.precedes _ _ _ [18, 19] (by decide +kernel) path

theorem chip_cc_dispatch :
    (cupti_metadata_query_chip.code[15]?).map
      (chipCall "Switch" "copy pci_matched") = some true ∧
    (cupti_metadata_query_chip_call_once.code[0]?).map Block.event =
      some "rupti_cupti::metadata::cuda_chip" ∧
    (cupti_metadata_query_chip.code[20]?).map
      (chipCall "Switch" "1isize: bb21, otherwise: bb23") = some true ∧
    (cupti_metadata_query_chip.code[21]?).map
      (chipCall "Switch" "0isize: bb22, otherwise: bb23") = some true := by decide +kernel

-- Missing or failed CUDA lookup discards the physical guess. No later
-- block can overwrite the zero or enable caching.
theorem chip_cc_failure_returns_zero {trace} (pc : Nat) (h : pc = 20 ∨ pc = 21)
    (path : Walk cupti_metadata_query_chip (branchTarget cupti_metadata_query_chip pc false) trace 30) :
    (∃ b ∈ trace, chipCall "Goto" "_0 = (const 0u32, const false)" b = true) ∧
    ∀ b ∈ trace, containsOperand "_0 =" b = true →
      chipCall "Goto" "_0 = (const 0u32, const false)" b = true := by
  have start : branchTarget cupti_metadata_query_chip pc false = 23 := by
    rcases h with rfl | rfl <;> decide +kernel
  rw [start] at path
  refine ⟨Flow.precedesBy _ _ _ [23] (by decide +kernel) path, ?_⟩
  have valid := regionAll_walk (test := fun b =>
      !containsOperand "_0 =" b ||
      chipCall "Goto" "_0 = (const 0u32, const false)" b)
    [23, 24, 30] (by decide +kernel) path (by decide +kernel)
  intro b hb hw
  simpa only [hw, Bool.not_true, Bool.false_or] using valid b hb

theorem chip_probe_logical_index :
    (cupti_metadata_query_chip.code[10]?).map
      (chipCall "rupti_cupti::metadata::probe_nvidiactl_chip" "copy index") = some true := by decide +kernel

theorem chip_card_dispatch :
    (counter_ops_resolve_card_ops.code[0]?).map
      (chipCall "Switch" "copy pci._0") = some true ∧
    (counter_ops_resolve_card_ops.code[4]?).map
      (chipCall "rupti::counter_ops::card_matches" "copy pci._3") = some true ∧
    (counter_ops_resolve_card_ops.code[8]?).map
      (chipCall "Goto" "matched_idx = move") = some true ∧
    (counter_ops_resolve_card_ops.code[15]?).map
      (chipCall "Switch" "!= const 1usize; if move _23 -> bb16") = some true ∧
    (counter_ops_resolve_card_ops.code[19]?).map
      (chipCall "Goto" "_0 = (const -19i32, const -1i32") = some true ∧
    (counter_ops_resolve_card_ops.code[20]?).map
      (chipCall "Assert" "copy matched_idx") = some true ∧
    (counter_ops_resolve_card_ops.code[21]?).map
      (chipCall "rupti::counter_ops::open_card" "&(*cards)[copy _32]") = some true ∧
    (counter_ops_resolve_card_ops.code[27]?).map
      (chipCall "Switch" "copy (*card).valid") = some true ∧
    (counter_ops_resolve_card_ops.code[28]?).map
      (chipCall "rupti::counter_ops::minor_present" "copy (*card).minor_number") = some true ∧
    (counter_ops_resolve_card_ops.code[29]?).map
      (chipCall "Switch" "< const 0i32") = some true ∧
    (counter_ops_resolve_card_ops.code[30]?).map
      (chipCall "Goto" "copy probe") = some true ∧
    (counter_ops_resolve_card_ops.code[30]?).map
      (chipCall "Goto" "_0 = (move _49, const -1i32") = some true ∧
    (counter_ops_resolve_card_ops.code[31]?).map
      (chipCall "Switch" "== const 1i32") = some true ∧
    (counter_ops_resolve_card_ops.code[46]?).map
      (chipCall "Switch" "> const 1usize; if move _60 -> bb47") = some true ∧
    (counter_ops_resolve_card_ops.code[47]?).map
      (chipCall "Trait::cuda_pci_bus_order" "_62 = TraitClause1::cuda_pci_bus_order") = some true ∧
    (counter_ops_resolve_card_ops.code[48]?).map
      (chipCall "Switch" "if move _62 -> bb49 else -> bb54") = some true ∧
    (counter_ops_resolve_card_ops.code[49]?).map
      (chipCall "rupti::counter_ops::sort_cards_by_pci" "&mut present") = some true ∧
    (counter_ops_resolve_card_ops.code[50]?).map
      (chipCall "rupti::counter_ops::unique_pci_keys" "&present") = some true ∧
    (counter_ops_resolve_card_ops.code[51]?).map
      (chipCall "Switch" "if move _70 -> bb52 else -> bb53") = some true ∧
    (counter_ops_resolve_card_ops.code[53]?).map
      (chipCall "Goto" "_0 = (const -19i32, const -1i32") = some true ∧
    (counter_ops_resolve_card_ops.code[54]?).map
      (chipCall "Goto" "_0 = (const -19i32, const -1i32") = some true ∧
    (counter_ops_resolve_card_ops.code[57]?).map
      (chipCall "rupti::counter_ops::visible_target" "copy count") = some true ∧
    (counter_ops_resolve_card_ops.code[58]?).map
      (chipCall "Switch" "!= const 0i32") = some true ∧
    (counter_ops_resolve_card_ops.code[60]?).map
      (chipCall "Assert" "copy target") = some true ∧
    (counter_ops_resolve_card_ops.code[61]?).map
      (chipCall "Switch" "copy present[copy _87]") = some true ∧
    (counter_ops_resolve_card_ops.code[65]?).map
      (chipCall "Assert" "copy selected") = some true ∧
    (counter_ops_resolve_card_ops.code[66]?).map
      (chipCall "rupti::counter_ops::open_card" "&(*cards)[copy _96]") = some true := by decide +kernel

theorem duplicate_pci_key_rejected {trace}
    (path : Walk counter_ops_unique_pci_keys (branchTarget counter_ops_unique_pci_keys 15 true) trace 27) :
    ∃ b ∈ trace, chipCall "Goto" "_0 = const false" b = true :=
  Flow.precedesBy _ _ _ [16, 17] (by decide +kernel) path

theorem pci_key_comparison :
    (counter_ops_unique_pci_keys.code[12]?).map
      (chipCall "rupti::counter_ops::pci_key" "_23 = pci_key") = some true ∧
    (counter_ops_unique_pci_keys.code[14]?).map
      (chipCall "rupti::counter_ops::pci_key" "_28 = pci_key") = some true ∧
    (counter_ops_unique_pci_keys.code[15]?).map
      (chipCall "Switch" "move _23 == move _28; if move _22 -> bb16") = some true := by decide +kernel

theorem legacy_pci_dispatch :
    (counter_ops_resolve_gpu_by_pci_ops.code[3]?).map
      (chipCall "Switch" "copy (*ids)") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[4]?).map
      (chipCall "Trait::rm_gpu_pci_info" "copy id") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[5]?).map
      (chipCall "Switch" "!= const 0i32; if move _25 -> bb6") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[6]?).map
      (chipCall "Goto" "copy rc_17") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[6]?).map
      (chipCall "Goto" "_0 = (move _27, const -1i32") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[12]?).map
      (chipCall "Goto" "matched_id = move") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[23]?).map
      (chipCall "Switch" "!= const 1usize; if move _41 -> bb24") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[24]?).map
      (chipCall "Goto" "_0 = (const -19i32, const -1i32") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[25]?).map
      (chipCall "Trait::rm_gpu_info" "copy matched_id") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[26]?).map
      (chipCall "Switch" "!= const 0i32") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[29]?).map
      (chipCall "Goto" "copy info; _0 = (const 0i32, const -1i32, move _54)") = some true := by decide +kernel

theorem legacy_identity_dispatch :
    (counter_ops_resolve_gpu_ops.code[12]?).map
      (chipCall "Switch" "copy has_pci; if move _48 -> bb13 else -> bb18") = some true ∧
    (counter_ops_resolve_gpu_ops.code[18]?).map
      (chipCall "Goto" "_0 = (const -19i32, const -1i32") = some true ∧
    (counter_ops_resolve_gpu_ops.code[17]?).map
      (chipCall "Goto" "copy prc") = some true := by decide +kernel

theorem card_sort_compares_pci_keys :
    (counter_ops_sort_cards_by_pci.code[15]?).map
      (chipCall "rupti::counter_ops::pci_key" "&(*cards)") = some true ∧
    (counter_ops_sort_cards_by_pci.code[17]?).map
      (chipCall "rupti::counter_ops::pci_key" "&(*cards)") = some true ∧
    (counter_ops_sort_cards_by_pci.code[18]?).map
      (chipCall "Switch" "<=") = some true := by decide +kernel

theorem visible_target_dispatch :
    (counter_ops_visible_target.code[0]?).map
      (chipCall "Switch" "== const 0usize") = some true ∧
    (counter_ops_visible_target.code[2]?).map
      (chipCall "Trait::cuda_visible_ordinal" "copy count") = some true ∧
    (counter_ops_visible_target.code[3]?).map
      (chipCall "Switch" "< const 0i32") = some true ∧
    (counter_ops_visible_target.code[4]?).map
      (chipCall "Goto" "copy rc") = some true ∧
    (counter_ops_visible_target.code[5]?).map
      (chipCall "Switch" "== const 0i32") = some true ∧
    (counter_ops_visible_target.code[6]?).map
      (chipCall "Goto" "target = copy mapped") = some true ∧
    (counter_ops_visible_target.code[7]?).map
      (chipCall "Goto" "target = copy ordinal") = some true ∧
    (counter_ops_visible_target.code[8]?).map
      (chipCall "Switch" "copy count") = some true := by decide +kernel

theorem chip_env_before_mask :
    Requires «cupti_metadata_cuda_visible_ordinal» 1 "rupti_cupti::gpu::visible_ordinal" "rupti_cupti::ffi::getenv_raw" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_env_before_order :
    Requires «cupti_metadata_cuda_pci_bus_order» 1 "rupti_cupti::gpu::pci_bus_order" "rupti_cupti::ffi::getenv_raw" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_mask_slice_before_parse :
    Requires «cupti_gpu_visible_ordinal» 12 "rupti::cupti_ops::parse_cuda_visible_ordinal" "core::slice::raw::from_raw_parts" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 19, 20, 21] (by decide +kernel) (by decide +kernel)

theorem chip_mask_bounds :
    (cupti_gpu_visible_ordinal.code[2]?).map
      (chipCall "Goto" "_0 = (const 1i32") = some true ∧
    (cupti_gpu_visible_ordinal.code[3]?).map
      (chipCall "core::iter::traits::collect::into_iter" "start: const 0usize, end: const 256usize") = some true ∧
    (cupti_gpu_visible_ordinal.code[6]?).map
      (chipCall "Switch" "0isize: bb7") = some true ∧
    (cupti_gpu_visible_ordinal.code[7]?).map
      (chipCall "Goto" "_0 = (const -19i32") = some true ∧
    (cupti_gpu_visible_ordinal.code[12]?).map
      (chipCall "rupti::cupti_ops::parse_cuda_visible_ordinal" "copy count") = some true ∧
    (cupti_gpu_visible_ordinal.code[14]?).map
      (chipCall "Goto" "_0 = (const -19i32") = some true := by decide +kernel

theorem chip_mask_nul_before_slice {trace}
    (path : Walk cupti_gpu_visible_ordinal 0 trace 11) :
    ∃ b ∈ trace, chipCall "Switch" "== const 0i8; if move _15 -> bb10" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 20, 21] (by decide +kernel) path

theorem chip_exact_pci_order :
    (cupti_gpu_pci_bus_order.code[3]?).map
      (chipCall "core::slice::iter" "const 80u8, const 67u8, const 73u8, const 95u8, const 66u8, const 85u8, const 83u8, const 95u8, const 73u8, const 68u8, const 0u8") = some true ∧
    (cupti_gpu_pci_bus_order.code[9]?).map
      (chipCall "Goto" "_0 = const true") = some true ∧
    (cupti_gpu_pci_bus_order.code[12]?).map
      (chipCall "Switch" "!= move _23") = some true ∧
    (cupti_gpu_pci_bus_order.code[13]?).map
      (chipCall "Goto" "_0 = const false") = some true := by decide +kernel

theorem chip_minor_probe :
    (cupti_metadata_nvidia_minor_exists.code[0]?).map
      (chipCall "rupti_cupti::gpu::minor_exists" "&(*path)") = some true := by decide +kernel

theorem chip_stat_before_identity :
    Requires «cupti_gpu_minor_exists_call_mut» 6 "rupti::counter_ops::is_nvidia_minor_dev" "rupti_cupti::gpu::fstatat" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11] (by decide +kernel) (by decide +kernel)

theorem chip_stat_before_errno :
    Requires «cupti_gpu_minor_exists_call_mut» 8 "rupti_cupti::common::__errno_location" "rupti_cupti::gpu::fstatat" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11] (by decide +kernel) (by decide +kernel)

theorem chip_stat_flags :
    (cupti_gpu_minor_exists_call_mut.code[3]?).map
      (chipCall "rupti_cupti::gpu::fstatat" "fstatat(const -100i32, move _5, move _9, const 0i32)") = some true ∧
    (cupti_gpu_minor_exists_call_mut.code[4]?).map
      (chipCall "Switch" "== const 0i32") = some true ∧
    (cupti_gpu_minor_exists_call_mut.code[9]?).map
      (chipCall "Goto" "Result::Err") = some true := by decide +kernel

theorem chip_stat_retry :
    (cupti_gpu_probe_minor.code[0]?).map
      (chipCall "core::iter::traits::collect::into_iter" "start: const 0i32, end: const 64i32") = some true ∧
    (cupti_gpu_probe_minor.code[4]?).map
      (chipCall "Drop" "_0 = const -4i32") = some true ∧
    (cupti_gpu_probe_minor.code[9]?).map
      (chipCall "Switch" "2i32: bb10, 4i32: bb11, otherwise: bb12") = some true ∧
    (cupti_gpu_probe_minor.code[10]?).map
      (chipCall "Goto" "_0 = const 0i32") = some true ∧
    (cupti_gpu_probe_minor.code[11]?).map
      (chipCall "Goto" "goto bb2") = some true ∧
    (cupti_gpu_probe_minor.code[12]?).map
      (chipCall "Switch" "> const 0i32") = some true ∧
    (cupti_gpu_probe_minor.code[13]?).map
      (chipCall "Goto" "_0 = wrap.-") = some true ∧
    (cupti_gpu_probe_minor.code[14]?).map
      (chipCall "Goto" "_0 = const -5i32") = some true := by decide +kernel

theorem chip_open_before_minor_check :
    Requires «cupti_metadata_open_nvidia_minor» 1 "rupti_cupti::gpu::open_nvidia_minor" "rupti_cupti::metadata::open_node" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_fstat_before_fields :
    Requires «cupti_gpu_fd_stat» 5 "Goto" "rupti_cupti::gpu::fstat" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 9] (by decide +kernel) (by decide +kernel)

theorem chip_fd_stat_before_identity :
    Requires «cupti_gpu_open_nvidia_minor_call_mut» 3 "rupti::counter_ops::is_nvidia_minor_dev" "Trait::call" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_identity_before_stat_success :
    Requires cupti_gpu_minor_exists_call_mut 7 "Goto" "rupti::counter_ops::is_nvidia_minor_dev" ∧
    Requires cupti_gpu_open_nvidia_minor_call_mut 4 "Goto" "rupti::counter_ops::is_nvidia_minor_dev" :=
  ⟨requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11] (by decide +kernel) (by decide +kernel),
   requires_of_cut _ _ _ _ [0, 1, 2, 3, 5, 6, 7, 8, 9] (by decide +kernel) (by decide +kernel)⟩

theorem chip_minor_identity :
    (cupti_gpu_minor_exists.code[4]?).map
      (chipCall "rupti_cupti::gpu::probe_minor" "&expected_minor") = some true ∧
    (cupti_gpu_minor_exists_call_mut.code[7]?).map
      (chipCall "Goto" "Result::Ok { _0: move _13 }") = some true ∧
    (cupti_gpu_minor_exists_call_mut.code[6]?).map
      (chipCall "rupti::counter_ops::is_nvidia_minor_dev" "copy (*st).st_rdev") = some true ∧
    (cupti_metadata_open_nvidia_minor.code[1]?).map
      (chipCall "rupti_cupti::gpu::open_nvidia_minor" "const fd_stat") = some true ∧
    (cupti_gpu_fd_stat.code[5]?).map
      (chipCall "Goto" "copy (*st_8).st_rdev") = some true ∧
    (cupti_gpu_open_nvidia_minor.code[2]?).map
      (chipCall "rupti_cupti::gpu::probe_minor" "&minor") = some true ∧
    (cupti_gpu_open_nvidia_minor_call_mut.code[3]?).map
      (chipCall "rupti::counter_ops::is_nvidia_minor_dev" "copy rdev") = some true ∧
    (cupti_gpu_open_nvidia_minor_call_mut.code[4]?).map
      (chipCall "Goto" "Result::Ok { _0: move _15 }") = some true ∧
    (cupti_gpu_open_nvidia_minor.code[3]?).map
      (chipCall "Switch" "== const 1i32") = some true ∧
    (cupti_gpu_open_nvidia_minor.code[8]?).map
      (chipCall "Goto" "_0 = const -19i32") = some true := by decide +kernel

theorem chip_invalid_minor_closed {trace}
    (path : Walk cupti_gpu_open_nvidia_minor (branchTarget cupti_gpu_open_nvidia_minor 3 false) trace 11) :
    ∃ b ∈ trace, b.event = "Trait::close_fd" :=
  Flow.precedes _ _ _ [6] (by decide +kernel) path

theorem chip_cloexec :
    (cupti_gpu_F_DUPFD_CLOEXEC.code[0]?).map
      (chipCall "Return" "const 1030i32") = some true := by decide +kernel

theorem counter_env_before_mask :
    Requires «counters_cuda_visible_ordinal» 2 "rupti::gpu::visible_ordinal" "rupti::rm::getenv" :=
  requires_of_cut _ _ _ _ [0, 1, 4] (by decide +kernel) (by decide +kernel)

theorem counter_env_before_order :
    Requires «counters_cuda_pci_bus_order» 2 "rupti::gpu::pci_bus_order" "rupti::rm::getenv" :=
  requires_of_cut _ _ _ _ [0, 1, 4] (by decide +kernel) (by decide +kernel)

theorem counter_mask_slice_before_parse :
    Requires «gpu_visible_ordinal» 12 "rupti::cupti_ops::parse_cuda_visible_ordinal" "core::slice::raw::from_raw_parts" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 19, 20, 21] (by decide +kernel) (by decide +kernel)

theorem counter_mask_bounds :
    (gpu_visible_ordinal.code[2]?).map
      (chipCall "Goto" "_0 = (const 1i32") = some true ∧
    (gpu_visible_ordinal.code[3]?).map
      (chipCall "core::iter::traits::collect::into_iter" "start: const 0usize, end: const 256usize") = some true ∧
    (gpu_visible_ordinal.code[6]?).map
      (chipCall "Switch" "0isize: bb7") = some true ∧
    (gpu_visible_ordinal.code[7]?).map
      (chipCall "Goto" "_0 = (const -19i32") = some true ∧
    (gpu_visible_ordinal.code[12]?).map
      (chipCall "rupti::cupti_ops::parse_cuda_visible_ordinal" "copy count") = some true ∧
    (gpu_visible_ordinal.code[14]?).map
      (chipCall "Goto" "_0 = (const -19i32") = some true := by decide +kernel

theorem counter_mask_nul_before_slice {trace}
    (path : Walk gpu_visible_ordinal 0 trace 11) :
    ∃ b ∈ trace, chipCall "Switch" "== const 0i8; if move _15 -> bb10" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 20, 21] (by decide +kernel) path

theorem counter_exact_pci_order :
    (gpu_pci_bus_order.code[3]?).map
      (chipCall "core::slice::iter" "const 80u8, const 67u8, const 73u8, const 95u8, const 66u8, const 85u8, const 83u8, const 95u8, const 73u8, const 68u8, const 0u8") = some true ∧
    (gpu_pci_bus_order.code[9]?).map
      (chipCall "Goto" "_0 = const true") = some true ∧
    (gpu_pci_bus_order.code[12]?).map
      (chipCall "Switch" "!= move _23") = some true ∧
    (gpu_pci_bus_order.code[13]?).map
      (chipCall "Goto" "_0 = const false") = some true := by decide +kernel

theorem counter_minor_probe :
    (counters_nvidia_minor_exists.code[0]?).map
      (chipCall "rupti::gpu::minor_exists" "&(*path)") = some true := by decide +kernel

theorem counter_stat_before_identity :
    Requires «gpu_minor_exists_call_mut» 6 "rupti::counter_ops::is_nvidia_minor_dev" "rupti::gpu::fstatat" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11] (by decide +kernel) (by decide +kernel)

theorem counter_stat_before_errno :
    Requires «gpu_minor_exists_call_mut» 8 "rupti::common::__errno_location" "rupti::gpu::fstatat" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11] (by decide +kernel) (by decide +kernel)

theorem counter_stat_flags :
    (gpu_minor_exists_call_mut.code[3]?).map
      (chipCall "rupti::gpu::fstatat" "fstatat(const -100i32, move _5, move _9, const 0i32)") = some true ∧
    (gpu_minor_exists_call_mut.code[4]?).map
      (chipCall "Switch" "== const 0i32") = some true ∧
    (gpu_minor_exists_call_mut.code[9]?).map
      (chipCall "Goto" "Result::Err") = some true := by decide +kernel

theorem counter_stat_retry :
    (gpu_probe_minor.code[0]?).map
      (chipCall "core::iter::traits::collect::into_iter" "start: const 0i32, end: const 64i32") = some true ∧
    (gpu_probe_minor.code[4]?).map
      (chipCall "Drop" "_0 = const -4i32") = some true ∧
    (gpu_probe_minor.code[9]?).map
      (chipCall "Switch" "2i32: bb10, 4i32: bb11, otherwise: bb12") = some true ∧
    (gpu_probe_minor.code[10]?).map
      (chipCall "Goto" "_0 = const 0i32") = some true ∧
    (gpu_probe_minor.code[11]?).map
      (chipCall "Goto" "goto bb2") = some true ∧
    (gpu_probe_minor.code[12]?).map
      (chipCall "Switch" "> const 0i32") = some true ∧
    (gpu_probe_minor.code[14]?).map
      (chipCall "Goto" "_0 = wrap.-") = some true ∧
    (gpu_probe_minor.code[15]?).map
      (chipCall "Goto" "_0 = const -5i32") = some true := by decide +kernel

theorem counter_open_before_minor_check :
    Requires «counters_open_nvidia_minor» 1 "rupti::gpu::open_nvidia_minor" "rupti::counters::raw_open_node" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem counter_fstat_before_fields :
    Requires «gpu_fd_stat» 5 "Goto" "rupti::gpu::fstat" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 9] (by decide +kernel) (by decide +kernel)

theorem counter_fd_stat_before_identity :
    Requires «gpu_open_nvidia_minor_call_mut» 3 "rupti::counter_ops::is_nvidia_minor_dev" "Trait::call" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem counter_identity_before_stat_success :
    Requires gpu_minor_exists_call_mut 7 "Goto" "rupti::counter_ops::is_nvidia_minor_dev" ∧
    Requires gpu_open_nvidia_minor_call_mut 4 "Goto" "rupti::counter_ops::is_nvidia_minor_dev" :=
  ⟨requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11] (by decide +kernel) (by decide +kernel),
   requires_of_cut _ _ _ _ [0, 1, 2, 3, 5, 6, 7, 8, 9] (by decide +kernel) (by decide +kernel)⟩

theorem counter_minor_identity :
    (gpu_minor_exists.code[4]?).map
      (chipCall "rupti::gpu::probe_minor" "&expected_minor") = some true ∧
    (gpu_minor_exists_call_mut.code[7]?).map
      (chipCall "Goto" "Result::Ok { _0: move _13 }") = some true ∧
    (gpu_minor_exists_call_mut.code[6]?).map
      (chipCall "rupti::counter_ops::is_nvidia_minor_dev" "copy (*st).st_rdev") = some true ∧
    (counters_open_nvidia_minor.code[1]?).map
      (chipCall "rupti::gpu::open_nvidia_minor" "const fd_stat") = some true ∧
    (gpu_fd_stat.code[5]?).map
      (chipCall "Goto" "copy (*st_8).st_rdev") = some true ∧
    (gpu_open_nvidia_minor.code[2]?).map
      (chipCall "rupti::gpu::probe_minor" "&minor") = some true ∧
    (gpu_open_nvidia_minor_call_mut.code[3]?).map
      (chipCall "rupti::counter_ops::is_nvidia_minor_dev" "copy rdev") = some true ∧
    (gpu_open_nvidia_minor_call_mut.code[4]?).map
      (chipCall "Goto" "Result::Ok { _0: move _15 }") = some true ∧
    (gpu_open_nvidia_minor.code[3]?).map
      (chipCall "Switch" "== const 1i32") = some true ∧
    (gpu_open_nvidia_minor.code[8]?).map
      (chipCall "Goto" "_0 = const -19i32") = some true := by decide +kernel

theorem counter_invalid_minor_closed {trace}
    (path : Walk gpu_open_nvidia_minor (branchTarget gpu_open_nvidia_minor 3 false) trace 11) :
    ∃ b ∈ trace, b.event = "Trait::close_fd" :=
  Flow.precedes _ _ _ [6] (by decide +kernel) path

theorem counter_cloexec :
    (gpu_F_DUPFD_CLOEXEC.code[0]?).map
      (chipCall "Return" "const 1030i32") = some true := by decide +kernel

theorem counter_fcntl_number :
    (counters_raw_open_node_FCNTL.code[0]?).map
      (chipCall "Return" "const 72usize") = some true := by decide +kernel

theorem counter_low_range :
    (counters_raw_open_node_PromotedConst.code[0]?).map
      (chipCall "Return" "start: const 0i32, end: const 3i32") = some true := by decide +kernel

theorem counter_low_fd_operands :
    (counters_raw_open_node.code[1]?).map
      (chipCall "rupti::rm::syscall" "syscall(read rupti::counters::raw_open_node::OPENAT, move _4, move _5, move _8)") = some true ∧
    (counters_raw_open_node.code[2]?).map
      (chipCall "core::ops::range::contains" "&fd") = some true ∧
    (counters_raw_open_node.code[4]?).map
      (chipCall "rupti::rm::syscall" "copy fd") = some true ∧
    (counters_raw_open_node.code[4]?).map
      (chipCall "rupti::rm::syscall" "read F_DUPFD_CLOEXEC") = some true ∧
    (counters_raw_open_node.code[4]?).map
      (chipCall "rupti::rm::syscall" "syscall(read FCNTL, move _14, move _16, const 3usize)") = some true ∧
    (counters_raw_open_node.code[5]?).map
      (chipCall "rupti::rm::close" "copy fd") = some true ∧
    (counters_raw_open_node.code[6]?).map
      (chipCall "Goto" "copy dup") = some true := by decide +kernel

theorem chip_low_fd_operands :
    (cupti_metadata_open_node.code[2]?).map
      (chipCall "Switch" "< const 0i32") = some true ∧
    (cupti_metadata_open_node.code[8]?).map
      (chipCall "Switch" "< const 3i32") = some true ∧
    (cupti_metadata_open_node.code[9]?).map
      (chipCall "rupti_cupti::metadata::fcntl" "copy fd; dup = fcntl(move _18, read F_DUPFD_CLOEXEC, const 3i32)") = some true ∧
    (cupti_metadata_open_node.code[11]?).map
      (chipCall "rupti_cupti::metadata::close" "copy fd") = some true ∧
    (cupti_metadata_open_node.code[12]?).map
      (chipCall "Switch" "copy dup") = some true ∧
    (cupti_metadata_open_node.code[13]?).map
      (chipCall "Switch" "> const 0i32") = some true ∧
    (cupti_metadata_open_node.code[15]?).map
      (chipCall "Goto" "const -5i32") = some true ∧
    (cupti_metadata_open_node.code[18]?).map
      (chipCall "Goto" "_0 = copy dup") = some true ∧
    (cupti_metadata_open_nvidiactl.code[5]?).map
      (chipCall "Switch" "& const 61440u32") = some true ∧
    (cupti_metadata_open_nvidiactl.code[5]?).map
      (chipCall "Switch" "== const 8192u32") = some true ∧
    (cupti_metadata_open_nvidiactl.code[12]?).map
      (chipCall "rupti_cupti::metadata::close_fd" "copy fd") = some true := by decide +kernel

theorem counter_dup_before_close {trace}
    (path : Walk counters_raw_open_node 0 trace 5) :
    ∃ b ∈ trace, chipCall "rupti::rm::syscall" "dup = syscall(read FCNTL" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 7, 8, 9] (by decide +kernel) path

-- Every normal return from either CC fallback sets the cache flag to false.
theorem chip_cc_never_authoritative {trace} (pc : Nat) (h : pc = 19 ∨ pc = 25)
    (path : Walk cupti_metadata_query_chip pc trace 30) :
    ∃ b ∈ trace, chipCall "Goto" ", const false)" b = true := by
  rcases h with rfl | rfl
  · exact Flow.precedesBy _ _ _ [19, 20, 21, 22, 23, 33] (by decide +kernel) path
  · exact Flow.precedesBy _ _ _ [25, 26, 27, 33] (by decide +kernel) path

theorem chip_legacy_pci_reply :
    Requires cupti_metadata_rm_gpu_pci_info 2 "Return" "rupti_cupti::metadata::rm_control" ∧
    (cupti_metadata_rm_gpu_pci_info.code[2]?).map
      (containsOperand "_0 = (move _11, move _12, move _13, move _14)") = some true :=
  ⟨requires_of_cut _ _ _ _ [0, 1, 3] (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem chip_subdevice_fd_ownership :
    (counter_ops_client_subdevice_ops.code[0]?).map
      (chipCall "Switch" "copy (*client).gpu; _4 = move _5 >= const 0i32") = some true ∧
    (counter_ops_client_subdevice_ops.code[1]?).map
      (chipCall "Goto" "_0 = (const -16i32, move _6, const false)") = some true ∧
    (counter_ops_client_subdevice_ops.code[7]?).map
      (chipCall "Switch" "copy drc; _26 = move _27 != const 0i32; if move _26 -> bb8") = some true ∧
    (counter_ops_client_subdevice_ops.code[8]?).map
      (chipCall "Switch" "copy gpu_fd; _28 = move _29 >= const 0i32") = some true ∧
    (counter_ops_client_subdevice_ops.code[9]?).map
      (chipCall "Trait::close_fd" "_32 = copy gpu_fd; _30 = TraitClause1::close_fd<'17>(move _31, move _32)") = some true ∧
    (counter_ops_client_subdevice_ops.code[15]?).map
      (chipCall "Switch" "copy src; _41 = move _42 != const 0i32; if move _41 -> bb16 else -> bb24") = some true ∧
    (counter_ops_client_subdevice_ops.code[16]?).map
      (chipCall "Trait::rm_free" "parent: move _46, object: read DEVICE") = some true ∧
    (counter_ops_client_subdevice_ops.code[17]?).map
      (chipCall "Switch" "copy gpu_fd; _47 = move _48 >= const 0i32") = some true ∧
    (counter_ops_client_subdevice_ops.code[18]?).map
      (chipCall "Trait::close_fd" "_51 = copy gpu_fd; _49 = TraitClause1::close_fd<'23>(move _50, move _51)") = some true ∧
    (counter_ops_client_subdevice_ops.code[24]?).map
      (chipCall "Goto" "_54 = copy gpu_fd; (*client).gpu = move _54") = some true := by decide +kernel

theorem chip_subdevice_match_flag :
    (counter_ops_client_subdevice_ops.code[3]?).map
      (chipCall "Switch" "pci_matched = copy _11._3") = some true ∧
    (counter_ops_client_subdevice_ops.code[24]?).map
      (chipCall "Goto" "_58 = copy pci_matched; _0 = (const 0i32, move _56, move _58)") = some true := by decide +kernel

theorem chip_probe_match_flag :
    (cupti_metadata_probe_nvidiactl_chip.code[3]?).map
      (chipCall "Switch" "pci_matched = copy _10._2") = some true ∧
    (cupti_metadata_probe_nvidiactl_chip.code[18]?).map
      (chipCall "Goto" "_44 = copy pci_matched; _0 = (move _43, move _44)") = some true ∧
    (cupti_metadata_probe_nvidiactl_chip.code[19]?).map
      (chipCall "Goto" "_0 = (const 0u32, const false)") = some true := by decide +kernel

theorem chip_cache_match_flag :
    (cupti_metadata_rs_cupti_device_get_chip_name.code[23]?).map
      (chipCall "rupti::cupti_ops::chip_name_index" "_48 = copy _49._1") = some true ∧
    (cupti_metadata_rs_cupti_device_get_chip_name.code[23]?).map
      (chipCall "rupti::cupti_ops::chip_name_index" "_53 = copy _48; authoritative = move _53") = some true ∧
    (cupti_metadata_rs_cupti_device_get_chip_name.code[29]?).map
      (chipCall "Switch" "copy authoritative; if move _58 -> bb30") = some true ∧
    (cupti_metadata_rs_cupti_device_get_chip_name.code[30]?).map
      (chipCall "core::sync::atomic::store" "copy id") = some true := by decide +kernel

theorem chip_authority_dispatch :
    (cupti_metadata_query_chip.code[11]?).map
      (containsOperand "pci_matched = copy _18._1") = some true ∧
    (cupti_metadata_query_chip.code[13]?).map
      (chipCall "Goto" "copy chip; _0 = (move _27, const false)") = some true ∧
    (cupti_metadata_query_chip.code[14]?).map
      (chipCall "Switch" "!= const 0u32; if move _28 -> bb15") = some true ∧
    (cupti_metadata_query_chip.code[branchTarget cupti_metadata_query_chip 15 true]?).map
      (chipCall "Goto" "copy pci_matched; _0 = (move _31, move _32)") = some true ∧
    (cupti_metadata_query_chip.code[22]?).map
      (chipCall "Goto" "copy id; _0 = (move _40, const false)") = some true ∧
    (cupti_metadata_query_chip.code[27]?).map
      (chipCall "Goto" "_0 = (move _12, const false)") = some true := by decide +kernel

-- Both driver call sites feed their status into the extracted classifier.
theorem counter_cuda_invalid_device_dispatch :
    (counter_ops_cuda_pci_status.code[0]?).map
      (chipCall "Switch" "0i32: bb1, 3i32: bb2, 4i32: bb2, 100i32: bb3, 101i32: bb3, otherwise: bb4") =
        some true ∧
    (counter_ops_cuda_pci_status.code[2]?).map (chipCall "Goto" "_0 = const 1i32") = some true ∧
    (counter_ops_cuda_pci_status.code[3]?).map (chipCall "Goto" "_0 = const -19i32") = some true ∧
    (counter_ops_cuda_pci_status.code[4]?).map (chipCall "Goto" "_0 = const -5i32") = some true :=
  by decide +kernel

theorem counter_cuda_device_status :
    (counters_cuda_device.code[9]?).map
      (chipCall "rupti::counter_ops::cuda_pci_status" "rc = cuda_pci_status(move _24)") = some true ∧
    (counters_cuda_device.code[10]?).map (chipCall "Switch" "copy rc; _30 = move _31 != const 0i32") =
      some true ∧
    (counters_cuda_device.code[branchTarget counters_cuda_device 10 true]?).map
      (chipCall "Goto" "copy rc; _0 = Result::Err { _0: move _32 }") = some true :=
  by decide +kernel

theorem counter_cuda_attribute_status :
    (counters_cuda_pci.code[16]?).map
      (chipCall "rupti::counter_ops::cuda_pci_status" "rc = cuda_pci_status(move _25)") = some true ∧
    (counters_cuda_pci.code[17]?).map (chipCall "Switch" "copy rc; _30 = move _31 != const 0i32") =
      some true ∧
    (counters_cuda_pci.code[branchTarget counters_cuda_pci 17 true]?).map
      (chipCall "Drop" "copy rc; _0 = (move _32, const 0u32, const 0u16, const 0u16)") = some true :=
  by decide +kernel

theorem counter_cuda_conversion_error (pc : Nat) (h : pc = 9 ∨ pc = 10 ∨ pc = 11) :
    (counters_cuda_pci.code[branchTarget counters_cuda_pci pc false]?).map
      (chipCall "Goto" "_0 = (const -5i32, const 0u32, const 0u16, const 0u16)") = some true := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

theorem counter_card_errno_checked :
    (counters_rm_card_info.code[12]?).map
      (chipCall "core::convert::num::ptr_try_from_impls::try_from" "impl_TryFrom_isize_for_i32") =
        some true ∧
    (counters_rm_card_info.code[14]?).map Block.event = some "core::option::filter" ∧
    (counters_rm_card_info_call_once.code[0]?).map (chipCall "Return" "< const 0i32") = some true ∧
    (counters_rm_card_info.code[15]?).map (chipCall "core::option::unwrap_or" "const -5i32") =
      some true := by decide +kernel

theorem chip_card_operands :
    (counter_ops_open_card.code[0]?).map
      (chipCall "rupti::counter_ops::open_gpu_minor_ops" "copy (*card).minor_number") = some true ∧
    (counter_ops_open_card.code[3]?).map
      (chipCall "Trait::rm_gpu_info" "copy (*card).gpu_id") = some true ∧
    (counter_ops_open_card.code[5]?).map
      (chipCall "Trait::close_fd" "copy fd") = some true := by decide +kernel

theorem chip_client_always_released {trace}
    (path : Walk «cupti_metadata_probe_nvidiactl_chip»
      (branchTarget «cupti_metadata_probe_nvidiactl_chip» 1 true) trace 20) :
    ∃ b ∈ trace, chipCall "rupti_cupti::metadata::rm_free" "copy root" b = true :=
  Flow.precedesBy _ _ _ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 21] (by decide +kernel) path

theorem chip_free_ioctl {trace} (path : Walk cupti_metadata_rm_free 0 trace 4) :
    ∃ b ∈ trace, chipCall "rupti_cupti::metadata::ioctl" "read RM_FREE" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 5] (by decide +kernel) path

theorem chip_control_closed_after_free {trace}
    (path : Walk «cupti_metadata_probe_nvidiactl_chip» 12 trace 20) :
    ∃ b ∈ trace, chipCall "rupti_cupti::metadata::close_fd" "copy root.fd" b = true :=
  Flow.precedesBy _ _ _ [12, 13, 14, 15, 16, 17, 21] (by decide +kernel) path

theorem chip_owned_gpu_closed_before_control {trace}
    (path : Walk «cupti_metadata_probe_nvidiactl_chip»
      (branchTarget «cupti_metadata_probe_nvidiactl_chip» 13 true) trace 17) :
    ∃ b ∈ trace, chipCall "rupti_cupti::metadata::close_fd" "copy client.gpu" b = true :=
  Flow.precedesBy _ _ _ [14] (by decide +kernel) path

theorem profiler_owned_start_no_snapshot {trace k}
    (path : Walk «cupti_profiler_op_start_pm»
      (branchTarget «cupti_profiler_op_start_pm» 10 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::take_snapshot" :=
  excludes_walk (List.range' 11 11 ++ [30] ++ List.range' 34 37) (by decide +kernel) path (by decide +kernel)

theorem profiler_failed_backend_no_worker {trace k}
    (path : Walk «cupti_profiler_start_continuous_backend»
      (branchTarget «cupti_profiler_start_continuous_backend» 11 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::ffi::thread_create" :=
  excludes_walk [12, 41, 44] (by decide +kernel) path (by decide +kernel)

-- Check the call, its successors (including unwind), and the operands
-- connecting the tested value to the branch or callback.
private def blockMatches (f : Body) (pc : Nat) (event : String) (edges : List Nat)
    (operands : List String) : Bool :=
  (f.code[pc]?).any fun b =>
    b.event == event && b.next == edges && operands.all (fun op => containsOperand op b)

-- Legacy readers skip verification. An inconclusive query cannot authorize shutdown.
theorem profiler_collector_identity :
    let f := cupti_profiler_collector_status
    (cupti_profiler_ENODEV.code[0]?).map (containsOperand "_0 = const 19i32") = some true ∧
    (f.code[0]?).map (chipCall "Switch" "copy (*ctrl).peaks_ok; if move _3 -> bb1 else -> bb8") = some true ∧
    (f.code[8]?).map (containsOperand "_0 = const 0i32") = some true ∧
    (f.code[1]?).map (chipCall "rupti_cupti::profiler::checked_peaks" "copy device; _4 = checked_peaks") = some true ∧
    (f.code[2]?).map (chipCall "Switch" "@discriminant(_4); switch move _7 -> 0isize: bb3, 1isize: bb4") = some true ∧
    (f.code[3]?).map (containsOperand "_0 = const 0i32") = some true ∧
    (f.code[4]?).map (containsOperand "rc = copy (_4 as variant Result::Err)._0; _0 = copy rc") = some true := by
  decide +kernel

-- Every errno, including EIO and EBUSY, is returned without another translation.
theorem profiler_collector_error_passthrough {trace k}
    (path : Walk cupti_profiler_collector_status 4 trace k) :
    ∀ b ∈ trace, ((!containsOperand "_0 =" b || containsOperand "_0 = copy rc" b) &&
      (b.event == "Goto" || b.event == "Return")) = true :=
  regionAll_walk [4, 5, 9] (by decide +kernel) path (by decide +kernel)

theorem profiler_worker_ownership_dispatch_part1 :
    let f := cupti_profiler_stop_worker
    blockMatches f 3 "Switch" [4, 20] ["copy (*ctrl).dma_stream; if move _14"] ∧
    blockMatches f 4 "Switch" [5, 16] ["copy (*ctrl).peaks_ok; if move _15"] ∧
    blockMatches f 5 "core::option::is_none" [6, 36] ["&(*cfg).reader.stream_stop_gen; _16 = is_none"] ∧
    blockMatches f 6 "Switch" [7, 8] ["if move _16"] ∧
    blockMatches f 7 "Goto" [11] [] := by
  decide +kernel

theorem profiler_worker_ownership_dispatch_part2 :
    let f := cupti_profiler_stop_worker
    blockMatches f 8 "Switch" [16, 9] ["copy disabling; if move _18"] ∧
    blockMatches f 9 "Switch" [10, 15]
      ["copy (*ctrl).config.mask; _20 = move _21 & read PM_PEAK_SLOT_MASK", "_19 = move _20 != const 0u32; if move _19"] ∧
    blockMatches f 10 "Goto" [11] [] ∧
    blockMatches f 11 "rupti_cupti::profiler::collector_status" [12, 36]
      ["_23 = &(*ctrl)", "_24 = copy (*cfg).device; status = collector_status", "(move _23, move _24)"] ∧
    blockMatches f 12 "Switch" [13, 14] ["copy status; _25 = move _26 != const 0i32; if move _25"] ∧
    blockMatches f 13 "Goto" [24] ["_0 = copy status"] := by
  decide +kernel

-- With a saved identity and no checked callback, even SM-only Stop takes this edge.
theorem profiler_identity_before_unchecked_stop {trace}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 6 true) trace 16) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::collector_status" :=
  Flow.precedes _ _ _ [7, 11] (by decide +kernel) path

theorem profiler_busy_or_lost_no_hardware_stop {trace k}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 12 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [13, 24, 35] (by decide +kernel) path (by decide +kernel)

theorem profiler_generation_bound_sm_stop_no_query {trace k}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 9 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::collector_status" :=
  excludes_walk [15, 16, 17, 18, 19, 24, 33, 34, 35, 36] (by decide +kernel) path (by decide +kernel)

theorem profiler_generation_bound_disable_no_query {trace k}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 8 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::collector_status" :=
  excludes_walk [16, 17, 18, 19, 24, 33, 34, 35, 36] (by decide +kernel) path (by decide +kernel)

theorem profiler_worker_stop_status :
    let f := cupti_profiler_stop_worker
    blockMatches f 16 "rupti_cupti::profiler::stop_stream" [17, 36]
      ["_31 = copy (*ctrl).peak_gen; rc = stop_stream", "(move _28, move _30, move _31)"] ∧
    blockMatches f 17 "Switch" [18, 19] ["copy rc; _32 = move _33 != const 0i32; if move _32"] ∧
    blockMatches f 18 "Goto" [24] ["_0 = copy rc"] ∧
    blockMatches f 33 "Goto" [34] ["(*ctrl).stopped = const true",
      "copy (*ctrl).dma_stream; (*ctrl).dma_more = move _46", "(*ctrl).running = const false"] ∧
    blockMatches f 34 "Goto" [35] ["_0 = const 0i32"] := by
  decide +kernel

theorem profiler_dma_stop_check_before_idle {trace}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 3 true) trace 33) :
    ∃ b ∈ trace, chipCall "Switch" "copy rc; _32 = move _33 != const 0i32" b = true :=
  Flow.precedesBy _ _ _ (List.range' 4 14 ++ [24, 35, 36]) (by decide +kernel) path

private def returnsStatusUnchanged (b : Block) : Bool :=
  (b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b &&
    (!containsOperand "_0 =" b || containsOperand "_0 = copy rc" b)

theorem profiler_failed_dma_stop_keeps_running {trace k}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 17 true) trace k) :
    ∀ b ∈ trace, returnsStatusUnchanged b = true :=
  regionAll_walk [18, 24, 35] (by decide +kernel) path (by decide +kernel)

theorem counter_disarm_strict_status :
    let f := counter_ops_disarm_stream_units_ops
    blockMatches f 0 "Switch" [1, 2] ["copy count; _5 = move _6 == const 0usize"] ∧
    blockMatches f 1 "Goto" [6] ["_0 = const 0i32"] ∧
    blockMatches f 2 "rupti::rm_proto::empty" [3, 7] ["empty(const 0u32)"] ∧
    blockMatches f 3 "rupti::counter_ops::append_disarm_writes" [4, 7] ["&mut batch", "&(*armed)", "copy count"] ∧
    blockMatches f 4 "rupti::counter_ops::exec_batch_ops" [5, 7]
      ["&mut batch", "_0 = exec_batch_ops", "move _15, const true)"] := by
  decide +kernel

theorem counter_stop_retries_retained_part1 :
    let f := counter_ops_client_stop_periodic_ops
    blockMatches f 0 "Switch" [2, 1] ["copy (*client).stream.streaming; if move _3"] ∧
    blockMatches f 1 "Switch" [2, 9] ["copy (*client).stream.trigger_dirty; if move _4"] ∧
    blockMatches f 9 "Switch" [10, 11] ["copy (*client).armed_count; _5 = move _6 == const 0usize"] ∧
    blockMatches f 10 "Goto" [17] ["_0 = const 0i32"] := by
  decide +kernel

theorem counter_stop_retries_retained_part2 :
    let f := counter_ops_client_stop_periodic_ops
    blockMatches f 11 "rupti::counter_ops::client_profiler" [12, 19] ["copy (*client).root"] ∧
    blockMatches f 12 "rupti::counter_ops::disarm_stream_units_ops" [13, 19]
      ["&(*client).armed_bases", "copy (*client).armed_count", "drc = disarm_stream_units_ops"] ∧
    blockMatches f 13 "Switch" [14, 15] ["copy drc; _14 = move _15 == const 0i32"] ∧
    blockMatches f 14 "Goto" [16] ["(*client).armed_count = const 0usize"] ∧
    blockMatches f 16 "Goto" [17] ["_0 = copy drc"] := by
  decide +kernel

theorem counter_stop_retained_failure_preserves_client {trace k}
    (path : Walk counter_ops_client_stop_periodic_ops
      (branchTarget counter_ops_client_stop_periodic_ops 13 false) trace k) :
    ∀ b ∈ trace, (!containsOperand "(*client)" b) = true :=
  regionAll_walk [15, 16, 17, 18] (by decide +kernel) path (by decide +kernel)

theorem counter_stop_dirty_uses_periodic_shutdown_part1 :
    let f := counter_ops_client_stop_periodic_ops
    branchTarget f 1 true = branchTarget f 0 true ∧
    blockMatches f 2 "Switch" [3, 8] ["@discriminant((*client).programmed)", "1isize: bb3"] ∧
    blockMatches f 3 "rupti::counter_ops::client_profiler" [4, 19] ["copy (*client).root"] ∧
    blockMatches f 4 "rupti::counter_ops::disarm_periodic_ops" [5, 19]
      ["copy v", "&(*client).armed_bases", "copy (*client).armed_count", "rc = disarm_periodic_ops"] := by
  decide +kernel

theorem counter_stop_dirty_uses_periodic_shutdown_part2 :
    let f := counter_ops_client_stop_periodic_ops
    blockMatches f 5 "Switch" [6, 7] ["copy rc; _26 = move _27 != const 0i32"] ∧
    blockMatches f 6 "Goto" [18] ["_0 = copy rc"] ∧
    blockMatches f 7 "Goto" [18] ["(*client).armed_count = const 0usize",
      "(*client).stream.streaming = const false", "(*client).stream.trigger_dirty = const false"] ∧
    blockMatches f 8 "Goto" [18] ["_0 = const -95i32"] := by
  decide +kernel

theorem counter_stop_dirty_failure_preserves_client {trace k}
    (path : Walk counter_ops_client_stop_periodic_ops
      (branchTarget counter_ops_client_stop_periodic_ops 5 true) trace k) :
    ∀ b ∈ trace, (!containsOperand "(*client)" b) = true :=
  regionAll_walk [6, 18] (by decide +kernel) path (by decide +kernel)

theorem counter_start_prepared_before_activation :
    Requires counter_ops_start_attempt_ops 39 "rupti::counter_ops::activate_periodic_stream_ops"
      "rupti::counter_ops::prepare_periodic_setup_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 55, 56, 57, 58, 59, 60, 61] (by decide +kernel) (by decide +kernel)

theorem counter_start_setup_result :
    let f := counter_ops_start_attempt_ops
    blockMatches f 38 "Switch" [39, 41] ["setup_rc = copy _62._0", "count = copy _62._1", "idx = copy _62._2", "copy setup_rc; _83 = move _84 == const 0i32"] ∧
    blockMatches f 39 "rupti::counter_ops::activate_periodic_stream_ops" [40, 61] ["copy idx", "&armed", "copy count", "_82 = activate_periodic_stream_ops"] ∧
    blockMatches f 41 "Goto" [42] ["copy setup_rc", "copy count", "_82 = (move _93, move _94, const false, const false, const 0u64)"] ∧
    blockMatches f 42 "Switch" [43, 44] ["start_ts = copy _82._4"] := by
  decide +kernel

theorem counter_activation_discard_before_clock :
    Requires counter_ops_activate_periodic_stream_ops 8 "Trait::rm_sample_gpu"
      "rupti::counter_ops::discard_stream_backlog_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 48] (by decide +kernel) (by decide +kernel)

theorem counter_activation_clock_before_trigger :
    Requires counter_ops_activate_periodic_stream_ops 36 "rupti::counter_ops::exec_batch_ops"
      "Trait::rm_sample_gpu" :=
  requires_of_cut _ _ _ _ (List.range 9 ++ [45, 47, 48]) (by decide +kernel) (by decide +kernel)

theorem counter_activation_guards :
    let f := counter_ops_activate_periodic_stream_ops
    blockMatches f 1 "rupti::counter_ops::discard_stream_backlog_ops" [2, 48] ["brc = discard_stream_backlog_ops"] ∧
    blockMatches f 2 "Switch" [3, 8] ["copy brc; _13 = move _14 != const 0i32"] ∧
    blockMatches f 8 "Trait::rm_sample_gpu" [9, 48] ["copy (*client).root.fd", "copy (*client).root.client", "read SUB"] ∧
    blockMatches f 9 "Switch" [10, 15] ["trc = copy _26._0", "start_ts = copy _26._1", "copy trc; _30 = move _31 != const 0i32"] := by
  decide +kernel

theorem counter_activation_discard_rollback :
    let f := counter_ops_activate_periodic_stream_ops
    blockMatches f 3 "rupti::counter_ops::disarm_stream_units_ops" [4, 48] ["&(*armed)", "copy armed_count"] ∧
    blockMatches f 4 "Switch" [5, 6] ["copy brc", "copy drc_15; _22 = move _23 == const 0i32"] ∧
    blockMatches f 5 "Goto" [7] ["_21 = const 0usize"] ∧
    blockMatches f 6 "Goto" [7] ["_21 = copy armed_count"] ∧
    blockMatches f 7 "Goto" [45] ["_0 = (move _20, move _21, const false, const false, const 0u64)"] := by
  decide +kernel

theorem counter_activation_sample_rollback :
    let f := counter_ops_activate_periodic_stream_ops
    blockMatches f 10 "rupti::counter_ops::disarm_stream_units_ops" [11, 48] ["&(*armed)", "copy armed_count"] ∧
    blockMatches f 11 "Switch" [12, 13] ["copy trc", "copy drc_32; _39 = move _40 == const 0i32"] ∧
    blockMatches f 12 "Goto" [14] ["_38 = const 0usize"] ∧
    blockMatches f 13 "Goto" [14] ["_38 = copy armed_count"] ∧
    blockMatches f 14 "Goto" [44] ["_0 = (move _37, move _38, const false, const false, const 0u64)"] := by
  decide +kernel

theorem counter_activation_failure_skips_trigger {pc trace k}
    (guard : pc = 2 ∨ pc = 9)
    (path : Walk counter_ops_activate_periodic_stream_ops
      (branchTarget counter_ops_activate_periodic_stream_ops pc true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::exec_batch_ops" := by
  rcases guard with rfl | rfl <;>
    exact excludes_walk [3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 44, 45, 47, 48]
      (by decide +kernel) path (by decide +kernel)

theorem counter_discard_errors_and_put_equality :
    let f := counter_ops_discard_stream_backlog_ops
    blockMatches f 7 "Goto" [33] ["stream.backlog_dirty = const true; _0 = copy urc"] ∧
    blockMatches f 21 "Goto" [31] ["stream.backlog_dirty = const true; _0 = copy crc"] ∧
    blockMatches f 28 "Switch" [29, 35] ["_53 = copy check.put", "_54 = copy cur.put; _52 = move _53 != move _54"] ∧
    blockMatches f 29 "Goto" [30] [] := by
  decide +kernel

theorem counter_discard_preserves_peak :
    counter_ops_discard_stream_backlog_ops.code.any (containsOperand "lts_clk_khz =") = false := by
  decide +kernel

theorem counter_discard_never_clears_backlog :
    counter_ops_discard_stream_backlog_ops.code.any (containsOperand "backlog_dirty = const false") = false := by
  decide +kernel

theorem counter_discard_preserves_window :
    ["cur_words =", "cur_sm0_parts =", "has_pending =", "cur_ts =", "prev_ts =", "min_ts ="].all
      (fun field => !counter_ops_discard_stream_backlog_ops.code.any (containsOperand field)) = true := by
  decide +kernel

theorem counter_discard_preserves_loss :
    ["overflow_pending =", "overflow_seen =", "overflow_remnant ="].all
      (fun field => !counter_ops_discard_stream_backlog_ops.code.any (containsOperand field)) = true := by
  decide +kernel

theorem counter_start_preserves_backlog_before_activation :
    (counter_ops_start_attempt_ops.code.take 32).any
      (containsOperand "backlog_dirty = const false") = false := by
  decide +kernel

theorem counter_start_preserves_backlog_during_setup :
    ((counter_ops_start_attempt_ops.code.drop 32).take 10).any
      (containsOperand "backlog_dirty = const false") = false := by
  decide +kernel

theorem counter_start_preserves_backlog_on_error :
    let code := counter_ops_start_attempt_ops.code
    ((code.drop 42).take 8 ++ code.drop 51).any
      (containsOperand "backlog_dirty = const false") = false := by
  decide +kernel

theorem counter_start_only_success_clears_backlog :
    let f := counter_ops_start_attempt_ops
    blockMatches f 49 "Switch" [50, 53] ["copy rc; _101 = move _102 == const 0i32"] ∧
    blockMatches f 50 "Switch" [51, 52] ["stream.backlog_dirty = const false", "stream.has_pending = const false", "stream.prev_ts = const 0u64", "stream.cur_ts = const 0u64", "stream.cur_words = [const 0u32; 20usize]", "stream.cur_sm0_parts = const 0u32"] := by
  decide +kernel

theorem counter_drain_error_overflow_latches :
    blockMatches counter_ops_drain_client_ops 15 "Switch" [16, 17] ["copy cur.overflow; _28 = move _29 != const 0u8"] ∧
    blockMatches counter_ops_drain_client_ops 16 "Goto" [18] ["stream.overflow_pending = const true"] ∧
    blockMatches counter_ops_confirm_stopped_ops 4 "Switch" [5, 6] ["copy check.overflow; _15 = move _16 != const 0u8"] ∧
    blockMatches counter_ops_confirm_stopped_ops 5 "Goto" [7] ["stream.overflow_pending = const true"] := by
  decide +kernel

theorem counter_drain_ack_overflow_latches :
    let f := counter_ops_drain_decode_ack_ops
    blockMatches f 17 "Switch" [18, 19] ["copy ack.overflow; _66 = move _67 != const 0u8"] ∧
    blockMatches f 18 "Goto" [20] ["stream.overflow_pending = const true"] ∧
    blockMatches f 24 "Switch" [25, 26] ["copy ack.overflow; _77 = move _78 != const 0u8"] ∧
    blockMatches f 25 "Goto" [27] ["stream.overflow_pending = const true"] := by
  decide +kernel

theorem counter_drain_pending_guard :
    let f := counter_ops_drain_batches_ops
    blockMatches f 11 "Switch" [12, 18] ["copy (*client).stream.overflow_pending; if move _32"] ∧
    blockMatches f 12 "Switch" [14, 13] ["copy streaming; if move _33"] ∧
    blockMatches f 13 "Goto" [14] ["stream.tail_pending = const true"] := by
  decide +kernel

theorem counter_drain_pending_prefix :
    let f := counter_ops_drain_batches_ops
    blockMatches f 14 "Switch" [15, 16] ["copy committed_emitted; _35 = move _36 > const 0usize"] ∧
    blockMatches f 15 "Goto" [17] ["_34 = const 0i32"] ∧
    blockMatches f 16 "Goto" [17] ["_34 = const -11i32"] ∧
    blockMatches f 17 "Goto" [35] ["copy committed_emitted; _0 = (move _34, move _37)"] := by
  decide +kernel

theorem counter_ack_overflow_no_confirm_or_flush {trace k}
    (path : Walk counter_ops_drain_batches_ops (branchTarget counter_ops_drain_batches_ops 11 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti::counter_ops::confirm_stopped_ops" &&
      b.event != "rupti::counter_ops::flush_stopped_tail_ops") = true :=
  regionAll_walk [12, 13, 14, 15, 16, 17, 35, 41] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_packet_guards :
    let f := counter_ops_drain_span_ops
    blockMatches f 7 "Switch" [8, 25] ["copy rec.kind; _26 = move _27 == const 1u8"] ∧
    blockMatches f 8 "Switch" [9, 11] ["copy rec.timestamp_ns", "copy (*acc).min_ts; _28 = move _29 < move _30"] ∧
    blockMatches f 11 "Switch" [12, 20] ["copy (*acc).has_pending"] ∧
    blockMatches f 25 "Switch" [26, 45] ["copy rec.kind; _58 = move _59 == const 2u8"] ∧
    blockMatches f 26 "Switch" [27, 40] ["copy (*acc).has_pending"] ∧
    blockMatches f 27 "rupti::pma::pma_record_apply" [28, 51] ["&mut (*acc).cur_words"] := by
  decide +kernel

theorem counter_drain_late_trigger :
    let f := counter_ops_drain_span_ops
    blockMatches f 20 "Assert" [21, 51] ["_52 = const 4usize", "copy _52 < const 20usize"] ∧
    blockMatches f 21 "core::num::saturating_add" [22, 51]
      ["cur_words[copy _52] = const 0u32", "cur_sm0_parts = const 0u32",
       "_54 = copy (*acc).cur_ts; (*acc).prev_ts = move _54",
       "_55 = copy rec.timestamp_ns; (*acc).cur_ts = move _55", "has_pending = const true"] := by
  decide +kernel

theorem counter_drain_delayed_counter :
    let f := counter_ops_drain_span_ops
    blockMatches f 40 "Switch" [41, 42] ["copy (*acc).cur_ts; _80 = move _81 != const 0u64"] ∧
    blockMatches f 41 "Goto" [43] ["(*acc).overflow_pending = const true; full = const true"] ∧
    blockMatches f 42 "Goto" [43] [] ∧
    blockMatches f 43 "Goto" [44] [] ∧
    blockMatches f 44 "Goto" [46] [] := by
  decide +kernel

theorem counter_drain_delayed_counter_stops :
    let f := counter_ops_drain_span_ops
    blockMatches f 46 "core::num::saturating_add" [47, 51]
      ["copy off", "saturating_add(move _83, const 32u64)"] ∧
    blockMatches f 47 "Goto" [48] ["off = move _82"] ∧
    blockMatches f 48 "Goto" [1] [] ∧
    blockMatches f 1 "Switch" [50, 2] ["copy full; if move _12"] ∧
    blockMatches f 50 "Return" [] ["_0 = copy off"] := by
  decide +kernel

theorem counter_start_clock_constant :
    blockMatches counters_gpu_sample_clock 0 "Return" [] ["_0 = const 1u64"] := by
  decide +kernel

theorem counter_start_busy_guard :
    let f := counter_ops_start_attempt_ops
    blockMatches f 13 "Switch" [14, 15] ["~(move _27)", "move _25 & move _26", "!= const 0u32; if move _23"] ∧
    blockMatches f 15 "Switch" [17, 16] ["copy (*client).stream.streaming; if move _29"] ∧
    blockMatches f 16 "Switch" [17, 18] ["copy (*client).stream.tail_pending; if move _30"] ∧
    blockMatches f 17 "Goto" [36] ["_0 = const -16i32"] ∧
    blockMatches f 18 "rupti::counter_ops::client_profiler" [19, 61] ["copy (*client).root"] := by
  decide +kernel

theorem counter_start_busy_no_writes {trace k}
    (path : Walk counter_ops_start_attempt_ops
      (branchTarget counter_ops_start_attempt_ops 15 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [17, 36, 56, 58, 60] (by decide +kernel) path (by decide +kernel)

theorem counter_start_tail_pending_no_writes {trace k}
    (path : Walk counter_ops_start_attempt_ops
      (branchTarget counter_ops_start_attempt_ops 16 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [17, 36, 56, 58, 60] (by decide +kernel) path (by decide +kernel)

theorem counter_start_retained_guard_part1 :
    let f := counter_ops_start_attempt_ops
    blockMatches f 19 "Switch" [20, 24] ["copy (*client).stream.trigger_dirty; if move _33"] ∧
    blockMatches f 20 "rupti::counter_ops::disarm_periodic_ops" [21, 61] ["copy v", "&(*client).armed_bases", "copy (*client).armed_count", "drc_34 = disarm_periodic_ops"] ∧
    blockMatches f 21 "Switch" [22, 23] ["copy drc_34; _41 = move _42 != const 0i32"] ∧
    blockMatches f 22 "Goto" [28] ["_0 = copy drc_34"] ∧
    blockMatches f 23 "Goto" [32] ["(*client).armed_count = const 0usize", "stream.trigger_dirty = const false"] := by
  decide +kernel

theorem counter_start_retained_guard_part2 :
    let f := counter_ops_start_attempt_ops
    blockMatches f 24 "Switch" [25, 30] ["copy (*client).armed_count; _43 = move _44 > const 0usize"] ∧
    blockMatches f 25 "rupti::counter_ops::disarm_stream_units_ops" [26, 61] ["&(*client).armed_bases", "copy (*client).armed_count", "drc_45 = disarm_stream_units_ops"] ∧
    blockMatches f 26 "Switch" [27, 29] ["copy drc_45; _51 = move _52 != const 0i32"] ∧
    blockMatches f 27 "Goto" [28] ["_0 = copy drc_45"] ∧
    blockMatches f 29 "Goto" [31] ["(*client).armed_count = const 0usize"] ∧
    blockMatches f 37 "rupti::counter_ops::prepare_periodic_setup_ops" [38, 61] ["&mut armed"] := by
  decide +kernel

theorem counter_start_dirty_disarm_before_setup {trace}
    (path : Walk counter_ops_start_attempt_ops
      (branchTarget counter_ops_start_attempt_ops 19 true) trace 37) :
    ∃ b ∈ trace, b.event = "rupti::counter_ops::disarm_periodic_ops" :=
  Flow.precedes _ _ _ [20] (by decide +kernel) path

theorem counter_start_retained_disarm_before_setup {trace}
    (path : Walk counter_ops_start_attempt_ops
      (branchTarget counter_ops_start_attempt_ops 24 true) trace 37) :
    ∃ b ∈ trace, b.event = "rupti::counter_ops::disarm_stream_units_ops" :=
  Flow.precedes _ _ _ [25] (by decide +kernel) path

theorem counter_start_dirty_failure_no_setup {trace k}
    (path : Walk counter_ops_start_attempt_ops
      (branchTarget counter_ops_start_attempt_ops 21 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [22, 28, 35, 36, 56, 58, 60] (by decide +kernel) path (by decide +kernel)

theorem counter_start_retry_failure_no_setup {trace k}
    (path : Walk counter_ops_start_attempt_ops
      (branchTarget counter_ops_start_attempt_ops 26 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [27, 28, 35, 36, 56, 58, 60] (by decide +kernel) path (by decide +kernel)

theorem counter_start_backlog_guard :
    let f := counter_ops_start_attempt_ops
    blockMatches f 30 "Goto" [31] [] ∧
    blockMatches f 31 "Goto" [32] [] ∧
    blockMatches f 32 "rupti::counter_ops::discard_stream_backlog_ops" [33, 61] ["&two-phase-mut (*client)", "brc = discard_stream_backlog_ops"] ∧
    blockMatches f 33 "Switch" [34, 37] ["copy brc; _56 = move _57 != const 0i32"] ∧
    blockMatches f 34 "Goto" [35] ["_0 = copy brc"] ∧
    (f.code[50]?).map (containsOperand "stream.get") = some false := by
  decide +kernel

theorem counter_start_discard_before_setup :
    Requires counter_ops_start_attempt_ops 37 "rupti::counter_ops::prepare_periodic_setup_ops"
      "rupti::counter_ops::discard_stream_backlog_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 55, 56, 57, 58, 59, 60, 61] (by decide +kernel) (by decide +kernel)

theorem counter_start_discard_failure_skips_setup {trace k}
    (path : Walk counter_ops_start_attempt_ops (branchTarget counter_ops_start_attempt_ops 33 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [34, 35, 36, 56, 58, 60] (by decide +kernel) path (by decide +kernel)

theorem counter_start_records_retained_before_status_part1 :
    let f := counter_ops_start_attempt_ops
    blockMatches f 42 "Switch" [43, 44] ["rc = copy _82._0", "armed_count = copy _82._1", "trigger_dirty = copy _82._2", "backlog_dirty = copy _82._3", "copy armed_count; _95 = move _96 > const 0usize"] ∧
    blockMatches f 43 "Goto" [45] ["_97 = copy armed; (*client).armed_bases = move _97", "_98 = copy armed_count; (*client).armed_count = move _98"] ∧
    blockMatches f 45 "Switch" [46, 47] ["copy trigger_dirty; if move _99"] ∧
    blockMatches f 46 "Goto" [47] ["(*client).stream.trigger_dirty = const true"] ∧
    blockMatches f 47 "Switch" [48, 49] ["copy backlog_dirty; if move _100"] := by
  decide +kernel

theorem counter_start_records_retained_before_status_part2 :
    let f := counter_ops_start_attempt_ops
    blockMatches f 48 "Goto" [49] ["(*client).stream.backlog_dirty = const true"] ∧
    blockMatches f 49 "Switch" [50, 53] ["copy rc; _101 = move _102 == const 0i32"] ∧
    blockMatches f 50 "Switch" [51, 52] ["_104 = copy gen_checked; if move _104", "copy start_ts; (*client).stream.min_ts = move _103", "stream.lts_clk_khz = const 0u32", "stream.trigger_dirty = const false", "stream.backlog_dirty = const false", "stream.overflow_pending = const false", "stream.overflow_remnant = const false"] ∧
    blockMatches f 51 "Goto" [52] ["(*client).stream.gen_owned = const true"] ∧
    blockMatches f 52 "Goto" [54] ["(*client).stream.streaming = const true", "(*client).stream.tail_pending = const true", "(*client).stream.overflow_seen = const false"] ∧
    blockMatches f 53 "Goto" [54] [] := by
  decide +kernel

theorem counter_start_returns_setup_status :
    blockMatches counter_ops_start_attempt_ops 54 "Goto" [60] ["_0 = copy rc"] := by
  decide +kernel

theorem counter_mux_strict :
    let f := counter_ops_write_mux
    blockMatches f 0 "rupti::rm_proto::empty" [1, 5] ["copy op._0", "copy op._1", "copy op._2"] ∧
    blockMatches f 1 "rupti::counter_ops::push_write_ops" [2, 5] ["copy mask"] ∧
    blockMatches f 2 "rupti::counter_ops::profile_for" [3, 5] ["copy off"] ∧
    blockMatches f 3 "rupti::counter_ops::exec_stream_batch_ops" [4, 5] ["exec_stream_batch_ops"] := by
  decide +kernel

theorem counter_mux_first_read :
    let f := counter_ops_program_mux
    blockMatches f 0 "Assert" [1, 16] ["copy (*journal).dirty", "copy i"] ∧
    blockMatches f 1 "Switch" [2, 12] ["const 1u32 wrap.<< move _11", "move _9 & move _10", "== const 0u32"] ∧
    blockMatches f 2 "rupti::rm_proto::empty" [3, 16] ["empty(const 0u32)"] ∧
    blockMatches f 3 "Assert" [4, 16] ["batch.count = const 1u32"] ∧
    blockMatches f 4 "Assert" [5, 16] [".op = const 0u8", "_16 = copy op._0"] ∧
    blockMatches f 5 "Assert" [6, 16] [".offset = move _16"] ∧
    blockMatches f 6 "rupti::counter_ops::exec_stream_batch_ops" [7, 16] [".mask = read core::num::{u32}::MAX", "&mut batch"] := by
  decide +kernel

theorem counter_mux_save_before_write :
    let f := counter_ops_program_mux
    blockMatches f 7 "Switch" [8, 9] ["copy rc", "!= const 0i32"] ∧
    blockMatches f 8 "Goto" [15] ["copy rc", "copy ioctl", "const false"] ∧
    blockMatches f 10 "Assert" [11, 16] ["_34 = copy batch.ops[copy _35].value", "copy i"] ∧
    blockMatches f 11 "Goto" [13] ["(*journal).saved[copy _37] = move _34"] ∧
    blockMatches f 12 "Goto" [13] [] ∧
    blockMatches f 13 "rupti::counter_ops::write_mux" [14, 16] ["copy op", "write_mux"] := by
  decide +kernel

theorem counter_mux_failed_read_no_write {trace k}
    (path : Walk counter_ops_program_mux (branchTarget counter_ops_program_mux 7 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [8, 15] (by decide +kernel) path (by decide +kernel)

theorem counter_mux_route :
    let f := counter_ops_program_stream_muxes_ops
    blockMatches f 0 "rupti::pma::stream_routes" [1, 29] ["copy (*journal).available"] ∧
    blockMatches f 2 "Switch" [3, 28] ["< const 16u32"] ∧
    blockMatches f 3 "rupti::counter_ops::mux_slots" [4, 29] ["copy i"] ∧
    blockMatches f 4 "Switch" [5, 23] ["copy routes", "copy slots", "!= const 0u32"] ∧
    blockMatches f 5 "rupti::counter_ops::mux_op" [6, 29] ["copy topo", "copy i"] ∧
    blockMatches f 7 "rupti::counter_ops::program_mux" [8, 29] ["copy op"] := by
  decide +kernel

theorem counter_mux_journal :
    let f := counter_ops_program_stream_muxes_ops
    blockMatches f 8 "Switch" [9, 10] ["rc = copy", "uncertain = copy", "== const 0i32"] ∧
    blockMatches f 10 "Switch" [11, 13] ["copy uncertain"] ∧
    blockMatches f 12 "Goto" [13] ["const 1u32 wrap.<<", "(*journal).dirty = copy (*journal).dirty |"] ∧
    blockMatches f 13 "Switch" [14, 16] ["!= const 0i32"] ∧
    blockMatches f 14 "rupti::counter_ops::record_stream_error" [15, 29] ["copy slots", "routes = copy routes &", "record_stream_error"] := by
  decide +kernel

theorem counter_mux_reverse :
    let f := counter_ops_clear_muxes_ops
    blockMatches f 0 "Goto" [1] ["i = const 16u32"] ∧
    blockMatches f 2 "core::intrinsics::sub_with_overflow" [3, 25] ["const 1u32"] ∧
    blockMatches f 5 "Switch" [6, 22] ["(*journal).dirty", "!= const 0u32"] ∧
    blockMatches f 6 "rupti::counter_ops::mux_slots" [7, 24] ["copy keep"] ∧
    blockMatches f 11 "rupti::counter_ops::write_mux" [12, 24] ["copy (*journal).saved", "copy mask", "_39 = move _40 & move _44", "write_mux"] ∧
    blockMatches f 14 "Switch" [15, 16] ["copy rc", "== const 0i32"] ∧
    blockMatches f 15 "Goto" [20] ["copy bit", "(*journal).dirty = copy (*journal).dirty &"] ∧
    blockMatches f 17 "Goto" [19] ["copy rc", "first = move"] := by
  decide +kernel

theorem counter_periodic_muxes_before_units :
    Requires counter_ops_prepare_periodic_setup_ops 39 "rupti::counter_ops::program_stream_units_ops"
      "rupti::counter_ops::program_stream_muxes_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 65, 66, 68, 69, 70, 71, 72, 73] (by decide +kernel) (by decide +kernel)

theorem counter_unit_mux_guard_part1 :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 38 "rupti::counter_ops::program_stream_muxes_ops" [39, 73] ["seq = const 0u32", "&mut slot_errors", "&mut seq", "mux_units = program_stream_muxes_ops"] ∧
    blockMatches f 39 "rupti::counter_ops::program_stream_units_ops" [40, 73] ["_94 = copy mux_units", "&mut slot_errors", "&mut seq", "move _93, move _94, move _95, move _96, move _98)"] := by
  decide +kernel

theorem counter_unit_mux_guard_part2 :
    let u := counter_ops_program_stream_units_ops
    blockMatches u 2 "Assert" [3, 59] ["_18 = copy mux_units", "_20 = copy slot"] ∧
    blockMatches u 3 "Switch" [4, 8]
      ["_19 = const 1u32 wrap.<< move _20", "_17 = move _18 & move _19", "_16 = move _17 == const 0u32"] ∧
    blockMatches u 4 "core::intrinsics::add_with_overflow" [5, 7] ["(copy slot, const 1u32)"] ∧
    blockMatches u 5 "Assert" [6, 59] ["move _22._1 == false"] ∧
    blockMatches u 6 "Goto" [1] ["slot = move _22._0"] := by
  decide +kernel

theorem counter_stop_strict_batch_part1 :
    let f := counter_ops_disarm_periodic_ops
    blockMatches f 0 "rupti::rm_proto::empty" [1, 17] ["batch = rupti::rm_proto::{Batch}::empty(const 0u32)"] ∧
    blockMatches f 1 "Goto" [2] ["i = const 0u32"] ∧
    blockMatches f 2 "Switch" [3, 11] ["copy i; _8 = move _9 < const 2u32"] ∧
    blockMatches f 3 "rupti::pma::pm_periodic_stop_write" [4, 17] ["copy v", "copy i"] ∧
    blockMatches f 4 "Switch" [5, 7] ["1isize: bb5"] ∧
    blockMatches f 5 "rupti::counter_ops::push_write_ops" [6, 17] ["&mut batch", "copy offset", "copy value", "copy mask"] := by
  decide +kernel

theorem counter_stop_strict_batch_part2 :
    let f := counter_ops_disarm_periodic_ops
    blockMatches f 7 "core::intrinsics::add_with_overflow" [8, 10] ["copy i, const 1u32"] ∧
    blockMatches f 9 "Goto" [2] ["i = move _23._0"] ∧
    blockMatches f 11 "Switch" [12, 13] ["copy batch.count; _24 = move _25 == const 0u32"] ∧
    blockMatches f 12 "Goto" [16] ["_0 = const -95i32"] ∧
    blockMatches f 13 "rupti::counter_ops::append_disarm_writes" [14, 17] ["&mut batch", "&(*armed)", "copy count"] ∧
    blockMatches f 14 "rupti::counter_ops::exec_batch_ops" [15, 17] ["&mut batch", "_0 = exec_batch_ops", "move _33, const true)"] := by
  decide +kernel

theorem counter_stop_disarm_before_exec :
    Requires counter_ops_disarm_periodic_ops 14 "rupti::counter_ops::exec_batch_ops" "rupti::counter_ops::append_disarm_writes" :=
  requires_of_cut _ _ _ _ (List.range 14 ++ [16, 17]) (by decide +kernel) (by decide +kernel)

theorem counter_physical_tpc_and_variant :
    let f := counter_ops_program_stream_units_ops
    blockMatches f 12 "Switch" [13, 14] ["physical = copy", "_0._1", "local = copy", "_0._2", "6isize: bb13, 8isize: bb13, 9isize: bb13, 10isize: bb13"] ∧
    blockMatches f 13 "Goto" [15] ["_40 = copy physical"] ∧
    blockMatches f 14 "Goto" [15] ["_40 = copy local"] ∧
    blockMatches f 15 "Goto" [17] ["tpc = move _40"] ∧
    blockMatches f 19 "rupti::pma::pmm_stream_unit" [20, 59] ["copy v", "copy gpc", "copy tpc"] ∧
    blockMatches f 24 "rupti::pma::pmm_metric_program_write_for" [25, 59] ["copy v", "copy profile", "copy tag"] := by
  decide +kernel

theorem counter_unit_strict_batch :
    let f := counter_ops_program_stream_units_ops
    (f.code[21]?).map (chipCall "rupti::rm_proto::empty" "batch = rupti::rm_proto::{Batch}::empty(const 0u32)") = some true ∧
    (f.code[31]?).map (chipCall "rupti::counter_ops::exec_stream_batch_ops" "move _80) -> bb32") = some true ∧
    blockMatches f 32 "Switch" [33, 44] ["rc = copy _75._0", "ioctl = copy _75._1", "maybe_committed = copy _75._2", "copy rc; _82 = move _83 != const 0i32"] ∧
    blockMatches f 34 "rupti::counter_ops::record_stream_error" [35, 59] ["_86 = const 1u32 wrap.<< move _87", "copy rc", "copy ioctl", "&two-phase-mut (*seq)"] ∧
    (f.code[44]?).map (chipCall "Switch" "copy armed_count; _99 = move _100 < const 13usize; if move _99 -> bb45 else -> bb51") = some true ∧
    (f.code[45]?).map (containsOperand "_101 = copy base; storage_live(_102); _102 = copy armed_count") = some true ∧
    (f.code[46]?).map (containsOperand "(*armed)[copy _102] = move _101") = some true ∧
    blockMatches f 48 "Assert" [49, 59] ["armed_count = move _104._0", "_106 = copy slot"] ∧
    blockMatches f 49 "Goto" [52] ["_105 = const 1u32 wrap.<< move _106", "armed_units = copy armed_units | move _105"] ∧
    blockMatches f 60 "Return" [] ["_109 = copy armed_count", "_110 = copy armed_units", "_0 = (move _109, move _110)"] := by
  decide +kernel

theorem counter_unit_uncertain_cleanup_only_part1 :
    let f := counter_ops_program_stream_units_ops
    blockMatches f 35 "Switch" [36, 43] ["copy maybe_committed; if move _92"] ∧
    blockMatches f 36 "Switch" [37, 42] ["copy armed_count; _93 = move _94 < const 13usize"] ∧
    blockMatches f 37 "Assert" [38, 59] ["_95 = copy base", "_96 = copy armed_count"] ∧
    blockMatches f 38 "core::intrinsics::add_with_overflow" [39, 41] ["(*armed)[copy _96] = move _95", "(copy armed_count, const 1usize)"] := by
  decide +kernel

theorem counter_unit_uncertain_cleanup_only_part2 :
    let f := counter_ops_program_stream_units_ops
    blockMatches f 39 "Assert" [40, 59] ["move _98._1 == false"] ∧
    blockMatches f 40 "Goto" [43] ["armed_count = move _98._0"] ∧
    blockMatches f 42 "Goto" [43] [] ∧
    blockMatches f 43 "Goto" [53] [] := by
  decide +kernel

theorem counter_unit_exec_before_uncertain_record :
    Requires counter_ops_program_stream_units_ops 38 "core::intrinsics::add_with_overflow" "rupti::counter_ops::exec_stream_batch_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 54, 55, 56, 57, 58, 59, 60] (by decide +kernel) (by decide +kernel)

theorem counter_unit_exec_before_record :
    Requires counter_ops_program_stream_units_ops 46 "core::intrinsics::add_with_overflow" "rupti::counter_ops::exec_stream_batch_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 54, 55, 56, 57, 58, 59, 60] (by decide +kernel) (by decide +kernel)

theorem counter_rm_default_page_size :
    let f := counters_rm_alloc_mem
    blockMatches f 2 "Assert" [3, 22] ["_15 = copy attr2"] ∧
    blockMatches f 3 "Assert" [4, 22] ["_14 = move _15 wrap.<< const 32i32", "_18 = const 3usize"] ∧
    blockMatches f 4 "Assert" [5, 22] ["mem[copy _18] = const 704643072u64 | move _14"] := by
  decide +kernel

theorem counter_rm_alloc_mem_pre545_part1 :
    let f := counters_rm_alloc_mem
    blockMatches f 7 "rupti::profiler::alloc_prefix" [8, 22] ["legacy = copy mem", "&mut mem", "rc = alloc_prefix", "[u64; 16usize]", "const 62u32", "const 128u32"] ∧
    blockMatches f 8 "Switch" [9, 12] ["copy rc", "!= const 64i32"] ∧
    blockMatches f 9 "Switch" [10, 11] ["copy rc", "!= const 58i32"] ∧
    blockMatches f 10 "Goto" [20] [] := by
  decide +kernel

theorem counter_rm_alloc_mem_pre545_part2 :
    let f := counters_rm_alloc_mem
    blockMatches f 11 "Goto" [13] [] ∧
    blockMatches f 12 "Goto" [13] [] ∧
    blockMatches f 13 "rupti::counters::legacy_memory_abi" [14, 22] ["_40 = legacy_memory_abi"] ∧
    blockMatches f 14 "Switch" [15, 20] ["if move _40"] ∧
    blockMatches f 15 "rupti::profiler::alloc_prefix" [16, 22] ["&mut legacy", "[u64; 16usize]", "const 62u32", "const 120u32"] ∧
    blockMatches f 16 "Switch" [17, 18] ["== const 0i32"] ∧
    blockMatches f 17 "Goto" [19] ["_0 = const 0i32"] ∧
    blockMatches f 18 "Goto" [19] ["_0 = copy rc"] ∧
    blockMatches f 20 "Goto" [21] ["_0 = copy rc"] := by
  decide +kernel

theorem counter_rm_prefix_requires_old_branch :
    Requires counters_rm_alloc_mem 15 "rupti::profiler::alloc_prefix" "rupti::counters::legacy_memory_abi" :=
  requires_of_cut _ _ _ _ (List.range 14 ++ [20, 21, 22]) (by decide +kernel) (by decide +kernel)

theorem counter_rm_running_driver :
    let f := rm_driver_prefix
    blockMatches f 0 "core::ffi::c_str::as_ptr" [1, 10] ["prefix = [const 0u8; 4usize]"] ∧
    blockMatches f 1 "rupti::rm::syscall" [2, 10] ["driver_prefix::OPENAT", "const 524288usize"] ∧
    blockMatches f 2 "Switch" [3, 8] [">= const 0isize"] ∧
    blockMatches f 5 "rupti::rm::syscall" [6, 10] ["read READ, move _11, move _13, move _17"] ∧
    blockMatches f 6 "rupti::rm::close" [7, 10] ["copy fd"] := by
  decide +kernel

theorem counter_rm_legacy_branch :
    let f := counters_legacy_memory_abi
    blockMatches f 0 "rupti::rm::driver_prefix" [1, 16] ["driver_prefix"] ∧
    blockMatches f 1 "core::num::is_ascii_digit" [2, 16] ["&a"] ∧
    blockMatches f 3 "core::num::is_ascii_digit" [4, 16] ["&b"] ∧
    blockMatches f 5 "core::num::is_ascii_digit" [6, 16] ["&c"] ∧
    blockMatches f 7 "Switch" [8, 10] ["copy dot", "== const 46u8"] ∧
    blockMatches f 8 "core::array::lt" [9, 16] ["[const 53u8, const 52u8, const 53u8]"] ∧
    blockMatches f 14 "Goto" [15] ["_0 = const false"] := by
  decide +kernel

theorem counter_rm_alloc_prefix_bound :
    let f := profiler_alloc_prefix
    blockMatches f 0 "core::mem::size_of" [1, 6] ["copy len", "size_of<T>"] ∧
    blockMatches f 1 "Switch" [2, 3] ["move _6 > move _8"] ∧
    blockMatches f 2 "Goto" [5] ["_0 = const -22i32"] ∧
    blockMatches f 3 "rupti::profiler::io" [4, 6] ["copy len"] := by
  decide +kernel

theorem counter_rm_alloc_storage (wire : Nat) (h : wire = 128 ∨ wire = 120) :
    wire ≤ 16 * 8 ∧ 128 ≤ 16 * 8 := by omega

theorem counter_start_supported_first :
    let f := counter_ops_stream_start_slot_ops
    blockMatches f 4 "Switch" [7, 5] ["copy (*client_13).closing"] ∧
    blockMatches f 7 "Goto" [18] ["_0 = const -16i32"] ∧
    blockMatches f 9 "rupti::pma::topology_counter_mask" [10, 36] ["copy required", "mux.available", "topology_counter_mask"] ∧
    blockMatches f 10 "Switch" [11, 12] ["!= const 0u32"] ∧
    blockMatches f 11 "Goto" [18] ["_0 = const -95i32"] ∧
    blockMatches f 13 "Switch" [14, 20] ["mux.dirty"] ∧
    blockMatches f 15 "rupti::counter_ops::stream_stop_slot_ops" [16, 36] ["stream_stop_slot_ops"] := by
  decide +kernel

theorem counter_periodic_chip_guards :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 0 "rupti::pma::pmm_supported_counter_mask" [1, 73] ["copy v", "supported = pmm_supported_counter_mask"] ∧
    blockMatches f 3 "rupti::pma::stream_topology_valid" [4, 73] ["copy gpcs", "copy max_tpc"] ∧
    blockMatches f 4 "Switch" [5, 69] [] ∧
    blockMatches f 56 "rupti::counter_ops::clear_muxes_ops" [57, 73] ["copy routed"] ∧
    blockMatches f 57 "Switch" [58, 67] ["copy clear", "!= const 0i32"] ∧
    blockMatches f 58 "rupti::counter_ops::disarm_stream_units_ops" [59, 73] ["copy armed_count"] := by
  decide +kernel

theorem counter_periodic_trigger_guard :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 1 "Switch" [2, 3] ["copy required_mask", "copy supported", "~(move _15)", "move _13 & move _14", "!= const 0u32"] ∧
    blockMatches f 2 "Goto" [71] ["_0 = (const -95i32, const 0usize, const 0u32)"] ∧
    blockMatches f 39 "rupti::counter_ops::program_stream_units_ops" [40, 73] ["_87 = program_stream_units_ops"] ∧
    blockMatches f 40 "Switch" [41, 47] ["armed_count = copy _87._0", "armed_units = copy _87._1", "copy armed_units; _100 = move _101 == const 0u32; if move _100"] := by
  decide +kernel

theorem counter_periodic_no_units_rollback :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 41 "rupti::pma::pmm_programming_error" [42, 73] ["copy required_mask", "&slot_errors", "const 0u32, move _104, const -5i32"] ∧
    blockMatches f 42 "rupti::counter_ops::disarm_stream_units_ops" [43, 73] ["&(*armed)", "copy armed_count", "drc_106 = disarm_stream_units_ops"] := by
  decide +kernel

theorem counter_periodic_no_units_retention :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 43 "Switch" [44, 45] ["_111 = copy fail_rc_102", "copy drc_106; _113 = move _114 == const 0i32"] ∧
    blockMatches f 44 "Goto" [46] ["_112 = const 0usize"] ∧
    blockMatches f 45 "Goto" [46] ["_112 = copy armed_count"] ∧
    blockMatches f 46 "Goto" [64] ["_0 = (move _111, move _112, const 0u32)"] := by
  decide +kernel

theorem counter_periodic_unknown_no_writes {trace k}
    (path : Walk counter_ops_prepare_periodic_setup_ops
      (branchTarget counter_ops_prepare_periodic_setup_ops 1 true) trace k) :
    ∀ b ∈ trace, (b.event == "Goto" || b.event == "Return") = true :=
  regionAll_walk [2, 71, 72] (by decide +kernel) path (by decide +kernel)

theorem counter_periodic_no_units_no_trigger {trace k}
    (path : Walk counter_ops_prepare_periodic_setup_ops
      (branchTarget counter_ops_prepare_periodic_setup_ops 40 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::exec_batch_ops" :=
  excludes_walk [41, 42, 43, 44, 45, 46, 64, 65, 66, 70, 71, 72, 73] (by decide +kernel) path (by decide +kernel)

theorem counter_periodic_no_units_disarm_before_return {trace}
    (path : Walk counter_ops_prepare_periodic_setup_ops (branchTarget counter_ops_prepare_periodic_setup_ops 40 true) trace 72) :
    ∃ b ∈ trace, b.event = "rupti::counter_ops::disarm_stream_units_ops" :=
  Flow.precedes _ _ _ [41, 42, 73] (by decide +kernel) path

theorem counter_periodic_routed :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 47 "rupti::pma::routed_units" [48, 73] ["copy armed_units", "copy mux_units", "routed = routed_units"] := by
  decide +kernel

theorem counter_periodic_required_guard_part1 :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 48 "rupti::pma::pmm_armed_counter_mask" [49, 73] ["copy required_mask", "copy routed", "pmm_armed_counter_mask"] ∧
    blockMatches f 49 "Switch" [50, 56] ["copy supported", "move _123 & move _125", "~(move _122)", "move _120 & move _121", "!= const 0u32"] ∧
    blockMatches f 50 "rupti::pma::pmm_programming_error" [51, 73] ["copy required_mask", "copy routed", "&slot_errors", "fail_rc_126 = pmm_programming_error", "const -95i32"] ∧
    blockMatches f 51 "rupti::counter_ops::disarm_stream_units_ops" [52, 73] ["_134 = &(*armed)", "_135 = copy armed_count", "drc_131 = disarm_stream_units_ops", "(move _132, move _133, move _134, move _135)"] ∧
    blockMatches f 52 "Switch" [53, 54] ["_136 = copy fail_rc_126", "copy drc_131; _138 = move _139 == const 0i32"] := by
  decide +kernel

theorem counter_periodic_required_guard_part2 :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 53 "Goto" [55] ["_137 = const 0usize"] ∧
    blockMatches f 54 "Goto" [55] ["_137 = copy armed_count"] ∧
    blockMatches f 55 "Goto" [63] ["_0 = (move _136, move _137, const 0u32)"] ∧
    blockMatches f 67 "Goto" [72] ["copy armed_count", "copy idx", "_0 = (const 0i32, move _158, move _159)"] := by
  decide +kernel

theorem counter_periodic_missing_disarms_before_return {trace}
    (path : Walk counter_ops_prepare_periodic_setup_ops
      (branchTarget counter_ops_prepare_periodic_setup_ops 49 true) trace 72) :
    ∃ b ∈ trace, b.event = "rupti::counter_ops::disarm_stream_units_ops" :=
  Flow.precedes _ _ _ [50, 51, 73] (by decide +kernel) path

theorem counter_periodic_missing_no_trigger {trace k}
    (path : Walk counter_ops_prepare_periodic_setup_ops
      (branchTarget counter_ops_prepare_periodic_setup_ops 49 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::exec_batch_ops" :=
  excludes_walk [50, 51, 52, 53, 54, 55, 63, 64, 65, 66, 70, 71, 72, 73] (by decide +kernel) path (by decide +kernel)

theorem counter_periodic_units_before_prepared_return :
    Requires counter_ops_prepare_periodic_setup_ops 67 "Goto"
      "rupti::counter_ops::program_stream_units_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 65, 66, 68, 69, 70, 71, 72, 73] (by decide +kernel) (by decide +kernel)

theorem counter_periodic_mask_before_prepared_return :
    Requires counter_ops_prepare_periodic_setup_ops 67 "Goto"
      "rupti::pma::pmm_armed_counter_mask" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 64, 65, 66, 68, 69, 70, 71, 72, 73] (by decide +kernel) (by decide +kernel)

theorem counter_batch_reply_count_guard_part1 :
    let f := counter_ops_exec_batch_ops
    blockMatches f 0 "Switch" [1, 2] ["submitted = copy (*batch).count"] ∧
    blockMatches f 2 "Trait::pm_exec" [3, 29] ["&two-phase-mut (*batch)"] ∧
    blockMatches f 3 "Switch" [4, 6] ["returned = copy (*batch).count", "(*batch).count = const 0u32"] ∧
    blockMatches f 6 "Goto" [7] ["_21 = copy returned", "_22 = copy submitted; ok = move _21 == move _22"] := by
  decide +kernel

theorem counter_batch_reply_count_guard_part2 :
    let g := counter_ops_exec_stream_batch_ops
    blockMatches g 0 "Switch" [1, 2] ["submitted = copy (*batch).count"] ∧
    blockMatches g 2 "Trait::pm_exec" [3, 31] ["&two-phase-mut (*batch)"] ∧
    blockMatches g 3 "Switch" [4, 6] ["returned = copy (*batch).count", "(*batch).count = const 0u32"] ∧
    blockMatches g 6 "Goto" [7] ["_21 = copy returned", "_22 = copy submitted; ok = move _21 == move _22"] := by
  decide +kernel

theorem counter_batch_uncertain_results_part1 :
    let f := counter_ops_exec_stream_batch_ops
    blockMatches f 4 "Goto" [5] ["copy rc; _0 = (move _16, const true, const true)"] ∧
    blockMatches f 20 "Switch" [21, 22] ["copy returned", "copy submitted", "_34 = move _35 != move _36"] ∧
    blockMatches f 21 "Goto" [24] [] ∧
    blockMatches f 22 "Switch" [23, 25] ["copy lim; _37 = move _38 > const 124usize"] := by
  decide +kernel

theorem counter_batch_uncertain_results_part2 :
    let f := counter_ops_exec_stream_batch_ops
    blockMatches f 23 "Goto" [24] [] ∧
    blockMatches f 24 "Goto" [29] ["_0 = (const -95i32, const false, const true)"] ∧
    blockMatches f 25 "Switch" [26, 27] ["copy ok; if move _39"] ∧
    blockMatches f 26 "Goto" [28] ["_0 = (const 0i32, const false, const false)"] ∧
    blockMatches f 27 "Goto" [28] ["_0 = (const -95i32, const false, const false)"] := by
  decide +kernel

theorem counter_discard_cursor_protocol :
    let f := counter_ops_discard_stream_backlog_ops
    blockMatches f 5 "Trait::pm_update" [6, 41]
      ["cur.update = const 1u8", "cur.wait = const 1u8", "cur.request = const 1u8", "&mut cur"] ∧
    blockMatches f 6 "Switch" [7, 8] ["copy urc; _17 = move _18 != const 0i32"] ∧
    blockMatches f 8 "Switch" [9, 14]
      ["copy cur.available", "~(const 31u64); avail = move _20 & move _21", "copy avail; _22 = move _23 > const 0u64"] ∧
    blockMatches f 9 "rupti::rm_proto::empty" [10, 41] ["(*client).stream.backlog_dirty = const true"] ∧
    blockMatches f 10 "Trait::pm_update" [11, 41] ["copy avail; ack.consumed = move _26", "&mut ack"] ∧
    blockMatches f 11 "Switch" [12, 13] ["copy arc; _32 = move _33 != const 0i32"] := by
  decide +kernel

theorem counter_discard_dirty_before_ack {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops 0 trace 10) :
    ∃ b ∈ trace, containsOperand "(*client).stream.backlog_dirty = const true" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) path

theorem counter_discard_overflow_guard :
    let f := counter_ops_discard_stream_backlog_ops
    blockMatches f 14 "Switch" [15, 16] ["copy cur.overflow; _34 = move _35 != const 0u8"] ∧
    blockMatches f 15 "Goto" [17] ["(*client).stream.backlog_dirty = const true"] ∧
    blockMatches f 17 "Goto" [18] [] ∧
    blockMatches f 18 "rupti::rm_proto::empty" [19, 41] ["storage_live(check)"] := by
  decide +kernel

theorem counter_discard_overflow_dirty_before_recheck {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops
      (branchTarget counter_ops_discard_stream_backlog_ops 14 true) trace 19) :
    ∃ b ∈ trace, containsOperand "(*client).stream.backlog_dirty = const true" b = true :=
  Flow.precedesBy _ _ _ [15] (by decide +kernel) path

theorem counter_discard_confirmation :
    let f := counter_ops_discard_stream_backlog_ops
    blockMatches f 19 "Trait::pm_update" [20, 41]
      ["check.update = const 1u8", "check.wait = const 1u8", "check.request = const 1u8", "&mut check"] ∧
    blockMatches f 20 "Switch" [21, 22] ["copy crc; _43 = move _44 != const 0i32"] ∧
    blockMatches f 22 "Switch" [23, 24] ["copy check.overflow; _45 = move _46 != const 0u8"] ∧
    blockMatches f 24 "Switch" [25, 26] ["copy check.available; _47 = move _48 != const 0u64"] ∧
    blockMatches f 26 "Switch" [27, 28]
      ["copy check.put; _50 = move _51 & const 31u64", "_49 = move _50 != const 0u64"] := by
  decide +kernel

theorem counter_discard_rejects_dirty :
    let f := counter_ops_discard_stream_backlog_ops
    blockMatches f 23 "Goto" [31] ["(*client).stream.backlog_dirty = const true; _0 = const -11i32"] ∧
    blockMatches f 25 "Goto" [30] [] ∧
    blockMatches f 27 "Goto" [30] [] ∧
    blockMatches f 30 "Goto" [31] ["_0 = const -11i32"] := by
  decide +kernel

theorem counter_discard_check_overflow_dirty_before_return {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops
      (branchTarget counter_ops_discard_stream_backlog_ops 22 true) trace 43) :
    ∃ b ∈ trace, containsOperand "(*client).stream.backlog_dirty = const true" b = true :=
  Flow.precedesBy _ _ _ [23] (by decide +kernel) path

theorem counter_discard_exact_cursor :
    let f := counter_ops_discard_stream_backlog_ops
    blockMatches f 35 "core::num::checked_rem" [36, 41]
      ["copy check.put", "copy size", "_56 = checked_rem(move _57, move _58)"] ∧
    blockMatches f 36 "core::option::unwrap_or" [37, 41] ["next_get = unwrap_or", "move _56, const 0u64"] ∧
    blockMatches f 37 "Switch" [38, 39]
      ["_60 = copy next_get", "_61 = copy (*client).stream.get", "_59 = move _60 != move _61"] ∧
    blockMatches f 38 "Goto" [40]
      ["stream.backlog_dirty = const true", "_62 = copy next_get", "stream.get = move _62"] ∧
    blockMatches f 39 "Goto" [40] [] ∧
    blockMatches f 40 "Goto" [43] ["_0 = const 0i32"] := by
  decide +kernel

theorem counter_discard_positive_ack_before_recheck {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops (branchTarget counter_ops_discard_stream_backlog_ops 8 true) trace 19) :
    ∃ b ∈ trace, b.event = "Trait::pm_update" :=
  Flow.precedes _ _ _ [9, 10, 41] (by decide +kernel) path

theorem counter_discard_recheck_before_reconcile {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops 0 trace 37) :
    ∃ b ∈ trace, chipCall "Trait::pm_update" "&mut check" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 32, 33, 34, 41, 42, 43] (by decide +kernel) path

theorem counter_discard_empty_before_reconcile {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops 0 trace 37) :
    ∃ b ∈ trace, chipCall "Switch" "copy check.available" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 32, 33, 34, 41, 42, 43] (by decide +kernel) path

theorem counter_discard_no_overflow_before_reconcile {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops 0 trace 37) :
    ∃ b ∈ trace, chipCall "Switch" "copy check.overflow" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 32, 33, 34, 41, 42, 43] (by decide +kernel) path

theorem counter_discard_aligned_before_reconcile {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops 0 trace 37) :
    ∃ b ∈ trace, chipCall "Switch" "copy check.put" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 41, 42, 43] (by decide +kernel) path

theorem counter_start_generation_guard :
    let f := counter_ops_start_attempt_ops
    blockMatches f 3 "Switch" [4, 57] ["@discriminant(_11)"] ∧
    blockMatches f 4 "Switch" [5, 7] ["copy (*client).stream.gen_owned; if move _14"] ∧
    blockMatches f 5 "Switch" [7, 6] ["copy gen_checked; if move _15"] ∧
    blockMatches f 6 "Goto" [56] ["_0 = const -16i32"] ∧
    blockMatches f 7 "Switch" [8, 55] [] ∧
    blockMatches f 60 "Return" [] [] := by
  decide +kernel

theorem counter_start_owned_before_client {trace}
    (path : Walk counter_ops_start_attempt_ops
      (branchTarget counter_ops_start_attempt_ops 3 true) trace 7) :
    ∃ b ∈ trace, chipCall "Switch" "copy (*client).stream.gen_owned" b = true :=
  Flow.precedesBy _ _ _ [4] (by decide +kernel) path

theorem counter_start_unchecked_no_update {trace k}
    (path : Walk counter_ops_start_attempt_ops
      (branchTarget counter_ops_start_attempt_ops 5 false) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [6, 56, 58, 60] (by decide +kernel) path (by decide +kernel)

theorem counter_stop_generation_guard :
    let f := counter_ops_stream_stop_slot_ops
    blockMatches f 3 "Switch" [4, 13] ["@discriminant(_9)"] ∧
    blockMatches f 4 "Switch" [5, 7] ["copy (*client).stream.gen_owned; if move _12"] ∧
    blockMatches f 5 "Switch" [7, 6] ["copy gen_checked; if move _13"] ∧
    blockMatches f 6 "Goto" [10] ["_0 = const -16i32"] ∧
    blockMatches f 7 "rupti::counter_ops::client_stop_periodic_ops" [8, 17] [] ∧
    blockMatches f 16 "Return" [] [] := by
  decide +kernel

theorem counter_stop_owned_before_client {trace}
    (path : Walk counter_ops_stream_stop_slot_ops
      (branchTarget counter_ops_stream_stop_slot_ops 3 true) trace 7) :
    ∃ b ∈ trace, chipCall "Switch" "copy (*client).stream.gen_owned" b = true :=
  Flow.precedesBy _ _ _ [4] (by decide +kernel) path

theorem counter_stop_unchecked_no_update {trace k}
    (path : Walk counter_ops_stream_stop_slot_ops
      (branchTarget counter_ops_stream_stop_slot_ops 5 false) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [6, 10, 14, 16] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_generation_guard :
    let f := counter_ops_stream_drain_slot_ops
    blockMatches f 3 "Switch" [4, 9] ["@discriminant(_9)"] ∧
    blockMatches f 4 "Switch" [7, 5] ["copy (*client).closing"] ∧
    blockMatches f 5 "Switch" [6, 8] ["copy (*client).stream.gen_owned; if move _14"] ∧
    blockMatches f 6 "Switch" [8, 7] ["copy gen_checked; if move _15"] ∧
    blockMatches f 7 "Goto" [12] ["_0 = (const -16i32, const 0usize, const false)"] ∧
    blockMatches f 9 "rupti::counter_ops::drain_client_ops" [10, 13] [] ∧
    blockMatches f 12 "Return" [] [] := by
  decide +kernel

theorem counter_drain_owned_before_client {trace}
    (path : Walk counter_ops_stream_drain_slot_ops
      (branchTarget counter_ops_stream_drain_slot_ops 3 true) trace 9) :
    ∃ b ∈ trace, chipCall "Switch" "copy (*client).stream.gen_owned" b = true :=
  Flow.precedesBy _ _ _ [4, 5, 7, 12] (by decide +kernel) path

theorem counter_drain_unchecked_no_update {trace k}
    (path : Walk counter_ops_stream_drain_slot_ops
      (branchTarget counter_ops_stream_drain_slot_ops 6 false) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [7, 12] (by decide +kernel) path (by decide +kernel)

theorem counter_start_only_claims_generation :
    (counter_ops_start_attempt_ops.code.filter (containsOperand "gen_owned =")).map
      Block.operations = ["(*client).stream.gen_owned = const true; goto bb52;"] := by
  decide +kernel

theorem counter_stop_drain_never_write_generation :
    counter_ops_stream_stop_slot_ops.code.any (containsOperand "gen_owned =") = false ∧
    counter_ops_stream_drain_slot_ops.code.any (containsOperand "gen_owned =") = false := by
  decide +kernel

theorem counter_drain_query_error_rearms :
    let f := counter_ops_drain_client_ops
    blockMatches f 18 "Switch" [20, 19] ["stream.streaming; if move _30"] ∧
    blockMatches f 19 "Goto" [20] ["stream.tail_pending = const true"] ∧
    blockMatches f 20 "Goto" [52] ["copy urc; _0 = (move _31, const 0usize, const false)"] := by
  decide +kernel

theorem counter_drain_dirty_guard :
    let f := counter_ops_drain_client_ops
    blockMatches f 8 "Switch" [10, 9] ["stream.trigger_dirty; if move _15"] ∧
    blockMatches f 9 "Switch" [10, 11] ["stream.backlog_dirty; if move _16"] ∧
    blockMatches f 10 "Goto" [53] ["_0 = (const -16i32, const 0usize, const false)"] ∧
    blockMatches f 13 "Trait::pm_update" [14, 59]
      ["cur.update = const 1u8", "cur.wait = const 1u8", "cur.request = const 1u8", "&mut cur"] ∧
    blockMatches f 14 "Switch" [15, 21] ["copy urc; _26 = move _27 != const 0i32"] := by
  decide +kernel

theorem counter_drain_trigger_dirty_no_update {trace k}
    (path : Walk counter_ops_drain_client_ops (branchTarget counter_ops_drain_client_ops 8 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [10, 53, 55, 57, 58] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_backlog_dirty_no_update {trace k}
    (path : Walk counter_ops_drain_client_ops (branchTarget counter_ops_drain_client_ops 9 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [10, 53, 55, 57, 58] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_gap_remnant :
    let f := counter_ops_drain_client_ops
    blockMatches f 21 "Switch" [26, 22] ["streaming = copy (*client).stream.streaming", "copy streaming"] ∧
    blockMatches f 22 "Switch" [23, 26] ["stream.overflow_remnant; if move _35"] ∧
    blockMatches f 23 "Switch" [24, 25]
      ["copy cur.available", "~(const 31u64); _37 = move _38 & move _39", "_36 = move _37 == const 0u64"] ∧
    blockMatches f 24 "Goto" [27]
      ["copy cur.available; _40 = move _41 & const 31u64", "gap_remnant = move _40 != const 0u64"] ∧
    blockMatches f 25 "Goto" [26] [] ∧
    blockMatches f 26 "Goto" [27] ["gap_remnant = const false"] := by
  decide +kernel

theorem counter_drain_gap_excludes_complete_or_unmarked {pc trace}
    (gate : pc = 22 ∨ pc = 23)
    (path : Walk counter_ops_drain_client_ops (branchTarget counter_ops_drain_client_ops pc false) trace 27) :
    ∃ b ∈ trace, containsOperand "gap_remnant = const false" b = true := by
  rcases gate with rfl | rfl <;>
    exact Flow.precedesBy _ _ _ [25, 26] (by decide +kernel) path

theorem counter_drain_overflow_dispatch :
    let f := counter_ops_drain_client_ops
    blockMatches f 27 "Switch" [28, 29] ["copy cur.overflow; _42 = move _43 != const 0u8"] ∧
    blockMatches f 28 "Goto" [31] [] ∧
    blockMatches f 29 "Switch" [31, 30] ["stream.overflow_pending; if move _44"] ∧
    blockMatches f 30 "Switch" [31, 34] ["copy gap_remnant; if move _45"] ∧
    blockMatches f 31 "core::slice::is_empty" [32, 59]
      ["copy channel", "move cur", "_51 = core::slice"] ∧
    blockMatches f 32 "rupti::counter_ops::drain_overflow_ops" [33, 59]
      ["_50 = ~(move _51)", "_0 = drain_overflow_ops", "move _49, move _50)"] := by
  decide +kernel

theorem counter_drain_stopped_cursor :
    let f := counter_ops_drain_client_ops
    blockMatches f 34 "Switch" [38, 35] ["copy streaming; if move _53"] ∧
    blockMatches f 35 "rupti::counter_ops::cursor_matches_get" [36, 59]
      ["_55 = copy (*client).stream.get", "_56 = copy cur.available", "_57 = copy cur.put",
       "_58 = copy (*client).stream.buf_size", "_54 = cursor_matches_get(move _55, move _56, move _57, move _58)"] ∧
    blockMatches f 36 "Switch" [37, 50] ["if move _54"] ∧
    blockMatches f 37 "Goto" [38] [] ∧
    blockMatches f 50 "Goto" [51] ["stream.tail_pending = const true; _0 = (const -11i32, const 0usize, const false)"] := by
  decide +kernel

theorem counter_drain_cursor_mismatch_no_decode {trace k}
    (path : Walk counter_ops_drain_client_ops (branchTarget counter_ops_drain_client_ops 36 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::drain_passes_ops" :=
  excludes_walk [50, 51, 52, 53, 55, 57, 58] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_partial_tail_guard :
    let f := counter_ops_drain_client_ops
    blockMatches f 38 "Switch" [39, 40]
      ["copy cur.available", "~(const 31u64); avail = move _60 & move _61",
       "copy cur.available; _63 = move _64 & const 31u64", "_62 = move _63 == const 0u64"] ∧
    blockMatches f 39 "Goto" [46] ["stream.overflow_remnant = const false"] ∧
    blockMatches f 40 "Switch" [45, 41] ["copy streaming"] ∧
    blockMatches f 41 "Switch" [42, 43] ["copy avail; _66 = move _67 == const 0u64"] ∧
    blockMatches f 42 "Goto" [49] [] ∧
    blockMatches f 49 "Goto" [51] ["stream.tail_pending = const true; _0 = (const -11i32, const 0usize, const false)"] := by
  decide +kernel

theorem counter_drain_complete_after_gap :
    let f := counter_ops_drain_client_ops
    blockMatches f 43 "Switch" [44, 48] ["stream.overflow_seen", "stream.overflow_remnant", "_68 = move _69 | move _70"] ∧
    blockMatches f 44 "Goto" [45] [] ∧
    blockMatches f 45 "Goto" [46] [] ∧
    blockMatches f 46 "rupti::counter_ops::drain_passes_ops" [47, 59]
      ["copy avail", "_0 = drain_passes_ops"] := by
  decide +kernel

theorem counter_drain_partial_tail_no_ack {trace k}
    (path : Walk counter_ops_drain_client_ops (branchTarget counter_ops_drain_client_ops 41 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") &&
      (!containsOperand "(*" b || containsOperand "stream.tail_pending = const true" b)) = true :=
  regionAll_walk [42, 49, 51, 52, 53, 55, 57, 58] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_pending_overflow_skips_decode {trace k}
    (path : Walk counter_ops_drain_client_ops (branchTarget counter_ops_drain_client_ops 29 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::drain_passes_ops" :=
  excludes_walk [31, 32, 33, 51, 52, 53, 55, 57, 58, 59] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_gap_remnant_skips_decode {trace k}
    (path : Walk counter_ops_drain_client_ops (branchTarget counter_ops_drain_client_ops 30 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::drain_passes_ops" :=
  excludes_walk [31, 32, 33, 51, 52, 53, 55, 57, 58, 59] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_query_before_recovery :
    Requires counter_ops_drain_client_ops 32 "rupti::counter_ops::drain_overflow_ops" "Trait::pm_update" :=
  requires_of_cut _ _ _ _ (List.range 14 ++ List.range' 53 7) (by decide +kernel) (by decide +kernel)

theorem counter_drain_query_before_decode :
    Requires counter_ops_drain_client_ops 46 "rupti::counter_ops::drain_passes_ops" "Trait::pm_update" :=
  requires_of_cut _ _ _ _ (List.range 14 ++ List.range' 53 7) (by decide +kernel) (by decide +kernel)

theorem profiler_pin_existing_mapping_part1 :
    let f := cupti_loader_pin_self_noload
    blockMatches cupti_loader_RTLD_NOW 0 "Return" [] ["_0 = const 2i32"] ∧
    blockMatches cupti_state_RTLD_NOLOAD 0 "Return" [] ["_0 = const 4i32"] ∧
    blockMatches f 4 "rupti_cupti::loader::dladdr" [5, 15]
      ["fn_def_to_fn_ptr(const pin_self_noload)", "_11 = &mut info", "dladdr(move _8, move _10)"] := by
  decide +kernel

theorem profiler_pin_existing_mapping_part2 :
    let f := cupti_loader_pin_self_noload
    blockMatches f 5 "Switch" [6, 7] ["_6 = move _7 == const 0i32"] ∧
    blockMatches f 7 "core::ptr::const_ptr::is_null" [8, 15] ["_13 = copy info.dli_fname"] ∧
    blockMatches f 8 "Switch" [9, 12] ["if move _12"] ∧
    blockMatches f 12 "rupti_cupti::loader::dlopen" [13, 15]
      ["_14 = copy info.dli_fname", "_15 = read RTLD_NOW | read RTLD_NOLOAD", "dlopen(move _14, move _15)"] := by
  decide +kernel

theorem profiler_pin_before_worker :
    Requires cupti_profiler_start_continuous_backend 36 "rupti_cupti::ffi::thread_create"
      "rupti_cupti::loader::pin_self_noload" :=
  requires_of_cut _ _ _ _ (List.range 33 ++ [41, 44, 45]) (by decide +kernel) (by decide +kernel)

theorem profiler_polling_pin_dispatch_part1 :
    let f := cupti_profiler_start_continuous_backend
    blockMatches f 32 "rupti_cupti::loader::pin_self_noload" [33, 45] ["pin = pin_self_noload()"] ∧
    blockMatches f 33 "core::ptr::mut_ptr::is_null" [34, 45] ["_65 = copy pin", "_64 = core", "(move _65)"] ∧
    blockMatches f 34 "Switch" [35, 36] ["if move _64"] ∧
    blockMatches f 35 "Goto" [40] ["_0 = const 2i32"] ∧
    blockMatches f 36 "rupti_cupti::ffi::thread_create" [37, 45]
      ["&mut worker", "_70 = fn_def_to_fn_ptr(const sample_worker)", "_67 = thread_create(move _68, move _70, move _71)"] := by
  decide +kernel

theorem profiler_polling_pin_dispatch_part2 :
    let f := cupti_profiler_start_continuous_backend
    blockMatches f 37 "Switch" [38, 42] ["_66 = move _67 != const 0i32; if move _66"] ∧
    blockMatches f 38 "rupti_cupti::ffi::dlclose_handle" [39, 45] ["_73 = copy pin; _72 = dlclose_handle(move _73)"] ∧
    blockMatches f 39 "Goto" [40] ["_0 = const 2i32"] ∧
    blockMatches f 42 "core::cell::get" [43, 45] ["&(*slot).ctrl"] ∧
    blockMatches f 43 "Goto" [44] ["_78 = copy worker; (*ctrl_74).worker = move _78",
      "_79 = copy pin; (*ctrl_74).worker_pin = move _79", "_0 = const 0i32"] := by
  decide +kernel

theorem profiler_failed_create_drops_pin {trace}
    (path : Walk cupti_profiler_start_continuous_backend
      (branchTarget cupti_profiler_start_continuous_backend 37 true) trace 44) :
    ∃ b ∈ trace, chipCall "rupti_cupti::ffi::dlclose_handle" "_73 = copy pin" b = true :=
  Flow.precedesBy _ _ _ [38] (by decide +kernel) path

theorem profiler_missing_pin_no_worker {trace k}
    (path : Walk cupti_profiler_start_continuous_backend
      (branchTarget cupti_profiler_start_continuous_backend 34 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::ffi::thread_create" :=
  excludes_walk [35, 40, 41, 44] (by decide +kernel) path (by decide +kernel)

theorem profiler_dma_no_worker_pin {trace k}
    (path : Walk cupti_profiler_start_continuous_backend
      (branchTarget cupti_profiler_start_continuous_backend 13 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::loader::pin_self_noload" :=
  excludes_walk (List.range' 14 16 ++ [41, 44, 45]) (by decide +kernel) path (by decide +kernel)

theorem profiler_worker_join_before_unpin :
    Requires cupti_profiler_stop_worker 29 "rupti_cupti::ffi::dlclose_handle"
      "rupti_cupti::ffi::thread_join" :=
  requires_of_cut _ _ _ _ (List.range 22 ++ [24, 33, 34, 35, 36]) (by decide +kernel) (by decide +kernel)

theorem profiler_worker_unpin_guard_part1 :
    let f := cupti_profiler_stop_worker
    blockMatches f 21 "rupti_cupti::ffi::thread_join" [22, 36] ["_39 = copy (*ctrl).worker; _38 = thread_join(move _39)"] ∧
    blockMatches f 22 "Switch" [23, 25] ["_37 = move _38 != const 0i32; if move _37"] ∧
    blockMatches f 23 "Goto" [24] ["_0 = const -16i32"] ∧
    blockMatches f 25 "Switch" [31, 26] ["_40 = copy unloading; if move _40"] ∧
    blockMatches f 26 "core::ptr::mut_ptr::is_null" [27, 36] ["_42 = copy (*ctrl).worker_pin", "_41 = core", "(move _42)"] := by
  decide +kernel

theorem profiler_worker_unpin_guard_part2 :
    let f := cupti_profiler_stop_worker
    blockMatches f 27 "Switch" [28, 29] ["if move _41"] ∧
    blockMatches f 29 "rupti_cupti::ffi::dlclose_handle" [30, 36]
      ["_44 = copy (*ctrl).worker_pin; _43 = dlclose_handle(move _44)"] ∧
    blockMatches f 30 "Goto" [31] [] ∧
    blockMatches f 31 "core::ptr::null_mut" [32, 36] ["_45 = null_mut"] ∧
    blockMatches f 32 "Goto" [33] ["(*ctrl).worker_pin = move _45"] := by
  decide +kernel

theorem profiler_join_error_keeps_pin {trace k}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 22 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::ffi::dlclose_handle" && !containsOperand "(*ctrl)" b) = true :=
  regionAll_walk [23, 24, 35] (by decide +kernel) path (by decide +kernel)

theorem profiler_unloading_no_recursive_close {trace k}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 25 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::ffi::dlclose_handle" :=
  excludes_walk (List.range' 31 6) (by decide +kernel) path (by decide +kernel)

theorem profiler_normal_join_drops_nonnull_pin {trace}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 27 false) trace 35) :
    ∃ b ∈ trace, chipCall "rupti_cupti::ffi::dlclose_handle" "copy (*ctrl).worker_pin" b = true :=
  Flow.precedesBy _ _ _ [29] (by decide +kernel) path

theorem profiler_unloading_flag_forwarded :
    blockMatches cupti_profiler_profiler_cleanup_locked 14 "rupti_cupti::profiler::cleanup_pm_slot_locked"
      [15, 20] ["(move _12, const false)"] ∧
    blockMatches cupti_profiler_op_disable_pm 0 "rupti_cupti::profiler::disable_pm_slot"
      [1, 2] ["(move _3, const false)"] ∧
    blockMatches cupti_profiler_disable_pm_slot 0 "rupti_cupti::profiler::stop_worker"
      [1, 56] ["_5 = copy unloading", "(move _4, const true, move _5)"] := by
  decide +kernel

theorem counter_drain_stages_both_spans :
    let f := counter_ops_drain_decode_ack_ops
    blockMatches f 0 "rupti::pma::span" [1, 33]
      ["staged = copy (*client).stream", "staged.overflow_remnant = const false", "pass_emitted = copy (*committed_emitted)"] ∧
    blockMatches f 3 "rupti::counter_ops::drain_span_ops" [4, 33]
      ["copy first", "&mut staged", "&mut pass_emitted"] ∧
    blockMatches f 4 "Switch" [5, 11] ["consumed = copy c1", "_34 = move _35 == move _36"] ∧
    blockMatches f 5 "Switch" [6, 10] ["copy second; _37 = move _38 >= const 32u64"] ∧
    blockMatches f 6 "Switch" [12, 7] ["copy staged.overflow_pending; if move _39"] ∧
    blockMatches f 7 "rupti::counter_ops::drain_span_ops" [8, 33]
      ["(const 0u64, move _46)", "&mut staged", "&mut pass_emitted"] := by
  decide +kernel

theorem counter_drain_overflow_skips_wrap {trace k}
    (path : Walk counter_ops_drain_decode_ack_ops (branchTarget counter_ops_drain_decode_ack_ops 6 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti::counter_ops::drain_span_ops") = true :=
  regionAll_walk [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33]
    (by decide +kernel) path (by decide +kernel)

theorem counter_drain_decode_ack :
    let f := counter_ops_drain_decode_ack_ops
    blockMatches f 12 "Switch" [13, 28] ["copy consumed; _53 = move _54 > const 0u64"] ∧
    blockMatches f 14 "rupti::counter_ops::client_profiler" [15, 33]
      ["copy channel; ack.channel = move _56", "copy consumed; ack.consumed = move _57"] ∧
    blockMatches f 15 "Trait::pm_update" [16, 33] ["&mut ack", "arc = TraitClause1::pm_update"] ∧
    blockMatches f 16 "Switch" [17, 21] ["copy arc; _64 = move _65 != const 0i32"] ∧
    blockMatches f 20 "Goto" [31] ["copy arc; _0 = (move _68, const 0u64)"] := by
  decide +kernel

theorem counter_drain_commit :
    let f := counter_ops_drain_decode_ack_ops
    blockMatches f 21 "core::num::wrapping_add" [22, 33]
      ["copy staged.get", "copy consumed", "wrapping_add(move _72, move _73)"] ∧
    blockMatches f 22 "core::num::checked_rem" [23, 33] ["copy size", "checked_rem(move _71, move _74)"] ∧
    blockMatches f 23 "core::option::unwrap_or" [24, 33] ["(move _70, const 0u64)"] ∧
    blockMatches f 24 "Switch" [25, 26]
      ["staged.get = move _69", "copy staged; (*client).stream = move _75", "copy pass_emitted; (*committed_emitted) = move _76"] ∧
    blockMatches f 29 "Goto" [32] ["copy consumed; _0 = (const 0i32, move _79)"] := by
  decide +kernel

theorem counter_drain_rejected_ack_no_commit {trace k}
    (path : Walk counter_ops_drain_decode_ack_ops (branchTarget counter_ops_drain_decode_ack_ops 16 true) trace k) :
    ∀ b ∈ trace, (!containsOperand "(*client).stream =" b && !containsOperand "(*committed_emitted) =" b) = true :=
  regionAll_walk [17, 18, 19, 20, 31, 32] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_fence_before_decode :
    Requires counter_ops_drain_decode_ack_ops 3 "rupti::counter_ops::drain_span_ops" "Trait::acquire_fence" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem counter_drain_decode_before_ack :
    Requires counter_ops_drain_decode_ack_ops 15 "Trait::pm_update" "rupti::counter_ops::drain_span_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem counter_drain_ack_before_commit :
    Requires counter_ops_drain_decode_ack_ops 24 "Switch" "Trait::pm_update" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 28, 29, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem counter_drain_cursor_before_commit :
    Requires counter_ops_drain_decode_ack_ops 24 "Switch" "core::num::wrapping_add" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 28, 29, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem counter_drain_stopped_overflow_rearms :
    let f := counter_ops_drain_overflow_ops
    blockMatches f 0 "Switch" [2, 1] ["stream.streaming; if move _6"] ∧
    blockMatches f 1 "Goto" [2] ["stream.tail_pending = const true"] := by
  decide +kernel

theorem counter_drain_first_gap_guard {trace}
    (path : Walk counter_ops_drain_overflow_ops
      (branchTarget counter_ops_drain_overflow_ops 0 false) trace 23) :
    ∃ b ∈ trace, containsOperand "stream.tail_pending = const true" b = true :=
  Flow.precedesBy _ _ _ [1] (by decide +kernel) path

theorem counter_drain_zero_gap_no_release {trace k}
    (path : Walk counter_ops_drain_overflow_ops
      (branchTarget counter_ops_drain_overflow_ops 21 false) trace k) :
    ∀ b ∈ trace, (!containsOperand "stream.tail_pending = const false" b) = true :=
  regionAll_walk [23, 24, 25, 26] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_overflow_alignment :
    let f := counter_ops_drain_overflow_ops
    blockMatches f 2 "core::num::wrapping_sub" [3, 27]
      ["_8 = copy cur.put", "copy cur.available; _9 = move _10 & const 31u64", "wrapping_sub(move _8, move _9)"] ∧
    blockMatches f 3 "Switch" [4, 8]
      ["copy synced_put; _12 = move _13 & const 31u64", "_11 = move _12 != const 0u64"] ∧
    blockMatches f 4 "Switch" [5, 6] ["copy cur.overflow; _14 = move _15 != const 0u8"] ∧
    blockMatches f 5 "Goto" [7] ["stream.overflow_pending = const true"] ∧
    blockMatches f 6 "Goto" [7] [] ∧
    blockMatches f 7 "Goto" [14] ["_0 = (const -71i32, const 0usize, const false)"] := by
  decide +kernel

theorem counter_drain_skew_no_ack_or_cursor {trace k}
    (path : Walk counter_ops_drain_overflow_ops (branchTarget counter_ops_drain_overflow_ops 3 true) trace k) :
    ∀ b ∈ trace, (b.event != "Trait::pm_update" && !containsOperand "stream.get" b &&
      !containsOperand "stream.tail_pending" b && !containsOperand "stream.overflow_seen" b &&
      !containsOperand "stream.overflow_remnant" b) = true :=
  regionAll_walk [4, 5, 6, 7, 14, 26] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_skew_without_flag_preserves_pending {trace k}
    (path : Walk counter_ops_drain_overflow_ops (branchTarget counter_ops_drain_overflow_ops 4 false) trace k) :
    ∀ b ∈ trace, (!containsOperand "stream.overflow_pending" b) = true :=
  regionAll_walk [6, 7, 14, 26] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_alignment_before_ack :
    Requires counter_ops_drain_overflow_ops 11 "Trait::pm_update" "core::num::wrapping_sub" :=
  requires_of_cut _ _ _ _ [0, 1, 2] (by decide +kernel) (by decide +kernel)

theorem counter_drain_overflow_ack_guard :
    let f := counter_ops_drain_overflow_ops
    blockMatches f 8 "Switch" [9, 16]
      ["copy cur.available", "~(const 31u64); avail = move _17 & move _18", "copy avail; _20 = move _21 > const 0u64"] ∧
    blockMatches f 10 "rupti::counter_ops::client_profiler" [11, 27]
      ["copy channel; ack.channel = move _23", "copy avail; ack.consumed = move _24"] ∧
    blockMatches f 11 "Trait::pm_update" [12, 27] ["&mut ack", "arc = TraitClause1::pm_update"] ∧
    blockMatches f 12 "Switch" [13, 15] ["copy arc; _31 = move _32 != const 0i32"] ∧
    blockMatches f 13 "Goto" [14]
      ["stream.overflow_pending = const true", "copy arc; _0 = (move _33, const 0usize, const false)"] := by
  decide +kernel

theorem counter_drain_overflow_exact_cursor :
    let f := counter_ops_drain_overflow_ops
    blockMatches f 15 "Goto" [17] ["copy ack.overflow; ack_ov = move _34 != const 0u8"] ∧
    blockMatches f 16 "Goto" [17] [] ∧
    blockMatches f 17 "core::num::checked_rem" [18, 27]
      ["copy ack_ov; (*client).stream.overflow_pending = move _35", "copy cur.available; _36 = move _37 & const 31u64",
       "stream.overflow_remnant = move _36 != const 0u64", "_40 = copy synced_put",
       "copy (*client).stream.buf_size", "checked_rem(move _40, move _41)"] ∧
    blockMatches f 18 "core::option::unwrap_or" [19, 27] ["(move _39, const 0u64)"] := by
  decide +kernel

theorem counter_drain_overflow_retry :
    let f := counter_ops_drain_overflow_ops
    blockMatches f 19 "Switch" [25, 20]
      ["stream.get = move _38", "stream.has_pending = const false", "stream.prev_ts = const 0u64", "stream.cur_ts = const 0u64",
       "stream.cur_words = [const 0u32; 20usize]", "stream.cur_sm0_parts = const 0u32", "stream.streaming"] ∧
    blockMatches f 20 "Switch" [21, 23] ["stream.overflow_seen"] ∧
    blockMatches f 21 "Switch" [22, 23] ["copy can_finish; if move _44"] ∧
    blockMatches f 22 "Goto" [24]
      ["stream.overflow_seen = const false", "stream.overflow_pending = const false", "stream.overflow_remnant = const false",
       "stream.tail_pending = const false", "stream.backlog_dirty = const true"] ∧
    blockMatches f 23 "Goto" [24] ["stream.overflow_seen = const true"] ∧
    blockMatches f 25 "Goto" [26] ["_0 = (const 0i32, const 0usize, const true)"] := by
  decide +kernel

theorem counter_drain_overflow_ack_before_reset {trace}
    (path : Walk counter_ops_drain_overflow_ops (branchTarget counter_ops_drain_overflow_ops 8 true) trace 17) :
    ∃ b ∈ trace, b.event = "Trait::pm_update" :=
  Flow.precedes _ _ _ [9, 10, 11, 27] (by decide +kernel) path

theorem counter_drain_overflow_ack_failure_preserves_state {trace k}
    (path : Walk counter_ops_drain_overflow_ops (branchTarget counter_ops_drain_overflow_ops 12 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") &&
      (!containsOperand "(*" b || containsOperand "stream.overflow_pending = const true" b) &&
      !containsOperand "stream.get" b && !containsOperand "stream.tail_pending" b &&
      !containsOperand "stream.overflow_seen" b) = true :=
  regionAll_walk [13, 14, 26] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_pending_tracks_ack_before_success {trace}
    (path : Walk counter_ops_drain_overflow_ops 0 trace 25) :
    ∃ b ∈ trace, chipCall "core::num::checked_rem" "stream.overflow_pending = move _35" b = true :=
  Flow.precedesBy _ _ _ (List.range 18 ++ [26, 27]) (by decide +kernel) path

theorem counter_drain_retry_on_return :
    let f := counter_ops_drain_passes_ops
    blockMatches f 0 "rupti::counter_ops::drain_batches_ops" [1, 5]
      ["seen = copy (*client).stream.overflow_seen", "_10 = drain_batches_ops"] ∧
    blockMatches f 1 "Switch" [2, 3] ["rc = copy _10._0", "count = copy _10._1", "copy rc; _18 = move _19 != const 0i32"] ∧
    blockMatches f 2 "Goto" [4] ["_17 = copy seen"] ∧
    blockMatches f 3 "Goto" [4] ["_17 = const false"] ∧
    blockMatches f 4 "Return" [] ["stream.overflow_seen = move _17", "copy rc", "copy count",
      "_0 = (move _20, move _21, const false)"] := by
  decide +kernel

theorem counter_drain_batches_before_retry_bit :
    Requires counter_ops_drain_passes_ops 4 "Return" "rupti::counter_ops::drain_batches_ops" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem counter_drain_pass_entry :
    let f := counter_ops_drain_batches_ops
    blockMatches f 0 "core::slice::len" [1, 42] ["streaming = copy (*client).stream.streaming", "capacity = core::slice"] ∧
    blockMatches f 1 "Goto" [2] ["committed_emitted = const 0usize", "passes = const 0usize"] ∧
    blockMatches f 2 "Switch" [3, 37] ["copy avail; _12 = move _13 > const 0u64"] ∧
    blockMatches f 3 "rupti::counter_ops::drain_decode_ack_ops" [4, 42]
      ["copy avail", "&mut committed_emitted", "drain_decode_ack_ops"] ∧
    blockMatches f 4 "Switch" [5, 11]
      ["arc = copy _16._0", "consumed = copy _16._1", "copy arc; _25 = move _26 != const 0i32"] := by
  decide +kernel

theorem counter_drain_pass_ack_failure :
    let f := counter_ops_drain_batches_ops
    blockMatches f 5 "Switch" [7, 6] ["copy streaming; if move _27"] ∧
    blockMatches f 6 "Goto" [7] ["stream.tail_pending = const true"] ∧
    blockMatches f 7 "Switch" [8, 9] ["copy committed_emitted; _29 = move _30 > const 0usize"] ∧
    blockMatches f 8 "Goto" [10] ["_28 = const 0i32"] ∧
    blockMatches f 9 "Goto" [10] ["_28 = copy arc"] ∧
    blockMatches f 10 "Goto" [35] ["copy committed_emitted; _0 = (move _28, move _31)"] := by
  decide +kernel

theorem counter_drain_pass_short_read :
    let f := counter_ops_drain_batches_ops
    blockMatches f 18 "Switch" [23, 19] ["copy streaming; if move _38"] ∧
    blockMatches f 19 "Switch" [20, 21] ["copy committed_emitted", "copy capacity; _39 = move _40 >= move _41"] ∧
    blockMatches f 21 "Switch" [22, 26] ["copy consumed", "copy avail", "_42 = move _43 < move _44"] ∧
    blockMatches f 23 "Switch" [25, 24] ["copy streaming; if move _45"] ∧
    blockMatches f 24 "Goto" [25] ["stream.tail_pending = const true"] ∧
    blockMatches f 25 "Goto" [35] ["copy committed_emitted; _0 = (const 0i32, move _46)"] := by
  decide +kernel

theorem counter_drain_pass_recheck :
    let f := counter_ops_drain_batches_ops
    blockMatches f 20 "Goto" [23] [] ∧
    blockMatches f 22 "Goto" [23] [] ∧
    blockMatches f 26 "core::num::saturating_add" [27, 42]
      ["copy passes", "saturating_add(move _48, const 1usize)"] ∧
    blockMatches f 27 "rupti::counter_ops::confirm_stopped_ops" [28, 42]
      ["passes = move _47", "copy passes", "confirm_stopped_ops"] ∧
    blockMatches f 28 "Switch" [29, 36]
      ["crc = copy _51._0", "remaining = copy _51._1", "copy crc; _56 = move _57 != const 0i32"] ∧
    blockMatches f 36 "Goto" [2] ["copy remaining; avail = move _63"] := by
  decide +kernel

theorem counter_drain_pass_check_failure :
    let f := counter_ops_drain_batches_ops
    blockMatches f 29 "Switch" [31, 30] ["copy streaming; if move _58"] ∧
    blockMatches f 30 "Goto" [31] ["stream.tail_pending = const true"] ∧
    blockMatches f 31 "Switch" [32, 33] ["copy committed_emitted; _60 = move _61 > const 0usize"] ∧
    blockMatches f 32 "Goto" [34] ["_59 = const 0i32"] ∧
    blockMatches f 33 "Goto" [34] ["_59 = copy crc"] ∧
    blockMatches f 34 "Goto" [35] ["copy committed_emitted; _0 = (move _59, move _62)"] := by
  decide +kernel

theorem counter_drain_stopped_early_rearms {pc trace}
    (exitSite : pc = 5 ∨ pc = 12 ∨ pc = 23 ∨ pc = 29)
    (path : Walk counter_ops_drain_batches_ops
      (branchTarget counter_ops_drain_batches_ops pc false) trace 35) :
    ∃ b ∈ trace, containsOperand "stream.tail_pending = const true" b = true := by
  rcases exitSite with rfl | rfl | rfl | rfl <;>
    exact Flow.precedesBy _ _ _ [6, 13, 24, 30] (by decide +kernel) path

theorem counter_drain_pass_flush :
    let f := counter_ops_drain_batches_ops
    blockMatches f 37 "Switch" [40, 38] ["copy streaming; if move _64"] ∧
    blockMatches f 38 "rupti::counter_ops::flush_stopped_tail_ops" [39, 42]
      ["&mut committed_emitted", "flush_stopped_tail_ops"] ∧
    blockMatches f 40 "Goto" [41] ["copy committed_emitted; _0 = (const 0i32, move _71)"] := by
  decide +kernel

theorem counter_drain_ack_before_confirm :
    Requires counter_ops_drain_batches_ops 27 "rupti::counter_ops::confirm_stopped_ops" "rupti::counter_ops::drain_decode_ack_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 37, 38, 39, 40, 41, 42] (by decide +kernel) (by decide +kernel)

theorem counter_drain_post_ack_confirm_before_flush {trace}
    (path : Walk counter_ops_drain_batches_ops 4 trace 38) :
    ∃ b ∈ trace, b.event = "rupti::counter_ops::confirm_stopped_ops" :=
  Flow.precedes _ _ _ (List.range' 4 24 ++ [35, 41, 42]) (by decide +kernel) path

theorem counter_drain_confirm_before_retry :
    Requires counter_ops_drain_batches_ops 36 "Goto" "rupti::counter_ops::confirm_stopped_ops" :=
  requires_of_cut _ _ _ _ (List.range 28 ++ [35, 37, 38, 39, 40, 41, 42]) (by decide +kernel) (by decide +kernel)

theorem counter_drain_running_no_recheck {trace k}
    (path : Walk counter_ops_drain_batches_ops (branchTarget counter_ops_drain_batches_ops 18 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::confirm_stopped_ops" :=
  excludes_walk [23, 24, 25, 35, 41] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_ack_error_no_flush {trace k}
    (path : Walk counter_ops_drain_batches_ops (branchTarget counter_ops_drain_batches_ops 4 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::flush_stopped_tail_ops" :=
  excludes_walk [5, 6, 7, 8, 9, 10, 35, 41] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_check_error_no_flush {trace k}
    (path : Walk counter_ops_drain_batches_ops (branchTarget counter_ops_drain_batches_ops 28 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::flush_stopped_tail_ops" :=
  excludes_walk [29, 30, 31, 32, 33, 34, 35, 41] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_full_no_flush {trace k}
    (path : Walk counter_ops_drain_batches_ops (branchTarget counter_ops_drain_batches_ops 19 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::flush_stopped_tail_ops" :=
  excludes_walk [20, 23, 24, 25, 35, 41] (by decide +kernel) path (by decide +kernel)

theorem counter_drain_short_no_flush {trace k}
    (path : Walk counter_ops_drain_batches_ops (branchTarget counter_ops_drain_batches_ops 21 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::flush_stopped_tail_ops" :=
  excludes_walk [22, 23, 24, 25, 35, 41] (by decide +kernel) path (by decide +kernel)

theorem counter_confirm_query :
    let f := counter_ops_confirm_stopped_ops
    blockMatches f 0 "rupti::rm_proto::empty" [1, 24] ["check ="] ∧
    blockMatches f 1 "rupti::counter_ops::client_profiler" [2, 24]
      ["check.update = const 1u8", "check.wait = const 1u8", "check.request = const 1u8"] ∧
    blockMatches f 2 "Trait::pm_update" [3, 24] ["&mut check", "crc = TraitClause1::pm_update"] ∧
    blockMatches f 3 "Switch" [4, 8] ["copy crc; _13 = move _14 != const 0i32"] ∧
    blockMatches f 7 "Goto" [22] ["copy crc; _0 = (move _17, const 0u64)"] := by
  decide +kernel

theorem counter_confirm_overflow :
    let f := counter_ops_confirm_stopped_ops
    blockMatches f 8 "Switch" [9, 10] ["copy check.overflow; _18 = move _19 != const 0u8"] ∧
    blockMatches f 9 "Goto" [22] ["stream.overflow_pending = const true", "_0 = (const -11i32, const 0u64)"] ∧
    blockMatches f 10 "rupti::counter_ops::cursor_matches_get" [11, 24]
      ["_21 = copy (*client).stream.get", "_22 = copy check.available", "_23 = copy check.put",
       "_24 = copy (*client).stream.buf_size", "_20 = cursor_matches_get(move _21, move _22, move _23, move _24)"] ∧
    blockMatches f 11 "Switch" [12, 21] ["if move _20"] ∧
    blockMatches f 21 "Goto" [22] ["_0 = (const -11i32, const 0u64)"] := by
  decide +kernel

theorem counter_confirm_available :
    let f := counter_ops_confirm_stopped_ops
    blockMatches f 12 "Switch" [13, 19] ["copy check.available; _25 = move _26 != const 0u64"] ∧
    blockMatches f 13 "Switch" [14, 15]
      ["copy check.available; _28 = move _29 & const 31u64", "_27 = move _28 != const 0u64"] := by
  decide +kernel

theorem counter_confirm_pass_limit :
    let f := counter_ops_confirm_stopped_ops
    blockMatches f 14 "Goto" [17] [] ∧
    blockMatches f 15 "Switch" [16, 18] ["copy passes; _30 = move _31 >= read MAX_STOPPED_DRAIN_PASSES"] ∧
    blockMatches f 16 "Goto" [17] [] ∧
    blockMatches f 17 "Goto" [22] ["_0 = (const -11i32, const 0u64)"] ∧
    blockMatches f 20 "Goto" [23] ["copy check.available; _0 = (const 0i32, move _32)"] := by
  decide +kernel

theorem counter_confirm_query_before_success :
    Requires counter_ops_confirm_stopped_ops 20 "Goto" "Trait::pm_update" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 24] (by decide +kernel) (by decide +kernel)

theorem counter_confirm_overflow_before_success {trace}
    (path : Walk counter_ops_confirm_stopped_ops 0 trace 20) :
    ∃ b ∈ trace, chipCall "Switch" "copy check.overflow" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 22, 23, 24] (by decide +kernel) path

theorem counter_confirm_cursor_before_success :
    Requires counter_ops_confirm_stopped_ops 20 "Goto" "rupti::counter_ops::cursor_matches_get" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 22, 23, 24]
    (by decide +kernel) (by decide +kernel)

theorem counter_confirm_bound :
    let f := counter_ops_MAX_STOPPED_DRAIN_PASSES
    blockMatches f 0 "Return" [] ["_0 = const 16usize"] := by
  decide +kernel

theorem counter_drain_flush_pending :
    let f := counter_ops_flush_stopped_tail_ops
    blockMatches f 0 "Switch" [1, 6] ["stream.has_pending"] ∧
    blockMatches f 1 "core::slice::get_mut" [2, 15] ["copy (*emitted)"] ∧
    blockMatches f 2 "Switch" [3, 5] ["@discriminant(_6)"] ∧
    blockMatches f 3 "core::num::saturating_add" [4, 15]
      ["stream.cur_ts", "stream.cur_words", "stream.cur_sm0_parts", "(*slot) = move _11", "saturating_add(move _17, const 1usize)"] ∧
    blockMatches f 4 "Goto" [5]
      ["(*emitted) = move _16", "stream.has_pending = const false", "stream.cur_sm0_parts = const 0u32"] := by
  decide +kernel

theorem counter_drain_clean_tail_guard :
    let f := counter_ops_flush_stopped_tail_ops
    blockMatches f 6 "core::slice::is_empty" [7, 15] ["&(*out)", "_19 = core::slice"] ∧
    blockMatches f 7 "Switch" [8, 9] ["if move _19"] ∧
    blockMatches f 8 "Switch" [12, 10] ["copy (*client).stream.tail_pending; if move _21"] ∧
    blockMatches f 10 "Switch" [11, 13] ["_23 = copy (*emitted); _22 = move _23 != const 0usize"] ∧
    blockMatches f 13 "Goto" [14] ["_18 = copy (*client).stream.has_pending"] ∧
    blockMatches f 14 "Return" [] ["stream.tail_pending = move _18"] := by
  decide +kernel

theorem counter_drain_capacity_before_tail_update :
    Requires counter_ops_flush_stopped_tail_ops 14 "Return" "core::slice::is_empty" :=
  requires_of_cut _ _ _ _ (List.range 7 ++ [15]) (by decide +kernel) (by decide +kernel)

theorem counter_drain_count_before_tail_update {trace}
    (path : Walk counter_ops_flush_stopped_tail_ops
      (branchTarget counter_ops_flush_stopped_tail_ops 7 false) trace 14) :
    ∃ b ∈ trace, chipCall "Switch" "_22 = move _23 != const 0usize" b = true :=
  Flow.precedesBy _ _ _ [9, 10] (by decide +kernel) path

theorem counter_drain_zero_preserves_guard {trace}
    (path : Walk counter_ops_flush_stopped_tail_ops
      (branchTarget counter_ops_flush_stopped_tail_ops 8 true) trace 14) :
    ∃ b ∈ trace, chipCall "Goto" "_18 = const true" b = true :=
  Flow.precedesBy _ _ _ [12] (by decide +kernel) path

theorem counter_drain_nonempty_blocks_restart {trace}
    (path : Walk counter_ops_flush_stopped_tail_ops
      (branchTarget counter_ops_flush_stopped_tail_ops 10 true) trace 14) :
    ∃ b ∈ trace, chipCall "Goto" "_18 = const true" b = true :=
  Flow.precedesBy _ _ _ [11, 12] (by decide +kernel) path

theorem profiler_stop_and_disable_status :
    let f := cupti_profiler_op_stop_pm
    let d := cupti_profiler_disable_pm_slot
    (f.code[2]?).map (chipCall "rupti_cupti::profiler::stop_worker" "rc = stop_worker<'50>(move _8, const false, const false) -> bb3") = some true ∧
    (f.code[3]?).map (chipCall "Switch" "copy rc; _9 = move _10 != const 0i32; if move _9 -> bb4 else -> bb6") = some true ∧
    (f.code[4]?).map (chipCall "rupti::cupti_ops::profiler_pm_status" "copy rc; _0 = profiler_pm_status(move _11)") = some true ∧
    (d.code[0]?).map (chipCall "rupti_cupti::profiler::stop_worker" "stop_rc = stop_worker<'45>(move _4, const true, move _5) -> bb1") = some true ∧
    (d.code[16]?).map (chipCall "Switch" "copy rc; _26 = move _27 != const 0i32; if move _26 -> bb17 else -> bb21") = some true ∧
    (d.code[17]?).map (chipCall "Switch" "_30 = wrap.-(read ENODEV); _28 = move _29 != move _30; if move _28 -> bb18 else -> bb20") = some true ∧
    (d.code[18]?).map (chipCall "rupti::cupti_ops::profiler_pm_status" "copy rc; _0 = profiler_pm_status(move _31)") = some true := by
  decide +kernel

-- A busy stop can defer DMA shutdown to close only with a saved identity.
theorem profiler_disable_busy_dma_guard :
    let f := cupti_profiler_disable_pm_slot
    blockMatches cupti_profiler_EBUSY 0 "Return" [] ["_0 = const 16i32"] ∧
    blockMatches f 1 "core::cell::get" [2, 56] ["&(*slot).cfg"] ∧
    blockMatches f 2 "core::cell::get" [3, 56] ["&(*slot).ctrl"] ∧
    blockMatches f 3 "Switch" [4, 14]
      ["_17 = copy stop_rc", "_18 = wrap.-(read EBUSY); _16 = move _17 == move _18; if move _16"] ∧
    blockMatches f 4 "Switch" [5, 15] ["copy (*ctrl).dma_stream; if move _19"] ∧
    blockMatches f 5 "Switch" [6, 15] ["copy (*ctrl).running; if move _20"] ∧
    blockMatches f 6 "Switch" [7, 15] ["copy (*ctrl).peaks_ok; if move _21"] := by
  decide +kernel

theorem profiler_disable_partial_callbacks :
    let f := cupti_profiler_disable_pm_slot
    blockMatches f 7 "core::option::is_none" [8, 56]
      ["_23 = &(*cfg).reader.stream_stop_gen; _22 = is_none", "(move _23)"] ∧
    blockMatches f 8 "Switch" [9, 13] ["if move _22"] ∧
    blockMatches f 9 "core::option::is_some" [10, 56]
      ["_25 = &(*cfg).reader.close_gen; _24 = is_some", "(move _25)"] ∧
    blockMatches f 10 "Switch" [11, 12] ["if move _24"] ∧
    blockMatches f 11 "Goto" [16] ["rc = const 0i32"] ∧
    blockMatches f 15 "Goto" [16] ["rc = copy stop_rc"] := by
  decide +kernel

-- Every failed guard preserves the original errno, including EIO and ENODEV.
theorem profiler_disable_other_stop_status {pc trace}
    (guard : pc = 3 ∨ pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 8 ∨ pc = 10)
    (path : Walk cupti_profiler_disable_pm_slot (branchTarget cupti_profiler_disable_pm_slot pc false) trace 16) :
    ∃ b ∈ trace, chipCall "Goto" "rc = copy stop_rc" b = true := by
  rcases guard with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Flow.precedesBy _ _ _ [12, 13, 14, 15] (by decide +kernel) path

-- The caller never retries the unchecked stop itself or writes running.
-- After a busy worker return, only the post-release reset can clear it.
theorem profiler_disable_no_early_idle :
    cupti_profiler_disable_pm_slot.code.all (fun b =>
      b.event != "rupti_cupti::profiler::stop_stream" &&
      !containsOperand "(*ctrl).running =" b) = true := by
  decide +kernel

theorem profiler_disable_checks_before_release :
    Requires cupti_profiler_disable_pm_slot 49 "rupti_cupti::profiler::release_ring" "rupti_cupti::profiler::cleanup_status" :=
  requires_of_cut _ _ _ _ (List.range 23 ++ [47, 55, 56]) (by decide +kernel) (by decide +kernel)

private def onlyMapStatus (b : Block) : Bool :=
  !containsOperand "(*" b && (b.event == "rupti::cupti_ops::profiler_pm_status" ||
    ((b.event == "Goto" || b.event == "Return" || b.event == "UnwindResume") && !containsOperand "_0 =" b))

theorem profiler_failed_stop_no_mark_or_drain {trace k}
    (path : Walk cupti_profiler_op_stop_pm (branchTarget cupti_profiler_op_stop_pm 3 true) trace k) :
    ∀ b ∈ trace, onlyMapStatus b = true :=
  regionAll_walk [4, 5, 40, 41, 42] (by decide +kernel) path (by decide +kernel)

-- Both shutdown errors carry their original errno to the same ownership check.
theorem profiler_cleanup_direct_close_gen :
    let f := cupti_profiler_cleanup_status
    blockMatches f 0 "Switch" [1, 6] ["copy rc; _4 = move _5 == const 0i32; if move _4"] ∧
    blockMatches f 1 "Switch" [2, 7] ["copy (*ctrl).peaks_ok; if move _6"] ∧
    blockMatches f 2 "core::option::is_some" [3, 17] ["_8 = &(*cfg).reader.close_gen; _7 = is_some", "(move _8)"] ∧
    blockMatches f 3 "Switch" [4, 5] ["if move _7"] ∧
    blockMatches f 4 "Goto" [16] ["_0 = const 0i32"] ∧
    blockMatches f 16 "Return" [] [] := by
  decide +kernel

theorem profiler_cleanup_no_query_on_bound_close {trace k}
    (path : Walk cupti_profiler_cleanup_status (branchTarget cupti_profiler_cleanup_status 3 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::collector_status" :=
  excludes_walk [4, 16] (by decide +kernel) path (by decide +kernel)

theorem profiler_cleanup_probe_dispatch_part1 :
    let f := cupti_profiler_cleanup_status
    blockMatches f 5 "Goto" [7] [] ∧
    blockMatches f 6 "Goto" [7] [] ∧
    blockMatches f 7 "Switch" [8, 13]
      ["_10 = copy rc", "_11 = wrap.-(read ENODEV); _9 = move _10 == move _11; if move _9"] ∧
    blockMatches f 8 "Switch" [14, 9] ["copy (*ctrl).peaks_ok; if move _12"] ∧
    blockMatches f 9 "rupti_cupti::profiler::legacy_collector_missing" [10, 17]
      ["&(*cfg); _13 = legacy_collector_missing"] := by
  decide +kernel

theorem profiler_cleanup_probe_dispatch_part2 :
    let f := cupti_profiler_cleanup_status
    blockMatches f 10 "Switch" [11, 12] ["if move _13"] ∧
    blockMatches f 11 "Goto" [16] ["_0 = wrap.-(read ENODEV)"] ∧
    blockMatches f 12 "Goto" [14] [] ∧
    blockMatches f 13 "Goto" [14] [] ∧
    blockMatches f 14 "rupti_cupti::profiler::collector_status" [15, 17]
      ["copy (*cfg).device; _0 = collector_status"] := by
  decide +kernel

theorem profiler_legacy_probe_before_loss :
    Requires cupti_profiler_cleanup_status 11 "Goto" "rupti_cupti::profiler::legacy_collector_missing" :=
  requires_of_cut _ _ _ _ (List.range 10 ++ List.range' 13 5) (by decide +kernel) (by decide +kernel)

theorem profiler_legacy_snapshot_status :
    let f := cupti_profiler_legacy_collector_missing
    (f.code[0]?).map (chipCall "core::option::is_none" "&(*cfg).reader.full; _2 = is_none") = some true ∧
    (f.code[1]?).map (chipCall "Switch" "if move _2 -> bb2 else -> bb6") = some true ∧
    (f.code[2]?).map (chipCall "core::option::is_none" "&(*cfg).reader.basic; _4 = is_none") = some true ∧
    (f.code[3]?).map (chipCall "Switch" "if move _4 -> bb4 else -> bb5") = some true ∧
    (f.code[4]?).map (containsOperand "_0 = const false") = some true ∧
    (f.code[4]?).map Block.next = some [10] ∧
    (f.code[5]?).map Block.next = some [7] ∧ (f.code[6]?).map Block.next = some [7] ∧
    (f.code[7]?).map (containsOperand "snapshot = impl_Default_for_FullSnapshot::default() -> bb8") = some true ∧
    (f.code[8]?).map (chipCall "rupti_cupti::profiler::take_snapshot" "_7 = take_snapshot") = some true ∧
    (f.code[8]?).map (containsOperand "_10 = copy (*cfg).device") = some true ∧
    (f.code[8]?).map Block.next = some [9, 11] ∧
    (f.code[9]?).map (containsOperand "_13 = wrap.-(read ENODEV); _0 = move _7 == move _13") = some true := by
  decide +kernel

theorem profiler_legacy_snapshot_callbacks :
    let f := cupti_profiler_take_snapshot
    (f.code[1]?).map (containsOperand "full = copy ((*reader).full as variant Option::Some)._0") = some true ∧
    (f.code[1]?).map (chipCall "Indirect" "_0 = (move _6)(move _7, move _8, move _9)") = some true ∧
    (f.code[4]?).map (containsOperand "basic_fn = copy ((*reader).basic as variant Option::Some)._0") = some true ∧
    (f.code[5]?).map (chipCall "Indirect" "rc = (move _14)(move _15, move _16, move _17)") = some true ∧
    (f.code[18]?).map (containsOperand "_0 = copy rc") = some true := by
  decide +kernel

theorem profiler_disable_loss_dispatch_part1 :
    let f := cupti_profiler_disable_pm_slot
    blockMatches f 20 "Goto" [22] [] ∧
    blockMatches f 21 "Goto" [22] [] ∧
    blockMatches f 22 "rupti_cupti::profiler::cleanup_status" [23, 56]
      ["copy rc; owner = cleanup_status"] := by
  decide +kernel

theorem profiler_disable_loss_dispatch_part2 :
    let f := cupti_profiler_disable_pm_slot
    blockMatches f 23 "Switch" [24, 43] ["copy owner; _36 = move _37 == const 0i32"] ∧
    blockMatches f 24 "Switch" [25, 27] ["copy rc; _38 = move _39 != const 0i32"] ∧
    blockMatches f 25 "rupti::cupti_ops::profiler_pm_status" [26, 56]
      ["copy rc; _0 = profiler_pm_status"] ∧
    blockMatches f 43 "Switch" [44, 48]
      ["_63 = copy owner", "_64 = wrap.-(read ENODEV); _62 = move _63 != move _64"] ∧
    blockMatches f 44 "rupti::cupti_ops::profiler_pm_status" [45, 56]
      ["copy owner; _0 = profiler_pm_status"] := by
  decide +kernel

theorem profiler_failed_disable_no_release_or_close {pc trace k} (retry : pc = 17 ∨ pc = 24 ∨ pc = 43)
    (path : Walk cupti_profiler_disable_pm_slot (branchTarget cupti_profiler_disable_pm_slot pc true) trace k) :
    ∀ b ∈ trace, onlyMapStatus b = true := by
  rcases retry with rfl | rfl | rfl <;>
    exact regionAll_walk [18, 19, 25, 26, 44, 45, 46, 47, 55, 56] (by decide +kernel) path (by decide +kernel)

theorem profiler_disable_close_status_part1 :
    let f := cupti_profiler_disable_pm_slot
    blockMatches f 27 "rupti_cupti::profiler::close_reader" [28, 56]
      ["(*ctrl).pending_close = const true", "_44 = &(*ctrl)", "_45 = copy (*cfg).device; close_rc = close_reader", "(move _42, move _44, move _45)"] ∧
    blockMatches f 28 "Switch" [29, 37]
      ["_47 = copy close_rc", "_48 = wrap.-(read ENODEV); _46 = move _47 == move _48"] ∧
    blockMatches f 29 "rupti_cupti::profiler::cleanup_status" [30, 56]
      ["copy close_rc; status = cleanup_status"] ∧
    blockMatches f 30 "Switch" [31, 36]
      ["_54 = copy status", "_55 = wrap.-(read ENODEV); _53 = move _54 != move _55"] ∧
    blockMatches f 31 "Switch" [32, 33] ["copy status; _57 = move _58 == const 0i32"] := by
  decide +kernel

theorem profiler_disable_close_status_part2 :
    let f := cupti_profiler_disable_pm_slot
    blockMatches f 32 "Goto" [34] ["_56 = copy close_rc"] ∧
    blockMatches f 33 "Goto" [34] ["_56 = copy status"] ∧
    blockMatches f 34 "rupti::cupti_ops::profiler_pm_status" [35, 56]
      ["_0 = profiler_pm_status(move _56)"] ∧
    blockMatches f 37 "Switch" [38, 41] ["copy close_rc; _59 = move _60 != const 0i32"] ∧
    blockMatches f 38 "rupti::cupti_ops::profiler_pm_status" [39, 56]
      ["copy close_rc; _0 = profiler_pm_status"] := by
  decide +kernel

-- Both an inconclusive recheck and an ordinary close error preserve the ring and handle.
theorem profiler_close_retry_keeps_handle {pc trace k} (retry : pc = 30 ∨ pc = 37)
    (path : Walk cupti_profiler_disable_pm_slot (branchTarget cupti_profiler_disable_pm_slot pc true) trace k) :
    ∀ b ∈ trace, (b.event == "Switch" || onlyMapStatus b) = true := by
  rcases retry with rfl | rfl <;>
    exact regionAll_walk [31, 32, 33, 34, 35, 38, 39, 40, 46, 47, 55, 56] (by decide +kernel) path (by decide +kernel)

theorem profiler_disable_lost_no_close {trace k}
    (path : Walk cupti_profiler_disable_pm_slot (branchTarget cupti_profiler_disable_pm_slot 43 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::close_reader" :=
  excludes_walk (List.range' 48 9) (by decide +kernel) path (by decide +kernel)

theorem profiler_disable_resets_local_state_part1 :
    let f := cupti_profiler_disable_pm_slot
    blockMatches f 36 "Goto" [42] [] ∧
    blockMatches f 41 "Goto" [42] [] ∧
    blockMatches f 42 "Goto" [49] [] ∧
    blockMatches f 48 "Goto" [49] [] ∧
    blockMatches f 49 "rupti_cupti::profiler::release_ring" [50, 56] [] := by
  decide +kernel

theorem profiler_disable_resets_local_state_part2 :
    let f := cupti_profiler_disable_pm_slot
    blockMatches f 50 "rupti_cupti::profiler::new" [51, 56]
      ["_68 = rupti_cupti::profiler::{CtrlState}::new()"] ∧
    blockMatches f 51 "core::cell::get" [52, 56] ["&(*slot).ctrl; _69 ="] ∧
    blockMatches f 52 "core::ptr::null_mut" [53, 56]
      ["(*_69) = move _68", "&(*slot).object", "_73 = null_mut"] ∧
    blockMatches f 53 "core::sync::atomic::store" [54, 56] ["move _72, move _73, move _74"] ∧
    blockMatches f 54 "Goto" [55] ["_0 = const 0i32"] := by
  decide +kernel

-- The only paths to release are confirmed loss, successful close, or loss confirmed after close.
theorem profiler_disable_release_authorized {trace}
    (path : Walk cupti_profiler_disable_pm_slot 0 trace 49) :
    ∃ b ∈ trace, (b.event == "Switch" &&
      (b.next == [44, 48] || b.next == [38, 41] || b.next == [31, 36])) = true :=
  Flow.precedesBy _ _ _ (List.range 31 ++ [37, 43, 46, 47, 55, 56]) (by decide +kernel) path

theorem profiler_disable_loss_releases_ring {pc trace} (loss : pc = 48 ∨ pc = 36 ∨ pc = 41)
    (path : Walk cupti_profiler_disable_pm_slot pc trace 55) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::release_ring" := by
  rcases loss with rfl | rfl | rfl <;>
    exact Flow.precedes _ _ _ [36, 41, 42, 48, 49] (by decide +kernel) path

theorem profiler_disable_loss_frees_slot {pc trace} (loss : pc = 48 ∨ pc = 36 ∨ pc = 41)
    (path : Walk cupti_profiler_disable_pm_slot pc trace 55) :
    ∃ b ∈ trace, b.event = "core::sync::atomic::store" := by
  rcases loss with rfl | rfl | rfl <;>
    exact Flow.precedes _ _ _ [36, 41, 42, 48, 49, 50, 51, 52, 53, 56] (by decide +kernel) path

theorem profiler_stop_skip_no_collect {trace k}
    (path : Walk «cupti_profiler_op_stop_pm»
      (branchTarget «cupti_profiler_op_stop_pm» 22 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::collect_sample" :=
  excludes_walk ([33] ++ List.range' 35 8) (by decide +kernel) path (by decide +kernel)

theorem profiler_stop_pending_no_drain {trace k}
    (path : Walk cupti_profiler_op_stop_pm (branchTarget cupti_profiler_op_stop_pm 9 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::pull_dma_samples" :=
  excludes_walk (List.range' 13 30) (by decide +kernel) path (by decide +kernel)

theorem profiler_stop_dma_before_peaks {trace}
    (path : Walk cupti_profiler_op_stop_pm (branchTarget cupti_profiler_op_stop_pm 10 false) trace 36) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::pull_dma_samples" :=
  Flow.precedes _ _ _ [11] (by decide +kernel) path

theorem profiler_stop_snapshot_before_peaks {trace}
    (path : Walk cupti_profiler_op_stop_pm (branchTarget cupti_profiler_op_stop_pm 24 false) trace 36) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::collect_sample" :=
  Flow.precedes _ _ _ [26] (by decide +kernel) path

theorem profiler_release_clears_dma :
    (cupti_profiler_release_ring.code[19]?).map (chipCall "core::sync::atomic::store"
      "(*ctrl).dma_stream = const false; (*ctrl).dma_more = const false") = some true := by
  decide +kernel

theorem profiler_stop_drain_dispatch :
    let f := cupti_profiler_op_stop_pm
    blockMatches f 7 "rupti_cupti::profiler::has_confirmed_samples" [8, 42]
      ["_19 = copy (*ctrl_16).dma_stream", "_20 = copy (*ctrl_16).peak_pending",
       "_22 = &(*slot_3)", "_23 = &(*ctrl_16)", "_21 = has_confirmed_samples<'60, '61>(move _22, move _23)"] ∧
    blockMatches f 8 "Switch" [9, 14]
      ["_15 = (move _19, move _20, move _21)", "dma_stream = copy _15._0", "peak_pending = copy _15._1",
       "confirmed = copy _15._2", "copy dma_stream; if move _25"] ∧
    blockMatches f 9 "Switch" [13, 10] ["copy peak_pending; if move _26"] ∧
    blockMatches f 10 "Switch" [13, 11] ["copy confirmed; if move _27"] ∧
    (f.code[11]?).map Block.event = some "rupti_cupti::profiler::pull_dma_samples" := by
  decide +kernel

theorem profiler_stop_confirmation_before_pull :
    Requires cupti_profiler_op_stop_pm 11 "rupti_cupti::profiler::pull_dma_samples"
      "rupti_cupti::profiler::has_confirmed_samples" :=
  requires_of_cut _ _ _ _ (List.range 8 ++ [39, 40, 41, 42]) (by decide +kernel) (by decide +kernel)

-- The confirmed edge cannot pull or assign the pending bit. The common
-- refresh guard below reads that same bit, clear for confirmed samples.
theorem profiler_stop_confirmed_preserves_batch {trace k}
    (path : Walk cupti_profiler_op_stop_pm (branchTarget cupti_profiler_op_stop_pm 10 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::pull_dma_samples" &&
      !containsOperand ".peak_pending =" b) = true :=
  regionAll_walk (List.range' 13 30) (by decide +kernel) path (by decide +kernel)

-- Both the skipped and the completed pull join at the same pending test.
theorem profiler_stop_peak_dispatch :
    let f := cupti_profiler_op_stop_pm
    (f.code[35]?).map (chipCall "Switch" "copy (*ctrl_33).peak_pending; if move _60 -> bb36 else -> bb38") = some true ∧
    (f.code[36]?).map (chipCall "rupti_cupti::profiler::refresh_lts_peak"
      "(*ctrl_33); storage_live(_63); _63 = copy (*cfg).device; _61 = refresh_lts_peak") = some true ∧
    (f.code[36]?).map Block.next = some [37, 42] ∧
    (f.code[38]?).map (containsOperand "_0 = copy err") = some true := by
  decide +kernel

theorem profiler_stop_no_peaks {trace k}
    (path : Walk cupti_profiler_op_stop_pm (branchTarget cupti_profiler_op_stop_pm 35 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::refresh_lts_peak" :=
  excludes_walk [38, 41] (by decide +kernel) path (by decide +kernel)

theorem profiler_stop_after_refresh_preserves_pending {trace k}
    (path : Walk cupti_profiler_op_stop_pm 37 trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [37, 38, 41] (by decide +kernel) path (by decide +kernel)

-- Stop and Decode use the same identity guard. Check the returned array indices
-- independently of the branch tests and the writes they dominate.
theorem profiler_refresh_identity :
    let f := cupti_profiler_refresh_lts_peak
    (f.code[0]?).map (chipCall "rupti_cupti::profiler::image_peaks" "_7 = image_peaks(move _8) -> bb1") = some true ∧
    (f.code[1]?).map (chipCall "Switch" "@discriminant(_7); switch move _9 -> 0isize: bb2, 1isize: bb9") = some true ∧
    (f.code[2]?).map (containsOperand "peaks = copy (_7 as variant Result::Ok)._0; _6 = copy peaks") = some true ∧
    (f.code[2]?).map (containsOperand "dram = copy _6[const 0usize]; storage_live(lts); lts = copy _6[const 1usize]; storage_live(generation); generation = copy _6[const 2usize]") = some true := by
  decide +kernel

theorem profiler_refresh_match_dispatch :
    let f := cupti_profiler_refresh_lts_peak
    (f.code[2]?).map (chipCall "Switch"
      "copy generation; storage_live(_15); _15 = copy (*ctrl).peak_gen; _13 = move _14 != move _15; if move _13 -> bb3 else -> bb4") = some true ∧
    (f.code[4]?).map (chipCall "Switch"
      "copy dram; storage_live(_18); _18 = copy (*ctrl).peak_dram_bps; _16 = move _17 != move _18; if move _16 -> bb5 else -> bb7") = some true ∧
    (f.code[3]?).map Block.next = some [6] ∧ (f.code[5]?).map Block.next = some [6] ∧
    (f.code[6]?).map (containsOperand "_0 = const 27i32") = some true ∧
    (f.code[7]?).map (chipCall "core::cmp::impls::max"
      "copy (*ctrl).peak_lts_sps; storage_live(_21); _21 = copy lts; _19 = impl_Ord_for_u64::max(move _20, move _21) -> bb8") = some true ∧
    (f.code[8]?).map (containsOperand "(*ctrl).peak_lts_sps = move _19; storage_dead(_19); (*ctrl).peak_pending = const false; _0 = const 0i32") = some true := by
  decide +kernel

theorem profiler_refresh_checks_before_update {pc trace} (site : pc = 7 ∨ pc = 8)
    (path : Walk cupti_profiler_refresh_lts_peak 0 trace pc) :
    (∃ b ∈ trace, chipCall "Switch" "copy (*ctrl).peak_gen" b = true) ∧
    (∃ b ∈ trace, chipCall "Switch" "copy (*ctrl).peak_dram_bps" b = true) := by
  rcases site with rfl | rfl <;>
    exact ⟨Flow.precedesBy _ _ _ [0, 1, 2, 9, 10, 11, 12, 13] (by decide +kernel) path,
      Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 6, 9, 10, 11, 12, 13] (by decide +kernel) path⟩

theorem profiler_refresh_mismatch_preserves_pending {pc trace k} (gate : pc = 2 ∨ pc = 4)
    (path : Walk cupti_profiler_refresh_lts_peak (branchTarget cupti_profiler_refresh_lts_peak pc true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b &&
      (!containsOperand "_0 =" b || containsOperand "_0 = const 27i32" b)) = true := by
  rcases gate with rfl | rfl <;>
    exact regionAll_walk [3, 5, 6, 11] (by decide +kernel) path (by decide +kernel)

theorem profiler_refresh_error_preserves_pending {trace k}
    (path : Walk cupti_profiler_refresh_lts_peak 9 trace k) :
    ∀ b ∈ trace, ((b.event == "rupti::cupti_ops::profiler_pm_status" &&
      b.operations == "storage_live(rc); rc = copy (_7 as variant Result::Err)._0; storage_live(_12); _12 = copy rc; _0 = profiler_pm_status(move _12) -> bb10 (unwind: bb13);") ||
      ((b.event == "Goto" || b.event == "Return" || b.event == "UnwindResume") &&
      !containsOperand "(*" b && !containsOperand "_0 =" b)) = true :=
  regionAll_walk [9, 10, 11, 13] (by decide +kernel) path (by decide +kernel)

theorem profiler_session_serial_before_hash :
    Requires cupti_profiler_next_session_id 11 "rupti::cupti_ops::fnv1a_bytes" "rupti_cupti::ffi::next_serial" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 17] (by decide +kernel) (by decide +kernel)

theorem profiler_session_clock_before_hash :
    Requires cupti_profiler_next_session_id 11 "rupti::cupti_ops::fnv1a_bytes" "rupti_cupti::ffi::clock_ns" :=
  requires_of_cut _ _ _ _ (List.range 9 ++ [17]) (by decide +kernel) (by decide +kernel)

theorem profiler_session_hash_before_id :
    Requires cupti_profiler_next_session_id 12 "core::cmp::impls::max" "rupti::cupti_ops::fnv1a_bytes" :=
  requires_of_cut _ _ _ _ (List.range 12 ++ [17]) (by decide +kernel) (by decide +kernel)

theorem profiler_session_tag_layout :
    let f := cupti_profiler_next_session_id
    (cupti_profiler_SESSION_UNBOUNDED.code[1]?).map
      (containsOperand "_0 = const 1u32 wrap.<< const 31i32") = some true ∧
    (cupti_profiler_SESSION_ID_MASK.code[0]?).map
      (containsOperand "_0 = ~(read SESSION_UNBOUNDED)") = some true ∧
    (f.code[1]?).map (chipCall "core::num::to_le_bytes" "&PROFILERS") = some true ∧
    (f.code[2]?).map Block.event = some "core::slice::copy_from_slice" ∧
    (f.code[3]?).map (containsOperand "Range { start: const 8usize, end: const 16usize }") = some true ∧
    (f.code[5]?).map (chipCall "core::num::to_le_bytes" "cast<u64>(move _27)") = some true ∧
    (f.code[6]?).map Block.event = some "core::slice::copy_from_slice" ∧
    (f.code[7]?).map (containsOperand "RangeFrom { start: const 16usize }") = some true ∧
    (f.code[8]?).map (chipCall "rupti_cupti::ffi::clock_ns"
      "_37 = clock_ns(read rupti_cupti::profiler::CLOCK_MONOTONIC)") = some true ∧
    (f.code[9]?).map (chipCall "core::num::to_le_bytes" "to_le_bytes(move _37)") = some true ∧
    (f.code[10]?).map Block.event = some "core::slice::copy_from_slice" ∧
    (f.code[11]?).map (containsOperand "24usize>(move _42)") = some true ∧
    (f.code[12]?).map (containsOperand "move _40 & read SESSION_ID_MASK") = some true ∧
    (f.code[12]?).map (containsOperand "max(move _39, const 1u32)") = some true ∧
    (f.code[13]?).map (chipCall "Switch" "copy unbounded; if move _44 -> bb14 else -> bb15") = some true ∧
    (f.code[14]?).map (containsOperand "copy id; _0 = move _45 | read SESSION_UNBOUNDED") = some true ∧
    (f.code[15]?).map (containsOperand "_0 = copy id") = some true := by
  decide +kernel

theorem profiler_auto_open_requires_peak_query_part1 :
    let f := cupti_profiler_try_auto_open
    blockMatches f 0 "rupti_cupti::ffi::load_rupti_sym" [1, 53] ["&SYM_PEAKS", "_7 = rupti_cupti::ffi::load_rupti_sym"] ∧
    blockMatches f 1 "core::ptr::mut_ptr::is_null" [2, 53] ["_6 = core", "(move _7)"] ∧
    blockMatches f 2 "Switch" [3, 6] ["has_peaks = ~(move _6)", "_12 = copy has_peaks; if move _12"] ∧
    blockMatches f 3 "rupti_cupti::ffi::load_rupti_sym" [4, 53] ["&SYM_AUTO_OPEN_PEAKS", "_13 = rupti_cupti::ffi::load_rupti_sym"] := by
  decide +kernel

theorem profiler_auto_open_requires_peak_query_part2 :
    let f := cupti_profiler_try_auto_open
    blockMatches f 4 "rupti_cupti::fn_from_ptr" [5, 53] ["_11 = fn_from_ptr", "(move _13)"] ∧
    blockMatches f 5 "Goto" [7] [] ∧
    blockMatches f 6 "Goto" [7] ["_11 = Option::None"] ∧
    blockMatches f 7 "rupti_cupti::ffi::load_rupti_sym" [8, 53] ["(*r).auto_open_peaks = move _11"] := by
  decide +kernel

theorem profiler_resolve_generation_callbacks_part1 :
    let f := cupti_profiler_try_auto_open
    blockMatches f 7 "rupti_cupti::ffi::load_rupti_sym" [8, 53]
      ["(*r).auto_open_peaks = move _11", "&SYM_CLOSE_GEN"] ∧
    blockMatches f 8 "rupti_cupti::fn_from_ptr" [9, 53] ["_17 = fn_from_ptr"] ∧
    blockMatches f 9 "rupti_cupti::ffi::load_rupti_sym" [10, 53]
      ["close_gen = move _17", "&SYM_STREAM_START_GEN"] ∧
    blockMatches f 10 "rupti_cupti::fn_from_ptr" [11, 53] ["_22 = fn_from_ptr"] := by
  decide +kernel

theorem profiler_resolve_generation_callbacks_part2 :
    let f := cupti_profiler_try_auto_open
    blockMatches f 11 "rupti_cupti::ffi::load_rupti_sym" [12, 53]
      ["(*r).stream_start_gen = move _22", "&SYM_STREAM_STOP_GEN"] ∧
    blockMatches f 12 "rupti_cupti::fn_from_ptr" [13, 53] ["_27 = fn_from_ptr"] ∧
    blockMatches f 13 "rupti_cupti::ffi::load_rupti_sym" [14, 53]
      ["(*r).stream_stop_gen = move _27", "&SYM_STREAM_DRAIN_GEN"] ∧
    blockMatches f 14 "rupti_cupti::fn_from_ptr" [15, 53] ["_32 = fn_from_ptr"] ∧
    blockMatches f 15 "rupti_cupti::ffi::load_rupti_sym" [16, 53] ["(*r).stream_drain_gen = move _32", "&SYM_AUTO_OPEN"] := by
  decide +kernel

theorem profiler_open_reader_passes_peaks :
    let f := cupti_profiler_open_reader
    blockMatches f 39 "Switch" [40, 44] ["_54 = copy rc", "_55 = wrap.-(read ENODEV); _53 = move _54 == move _55"] ∧
    blockMatches f 40 "rupti_cupti::profiler::try_auto_open" [41, 82] ["_59 = copy ordinal", "_60 = &two-phase-mut (*peaks)", "try_auto_open", "(move _57, move _59, move _60)"] ∧
    blockMatches f 41 "Switch" [42, 43] ["rc = move _56", "copy rc; _61 = move _62 == const -17i32"] ∧
    blockMatches f 42 "Goto" [74] ["_0 = const 13i32"] ∧
    blockMatches f 45 "rupti_cupti::profiler::owns_collector" [46, 82] ["copy r; (*cfg).reader = move _63"] := by
  decide +kernel

theorem profiler_ownership_includes_generation_only :
    let f := cupti_profiler_owns_collector
    blockMatches f 0 "core::option::is_some" [1, 6] ["&(*self).close; _2 = is_some"] ∧
    blockMatches f 1 "Switch" [2, 3] ["if move _2"] ∧
    blockMatches f 2 "Goto" [5] ["_0 = const true"] ∧
    blockMatches f 3 "core::option::is_some" [4, 6] ["&(*self).close_gen; _0 = is_some"] := by
  decide +kernel

theorem profiler_supported_query :
    let f := cupti_profiler_open_reader
    blockMatches f 58 "Switch" [59, 76] ["copy supported", "< const 0i32"] ∧
    blockMatches f 59 "core::option::is_some" [60, 82] ["&r.close;"] ∧
    blockMatches f 60 "Switch" [61, 62] ["if move _86"] ∧
    blockMatches f 62 "core::option::is_some" [63, 82] ["&r.close_gen;"] ∧
    blockMatches f 63 "Switch" [64, 71] ["if move _88"] ∧
    blockMatches f 65 "rupti_cupti::profiler::capture_owned_peaks" [66, 82] ["capture_owned_peaks"] ∧
    blockMatches f 67 "rupti_cupti::profiler::retry_pending_close" [68, 82] ["pending_close = const true", "retry_pending_close"] ∧
    blockMatches f 76 "Goto" [77] ["copy supported", "(*ctrl).available = copy (*ctrl).available &"] := by
  decide +kernel

theorem profiler_existing_reader_not_published {trace k}
    (path : Walk cupti_profiler_open_reader (branchTarget cupti_profiler_open_reader 41 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [42, 74, 75, 81] (by decide +kernel) path (by decide +kernel)

theorem profiler_generation_only_requires_atomic_open :
    let f := cupti_profiler_try_auto_open
    blockMatches f 19 "core::option::is_none" [20, 53] ["&stop", "_50 = is_none"] ∧
    blockMatches f 20 "Switch" [21, 29] ["if move _50"] ∧
    blockMatches f 21 "core::option::is_none" [22, 53] ["&close_gen", "_52 = is_none"] ∧
    blockMatches f 22 "Switch" [23, 24] ["if move _52"] ∧
    blockMatches f 24 "core::option::is_none" [25, 53] ["&(*r).auto_open_peaks", "_54 = is_none"] ∧
    blockMatches f 25 "Switch" [26, 28] ["if move _54"] ∧
    blockMatches f 27 "Goto" [51] ["_0 = wrap.-(read ENODEV)"] := by
  decide +kernel

theorem profiler_open_peaks_callback_part1 :
    let f := cupti_profiler_try_auto_open
    blockMatches f 30 "Switch" [31, 42] ["@discriminant((*r).auto_open_peaks)", "1isize: bb31, otherwise: bb42"] ∧
    blockMatches f 31 "Indirect" [32, 53] ["((*r).auto_open_peaks as variant Option::Some)", "_61 = copy ordinal", "_62 = &raw mut (*peaks); status = (move _60)(move _61, move _62)"] ∧
    blockMatches f 32 "Switch" [33, 40] ["copy status; _63 = move _64 == const 0i32"] ∧
    blockMatches f 33 "Assert" [34, 53] ["_67 = const 2usize"] := by
  decide +kernel

theorem profiler_open_peaks_callback_part2 :
    let f := cupti_profiler_try_auto_open
    blockMatches f 34 "Switch" [35, 39] ["copy (*peaks)[copy _67]; _65 = move _66 == const 0u64"] ∧
    blockMatches f 35 "Switch" [36, 38] ["@discriminant(stop)"] ∧
    blockMatches f 36 "Indirect" [37, 53] ["_72 = copy stop_fn", "_73 = copy ordinal; _71 = (move _72)(move _73)"] ∧
    blockMatches f 37 "Goto" [38] [] ∧
    blockMatches f 38 "Goto" [50] ["_0 = wrap.-(read ENODEV)"] ∧
    blockMatches f 39 "Goto" [41] [] ∧
    blockMatches f 40 "Goto" [41] [] ∧
    blockMatches f 41 "Goto" [45] ["rc = copy status"] := by
  decide +kernel

theorem profiler_open_fallback_and_publication_part1 :
    let f := cupti_profiler_try_auto_open
    blockMatches f 42 "Switch" [43, 49] ["@discriminant(start)"] ∧
    blockMatches f 43 "Indirect" [44, 53] ["copy ordinal; rc = (move _76)(move _77)"] ∧
    blockMatches f 44 "Goto" [45] [] ∧
    blockMatches f 45 "Switch" [46, 47] ["copy rc; _78 = move _79 == const 0i32"] := by
  decide +kernel

theorem profiler_open_fallback_and_publication_part2 :
    let f := cupti_profiler_try_auto_open
    blockMatches f 46 "Goto" [48] ["(*r).close = move _80", "copy close_gen; (*r).close_gen = move _81"] ∧
    blockMatches f 47 "Goto" [48] [] ∧
    blockMatches f 48 "Goto" [52] ["_0 = copy rc"] ∧
    blockMatches f 49 "Goto" [50] ["_0 = wrap.-(read ENODEV)"] := by
  decide +kernel

theorem profiler_zero_generation_close_before_return {trace}
    (path : Walk cupti_profiler_try_auto_open (branchTarget cupti_profiler_try_auto_open 35 true) trace 52) :
    ∃ b ∈ trace, chipCall "Indirect" "_72 = copy stop_fn" b = true :=
  Flow.precedesBy _ _ _ [36] (by decide +kernel) path

theorem profiler_failed_open_no_ownership {trace k}
    (path : Walk cupti_profiler_try_auto_open (branchTarget cupti_profiler_try_auto_open 45 false) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [47, 48, 52] (by decide +kernel) path (by decide +kernel)

theorem profiler_generation_backend_arguments_part1 :
    let f := cupti_profiler_start_continuous_backend
    blockMatches f 1 "core::cell::get" [2, 45] ["&(*slot).ctrl; _16 ="] ∧
    blockMatches f 2 "rupti_cupti::profiler::owns_collector" [3, 45] ["_18 = copy (*ctrl_15).peak_gen", "_19 = copy (*ctrl_15).config.mask", "_14 = (move _18, move _19)",
       "generation = copy _14._0", "required_mask = copy _14._1", "&reader"] ∧
    blockMatches f 3 "Switch" [4, 9] ["copy owned; if move _23"] ∧
    blockMatches f 9 "Goto" [10] ["dma = const false"] := by
  decide +kernel

theorem profiler_generation_backend_arguments_part2 :
    let f := cupti_profiler_start_continuous_backend
    blockMatches f 10 "rupti::cupti_ops::profiler_backend_status" [11, 45] ["copy owned", "copy dma"] ∧
    blockMatches f 11 "Switch" [12, 13] ["copy status; _30 = move _31 != const 0i32"] ∧
    blockMatches f 13 "Switch" [14, 30] ["copy dma; if move _32"] ∧
    blockMatches f 20 "rupti_cupti::profiler::start_stream" [21, 45]
      ["_43 = copy device", "_44 = copy interval", "_45 = copy generation",
       "_46 = copy required_mask; rc = start_stream", "(move _41, move _43, move _44, move _45, move _46)"] := by
  decide +kernel

theorem profiler_start_generation_callback_part1 :
    let f := cupti_profiler_start_stream
    blockMatches f 0 "Switch" [1, 4] ["copy generation; _6 = move _7 != const 0u64"] ∧
    blockMatches f 1 "Switch" [2, 5]
      ["@discriminant((*reader).stream_start_gen)", "1isize: bb2, otherwise: bb5"] ∧
    blockMatches f 2 "Indirect" [3, 10]
      ["_10 = copy start_gen", "_11 = copy device", "_12 = copy interval", "_13 = copy generation",
       "_14 = copy required_mask; _0 = (move _10)(move _11, move _12, move _13, move _14)"] ∧
    blockMatches f 3 "Goto" [9] [] := by
  decide +kernel

theorem profiler_start_generation_callback_part2 :
    let f := cupti_profiler_start_stream
    blockMatches f 4 "Goto" [5] [] ∧
    blockMatches f 5 "Switch" [6, 7, 11] ["@discriminant((*reader).stream_start)"] ∧
    blockMatches f 6 "Goto" [9] ["_0 = const -38i32"] ∧
    blockMatches f 7 "Indirect" [8, 10] ["copy interval; _0 = (move _17)(move _18, move _19)"] := by
  decide +kernel

theorem profiler_stop_stream_generation_callback_part1 :
    let f := cupti_profiler_stop_stream
    blockMatches f 0 "Switch" [1, 4] ["copy generation; _4 = move _5 != const 0u64"] ∧
    blockMatches f 1 "Switch" [2, 5]
      ["@discriminant((*reader).stream_stop_gen)", "1isize: bb2, otherwise: bb5"] ∧
    blockMatches f 2 "Indirect" [3, 10]
      ["((*reader).stream_stop_gen as variant Option::Some)", "_9 = copy device", "_10 = copy generation; _0 = (move _8)(move _9, move _10)"] := by
  decide +kernel

theorem profiler_stop_stream_generation_callback_part2 :
    let f := cupti_profiler_stop_stream
    blockMatches f 3 "Goto" [9] [] ∧
    blockMatches f 4 "Goto" [5] [] ∧
    blockMatches f 5 "Switch" [6, 7, 11] ["@discriminant((*reader).stream_stop)"] ∧
    blockMatches f 7 "Indirect" [8, 10] ["copy device; _0 = (move _13)(move _14)"] := by
  decide +kernel

theorem profiler_close_reader_generation_callback :
    let f := cupti_profiler_close_reader
    blockMatches f 0 "Switch" [1, 4] ["copy (*ctrl).peaks_ok; if move _4"] ∧
    blockMatches f 1 "Switch" [2, 4]
      ["@discriminant((*reader).close_gen)", "1isize: bb2, otherwise: bb4"] ∧
    blockMatches f 2 "Indirect" [3, 9]
      ["((*reader).close_gen as variant Option::Some)", "_8 = copy ordinal", "_9 = copy (*ctrl).peak_gen; _0 = (move _7)(move _8, move _9)"] ∧
    blockMatches f 3 "Goto" [8] [] ∧
    blockMatches f 4 "Switch" [5, 6, 10] ["@discriminant((*reader).close)"] ∧
    blockMatches f 6 "Indirect" [7, 9] ["copy ordinal; _0 = (move _12)(move _13)"] := by
  decide +kernel

-- Both successful stop and the guarded busy path select the same bound close.
theorem profiler_disable_partial_close_dispatch :
    let d := cupti_profiler_disable_pm_slot
    branchTarget d 3 true = 4 ∧ branchTarget d 4 true = 5 ∧
    branchTarget d 5 true = 6 ∧ branchTarget d 6 true = 7 ∧
    branchTarget d 8 true = 9 ∧ branchTarget d 10 true = 11 ∧
    blockMatches d 11 "Goto" [16] ["rc = const 0i32"] ∧
    branchTarget d 16 false = 21 := by
  decide +kernel

theorem profiler_disable_bound_close_dispatch :
    let d := cupti_profiler_disable_pm_slot
    let c := cupti_profiler_cleanup_status
    let r := cupti_profiler_close_reader
    branchTarget d 16 false = 21 ∧
    branchTarget c 0 true = 1 ∧ branchTarget c 1 true = 2 ∧ branchTarget c 3 true = 4 ∧
    branchTarget d 23 true = 24 ∧ branchTarget d 24 false = 27 ∧
    branchTarget r 0 true = 1 ∧ branchTarget r 1 true = 2 ∧
    (r.code[2]?).map (chipCall "Indirect" "copy (*ctrl).peak_gen") = some true := by
  decide +kernel

theorem profiler_drain_generation_callback :
    let f := cupti_profiler_drain_round
    blockMatches f 0 "Switch" [1, 8] ["copy (*ctrl).peak_gen; _7 = move _8 != const 0u64; if move _7"] ∧
    blockMatches f 1 "Switch" [2, 9]
      ["@discriminant((*cfg).reader.stream_drain_gen)", "1isize: bb2, otherwise: bb9"] ∧
    blockMatches f 2 "Indirect" [3, 12]
      ["lts_peak = const 0u64", "_13 = copy read", "_14 = copy (*cfg).device",
       "_15 = copy (*ctrl).peak_gen", "_16 = copy (*ctrl).dma_batch", "_17 = copy limit",
       "_18 = &raw mut (*count)", "_19 = &raw mut (*overflow)", "_21 = &mut lts_peak; _20 = &raw mut (*_21)",
       "rc = (move _13)(move _14, move _15, move _16, move _17, move _18, move _19, move _20)"] ∧
    blockMatches f 8 "Goto" [9] [] ∧
    blockMatches f 9 "Indirect" [10, 12]
      ["_27 = copy drain", "_0 = (move _27)(move _28, move _29, move _30, move _31, move _32)"] := by
  decide +kernel

theorem profiler_drain_generation_peak :
    let f := cupti_profiler_drain_round
    blockMatches f 3 "Switch" [4, 6] ["copy rc; _22 = move _23 == const 0i32; if move _22"] ∧
    blockMatches f 4 "core::cmp::impls::max" [5, 12]
      ["_25 = copy (*ctrl).peak_lts_sps", "_26 = copy lts_peak", "_24 = impl_Ord_for_u64::max(move _25, move _26)"] ∧
    blockMatches f 5 "Goto" [7] ["(*ctrl).peak_lts_sps = move _24"] ∧
    blockMatches f 6 "Goto" [7] [] ∧ blockMatches f 7 "Goto" [11] ["_0 = copy rc"] := by
  decide +kernel

theorem profiler_drain_round_uses_current_control :
    let f := cupti_profiler_drain_dma_samples
    blockMatches f 22 "rupti_cupti::profiler::drain_round" [23, 65]
      ["_50 = &(*cfg)", "_51 = &two-phase-mut (*ctrl)", "_52 = copy drain", "rc_49 = drain_round", "(move _50, move _51, move _52, move _53, move _54, move _56)"] := by
  decide +kernel

theorem profiler_availability_pending_dispatch_part1 :
    let f := cupti_profiler_op_availability
    blockMatches f 3 "core::ptr::mut_ptr::is_null" [4, 43] ["_14 = core"] ∧
    blockMatches f 4 "Switch" [5, 31] ["if move _14"] ∧
    blockMatches f 31 "Switch" [32, 33] ["copy (*ctrl).pending_close"] ∧
    blockMatches f 32 "Goto" [40] ["_0 = const 13i32"] ∧
    blockMatches f 6 "rupti_cupti::profiler::retry_pending_close" [7, 43] ["pending = retry_pending_close"] ∧
    blockMatches f 7 "Switch" [8, 9] ["copy pending; _35 = move _36 != const 0i32"] := by
  decide +kernel

theorem profiler_published_availability :
    let f := cupti_profiler_op_availability
    blockMatches f 33 "rupti_cupti::profiler::collector_status" [34, 43]
      ["copy (*p).device_index", "status_19 = collector_status"] ∧
    blockMatches f 34 "Switch" [35, 37] ["copy status_19; _23 = move _24 != const 0i32"] ∧
    blockMatches f 35 "rupti::cupti_ops::profiler_pm_status" [36, 43] ["_0 = profiler_pm_status"] ∧
    blockMatches f 37 "rupti_cupti::profiler::write_availability" [38, 43] ["copy (*ctrl).available"] := by
  decide +kernel

theorem profiler_availability_pending_dispatch_part2 :
    let f := cupti_profiler_op_availability
    blockMatches f 8 "Goto" [29] ["_0 = copy pending"] ∧
    blockMatches f 9 "rupti_cupti::profiler::open_reader" [10, 43] ["copy (*p).device_index; (*cfg).device = cast<u32>", "copy (*cfg).device", "&two-phase-mut (*cfg)", "&mut peaks", "rc = open_reader"] ∧
    blockMatches f 10 "Switch" [11, 12] ["copy rc; _45 = move _46 != const 0i32"] ∧
    blockMatches f 11 "Goto" [28] ["_0 = copy rc"] := by
  decide +kernel

theorem profiler_availability_generation_close_part1 :
    let f := cupti_profiler_op_availability
    blockMatches f 12 "core::option::is_none" [13, 43] ["&(*cfg).reader.close; _47 = is_none"] ∧
    blockMatches f 13 "Switch" [14, 19] ["if move _47"] ∧
    blockMatches f 14 "core::option::is_none" [15, 43] ["&(*cfg).reader.close_gen; _49 = is_none"] ∧
    blockMatches f 15 "Switch" [16, 18] ["if move _49"] ∧
    blockMatches f 16 "rupti_cupti::profiler::write_availability" [17, 43] ["copy (*ctrl).available"] := by
  decide +kernel

theorem profiler_availability_generation_close_part2 :
    let f := cupti_profiler_op_availability
    blockMatches f 17 "Goto" [28] [] ∧
    blockMatches f 18 "Goto" [20] [] ∧
    blockMatches f 19 "Goto" [20] [] ∧
    blockMatches f 20 "rupti_cupti::profiler::capture_owned_peaks" [21, 43] ["&two-phase-mut (*cfg)", "&two-phase-mut (*ctrl)", "copy peaks; identity = capture_owned_peaks"] ∧
    blockMatches f 21 "Switch" [22, 23] ["copy identity; _57 = move _58 != const 0i32"] := by
  decide +kernel

theorem profiler_availability_generation_close_part3 :
    let f := cupti_profiler_op_availability
    blockMatches f 22 "Goto" [27] ["_0 = copy identity"] ∧
    blockMatches f 23 "rupti_cupti::profiler::write_availability" [24, 43] ["copy (*ctrl).available; status_59 = write_availability"] ∧
    blockMatches f 24 "rupti_cupti::profiler::retry_pending_close" [25, 43] ["(*ctrl).pending_close = const true", "&two-phase-mut (*cfg)", "&two-phase-mut (*ctrl)", "close_rc = retry_pending_close"] ∧
    blockMatches f 25 "Switch" [26, 30] ["copy close_rc; _65 = move _66 != const 0i32"] ∧
    blockMatches f 26 "Goto" [27] ["_0 = copy close_rc"] := by
  decide +kernel

-- Retry, open, identity and close errors all return directly to the caller.
theorem profiler_availability_error_preserves_slot {pc trace k}
    (err : pc = 7 ∨ pc = 10 ∨ pc = 21 ∨ pc = 25)
    (path : Walk cupti_profiler_op_availability (branchTarget cupti_profiler_op_availability pc true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true := by
  rcases err with rfl | rfl | rfl | rfl <;>
    exact regionAll_walk [8, 11, 22, 26, 27, 28, 29, 41, 42] (by decide +kernel) path (by decide +kernel)

theorem profiler_enable_error_no_publish {pc trace k} (err : pc = 9 ∨ pc = 12 ∨ pc = 17)
    (path : Walk cupti_profiler_op_enable_pm (branchTarget cupti_profiler_op_enable_pm pc true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true := by
  rcases err with rfl | rfl | rfl <;>
    exact regionAll_walk [10, 13, 18, 19, 20, 28, 29] (by decide +kernel) path (by decide +kernel)

-- A guarded call returning an error must never fall through to the legacy operation.
theorem profiler_generation_no_unchecked_retry {f trace k}
    (which : f = cupti_profiler_start_stream ∨ f = cupti_profiler_stop_stream ∨
      f = cupti_profiler_drain_round ∨ f = cupti_profiler_close_reader)
    (path : Walk f 3 trace k) :
    ∀ b ∈ trace, (b.event != "Indirect" &&
      (!containsOperand "_0 =" b || containsOperand "_0 = copy rc" b)) = true := by
  rcases which with rfl | rfl | rfl | rfl
  · exact regionAll_walk [3, 9] (by decide +kernel) path (by decide +kernel)
  · exact regionAll_walk [3, 9] (by decide +kernel) path (by decide +kernel)
  · exact regionAll_walk [3, 4, 5, 6, 7, 11, 12] (by decide +kernel) path (by decide +kernel)
  · exact regionAll_walk [3, 8] (by decide +kernel) path (by decide +kernel)

-- After atomic open the only possible indirect call is rollback via stop_fn.
theorem profiler_open_peaks_no_legacy_retry {trace k}
    (path : Walk cupti_profiler_try_auto_open 32 trace k) :
    ∀ b ∈ trace, (b.event != "Indirect" || containsOperand "_72 = copy stop_fn" b) = true :=
  regionAll_walk (List.range' 32 10 ++ List.range' 45 9) (by decide +kernel) path (by decide +kernel)

theorem profiler_enable_retry_before_open :
    Requires cupti_profiler_op_enable_pm 11 "rupti_cupti::profiler::open_reader" "rupti_cupti::profiler::retry_pending_close" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 26, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem profiler_enable_pending_dispatch :
    let f := cupti_profiler_op_enable_pm
    blockMatches f 8 "rupti_cupti::profiler::retry_pending_close" [9, 30] ["pending = retry_pending_close"] ∧
    blockMatches f 9 "Switch" [10, 11] ["copy pending; _32 = move _33 != const 0i32"] ∧
    blockMatches f 10 "Goto" [20] ["_0 = copy pending"] ∧
    blockMatches f 11 "rupti_cupti::profiler::open_reader" [12, 30] ["&two-phase-mut (*cfg)", "&mut peaks", "rc = open_reader"] ∧
    blockMatches f 12 "Switch" [13, 14] ["copy rc; _41 = move _42 != const 0i32"] ∧
    blockMatches f 13 "Goto" [19] ["_0 = copy rc"] := by
  decide +kernel

theorem profiler_enable_publish_dispatch_part1 :
    let f := cupti_profiler_op_enable_pm
    blockMatches f 14 "rupti_cupti::profiler::owns_collector" [15, 30] ["copy dev; (*cfg).device = move _43", "&(*cfg).reader; _44 = owns_collector"] ∧
    blockMatches f 15 "Switch" [16, 22] ["if move _44"] ∧
    blockMatches f 16 "rupti_cupti::profiler::capture_owned_peaks" [17, 30] ["&two-phase-mut (*cfg)", "&two-phase-mut (*ctrl)", "copy peaks; status = capture_owned_peaks"] ∧
    blockMatches f 17 "Switch" [18, 21] ["copy status; _50 = move _51 != const 0i32"] ∧
    blockMatches f 18 "Goto" [19] ["_0 = copy status"] := by
  decide +kernel

theorem profiler_enable_publish_dispatch_part2 :
    let f := cupti_profiler_op_enable_pm
    blockMatches f 21 "Goto" [23] [] ∧
    blockMatches f 22 "Goto" [23] [] ∧
    blockMatches f 23 "rupti_cupti::ffi::next_serial" [24, 30] [] ∧
    blockMatches f 24 "core::sync::atomic::store" [25, 30] ["&(*slot_3).object"] ∧
    blockMatches f 25 "Goto" [29] ["copy obj; (*p).p_pm_sampling_object = move _58"] := by
  decide +kernel

-- Enable and availability use the same identity source and rollback path.
theorem profiler_owned_identity_source_part1 :
    let f := cupti_profiler_capture_owned_peaks
    blockMatches f 0 "core::option::is_some" [1, 19] ["&(*cfg).reader.auto_open_peaks; _5 = is_some"] ∧
    blockMatches f 1 "Switch" [2, 3] ["if move _5"] ∧
    blockMatches f 2 "Goto" [5] ["copy peaks; identity = Result::Ok { _0: move _7 }"] ∧
    blockMatches f 3 "rupti_cupti::profiler::image_peaks" [4, 19] ["copy (*cfg).device; identity = image_peaks(move _8)"] := by
  decide +kernel

theorem profiler_owned_identity_source_part2 :
    let f := cupti_profiler_capture_owned_peaks
    blockMatches f 4 "Goto" [5] [] ∧
    blockMatches f 5 "Switch" [6, 7, 18]
      ["@discriminant(identity); switch move _9 -> 0isize: bb6, 1isize: bb7"] ∧
    blockMatches f 6 "Goto" [8]
      ["dram = copy (identity as variant Result::Ok)._0[const 0usize]", "generation = copy (identity as variant Result::Ok)._0[const 2usize]",
       "copy generation; (*ctrl).peak_gen = move _12", "copy dram; (*ctrl).peak_dram_bps = move _13", "(*ctrl).peaks_ok = const true"] ∧
    blockMatches f 7 "Switch" [8, 9] ["(identity as variant Result::Err)._0 -> -38i32: bb8, otherwise: bb9"] ∧
    blockMatches f 8 "Goto" [17] ["_0 = const 0i32"] := by
  decide +kernel

theorem profiler_owned_atomic_no_requery {trace k}
    (path : Walk cupti_profiler_capture_owned_peaks (branchTarget cupti_profiler_capture_owned_peaks 1 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::image_peaks" :=
  excludes_walk ([2] ++ List.range' 5 15) (by decide +kernel) path (by decide +kernel)

theorem profiler_owned_fallback_query_before_return_or_rollback {pc trace} (site : pc = 17 ∨ pc = 10)
    (path : Walk cupti_profiler_capture_owned_peaks (branchTarget cupti_profiler_capture_owned_peaks 1 false) trace pc) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::image_peaks" := by
  rcases site with rfl | rfl <;> exact Flow.precedes _ _ _ [3] (by decide +kernel) path

theorem profiler_owned_rollback_dispatch_part1 :
    let f := cupti_profiler_capture_owned_peaks
    blockMatches f 9 "Switch" [10, 12]
      ["rc = copy (identity as variant Result::Err)._0", "_16 = copy rc", "_17 = wrap.-(read ENODEV); _15 = move _16 != move _17"] ∧
    blockMatches f 10 "rupti_cupti::profiler::close_reader" [11, 19]
      ["&(*cfg).reader", "_21 = &(*ctrl)", "copy (*cfg).device; _18 = close_reader", "(move _19, move _21, move _22)"] ∧
    blockMatches f 11 "Goto" [13] [] := by
  decide +kernel

theorem profiler_owned_rollback_dispatch_part2 :
    let f := cupti_profiler_capture_owned_peaks
    blockMatches f 12 "Goto" [13] [] ∧
    blockMatches f 13 "rupti_cupti::profiler::new" [14, 19] ["_23 = rupti_cupti::profiler::{CtrlState}::new()"] ∧
    blockMatches f 14 "rupti_cupti::profiler::empty" [15, 19] ["(*ctrl) = move _23", "_24 = rupti_cupti::profiler::{Reader}::empty()"] ∧
    blockMatches f 15 "rupti::cupti_ops::profiler_pm_status" [16, 19]
      ["(*cfg).reader = move _24", "_25 = copy rc; _0 = profiler_pm_status(move _25)"] := by
  decide +kernel

theorem profiler_owned_missing_no_close {trace k}
    (path : Walk cupti_profiler_capture_owned_peaks (branchTarget cupti_profiler_capture_owned_peaks 9 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::close_reader" :=
  excludes_walk [12, 13, 14, 15, 16, 17, 19] (by decide +kernel) path (by decide +kernel)

theorem profiler_owned_rollback_before_return {trace}
    (path : Walk cupti_profiler_capture_owned_peaks (branchTarget cupti_profiler_capture_owned_peaks 9 true) trace 17) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::close_reader" :=
  Flow.precedes _ _ _ [10] (by decide +kernel) path

-- Both failed-query paths discard the reader, regardless of the close result.
theorem profiler_failed_identity_clears_reader {trace}
    (path : Walk cupti_profiler_capture_owned_peaks 9 trace 17) :
    (∃ b ∈ trace, containsOperand "(*ctrl) = move _23" b = true) ∧
    (∃ b ∈ trace, containsOperand "(*cfg).reader = move _24" b = true) ∧
    (∀ b ∈ trace, (!containsOperand "pending_close" b &&
      b.event != "rupti_cupti::profiler::retry_pending_close") = true) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Flow.precedesBy _ _ _ [9, 10, 11, 12, 13, 14, 19] (by decide +kernel) path
  · exact Flow.precedesBy _ _ _ [9, 10, 11, 12, 13, 14, 15, 19] (by decide +kernel) path
  · exact regionAll_walk (List.range' 9 9 ++ [19]) (by decide +kernel) path (by decide +kernel)

theorem profiler_rollback_no_second_close {trace k}
    (path : Walk cupti_profiler_capture_owned_peaks 11 trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::close_reader" :=
  excludes_walk [11, 13, 14, 15, 16, 17, 19] (by decide +kernel) path (by decide +kernel)

theorem profiler_pending_owner_dispatch_part1 :
    let f := cupti_profiler_retry_pending_close
    blockMatches f 0 "Switch" [1, 34] ["copy (*ctrl).pending_close; if move _3"] ∧
    blockMatches f 1 "Switch" [2, 7] ["copy (*ctrl).peaks_ok; if move _5"] ∧
    blockMatches f 2 "core::option::is_none" [3, 33] ["&(*cfg).reader.close_gen; _6 = is_none"] ∧
    blockMatches f 3 "Switch" [4, 6] ["if move _6"] ∧
    blockMatches f 4 "rupti_cupti::profiler::collector_status" [5, 33]
      ["_8 = &(*ctrl)", "copy (*cfg).device; owner = collector_status", "(move _8, move _9)"] := by
  decide +kernel

theorem profiler_pending_owner_dispatch_part2 :
    let f := cupti_profiler_retry_pending_close
    blockMatches f 5 "Goto" [8] [] ∧
    blockMatches f 6 "Goto" [7] [] ∧
    blockMatches f 7 "Goto" [8] ["owner = const 0i32"] ∧
    blockMatches f 8 "Switch" [9, 25] ["copy owner; _10 = move _11 == const 0i32"] ∧
    blockMatches f 25 "Switch" [26, 29]
      ["_34 = copy owner", "wrap.-(read ENODEV); _33 = move _34 != move _35"] ∧
    blockMatches f 26 "rupti::cupti_ops::profiler_pm_status" [27, 33] ["copy owner; _0 = profiler_pm_status(move _36)"] := by
  decide +kernel

theorem profiler_pending_identity_before_unchecked_close {trace}
    (path : Walk cupti_profiler_retry_pending_close (branchTarget cupti_profiler_retry_pending_close 3 true) trace 9) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::collector_status" :=
  Flow.precedes _ _ _ [4] (by decide +kernel) path

theorem profiler_pending_owner_error_never_closes {trace k}
    (path : Walk cupti_profiler_retry_pending_close (branchTarget cupti_profiler_retry_pending_close 8 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::close_reader" :=
  excludes_walk (List.range' 25 11) (by decide +kernel) path (by decide +kernel)

theorem profiler_pending_close_dispatch_part1 :
    let f := cupti_profiler_retry_pending_close
    blockMatches f 9 "rupti_cupti::profiler::close_reader" [10, 33]
      ["&(*cfg).reader", "_15 = &(*ctrl)", "copy (*cfg).device; rc = close_reader", "(move _13, move _15, move _16)"] ∧
    blockMatches f 10 "Switch" [11, 19] ["_18 = copy rc", "_19 = wrap.-(read ENODEV); _17 = move _18 == move _19"] ∧
    blockMatches f 11 "rupti_cupti::profiler::cleanup_status" [12, 33]
      ["&(*ctrl)", "&(*cfg)", "copy rc; status = cleanup_status"] ∧
    blockMatches f 12 "Switch" [13, 18] ["_25 = copy status", "wrap.-(read ENODEV); _24 = move _25 != move _26"] := by
  decide +kernel

theorem profiler_pending_close_dispatch_part2 :
    let f := cupti_profiler_retry_pending_close
    blockMatches f 13 "Switch" [14, 15] ["copy status; _28 = move _29 == const 0i32"] ∧
    blockMatches f 14 "Goto" [16] ["_27 = copy rc"] ∧
    blockMatches f 15 "Goto" [16] ["_27 = copy status"] ∧
    blockMatches f 16 "rupti::cupti_ops::profiler_pm_status" [17, 33] ["_0 = profiler_pm_status(move _27)"] ∧
    blockMatches f 19 "Switch" [20, 23] ["copy rc; _30 = move _31 != const 0i32"] := by
  decide +kernel

theorem profiler_pending_close_dispatch_part3 :
    let f := cupti_profiler_retry_pending_close
    blockMatches f 20 "rupti::cupti_ops::profiler_pm_status" [21, 33] ["copy rc; _0 = profiler_pm_status(move _32)"] ∧
    blockMatches f 30 "rupti_cupti::profiler::new" [31, 33] ["_37 = rupti_cupti::profiler::{CtrlState}::new()"] ∧
    blockMatches f 31 "rupti_cupti::profiler::empty" [32, 33] ["(*ctrl) = move _37", "_38 = rupti_cupti::profiler::{Reader}::empty()"] ∧
    blockMatches f 32 "Goto" [34] ["(*cfg).reader = move _38"] ∧
    blockMatches f 34 "Goto" [35] ["_0 = const 0i32"] := by
  decide +kernel

-- An inconclusive identity check (including EBUSY or EIO), ordinary close
-- errors and unconfirmed ENODEV can only map the errno. Ownership stays pending.
theorem profiler_pending_close_retained {pc trace k} (err : pc = 25 ∨ pc = 19 ∨ pc = 12)
    (path : Walk cupti_profiler_retry_pending_close (branchTarget cupti_profiler_retry_pending_close pc true) trace k) :
    ∀ b ∈ trace, (b.event == "Switch" || onlyMapStatus b) = true := by
  rcases err with rfl | rfl | rfl <;>
    exact regionAll_walk [13, 14, 15, 16, 17, 20, 21, 22, 26, 27, 28, 33, 35] (by decide +kernel) path (by decide +kernel)

theorem profiler_control_initially_idle :
    blockMatches cupti_profiler_new 0 "core::ptr::null_mut" [1, 3] ["_4 = null_mut<c_void>"] ∧
    blockMatches cupti_profiler_new 2 "Return" [] ["worker_pin: move _4"] ∧
    (cupti_profiler_new.code[2]?).map (containsOperand "running: const false, stopped: const false, dma_stream: const false") = some true ∧
    (cupti_profiler_new.code[2]?).map (containsOperand "peak_gen: const 0u64, peak_pending: const false, peaks_ok: const false, pending_close: const false") = some true :=
  by decide +kernel

theorem profiler_pending_close_clears_on_success_or_absence {pc trace} (done : pc = 19 ∨ pc = 12 ∨ pc = 25)
    (path : Walk cupti_profiler_retry_pending_close (branchTarget cupti_profiler_retry_pending_close pc false) trace 35) :
    (∃ b ∈ trace, containsOperand "(*ctrl) = move _37" b = true) ∧
    (∃ b ∈ trace, containsOperand "(*cfg).reader = move _38" b = true) := by
  constructor
  · rcases done with rfl | rfl | rfl <;>
      exact Flow.precedesBy _ _ _ [18, 23, 24, 29, 30, 31, 33] (by decide +kernel) path
  · rcases done with rfl | rfl | rfl <;>
      exact Flow.precedesBy _ _ _ [18, 23, 24, 29, 30, 31, 32, 33] (by decide +kernel) path

theorem profiler_checked_peaks_identity :
    let f := cupti_profiler_checked_peaks
    (f.code[0]?).map (chipCall "rupti_cupti::profiler::image_peaks" "copy device; _3 = image_peaks") = some true ∧
    (f.code[1]?).map (chipCall "Switch" "@discriminant(_3); switch move _6 -> 0isize: bb2, otherwise: bb11") = some true ∧
    (f.code[2]?).map (containsOperand "dram_8 = &(_3 as variant Result::Ok)._0[const 0usize]") = some true ∧
    (f.code[2]?).map (containsOperand "generation_10 = &(_3 as variant Result::Ok)._0[const 2usize]") = some true ∧
    (f.code[2]?).map (chipCall "Switch" "copy (*ctrl).peaks_ok; if move _11 -> bb3 else -> bb9") = some true ∧
    (f.code[3]?).map (chipCall "Switch" "copy (*generation_10); storage_live(_14); _14 = copy (*ctrl).peak_gen; _12 = move _13 != move _14; if move _12 -> bb4 else -> bb5") = some true ∧
    (f.code[5]?).map (chipCall "Switch" "copy (*dram_8); storage_live(_17); _17 = copy (*ctrl).peak_dram_bps; _15 = move _16 != move _17; if move _15 -> bb6 else -> bb8") = some true := by
  decide +kernel

theorem profiler_checked_peaks_result :
    let f := cupti_profiler_checked_peaks
    (f.code[4]?).map Block.next = some [7] ∧ (f.code[6]?).map Block.next = some [7] ∧
    (f.code[7]?).map (containsOperand "_18 = wrap.-(read ENODEV); _0 = Result::Err { _0: move _18 }") = some true ∧
    (f.code[8]?).map Block.next = some [10] ∧ (f.code[9]?).map Block.next = some [10] ∧
    (f.code[10]?).map Block.next = some [11] ∧
    (f.code[11]?).map (containsOperand "result = copy _3; _0 = copy result") = some true := by
  decide +kernel

theorem profiler_pending_close_rejects_start_and_config :
    blockMatches cupti_profiler_op_start_pm 1 "Switch" [2, 3] ["copy (*ctrl_4).pending_close"] ∧
    blockMatches cupti_profiler_op_start_pm 2 "Goto" [67] ["_0 = const 13i32"] ∧
    blockMatches cupti_profiler_op_configure_pm 7 "Switch" [8, 9] ["copy (*ctrl).pending_close"] ∧
    blockMatches cupti_profiler_op_configure_pm 8 "Goto" [42] ["_0 = const 13i32"] := by
  decide +kernel

theorem profiler_start_ownership_dispatch :
    let f := cupti_profiler_op_start_pm
    (f.code[9]?).map (chipCall "rupti_cupti::profiler::owns_collector" "&(*cfg).reader; _23 = owns_collector") = some true ∧
    (f.code[10]?).map (chipCall "Switch" "if move _23 -> bb11 else -> bb22") = some true ∧
    (f.code[13]?).map (containsOperand "dram = copy (_25 as variant Result::Ok)._0[const 0usize]") = some true ∧
    (f.code[13]?).map (containsOperand "generation = copy (_25 as variant Result::Ok)._0[const 2usize]") = some true ∧
    (f.code[13]?).map (containsOperand "copy generation; (*ctrl_4).peak_gen = move _33") = some true ∧
    (f.code[13]?).map (containsOperand "copy dram; (*ctrl_4).peak_dram_bps = move _34") = some true ∧
    (f.code[13]?).map (containsOperand "(*ctrl_4).peaks_ok = const true") = some true ∧
    (f.code[36]?).map Block.event = some "rupti_cupti::ffi::mmap_anon" := by
  decide +kernel

theorem profiler_start_latches_before_setup {pc trace} (site : pc = 36 ∨ pc = 58)
    (path : Walk cupti_profiler_op_start_pm 13 trace pc) :
    ∃ b ∈ trace, (containsOperand "(*ctrl_4).peak_gen = move _33" b &&
      containsOperand "(*ctrl_4).peak_dram_bps = move _34" b &&
      containsOperand "(*ctrl_4).peaks_ok = const true" b) = true := by
  rcases site with rfl | rfl <;> exact Flow.precedesBy _ _ _ [13] (by decide +kernel) path

theorem profiler_start_failure_keeps_identity {pc trace k} (failure : pc = 39 ∨ pc = 59)
    (path : Walk cupti_profiler_op_start_pm (branchTarget cupti_profiler_op_start_pm pc true) trace k) :
    ∀ b ∈ trace, (!containsOperand "(*ctrl" b &&
      (b.event == "Goto" || b.event == "Return" || b.event == "UnwindResume" ||
       b.event == "rupti_cupti::profiler::release_ring")) = true := by
  rcases failure with rfl | rfl <;>
    exact regionAll_walk [40, 41, 60, 61, 67, 68, 69, 70] (by decide +kernel) path (by decide +kernel)

theorem profiler_borrowed_start_no_peaks {trace k}
    (path : Walk cupti_profiler_op_start_pm (branchTarget cupti_profiler_op_start_pm 10 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::checked_peaks" :=
  excludes_walk (List.range' 22 49) (by decide +kernel) path (by decide +kernel)

theorem profiler_peak_busy_status :
    let f := cupti_ops_profiler_pm_status
    (cupti_profiler_image_peaks.code[7]?).map
      (containsOperand "copy rc; _0 = Result::Err { _0: move _20 }") = some true ∧
    (f.code[11]?).map (chipCall "Switch" "copy rc; _12 = move _13 == const -16i32; if move _12 -> bb12") = some true ∧
    blockMatches f 12 "Goto" [15] [] ∧
    blockMatches f 13 "Switch" [14, 16] ["copy rc; _14 = move _15 == const -11i32"] ∧
    blockMatches f 14 "Goto" [15] [] ∧
    blockMatches f 15 "Goto" [17] ["_0 = const 13i32"] := by
  decide +kernel

theorem profiler_image_peaks_nonzero_generation :
    let f := cupti_profiler_image_peaks
    (f.code[0]?).map (containsOperand "peaks = [const 0u64; 3usize]") = some true ∧
    (f.code[6]?).map (chipCall "Switch" "copy rc; _18 = move _19 != const 0i32; if move _18 -> bb7 else -> bb8") = some true ∧
    (f.code[8]?).map (containsOperand "_23 = const 2usize") = some true ∧
    (f.code[9]?).map (chipCall "Switch" "copy peaks[copy _23]; _21 = move _22 == const 0u64; if move _21 -> bb10 else -> bb12") = some true ∧
    (f.code[10]?).map (containsOperand "_0 = Result::Err { _0: const -19i32 }") = some true ∧
    (f.code[12]?).map (containsOperand "copy peaks; _0 = Result::Ok { _0: move _25 }") = some true := by
  decide +kernel

theorem profiler_missing_symbol_disables_peaks :
    let f := cupti_profiler_image_peaks
    let start := cupti_profiler_op_start_pm
    (f.code[1]?).map (chipCall "rupti_cupti::fn_from_ptr" "copy sym; _8 = fn_from_ptr") = some true ∧
    (f.code[2]?).map (chipCall "Switch" "@discriminant(_8); switch move _10 -> 1isize: bb3, otherwise: bb13") = some true ∧
    (f.code[branchTarget f 2 false]?).map (containsOperand "_0 = Result::Err { _0: const -38i32 }; goto bb14") = some true ∧
    (f.code[4]?).map (chipCall "Switch" "copy rc; _16 = move _17 == const -38i32; if move _16 -> bb5 else -> bb6") = some true ∧
    (f.code[5]?).map (containsOperand "_0 = Result::Err { _0: const -5i32 }") = some true ∧
    (f.code[14]?).map Block.next = some [15] ∧
    (f.code[15]?).map Block.event = some "Return" ∧
    blockMatches start 14 "Switch" [15, 19] ["(_25 as variant Result::Err)._0 -> -38i32: bb15, otherwise: bb19"] ∧
    blockMatches start 15 "Switch" [16, 17] ["copy (*ctrl_4).peaks_ok; if move _35"] ∧
    blockMatches start 16 "Goto" [19] [] ∧
    blockMatches start 17 "Goto" [18] [] ∧
    blockMatches start 18 "Goto" [34] [] := by
  decide +kernel

theorem profiler_start_query_status :
    let f := cupti_profiler_op_start_pm
    (f.code[11]?).map (containsOperand "copy (*cfg).device; _25 = checked_peaks") = some true ∧
    (f.code[12]?).map (chipCall "Switch" "@discriminant(_25); switch move _30 -> 0isize: bb13, 1isize: bb14") = some true ∧
    blockMatches f 19 "rupti::cupti_ops::profiler_pm_status" [20, 70]
      ["rc_36 = copy (_25 as variant Result::Err)._0", "_37 = copy rc_36; _0 = profiler_pm_status(move _37)"] := by
  decide +kernel

-- Every error other than missing-symbol, and missing-symbol with a known
-- identity, exits through the status mapper before allocation or startup.
theorem profiler_start_rejected_no_ring_or_backend {pc trace k} (err : pc = 14 ∨ pc = 15)
    (path : Walk cupti_profiler_op_start_pm (branchTarget cupti_profiler_op_start_pm pc (pc == 15)) trace k) :
    ∀ b ∈ trace, onlyMapStatus b = true := by
  rcases err with rfl | rfl <;>
    exact regionAll_walk [16, 19, 20, 30, 41, 67, 68, 69, 70] (by decide +kernel) path (by decide +kernel)

theorem profiler_start_session_peaks :
    let f := cupti_profiler_op_start_pm
    (f.code[54]?).map (containsOperand "(*ctrl_4).peak_lts_sps = const 0u64") = some true ∧
    (f.code[54]?).map (containsOperand "(*ctrl_4).peak_pending = const false") = some true ∧
    (f.code[54]?).map (containsOperand "(*ctrl_4).dma_more = const false") = some true ∧
    (f.code[63]?).map (chipCall "rupti_cupti::profiler::next_session_id"
      "copy (*ctrl_103).dma_stream; _108 = ~(move _109); storage_dead(_109); _107 = next_session_id(move _108)") = some true ∧
    (f.code[64]?).map (containsOperand "(*ctrl_103).session = move _107") = some true ∧
    (f.code[64]?).map (containsOperand "(*ctrl_103).running = const true") = some true ∧
    (cupti_profiler_release_ring.code[20]?).map (containsOperand "(*ctrl).peak_pending = const false; (*ctrl).session = const 0u32") = some true := by
  decide +kernel

-- Check the entire tuple once so that session validation and the drain gate use the same snapshot.
theorem profiler_decode_entry_snapshot :
    (cupti_profiler_op_decode.code[4]?).map Block.operations = some
      "storage_dead(_25); storage_live(_26); _26 = copy (*ctrl_19).config.mask; storage_live(_27); _27 = copy \
       (*ctrl_19).running; storage_live(_28); _28 = copy (*ctrl_19).stopped; storage_live(_29); _29 = copy \
       (*ctrl_19).session; storage_live(_30); _30 = copy (*ctrl_19).peak_dram_bps; storage_live(_31); _31 = copy \
       (*ctrl_19).dma_stream; storage_live(_32); _32 = copy (*ctrl_19).peak_pending; _18 = (move _22, move _24, move \
       _26, move _27, move _28, move _29, move _30, move _31, move _32); storage_dead(_32); storage_dead(_31); \
       storage_dead(_30); storage_dead(_29); storage_dead(_28); storage_dead(_27); storage_dead(_26); \
       storage_dead(_24); storage_dead(_22); storage_dead(_20); storage_dead(ctrl_19); storage_live(data); data = \
       copy _18._0; storage_live(size); size = copy _18._1; storage_live(cfg_mask); cfg_mask = copy _18._2; \
       storage_live(running); running = copy _18._3; storage_live(stopped); stopped = copy _18._4; \
       storage_live(ctrl_session); ctrl_session = copy _18._5; storage_live(ctrl_dram); ctrl_dram = copy _18._6; \
       storage_live(dma_stream); dma_stream = copy _18._7; storage_live(peak_pending); peak_pending = copy _18._8; \
       storage_dead(_18); storage_live(_35); storage_live(_36); storage_live(_37); _37 = copy data; _36 = \
       cast<*const u8>(move _37); storage_dead(_37); storage_live(_38); _38 = copy size; _35 = image_info(move _36, \
       move _38) -> bb5 (unwind: bb81);" := by
  rfl

theorem profiler_decode_session_dispatch :
    let f := cupti_profiler_op_decode
    (f.code[9]?).map (chipCall "Switch" "copy running; if move _43 -> bb11 else -> bb10") = some true ∧
    (f.code[10]?).map (chipCall "Switch" "copy stopped; if move _44 -> bb11 else -> bb73") = some true ∧
    (f.code[76]?).map (containsOperand "_0 = const 0i32") = some true ∧
    (f.code[11]?).map (chipCall "Switch" "copy header.count; _53 = move _54 > const 0u32; if move _53 -> bb12") = some true ∧
    (f.code[12]?).map (chipCall "Switch"
      "copy header.session; storage_live(_57); _57 = copy ctrl_session; _55 = move _56 != move _57; if move _55 -> bb13 else -> bb14") = some true ∧
    (f.code[14]?).map (chipCall "Switch"
      "copy header.peak_dram_bps; storage_live(_60); _60 = copy ctrl_dram; _58 = move _59 != move _60; if move _58 -> bb15") = some true ∧
    (f.code[13]?).map Block.next = some [16] ∧ (f.code[15]?).map Block.next = some [16] ∧
    (f.code[16]?).map (containsOperand "_0 = const 1i32") = some true := by
  decide +kernel

theorem profiler_decode_session_before_consume {pc trace}
    (site : pc = 23 ∨ pc = 41 ∨ pc = 48)
    (path : Walk cupti_profiler_op_decode 0 trace pc) :
    ∃ b ∈ trace, chipCall "Switch" "copy header.count; _53 = move _54 > const 0u32" b = true := by
  rcases site with rfl | rfl | rfl <;>
    exact Flow.precedesBy _ _ _ (List.range 12 ++ List.range' 73 9) (by decide +kernel) path

theorem profiler_decode_nonempty_before_consume {pc trace}
    (site : pc = 23 ∨ pc = 41 ∨ pc = 48)
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 11 true) trace pc) :
    (∃ b ∈ trace, chipCall "Switch" "copy ctrl_session; _55 = move _56 != move _57" b = true) ∧
    (∃ b ∈ trace, chipCall "Switch" "copy ctrl_dram; _58 = move _59 != move _60" b = true) := by
  rcases site with rfl | rfl | rfl <;>
    exact ⟨Flow.precedesBy _ _ _ [12] (by decide +kernel) path,
      Flow.precedesBy _ _ _ [12, 13, 14, 16, 77, 79, 80] (by decide +kernel) path⟩

theorem profiler_decode_session_rejection {pc trace k} (gate : pc = 12 ∨ pc = 14)
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode pc true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") &&
      !containsOperand "(*" b && !containsOperand "header." b) = true := by
  rcases gate with rfl | rfl <;>
    exact regionAll_walk [13, 15, 16, 77, 79, 80] (by decide +kernel) path (by decide +kernel)

-- The pull latches every successful round before propagating a later read error.
theorem profiler_dma_nonempty_round :
    let f := cupti_profiler_drain_dma_samples
    (f.code[23]?).map (chipCall "Switch" "copy rc_49; _58 = move _59 != const 0i32; if move _58 -> bb24 else -> bb27") = some true ∧
    (f.code[27]?).map (containsOperand
      "copy count; _61 = move _62 != const 0usize; storage_dead(_62); (*drained_out) = copy (*drained_out) | move _61") = some true := by
  decide +kernel

theorem profiler_dma_error_preserves_rounds {trace k}
    (path : Walk cupti_profiler_drain_dma_samples (branchTarget cupti_profiler_drain_dma_samples 23 true) trace k) :
    ∀ b ∈ trace, (!containsOperand "(*" b) = true :=
  regionAll_walk [24, 25, 26, 61, 63, 64, 65] (by decide +kernel) path (by decide +kernel)

theorem profiler_pull_peak_guards :
    let f := cupti_profiler_pull_dma_samples
    (f.code[2]?).map (chipCall "Switch" "copy (*ctrl_4).stopped; if move _12 -> bb3 else -> bb5") = some true ∧
    (f.code[3]?).map (chipCall "Switch" "copy (*ctrl_4).dma_more; if move _13 -> bb5 else -> bb4") = some true ∧
    (f.code[4]?).map (containsOperand "_0 = const 0i32") = some true ∧
    blockMatches f 5 "Switch" [6, 8] ["copy (*ctrl_4).peaks_ok; if move _15"] ∧
    blockMatches f 6 "core::option::is_none" [7, 19]
      ["_16 = &(*cfg).reader.stream_drain_gen; check_owner = is_none", "(move _16) -> bb7"] ∧
    blockMatches f 7 "Goto" [9] [] ∧
    blockMatches f 8 "Goto" [9] ["check_owner = const false"] := by
  decide +kernel

theorem profiler_pull_ownership_dispatch :
    let f := cupti_profiler_pull_dma_samples
    (cupti_profiler_op_stop_pm.code[11]?).map (containsOperand "move _29, const false) -> bb12") = some true ∧
    (cupti_profiler_op_decode.code[23]?).map (containsOperand "move _84, const true) -> bb24") = some true ∧
    blockMatches f 9 "rupti_cupti::profiler::drain_dma_samples" [10, 19]
      ["_23 = copy check_owner", "(move _22, move _23,"] := by
  decide +kernel

-- With a saved identity only the absence of a guarded callback requests a query.
theorem profiler_pull_unchecked_requires_owner {trace}
    (path : Walk cupti_profiler_pull_dma_samples
      (branchTarget cupti_profiler_pull_dma_samples 5 true) trace 9) :
    ∃ b ∈ trace, chipCall "core::option::is_none" "reader.stream_drain_gen; check_owner = is_none" b = true :=
  Flow.precedesBy _ _ _ [6] (by decide +kernel) path

-- Both the initial path and every path from one read to the next pass the
-- same guard. Its true edge must pass the query and the successful result.
theorem profiler_dma_each_read_checks_guard {pc trace} (start : pc = 0 ∨ pc = 23)
    (path : Walk cupti_profiler_drain_dma_samples pc trace 22) :
    ∃ b ∈ trace, chipCall "Switch" "copy check_owner; if move _38 -> bb17 else -> bb22" b = true := by
  rcases start with rfl | rfl
  · exact Flow.precedesBy _ _ _ (List.range 17 ++ [55, 58, 59, 60, 61, 62, 63, 64, 65]) (by decide +kernel) path
  · exact Flow.precedesBy _ _ _ (List.range' 11 6 ++ List.range' 23 43) (by decide +kernel) path

theorem profiler_dma_check_before_read {trace}
    (path : Walk cupti_profiler_drain_dma_samples (branchTarget cupti_profiler_drain_dma_samples 16 true) trace 22) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::checked_peaks" :=
  Flow.precedes _ _ _ [17] (by decide +kernel) path

-- The Err edge has no errno filter. Its payload is the mapper's argument and
-- the mapped value is the function result, including on permission failure.
theorem profiler_dma_ownership_status :
    let f := cupti_profiler_drain_dma_samples
    blockMatches f 17 "rupti_cupti::profiler::checked_peaks" [18, 65]
      ["copy (*cfg).device; _39 = checked_peaks"] ∧
    blockMatches f 18 "Switch" [19, 21] ["@discriminant(_39); switch move _42 -> 1isize: bb19, otherwise: bb21"] ∧
    blockMatches f 19 "rupti::cupti_ops::profiler_pm_status" [20, 65]
      ["rc_43 = copy (_39 as variant Result::Err)._0", "_44 = copy rc_43; _0 = profiler_pm_status(move _44)"] ∧
    blockMatches f 20 "Goto" [26] [] ∧ blockMatches f 21 "Goto" [22] [] ∧
    (f.code[22]?).map Block.next = some [23, 65] := by
  decide +kernel

-- The same decision tree as profiler_pm_status_spec: EACCES selects 35,
-- EBUSY and EAGAIN select 13, and ENODEV and EIO fall through to 27.
theorem profiler_dma_ownership_errno_part1 :
    let f := cupti_ops_profiler_pm_status
    blockMatches f 0 "Switch" [1, 2] ["copy rc; _2 = move _3 == const -13i32"] ∧
    blockMatches f 1 "Goto" [8] [] ∧
    blockMatches f 2 "Switch" [3, 4] ["copy rc; _4 = move _5 == const -1i32"] ∧
    blockMatches f 3 "Goto" [8] [] ∧
    blockMatches f 4 "Switch" [5, 6] ["copy rc; _6 = move _7 == const 27i32"] := by
  decide +kernel

theorem profiler_dma_ownership_errno_part2 :
    let f := cupti_ops_profiler_pm_status
    blockMatches f 5 "Goto" [8] [] ∧
    blockMatches f 6 "Switch" [7, 9] ["copy rc; _8 = move _9 == const 107i32"] ∧
    blockMatches f 7 "Goto" [8] [] ∧
    blockMatches f 8 "Goto" [19] ["_0 = const 35i32"] ∧
    blockMatches f 9 "Switch" [10, 11] ["copy rc; _10 = move _11 == const 0i32"] ∧
    blockMatches f 10 "Goto" [18] ["_0 = const 0i32"] := by
  decide +kernel

theorem profiler_dma_ownership_errno_part3 :
    let f := cupti_ops_profiler_pm_status
    blockMatches f 11 "Switch" [12, 13] ["copy rc; _12 = move _13 == const -16i32"] ∧
    blockMatches f 12 "Goto" [15] [] ∧
    blockMatches f 13 "Switch" [14, 16] ["copy rc; _14 = move _15 == const -11i32"] ∧
    blockMatches f 14 "Goto" [15] [] ∧
    blockMatches f 15 "Goto" [17] ["_0 = const 13i32"] ∧
    blockMatches f 16 "Goto" [17] ["_0 = const 27i32"] := by
  decide +kernel

theorem profiler_dma_rejection_maps_before_return {trace}
    (path : Walk cupti_profiler_drain_dma_samples (branchTarget cupti_profiler_drain_dma_samples 18 true) trace 64) :
    ∃ b ∈ trace, b.event = "rupti::cupti_ops::profiler_pm_status" :=
  Flow.precedes _ _ _ [19] (by decide +kernel) path

theorem profiler_dma_rejection_no_read_or_mutation {trace k}
    (path : Walk cupti_profiler_drain_dma_samples (branchTarget cupti_profiler_drain_dma_samples 18 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::drain_round" && !containsOperand "(*" b) = true :=
  regionAll_walk [19, 20, 26, 61, 63, 64, 65] (by decide +kernel) path (by decide +kernel)

theorem profiler_dma_mapped_status_preserved {trace k}
    (path : Walk cupti_profiler_drain_dma_samples 20 trace k) :
    ∀ b ∈ trace, (!containsOperand "_0 =" b) = true :=
  regionAll_walk [20, 26, 61, 63, 64] (by decide +kernel) path (by decide +kernel)

-- The pull status is discarded. Both DMA paths start with success, and only
-- the non-DMA snapshot decision can select collect_sample.
theorem profiler_stop_returns_pull_status_part1 :
    let f := cupti_profiler_op_stop_pm
    blockMatches f 11 "rupti_cupti::profiler::pull_dma_samples" [12, 42] ["_28 = pull_dma_samples"] ∧
    blockMatches f 12 "Goto" [13] ["storage_dead(_28)"] ∧
    blockMatches f 13 "Goto" [16] ["err = const 0i32"] ∧
    blockMatches f 18 "Switch" [19, 34] ["copy err; _41 = move _42 == const 0i32; if move _41"] := by
  decide +kernel

theorem profiler_stop_returns_pull_status_part2 :
    let f := cupti_profiler_op_stop_pm
    blockMatches f 20 "core::sync::atomic::load" [21, 42] ["_46 = copy dma_stream"] ∧
    blockMatches f 21 "rupti::cupti_ops::profiler_stop_snapshot" [22, 42] ["_43 = profiler_stop_snapshot(move _44, move _46, move _47)"] ∧
    blockMatches f 22 "Switch" [23, 33] ["if move _43"] ∧
    (f.code[38]?).map (containsOperand "_0 = copy err") = some true ∧
    f.code.all (fun b => b.event != "core::sync::atomic::store") = true := by
  decide +kernel

theorem profiler_pull_error_skips_decode_completion {trace k}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 27 false) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::decode_completion" && !containsOperand "(*" b) = true :=
  regionAll_walk [29, 38, 77, 79, 80] (by decide +kernel) path (by decide +kernel)

theorem profiler_pull_drain_before_latch :
    Requires cupti_profiler_pull_dma_samples 11 "Switch" "rupti_cupti::profiler::drain_dma_samples" :=
  requires_of_cut _ _ _ _ (List.range 10 ++ [18, 19]) (by decide +kernel) (by decide +kernel)

theorem profiler_pull_latch_before_return {trace}
    (path : Walk cupti_profiler_pull_dma_samples 9 trace 18) :
    ∃ b ∈ trace, (chipCall "Switch"
      "copy overflow; (*ctrl_30).dma_overflow = copy (*ctrl_30).dma_overflow | move _34" b &&
      containsOperand "copy more; (*ctrl_30).dma_more = move _35" b &&
      containsOperand "copy check_owner; if move _36 -> bb12 else -> bb17" b) = true :=
  Flow.precedesBy _ _ _ [9, 10, 11, 19] (by decide +kernel) path

theorem profiler_pull_pending_dispatch :
    let f := cupti_profiler_pull_dma_samples
    (f.code[9]?).map (containsOperand "_27 = &mut more; _26 = &two-phase-mut (*_27)") = some true ∧
    (f.code[9]?).map (containsOperand "_29 = &mut drained; _28 = &two-phase-mut (*_29); rc = drain_dma_samples") = some true ∧
    (f.code[9]?).map (containsOperand "(move _22, move _23, move _24, move _26, move _28) -> bb10") = some true ∧
    (f.code[12]?).map (chipCall "Switch" "copy drained; if move _37 -> bb16 else -> bb13") = some true ∧
    (f.code[13]?).map (chipCall "Switch" "copy overflow; if move _38 -> bb16 else -> bb14") = some true ∧
    (f.code[14]?).map (chipCall "Switch" "copy (*ctrl_30).stopped; if move _39 -> bb15 else -> bb17") = some true ∧
    (f.code[15]?).map (chipCall "Switch" "copy more; if move _40 -> bb17 else -> bb16") = some true ∧
    (f.code[17]?).map (containsOperand "_0 = copy rc") = some true := by
  decide +kernel

private def peakSlots : UInt32 :=
  let bit (i : UInt32) := (1 : UInt32) <<< i
  bit 2 ||| bit 3 ||| bit 9 ||| bit 10

theorem profiler_peak_slots :
    (cupti_profiler_PM_LTS_SLOT_MASK.code[1]?).map
      (containsOperand "_0 = const 1u32 wrap.<< const 2i32") = some true ∧
    (cupti_profiler_PM_PEAK_SLOT_MASK.code[1]?).map
      (containsOperand "_3 = const 1u32 wrap.<< const 3i32; _2 = read PM_LTS_SLOT_MASK | move _3") = some true ∧
    (cupti_profiler_PM_PEAK_SLOT_MASK.code[2]?).map
      (containsOperand "_6 = const 1u32 wrap.<< const 9i32; _1 = move _2 | move _6") = some true ∧
    (cupti_profiler_PM_PEAK_SLOT_MASK.code[3]?).map
      (containsOperand "_9 = const 1u32 wrap.<< const 10i32; _0 = move _1 | move _9") = some true ∧
    peakSlots = 1548 ∧ (1 &&& peakSlots) = 0 := by
  decide +kernel

-- Follow the extracted short-circuit branches to the pending write or return.
private def pendingTarget (checkOwner drained overflow stopped more : Bool) : Nat :=
  let f := cupti_profiler_pull_dma_samples
  let guard := branchTarget f 11 checkOwner
  let batch := if guard == 12 then branchTarget f guard drained else guard
  let loss := if batch == 13 then branchTarget f batch overflow else batch
  let tail := if loss == 14 then branchTarget f loss stopped else loss
  if tail == 15 then branchTarget f tail more else tail

theorem profiler_peak_refresh_dispatch :
    ∀ checkOwner drained overflow stopped more : Bool,
      pendingTarget checkOwner drained overflow stopped more =
        if checkOwner && (drained || overflow || (stopped && !more)) then 16 else 17 := by
  decide +kernel

theorem profiler_overflow_only_pending (stopped more : Bool) :
    pendingTarget true false true stopped more = 16 := by
  rw [profiler_peak_refresh_dispatch]
  rfl

theorem profiler_pull_pending_write {trace}
    (path : Walk cupti_profiler_pull_dma_samples 16 trace 18) :
    ∃ b ∈ trace, containsOperand "(*ctrl_30).peak_pending = const true; goto bb17" b = true :=
  Flow.precedesBy _ _ _ [16] (by decide +kernel) path

theorem profiler_pull_no_new_peak {pc trace k} (gate : pc = 4 ∨ pc = 17)
    (path : Walk cupti_profiler_pull_dma_samples pc trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::drain_dma_samples" && !containsOperand "peak_pending" b) = true := by
  rcases gate with rfl | rfl <;>
    exact regionAll_walk [4, 17, 18] (by decide +kernel) path (by decide +kernel)

theorem profiler_decode_peak_guards :
    let f := cupti_profiler_op_decode
    blockMatches f 21 "Switch" [22, 32]
      ["_74 = copy ctrl_consumed; _70 = move _71 > move _74",
       "_75 = copy ctrl_overflow; buffered = move _70 | move _75",
       "_77 = copy dma_stream", "_79 = copy peak_pending", "_80 = copy buffered",
       "_78 = move _79 | move _80", "skipped_drain = move _77 & move _78", "copy dma_stream; if move _81"] ∧
    blockMatches f 22 "Switch" [32, 23] ["copy skipped_drain; if move _82"] ∧
    blockMatches f 23 "rupti_cupti::profiler::pull_dma_samples" [24, 81] ["pull_rc = pull_dma_samples"] ∧
    blockMatches f 24 "Switch" [25, 30] ["copy pull_rc; _85 = move _86 != const 0i32; if move _85"] ∧
    blockMatches f 29 "Goto" [38] ["_0 = copy pull_rc"] ∧
    blockMatches f 34 "Switch" [35, 40] ["copy (*ctrl_94).peak_pending; if move _102"] := by
  decide +kernel

-- After a stopped short read the next pull skips hardware and leaves a clear bit clear.
-- Every suffix from that edge skips both the provider and its retry status.
theorem profiler_decode_confirmed_no_peaks {trace k}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 34 false) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::refresh_lts_peak" &&
      b.event != "rupti::cupti_ops::profiler_pm_status") = true :=
  regionAll_walk (List.range' 40 42) (by decide +kernel) path (by decide +kernel)

theorem profiler_pending_decode_peaks_before_consume {pc trace}
    (site : pc = 41 ∨ pc = 48 ∨ pc = 62 ∨ pc = 64 ∨ pc = 69)
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 34 true) trace pc) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::refresh_lts_peak" := by
  rcases site with rfl | rfl | rfl | rfl | rfl <;>
    exact Flow.precedes _ _ _ [35] (by decide +kernel) path

theorem profiler_decode_peak_status :
    let f := cupti_profiler_op_decode
    (f.code[35]?).map (chipCall "rupti_cupti::profiler::refresh_lts_peak"
      "(*ctrl_94); storage_live(_105); _105 = copy (*cfg).device; rc = refresh_lts_peak") = some true ∧
    (f.code[35]?).map Block.next = some [36, 81] ∧
    (f.code[36]?).map (chipCall "Switch" "copy rc; _106 = move _107 != const 0i32; if move _106 -> bb37 else -> bb39") = some true ∧
    (f.code[37]?).map (containsOperand "_0 = copy rc") = some true ∧
    (f.code[41]?).map (chipCall "rupti::pma::catch_up"
      "copy (*ctrl_94).dma_overflow; _112 = SampleRing { read: move _113, overflow: move _114 }") = some true ∧
    (f.code[42]?).map (containsOperand "(*ctrl_94).dma_overflow = const false") = some true ∧
    (f.code[42]?).map (containsOperand "copy next.read; (*ctrl_94).consumed = move _117") = some true := by
  decide +kernel

-- A mismatched collector returns 27 along this suffix, before any output or cursor write.
theorem profiler_decode_error_preserves_samples {trace k}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 36 true) trace k) :
    ∀ b ∈ trace, (returnsStatusUnchanged b && !containsOperand "header." b) = true :=
  regionAll_walk [37, 38, 77, 79, 80] (by decide +kernel) path (by decide +kernel)

theorem profiler_decode_append_guard :
    let f := cupti_profiler_op_decode
    (f.code[42]?).map (containsOperand "start_count = copy header.count") = some true ∧
    (f.code[55]?).map (chipCall "Switch"
      "_139 = copy header.count; storage_live(_140); _140 = copy start_count; _138 = move _139 > move _140; if move _138") = some true ∧
    branchTarget f 55 true = 56 ∧
    (f.code[56]?).map (containsOperand "copy (*ctrl_94).session; header.session = move _141") = some true ∧
    (f.code[56]?).map (containsOperand "copy (*ctrl_94).peak_dram_bps; header.peak_dram_bps = move _142") = some true ∧
    (f.code[56]?).map (chipCall "Switch" "copy start_count; _144 = move _145 == const 0u32") = some true ∧
    branchTarget f 56 true = 57 ∧ branchTarget f 56 false = 58 ∧
    (f.code[57]?).map (containsOperand "copy (*ctrl_94).peak_lts_sps") = some true ∧
    (f.code[58]?).map (chipCall "core::cmp::impls::max" "copy header.peak_lts_sps") = some true := by
  decide +kernel

theorem profiler_decode_no_append_no_merge {trace k}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 55 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "core::cmp::impls::max" :=
  excludes_walk (List.range' 61 21) (by decide +kernel) path (by decide +kernel)

-- Decode never collects a polling snapshot, even after a busy Stop.
theorem profiler_decode_no_collect {trace k}
    (path : Walk «cupti_profiler_op_decode» 0 trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::collect_sample" :=
  excludes_walk (List.range cupti_profiler_op_decode.code.length) (by decide +kernel) path (by decide +kernel)

theorem profiler_time_trigger_no_clock_query {trace k}
    (path : Walk «cupti_profiler_op_configure_pm»
      (branchTarget «cupti_profiler_op_configure_pm» 23 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::metadata::sysclk_khz" :=
  excludes_walk [33, 34, 35, 36, 37, 38, 39, 42, 43, 44] (by decide +kernel) path (by decide +kernel)

theorem profiler_missing_clock_no_conversion {trace k}
    (path : Walk «cupti_profiler_op_configure_pm»
      (branchTarget «cupti_profiler_op_configure_pm» 26 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::pma::sysclk_cycles_to_ns" :=
  excludes_walk [31, 32, 37, 42, 43] (by decide +kernel) path (by decide +kernel)

theorem profiler_configure_valid_before_read :
    Requires «cupti_profiler_op_configure_pm» 22 "core::ptr::const_ptr::read_unaligned" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 41, 42, 43, 44] (by decide +kernel) (by decide +kernel)

theorem profiler_configure_clock_before_conversion :
    Requires «cupti_profiler_op_configure_pm» 27 "rupti::pma::sysclk_cycles_to_ns" "rupti_cupti::metadata::sysclk_khz" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44] (by decide +kernel) (by decide +kernel)

theorem profiler_configure_read_before_check :
    Requires «cupti_profiler_op_configure_pm» 34 "rupti::cupti_ops::profiler_configure_check" "core::ptr::const_ptr::read_unaligned" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 40, 41, 42, 43, 44] (by decide +kernel) (by decide +kernel)

theorem profiler_configure_check_before_cfg_borrow :
    Requires «cupti_profiler_op_configure_pm» 38 "core::cell::get" "rupti::cupti_ops::profiler_configure_check" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 37, 40, 41, 42, 43, 44] (by decide +kernel) (by decide +kernel)

theorem profiler_start_valid_plan_before_cfg_borrow :
    Requires «cupti_profiler_op_start_pm» 7 "core::cell::get" "rupti::cupti_ops::profiler_valid_plan" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 66, 67, 68, 69, 70] (by decide +kernel) (by decide +kernel)

theorem profiler_start_valid_plan_before_prev_borrow :
    Requires «cupti_profiler_op_start_pm» 8 "core::cell::get" "rupti::cupti_ops::profiler_valid_plan" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 66, 67, 68, 69, 70] (by decide +kernel) (by decide +kernel)

theorem profiler_start_valid_plan_before_snapshot :
    Requires «cupti_profiler_op_start_pm» 22 "rupti_cupti::profiler::take_snapshot" "rupti::cupti_ops::profiler_valid_plan" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 66, 67, 68, 69, 70] (by decide +kernel) (by decide +kernel)

theorem profiler_start_ownership_before_snapshot :
    Requires «cupti_profiler_op_start_pm» 22 "rupti_cupti::profiler::take_snapshot" "rupti_cupti::profiler::owns_collector" :=
  requires_of_cut _ _ _ _ (List.range 10 ++ List.range' 65 6) (by decide +kernel) (by decide +kernel)

theorem profiler_start_mmap_before_continuous :
    Requires «cupti_profiler_op_start_pm» 58 "rupti_cupti::profiler::start_continuous_backend" "rupti_cupti::ffi::mmap_anon" :=
  requires_of_cut _ _ _ _ (List.range 37 ++ [41] ++ List.range' 65 6) (by decide +kernel) (by decide +kernel)

theorem profiler_start_ownership_before_peaks :
    Requires cupti_profiler_op_start_pm 11 "rupti_cupti::profiler::checked_peaks" "rupti_cupti::profiler::owns_collector" :=
  requires_of_cut _ _ _ _ (List.range 10 ++ List.range' 65 6) (by decide +kernel) (by decide +kernel)

-- Only the owned branch requires a peak query before allocation and startup.
theorem profiler_owned_start_peaks_before_setup {pc trace}
    (site : pc = 36 ∨ pc = 58 ∨ pc = 62)
    (path : Walk cupti_profiler_op_start_pm (branchTarget cupti_profiler_op_start_pm 10 true) trace pc) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::checked_peaks" := by
  rcases site with rfl | rfl | rfl <;>
    exact Flow.precedes _ _ _ [11] (by decide +kernel) path

theorem profiler_start_backend_before_running :
    Requires «cupti_profiler_op_start_pm» 62 "core::cell::get" "rupti_cupti::profiler::start_continuous_backend" :=
  requires_of_cut _ _ _ _ (List.range 59 ++ List.range' 65 6) (by decide +kernel) (by decide +kernel)

theorem profiler_start_backend_before_release_on_failure :
    Requires «cupti_profiler_op_start_pm» 60 "rupti_cupti::profiler::release_ring" "rupti_cupti::profiler::start_continuous_backend" :=
  requires_of_cut _ _ _ _ (List.range 59 ++ List.range' 65 6) (by decide +kernel) (by decide +kernel)

theorem profiler_start_no_reader_close {trace k}
    (path : Walk «cupti_profiler_op_start_pm» 0 trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::close_reader" :=
  excludes_walk (List.range 71) (by decide +kernel) path (by decide +kernel)

theorem profiler_continuous_ownership_before_start :
    Requires cupti_profiler_start_continuous_backend 20 "rupti_cupti::profiler::start_stream" "rupti_cupti::profiler::owns_collector" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 45] (by decide +kernel) (by decide +kernel)

theorem profiler_continuous_ownership_before_status :
    Requires cupti_profiler_start_continuous_backend 10 "rupti::cupti_ops::profiler_backend_status" "rupti_cupti::profiler::owns_collector" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 45] (by decide +kernel) (by decide +kernel)

theorem profiler_continuous_status_before_worker :
    Requires cupti_profiler_start_continuous_backend 36 "rupti_cupti::ffi::thread_create" "rupti::cupti_ops::profiler_backend_status" :=
  requires_of_cut _ _ _ _ (List.range 11 ++ [45]) (by decide +kernel) (by decide +kernel)

theorem profiler_continuous_batch_before_start :
    Requires cupti_profiler_start_continuous_backend 20 "rupti_cupti::profiler::start_stream" "rupti_cupti::ffi::mmap_anon" :=
  requires_of_cut _ _ _ _ (List.range 16 ++ List.range' 30 16) (by decide +kernel) (by decide +kernel)

theorem profiler_continuous_free_before_status :
    Requires cupti_profiler_start_continuous_backend 24 "rupti::cupti_ops::profiler_pm_status" "rupti_cupti::ffi::munmap_anon" :=
  requires_of_cut _ _ _ _ (List.range 24 ++ List.range' 26 20) (by decide +kernel) (by decide +kernel)

theorem profiler_ring_allocation_guard :
    let f := cupti_profiler_op_start_pm
    blockMatches f 38 "core::ptr::mut_ptr::is_null" [39, 70] ["copy ring; _59 = core"] ∧
    blockMatches f 39 "Switch" [40, 42] ["if move _59"] ∧
    blockMatches f 40 "Goto" [41] ["_0 = const 8i32"] := by
  decide +kernel

theorem profiler_dma_allocation_guard :
    let f := cupti_profiler_start_continuous_backend
    blockMatches f 14 "core::mem::size_of" [15, 45] ["size_of<FullSnapshot>"] ∧
    blockMatches f 15 "rupti_cupti::ffi::mmap_anon" [16, 45]
      ["bytes = read DMA_DRAIN_BATCH wrap.* move _34", "copy bytes; _36 = mmap_anon(move _37)"] ∧
    blockMatches f 16 "core::ptr::mut_ptr::cast" [17, 45] ["batch = core", "(move _36)"] ∧
    blockMatches f 17 "core::ptr::mut_ptr::is_null" [18, 45] ["copy batch; _38 = core"] ∧
    blockMatches f 18 "Switch" [19, 20] ["if move _38"] ∧
    blockMatches f 19 "Goto" [29] ["_0 = const 8i32"] := by
  decide +kernel

theorem profiler_dma_oom_no_hardware {trace k}
    (path : Walk cupti_profiler_start_continuous_backend
      (branchTarget cupti_profiler_start_continuous_backend 18 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") &&
      (!containsOperand "_0 =" b || containsOperand "_0 = const 8i32" b)) = true :=
  regionAll_walk [19, 29, 41, 44] (by decide +kernel) path (by decide +kernel)

theorem profiler_dma_failed_start_frees_batch {trace}
    (path : Walk cupti_profiler_start_continuous_backend
      (branchTarget cupti_profiler_start_continuous_backend 21 true) trace 44) :
    ∃ b ∈ trace, b.event = "rupti_cupti::ffi::munmap_anon" :=
  Flow.precedes _ _ _ [22, 23, 45] (by decide +kernel) path

theorem profiler_dma_start_errno_part1 :
    let f := cupti_profiler_start_continuous_backend
    blockMatches f 21 "Switch" [22, 26] ["copy rc; _47 = move _48 != const 0i32"] ∧
    blockMatches f 22 "core::ptr::mut_ptr::cast" [23, 45] ["_51 = copy batch; _50 = core", "(move _51)"] ∧
    blockMatches f 23 "rupti_cupti::ffi::munmap_anon" [24, 45] ["_52 = copy bytes", "munmap_anon(move _50, move _52)"] ∧
    blockMatches f 24 "rupti::cupti_ops::profiler_pm_status" [25, 45] ["_53 = copy rc; _0 = profiler_pm_status(move _53)"] := by
  decide +kernel

theorem profiler_dma_start_errno_part2 :
    let h := cupti_ops_profiler_pm_status
    blockMatches h 11 "Switch" [12, 13] ["copy rc; _12 = move _13 == const -16i32"] ∧
    blockMatches h 12 "Goto" [15] [] ∧
    blockMatches h 13 "Switch" [14, 16] ["copy rc; _14 = move _15 == const -11i32"] ∧
    blockMatches h 14 "Goto" [15] [] ∧
    blockMatches h 15 "Goto" [17] ["_0 = const 13i32"] := by
  decide +kernel

theorem profiler_dma_start_errno_part3 :
    let g := cupti_profiler_op_start_pm
    blockMatches g 58 "rupti_cupti::profiler::start_continuous_backend" [59, 70] ["start_rc = start_continuous_backend"] ∧
    blockMatches g 59 "Switch" [60, 62] ["copy start_rc; _99 = move _100 != const 0i32"] ∧
    blockMatches g 60 "rupti_cupti::profiler::release_ring" [61, 70] [] ∧
    blockMatches g 61 "Goto" [68] ["_0 = copy start_rc"] := by
  decide +kernel

theorem profiler_dma_failed_start_no_stop_or_overwrite {trace k}
    (path : Walk cupti_profiler_start_continuous_backend 25 trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "_0 =" b) = true :=
  regionAll_walk [25, 28, 29, 41, 44] (by decide +kernel) path (by decide +kernel)

theorem profiler_stop_worker_before_drain :
    Requires «cupti_profiler_op_stop_pm» 11 "rupti_cupti::profiler::pull_dma_samples" "rupti_cupti::profiler::stop_worker" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 39, 40, 41, 42] (by decide +kernel) (by decide +kernel)

theorem profiler_stop_worker_before_collect :
    Requires «cupti_profiler_op_stop_pm» 26 "rupti_cupti::profiler::collect_sample" "rupti_cupti::profiler::stop_worker" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 39, 40, 41, 42] (by decide +kernel) (by decide +kernel)

theorem profiler_stop_ownership_before_decision :
    Requires «cupti_profiler_op_stop_pm» 21 "rupti::cupti_ops::profiler_stop_snapshot" "rupti_cupti::profiler::owns_collector" :=
  requires_of_cut _ _ _ _ (List.range 20 ++ [34, 35, 36, 37, 38, 39, 40, 41, 42]) (by decide +kernel) (by decide +kernel)

theorem profiler_stop_decision_before_collect :
    Requires «cupti_profiler_op_stop_pm» 26 "rupti_cupti::profiler::collect_sample" "rupti::cupti_ops::profiler_stop_snapshot" :=
  requires_of_cut _ _ _ _ (List.range 22 ++ [34, 35, 36, 37, 38, 39, 40, 41, 42]) (by decide +kernel) (by decide +kernel)

theorem profiler_stop_worker_before_peaks :
    Requires «cupti_profiler_op_stop_pm» 36 "rupti_cupti::profiler::refresh_lts_peak" "rupti_cupti::profiler::stop_worker" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 39, 40, 41, 42] (by decide +kernel) (by decide +kernel)

theorem profiler_refresh_peaks_before_lts_max :
    Requires cupti_profiler_refresh_lts_peak 7 "core::cmp::impls::max" "rupti_cupti::profiler::image_peaks" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem profiler_disable_stop_before_release :
    Requires cupti_profiler_disable_pm_slot 49 "rupti_cupti::profiler::release_ring" "rupti_cupti::profiler::stop_worker" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem profiler_disable_release_before_clear :
    Requires cupti_profiler_disable_pm_slot 53 "core::sync::atomic::store" "rupti_cupti::profiler::release_ring" :=
  requires_of_cut _ _ _ _ (List.range 50 ++ [55, 56]) (by decide +kernel) (by decide +kernel)

theorem profiler_disable_check_before_close :
    Requires cupti_profiler_disable_pm_slot 27 "rupti_cupti::profiler::close_reader" "rupti_cupti::profiler::cleanup_status" :=
  requires_of_cut _ _ _ _ (List.range 23 ++ [47, 55, 56]) (by decide +kernel) (by decide +kernel)

theorem profiler_release_local_mappings :
    let f := cupti_profiler_release_ring
    (f.code[8]?).map (chipCall "rupti_cupti::ffi::munmap_anon" "munmap_anon(move _18, move _20) -> bb9") = some true ∧
    (f.code[9]?).map (chipCall "core::ptr::null_mut" "_21 = null_mut<SampleCell>") = some true ∧
    (f.code[10]?).map (containsOperand "(*cfg).ring = move _21") = some true ∧
    (f.code[16]?).map (chipCall "rupti_cupti::ffi::munmap_anon" "munmap_anon(move _25, move _27) -> bb17") = some true ∧
    (f.code[17]?).map (chipCall "core::ptr::null_mut" "_29 = null_mut<FullSnapshot>") = some true ∧
    (f.code[18]?).map (containsOperand "(*ctrl).dma_batch = move _29") = some true := by
  decide +kernel

theorem profiler_release_keeps_identity :
    cupti_profiler_release_ring.code.all (fun b =>
      !containsOperand "peaks_ok" b && !containsOperand "peak_gen" b &&
      !containsOperand "peak_dram_bps" b) = true := by
  decide +kernel

theorem profiler_disable_reset_before_release_object :
    Requires cupti_profiler_disable_pm_slot 53 "core::sync::atomic::store" "rupti_cupti::profiler::new" :=
  requires_of_cut _ _ _ _ (List.range 51 ++ [55, 56]) (by decide +kernel) (by decide +kernel)

theorem profiler_decode_info_before_pull :
    Requires «cupti_profiler_op_decode» 23 "rupti_cupti::profiler::pull_dma_samples" "rupti_cupti::profiler::image_info" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 81] (by decide +kernel) (by decide +kernel)

-- Block 21 combines unread intervals and overflow before the DMA gate.
-- Only a DMA stream with clear peaks and an empty buffer pulls.
theorem profiler_decode_dma_dispatch (dma pending unread overflow : Bool) :
    let f := cupti_profiler_op_decode
    let buffered := unread || overflow
    let skipped := dma && (pending || buffered)
    let gate := branchTarget f 21 dma
    (if gate == 22 then branchTarget f gate skipped else gate) =
      (if dma && !pending && !unread && !overflow then 23 else 32) := by
  cases dma <;> cases pending <;> cases unread <;> cases overflow <;> decide +kernel

theorem profiler_decode_polling_no_drain {trace k}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 21 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::pull_dma_samples" :=
  excludes_walk (List.range' 32 50) (by decide +kernel) path (by decide +kernel)

theorem profiler_decode_pending_no_drain {trace k}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 22 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::pull_dma_samples" :=
  excludes_walk (List.range' 32 50) (by decide +kernel) path (by decide +kernel)

theorem profiler_decode_pull_before_peaks_or_catchup {pc trace}
    (site : pc = 35 ∨ pc = 41)
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 22 false) trace pc) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::pull_dma_samples" := by
  rcases site with rfl | rfl <;>
    exact Flow.precedes _ _ _ [23] (by decide +kernel) path

theorem profiler_dma_drain_budget :
    let f := cupti_profiler_drain_dma_samples
    (cupti_profiler_DMA_DRAIN_ROUNDS.code[0]?).map (containsOperand "_0 = const 16usize") = some true ∧
    (cupti_ops_DMA_DRAIN_BATCH.code[0]?).map (containsOperand "_0 = const 256usize") = some true ∧
    (f.code[0]?).map (containsOperand "(*more_out) = const false; (*drained_out) = const false") = some true ∧
    (f.code[7]?).map (chipCall "Switch" "copy (*ctrl).stopped; if move _20 -> bb8 else -> bb9") = some true ∧
    (f.code[8]?).map (chipCall "Switch" "copy (*ctrl).dma_more; if move _21 -> bb9 else -> bb60") = some true ∧
    (f.code[10]?).map (containsOperand "(*more_out) = const true; storage_live(round); round = const 0usize") = some true ∧
    (f.code[11]?).map (chipCall "Switch" "copy round; _27 = move _28 < read DMA_DRAIN_ROUNDS; if move _27 -> bb12 else -> bb58") = some true ∧
    blockMatches f 44 "Switch" [45, 56] ["copy count; storage_live(_98); _98 = copy limit; _96 = move _97 < move _98"] ∧
    blockMatches f 56 "Goto" [57] [] ∧
    blockMatches f 57 "Goto" [11] ["(*ctrl).dma_ov_empty = const false", "round = copy round wrap.+ const 1usize"] := by
  decide +kernel

theorem profiler_dma_short_read_dispatch :
    let f := cupti_profiler_drain_dma_samples
    blockMatches f 45 "Switch" [46, 50]
      ["_100 = copy ov", "_101 = copy (*ctrl).stopped", "_102 = copy count",
       "_99 = (move _100, move _101, move _102)", "switch copy _99._0 -> 0i32: bb46"] ∧
    blockMatches f 46 "Switch" [47, 49] ["if copy _99._1"] ∧
    blockMatches f 47 "Switch" [48, 49] ["_103 = const 1usize <= copy _99._2; if move _103"] ∧
    blockMatches f 48 "Goto" [57] [] ∧
    blockMatches f 49 "Goto" [54] ["(*ctrl).dma_ov_empty = const false; (*more_out) = const false"] := by
  decide +kernel

theorem profiler_dma_stopped_overflow_termination :
    let f := cupti_profiler_drain_dma_samples
    blockMatches f 50 "Switch" [51, 53] ["if copy _99._1"] ∧
    blockMatches f 51 "Switch" [52, 53] ["switch copy _99._2 -> 0usize: bb52"] ∧
    blockMatches f 52 "Goto" [54]
      ["_104 = copy (*ctrl).dma_ov_empty; (*ctrl).dma_ov_empty = ~(move _104)",
       "_105 = copy (*ctrl).dma_ov_empty; (*more_out) = move _105"] ∧
    blockMatches f 53 "Goto" [54] ["(*ctrl).dma_ov_empty = const false"] := by
  decide +kernel

-- Follow the extracted branches for stopped reads. The two outputs are the
-- retry bit and more_out, in that order. The leaf assignments are checked above.
private def stoppedRead (short overflow empty seen : Bool) : Bool × Bool :=
  let f := cupti_profiler_drain_dma_samples
  let next := branchTarget f 44 short
  let kind := if next == 45 then branchTarget f next (!overflow) else next
  let stopped := if kind == 46 || kind == 50 then branchTarget f kind true else kind
  let leaf := if stopped == 47 then branchTarget f stopped (!empty)
              else if stopped == 51 then branchTarget f stopped empty else stopped
  if leaf == 49 then (false, false)
  else if leaf == 52 then (!seen, !seen)
  else (false, true)

theorem profiler_dma_stopped_exhaustion (short overflow empty seen : Bool)
    (positiveLimit : empty = true → short = true) :
    (stoppedRead short overflow empty seen).2 = false ↔
      empty = true ∧ (overflow = false ∨ seen = true) := by
  cases short <;> cases overflow <;> cases empty <;> cases seen <;>
    first | exact False.elim (Bool.false_ne_true (positiveLimit rfl)) | decide +kernel

-- The collector reports overflow only on an empty successful read.
-- Compare the selected collector assignment with the consumer's retry bit.
private def collectorRetry (failed overflow seen : Bool) : Bool :=
  if overflow then branchTarget counter_ops_drain_overflow_ops 20 seen == 23
  else if branchTarget counter_ops_drain_passes_ops 1 failed == 2 then seen else false

theorem profiler_dma_stopped_retry_lockstep (failed overflow short empty seen : Bool)
    (loss : overflow = true → failed = false ∧ empty = true)
    (positiveLimit : empty = true → short = true) :
    collectorRetry failed overflow seen =
      (if failed then seen else (stoppedRead short overflow empty seen).1) := by
  cases overflow
  · cases failed <;> cases short <;> cases empty <;> cases seen <;> decide +kernel
  · obtain ⟨rfl, rfl⟩ := loss rfl
    have full := positiveLimit rfl
    subst short
    cases seen <;> decide +kernel

theorem profiler_dma_stopped_short_continues {trace}
    (path : Walk cupti_profiler_drain_dma_samples
      (branchTarget cupti_profiler_drain_dma_samples 47 true) trace 11) :
    ∃ b ∈ trace, containsOperand "(*ctrl).dma_ov_empty = const false; round = copy round wrap.+ const 1usize" b = true :=
  Flow.precedesBy _ _ _ [48, 57] (by decide +kernel) path

theorem profiler_dma_stopped_short_preserves_more :
    [48, 57].all (fun pc => cupti_profiler_drain_dma_samples.code[pc]?.any
      (fun b => !containsOperand "(*more_out)" b)) = true := by
  decide +kernel

theorem profiler_dma_short_overflow_preserves_tail :
    stoppedRead true true true false = (true, true) := by decide +kernel

theorem profiler_dma_second_empty_overflow_finishes :
    stoppedRead true true true true = (false, false) := by decide +kernel

theorem profiler_dma_overflow_exits_round {trace k}
    (path : Walk cupti_profiler_drain_dma_samples
      (branchTarget cupti_profiler_drain_dma_samples 45 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::drain_round" :=
  excludes_walk [50, 51, 52, 53, 54, 55, 59, 64] (by decide +kernel) path (by decide +kernel)

theorem profiler_dma_stopped_empty_no_read {trace k}
    (path : Walk cupti_profiler_drain_dma_samples (branchTarget cupti_profiler_drain_dma_samples 8 false) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::drain_round" && !containsOperand "(*drained_out)" b && !containsOperand "(*more_out)" b) = true :=
  regionAll_walk [60, 61, 63, 64] (by decide +kernel) path (by decide +kernel)

theorem profiler_dma_cursor_before_limit :
    Requires cupti_profiler_drain_dma_samples 13 "rupti::cupti_ops::profiler_dma_limit" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ (List.range 13 ++ List.range' 58 8) (by decide +kernel) (by decide +kernel)

theorem profiler_dma_limit_before_read :
    Requires cupti_profiler_drain_dma_samples 22 "rupti_cupti::profiler::drain_round" "rupti::cupti_ops::profiler_dma_limit" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 58, 59, 60, 61, 62, 63, 64, 65] (by decide +kernel) (by decide +kernel)

-- Each new round samples the cursor again, including after a full batch.
theorem profiler_dma_read_bound :
    let f := cupti_profiler_drain_dma_samples
    (f.code[12]?).map (chipCall "core::sync::atomic::load"
      "_30 = copy (*cfg).capacity; storage_live(_31); storage_live(_32); _32 = &(*slot).published; storage_live(_33); _33 = core::sync::atomic::Ordering::SeqCst") = some true ∧
    (f.code[13]?).map (chipCall "rupti::cupti_ops::profiler_dma_limit"
      "_34 = copy (*ctrl).consumed; storage_live(_35); _35 = copy (*ctrl).dma_primed; limit = profiler_dma_limit(move _30, move _31, move _34, move _35)") = some true ∧
    (f.code[14]?).map (chipCall "Switch" "copy limit; _36 = move _37 == const 0usize; if move _36 -> bb15 else -> bb16") = some true ∧
    (f.code[22]?).map (containsOperand "_53 = copy limit") = some true ∧
    (f.code[22]?).map (chipCall "rupti_cupti::profiler::drain_round"
      "(move _50, move _51, move _52, move _53, move _54, move _56) -> bb23") = some true := by
  decide +kernel

-- Neither a zero limit nor budget exhaustion signals a short read.
theorem profiler_dma_deferred_tail {pc trace k} (gate : pc = 15 ∨ pc = 58)
    (path : Walk cupti_profiler_drain_dma_samples pc trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::drain_round" && !containsOperand "(*more_out)" b) = true := by
  rcases gate with rfl | rfl <;>
    exact regionAll_walk [15, 55, 58, 59, 64] (by decide +kernel) path (by decide +kernel)

-- At most one publication per capped snapshot. Priming consumes one without publishing.
theorem profiler_dma_publish_bound :
    let f := cupti_profiler_drain_dma_samples
    (f.code[27]?).map (chipCall "Switch" "copy ov; _63 = move _64 != const 0i32; if move _63 -> bb28") = some true ∧
    (f.code[28]?).map (containsOperand "(*overflow_out) = const true; (*ctrl).dma_primed = const false") = some true ∧
    (f.code[30]?).map (chipCall "core::cmp::impls::min"
      "copy count; storage_live(_67); _67 = copy limit; capped = impl_Ord_for_usize::min(move _66, move _67)") = some true ∧
    (f.code[31]?).map (containsOperand "i = const 0usize") = some true ∧
    (f.code[32]?).map (chipCall "Switch" "copy i; storage_live(_71); _71 = copy capped; _69 = move _70 < move _71; if move _69 -> bb33 else -> bb44") = some true ∧
    (f.code[35]?).map (chipCall "Switch" "copy (*ctrl).dma_primed; if move _76 -> bb36 else -> bb42") = some true ∧
    (f.code[42]?).map (containsOperand "(*ctrl).dma_primed = const true; goto bb43") = some true ∧
    (f.code[43]?).map (containsOperand "i = copy i wrap.+ const 1usize") = some true ∧
    (f.code[43]?).map Block.next = some [32] := by
  decide +kernel

theorem profiler_dma_publish_advances {trace}
    (path : Walk cupti_profiler_drain_dma_samples 39 trace 38) :
    ∃ b ∈ trace, containsOperand "i = copy i wrap.+ const 1usize" b = true :=
  Flow.precedesBy _ _ _ [39, 41, 43] (by decide +kernel) path

-- Read the assignments selected by the actual short-circuit edges.
private def completionMore (dma dmaMore stopped skipped : Bool) : Option Bool :=
  let f := cupti_profiler_decode_completion
  let gate := branchTarget f 0 dma
  let first := if gate == 1 then branchTarget f gate dmaMore else gate
  let leaf := if first == 3 then branchTarget f first stopped else first
  match (f.code[leaf]?).map Block.operations with
  | some "more_hw = const true; goto bb7;" => some true
  | some "more_hw = const false; goto bb6;" => some false
  | some "more_hw = const false; goto bb9;" => some false
  | some "more_hw = copy skipped_drain; goto bb6;" => some skipped
  | _ => none

theorem profiler_decode_more_hw (dma dmaMore stopped skipped : Bool) :
    completionMore dma dmaMore stopped skipped = some (dma && (dmaMore || (!stopped && skipped))) := by
  cases dma <;> cases dmaMore <;> cases stopped <;> cases skipped <;> decide +kernel

theorem profiler_decode_release_guards :
    let f := cupti_profiler_decode_completion
    (f.code[0]?).map (chipCall "Switch" "copy (*ctrl).dma_stream; if move _7 -> bb1 else -> bb8") = some true ∧
    (f.code[7]?).map Block.next = some [9] ∧
    (f.code[1]?).map (chipCall "Switch" "copy (*ctrl).dma_more; if move _8 -> bb2 else -> bb3") = some true ∧
    (f.code[3]?).map (chipCall "Switch" "copy (*ctrl).stopped; if move _9 -> bb4 else -> bb5") = some true ∧
    (f.code[6]?).map Block.next = some [7] ∧
    (f.code[9]?).map (chipCall "Switch" "copy (*ctrl).stopped; if move _11 -> bb10 else -> bb12") = some true ∧
    (f.code[10]?).map (chipCall "Switch" "copy more_hw; if move _12 -> bb12 else -> bb11") = some true ∧
    (f.code[11]?).map (containsOperand "copy (*ctrl).consumed; storage_live(_14); _14 = copy end; done = move _13 == move _14") = some true ∧
    (f.code[12]?).map (containsOperand "done = const false; goto bb13") = some true := by
  decide +kernel

theorem profiler_decode_pending_reason :
    let f := cupti_profiler_decode_completion
    (f.code[13]?).map (chipCall "Switch"
      "copy count; storage_live(_18); _18 = copy capacity; _16 = move _17 < move _18; if move _16 -> bb14 else -> bb16") = some true ∧
    (f.code[14]?).map (chipCall "Switch" "copy more_hw; if move _19 -> bb15 else -> bb17") = some true ∧
    (f.code[15]?).map (containsOperand "stop_reason = const 0u32; goto bb19") = some true ∧
    (f.code[16]?).map Block.next = some [17] ∧
    (f.code[17]?).map (chipCall "rupti::cupti_ops::profiler_decode_stop_reason"
      "copy count; storage_live(_21); _21 = copy capacity; stop_reason = profiler_decode_stop_reason(move _20, move _21)") = some true ∧
    (f.code[19]?).map (chipCall "Return"
      "copy done; storage_live(_23); _23 = copy stop_reason; _0 = (move _22, move _23)") = some true := by
  decide +kernel

-- Only the stopped, drained case tests cursor equality. A full image always
-- takes the ordinary reason branch, even when the hardware tail is unknown.
theorem profiler_decode_outcomes (dma dmaMore stopped skipped : Bool) :
    let f := cupti_profiler_decode_completion
    let more := dma && (dmaMore || (!stopped && skipped))
    let check := branchTarget f 9 stopped
    (if check == 10 then branchTarget f check more else check) =
      (if stopped && !(dma && dmaMore) then 11 else 12) ∧
    branchTarget f 13 true = 14 ∧
    branchTarget f 14 more = (if more then 15 else 17) ∧
    branchTarget f 13 false = 16 := by
  cases dma <;> cases dmaMore <;> cases stopped <;> cases skipped <;> decide +kernel

-- With space left, count < capacity also selects the unequal arm in the helper.
theorem profiler_polling_end_of_records (dmaMore stopped skipped : Bool)
    {count capacity : Nat} (space : count < capacity) :
    let f := cupti_profiler_decode_completion
    let g := cupti_ops_profiler_decode_stop_reason
    completionMore false dmaMore stopped skipped = some false ∧
    branchTarget f 13 (decide (count < capacity)) = 14 ∧
    (f.code[branchTarget f 14 false]?).map Block.event = some "rupti::cupti_ops::profiler_decode_stop_reason" ∧
    (g.code[branchTarget g 0 (decide (count = capacity))]?).map (containsOperand "_0 = const 2u32") = some true := by
  simp only [decide_eq_true space, decide_eq_false (Nat.ne_of_lt space)]
  cases dmaMore <;> cases stopped <;> cases skipped <;> decide +kernel

-- Successful final retry, with the reader at end. Space yields END_OF_RECORDS,
-- equality yields COUNTER_DATA_FULL, and either reason permits immediate release.
theorem profiler_decode_final_retry :
    let f := cupti_profiler_decode_completion
    let g := cupti_ops_profiler_decode_stop_reason
    let d := cupti_profiler_op_decode
    completionMore true false true true = some false ∧
    branchTarget f 9 true = 10 ∧ branchTarget f 10 false = 11 ∧
    branchTarget f 14 false = 17 ∧
    (g.code[0]?).map (chipCall "Switch" "copy count; storage_live(_5); _5 = copy capacity; _3 = move _4 == move _5") = some true ∧
    (g.code[branchTarget g 0 false]?).map (containsOperand "_0 = const 2u32") = some true ∧
    (g.code[branchTarget g 0 true]?).map (containsOperand "_0 = const 1u32") = some true ∧
    (d.code[branchTarget d 68 true]?).map Block.event = some "rupti_cupti::profiler::release_ring" := by
  decide +kernel

theorem profiler_decode_completion_dispatch :
    let f := cupti_profiler_op_decode
    (f.code[62]?).map (chipCall "rupti_cupti::profiler::decode_completion"
      "_152 = copy skipped_drain; storage_live(_153); _153 = copy end") = some true ∧
    (f.code[62]?).map (containsOperand "(move _151, move _152, move _153, move _154, move _156) -> bb63") = some true ∧
    (f.code[63]?).map (containsOperand "done = copy _150._0; storage_live(stop_reason); stop_reason = copy _150._1") = some true ∧
    (f.code[67]?).map (chipCall "core::ptr::mut_ptr::write"
      "(*params).decode_stop_reason; storage_live(_167); _167 = copy stop_reason") = some true ∧
    (f.code[68]?).map (chipCall "Switch" "copy done; if move _168 -> bb69 else -> bb71") = some true ∧
    (f.code[69]?).map Block.event = some "rupti_cupti::profiler::release_ring" := by
  decide +kernel

theorem profiler_decode_not_done_keeps_ring {trace k}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 68 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::release_ring" :=
  excludes_walk [71, 72, 80, 81] (by decide +kernel) path (by decide +kernel)

theorem profiler_decode_completion_before_reason :
    Requires cupti_profiler_op_decode 67 "core::ptr::mut_ptr::write" "rupti_cupti::profiler::decode_completion" :=
  requires_of_cut _ _ _ _ (List.range 63 ++ List.range' 73 9) (by decide +kernel) (by decide +kernel)

theorem profiler_refresh_max_before_commit :
    Requires cupti_profiler_refresh_lts_peak 8 "Goto" "core::cmp::impls::max" :=
  requires_of_cut _ _ _ _ (List.range 8 ++ List.range' 9 5) (by decide +kernel) (by decide +kernel)

theorem profiler_decode_catchup_before_lts_max :
    Requires «cupti_profiler_op_decode» 58 "core::cmp::impls::max" "rupti::pma::catch_up" :=
  requires_of_cut _ _ _ _ (List.range 42 ++ List.range' 73 9) (by decide +kernel) (by decide +kernel)

theorem profiler_decode_catchup_before_copy :
    Requires «cupti_profiler_op_decode» 48 "rupti_cupti::profiler::copy_sample" "rupti::pma::catch_up" :=
  requires_of_cut _ _ _ _ (List.range 42 ++ List.range' 73 9) (by decide +kernel) (by decide +kernel)

theorem profiler_decode_offset_before_copy :
    Requires «cupti_profiler_op_decode» 48 "rupti_cupti::profiler::copy_sample" "rupti::cupti_ops::profiler_sample_offset" :=
  requires_of_cut _ _ _ _ (List.range 46 ++ List.range' 53 29) (by decide +kernel) (by decide +kernel)

theorem profiler_decode_catchup_before_write_hdr :
    Requires «cupti_profiler_op_decode» 64 "core::ptr::mut_ptr::write_unaligned" "rupti::pma::catch_up" :=
  requires_of_cut _ _ _ _ (List.range 42 ++ List.range' 73 9) (by decide +kernel) (by decide +kernel)

theorem profiler_decode_write_hdr_before_release :
    Requires «cupti_profiler_op_decode» 69 "rupti_cupti::profiler::release_ring" "core::ptr::mut_ptr::write_unaligned" :=
  requires_of_cut _ _ _ _ (List.range 65 ++ List.range' 73 9) (by decide +kernel) (by decide +kernel)

theorem fb_subdevice_before_control :
    Requires «counters_fb_info» 1 "rupti::counters::fb_query" "rupti::counters::rm_from_ids" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

-- Repeated calls with the same event must cross the specified block.
private def siteCut (f : Body) (site pc : Nat) (region : List Nat) : Bool :=
  region.contains 0 && region.all fun i =>
    match f.code[i]? with
    | none => false
    | some b => i != pc && (i == site || b.next.all region.contains)

private theorem requires_of_site (f : Body) (pc : Nat) (ev req : String)
    (site : Nat) (operand : String) (region : List Nat)
    (hev : (f.code[pc]?).map Block.event = some ev)
    (hsite : (f.code[site]?).map (chipCall req operand) = some true)
    (hcut : siteCut f site pc region = true) : Requires f pc ev req := by
  refine ⟨hev, ?_⟩
  simp only [siteCut, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcut
  intro trace path
  suffices ∀ i, Walk f i trace pc → i ∈ region → ∃ b ∈ trace, b.event = req from
    this 0 path hcut.1
  clear path
  intro i walk
  generalize eq : pc = k at walk
  induction walk with
  | nil i =>
    intro mem
    have h := hcut.2 i mem
    subst i
    cases hx : f.code[pc]? <;> simp [hx] at h
  | @step i j k b t block edge _ ih =>
    intro mem
    by_cases found : i = site
    · subst i
      simp [block, chipCall] at hsite
      exact ⟨b, by simp, hsite.1⟩
    have h := hcut.2 i mem
    simp [block, found] at h
    obtain ⟨x, hx, he⟩ := ih eq (h.2 _ edge)
    exact ⟨x, List.mem_cons_of_mem _ hx, he⟩

-- The setup batch and the activation batch have distinct storage and modes.
theorem counter_periodic_activation_all_or_none :
    let f := counter_ops_activate_periodic_stream_ops
    blockMatches counter_ops_prepare_periodic_setup_ops 15 "rupti::rm_proto::empty" [16, 73] ["batch = rupti::rm_proto::{Batch}::empty(const 1u32)"] ∧
    blockMatches counter_ops_prepare_periodic_setup_ops 34 "rupti::counter_ops::exec_batch_ops" [35, 73] ["&mut batch", "rc1 = exec_batch_ops"] ∧
    blockMatches f 21 "rupti::counter_ops::push_write_ops" [22, 48]
      ["_57 = &mut trigger; _56 = &two-phase-mut (*_57)", "(move _56, move _58, move _59, move _60)"] ∧
    blockMatches f 36 "rupti::counter_ops::exec_batch_ops" [37, 48]
      ["_78 = &mut trigger; _77 = &two-phase-mut (*_78)", "rc2 = exec_batch_ops", "move _77, const true)"] := by
  decide +kernel

theorem counter_periodic_activation_before_exec :
    Requires counter_ops_activate_periodic_stream_ops 36 "rupti::counter_ops::exec_batch_ops" "rupti::rm_proto::empty" :=
  requires_of_site _ _ _ _ 15 "trigger = rupti::rm_proto::{Batch}::empty(const 0u32)"
    (List.range 16 ++ List.range' 44 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem counter_periodic_activation_rollback_part1 :
    let f := counter_ops_activate_periodic_stream_ops
    blockMatches f 37 "Switch" [38, 46] ["copy rc2; _79 = move _80 != const 0i32; if move _79"] ∧
    blockMatches f 38 "rupti::counter_ops::disarm_periodic_ops" [39, 48]
      ["copy v", "&(*armed)", "copy armed_count", "drc_81 = disarm_periodic_ops"] ∧
    blockMatches f 39 "Switch" [40, 41] ["_87 = copy rc2", "copy drc_81; _89 = move _90 == const 0i32"] := by
  decide +kernel

theorem counter_periodic_activation_rollback_part2 :
    let f := counter_ops_activate_periodic_stream_ops
    blockMatches f 40 "Goto" [42] ["_88 = const 0usize"] ∧
    blockMatches f 41 "Goto" [42] ["_88 = copy armed_count"] ∧
    blockMatches f 42 "Goto" [43] ["copy drc_81; _91 = move _92 != const 0i32", "_0 = (move _87, move _88, move _91, const true, const 0u64)"] ∧
    blockMatches f 46 "Goto" [47] ["copy armed_count", "copy start_ts; _0 = (const 0i32, move _93, const false, const false, move _94)"] := by
  decide +kernel

theorem counter_periodic_failed_activation_disarms_before_return {trace}
    (path : Walk counter_ops_activate_periodic_stream_ops
      (branchTarget counter_ops_activate_periodic_stream_ops 37 true) trace 47) :
    ∃ b ∈ trace, b.event = "rupti::counter_ops::disarm_periodic_ops" :=
  Flow.precedes _ _ _ [38] (by decide +kernel) path

theorem profiler_reprime_initially_clear :
    blockMatches cupti_profiler_new_2 4 "core::sync::atomic::new" [5, 14]
      ["_5 = core::sync::atomic", "::new(const false)"] ∧
    blockMatches cupti_profiler_new_2 13 "Return" [] ["reprime: move _5"] ∧
    (cupti_profiler_PROFILERS.code[0]?).map (containsOperand "reprime: Atomic { 0: UnsafeCell { 0: Align1 { 0: 0u8") = some true ∧
    (cupti_profiler_HOSTS.code[0]?).map (containsOperand "reprime: Atomic { 0: UnsafeCell { 0: Align1 { 0: 0u8") = some true := by
  decide +kernel

theorem profiler_reprime_resets :
    blockMatches cupti_profiler_op_start_pm 56 "core::sync::atomic::store" [57, 70]
      ["_92 = &(*slot_3).reprime", "Ordering::SeqCst", "(move _92, const false, move _93)"] ∧
    blockMatches cupti_profiler_release_ring 19 "core::sync::atomic::store" [20, 21]
      ["_31 = &(*slot).reprime", "Ordering::SeqCst", "(move _31, const false, move _32)"] := by
  decide +kernel

theorem profiler_start_reprime_before_backend :
    Requires cupti_profiler_op_start_pm 58 "rupti_cupti::profiler::start_continuous_backend" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 56 "&(*slot_3).reprime"
    (List.range 57 ++ List.range' 65 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profiler_stop_reprime_before_collect :
    Requires cupti_profiler_op_stop_pm 26 "rupti_cupti::profiler::collect_sample" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 23 "&(*slot_3).reprime"
    (List.range 24 ++ List.range' 33 10) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profiler_stop_final_snapshot_status_part1 :
    let f := cupti_profiler_op_stop_pm
    blockMatches f 23 "core::sync::atomic::load" [24, 42]
      ["_51 = &(*slot_3).reprime", "Ordering::SeqCst", "_50 = core::sync::atomic", "(move _51, move _52)"] ∧
    blockMatches f 24 "Switch" [25, 26] ["if move _50"] ∧
    blockMatches f 25 "Goto" [35] [] ∧
    blockMatches f 26 "rupti_cupti::profiler::collect_sample" [27, 42]
      ["snap_rc = collect_sample", "(move _54, const false)"] ∧
    blockMatches f 27 "Switch" [28, 31] ["copy snap_rc; _55 = move _56 != const 0i32; if move _55"] := by
  decide +kernel

theorem profiler_stop_final_snapshot_status_part2 :
    let f := cupti_profiler_op_stop_pm
    blockMatches f 28 "Switch" [29, 30] ["copy snap_rc; _57 = move _58 != const 13i32; if move _57"] ∧
    blockMatches f 29 "Goto" [32] ["_59 = copy snap_rc; err = move _59"] ∧
    blockMatches f 30 "Goto" [32] [] ∧
    blockMatches f 31 "Goto" [32] [] ∧
    blockMatches f 32 "Goto" [35] [] := by
  decide +kernel

theorem profiler_stop_gap_no_collect {trace k}
    (path : Walk cupti_profiler_op_stop_pm (branchTarget cupti_profiler_op_stop_pm 24 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::collect_sample" :=
  excludes_walk [25, 35, 36, 37, 38, 41, 42] (by decide +kernel) path (by decide +kernel)

theorem profiler_stop_busy_snapshot_preserves_success {trace k}
    (path : Walk cupti_profiler_op_stop_pm (branchTarget cupti_profiler_op_stop_pm 28 false) trace k) :
    ∀ b ∈ trace, (!containsOperand "err =" b && b.event != "core::sync::atomic::store" &&
      b.event != "rupti_cupti::profiler::collect_sample" && b.event != "rupti_cupti::profiler::release_ring") = true :=
  regionAll_walk [30, 32, 35, 36, 37, 38, 41, 42] (by decide +kernel) path (by decide +kernel)

theorem profiler_stop_error_before_return {trace}
    (path : Walk cupti_profiler_op_stop_pm (branchTarget cupti_profiler_op_stop_pm 28 true) trace 38) :
    ∃ b ∈ trace, containsOperand "_59 = copy snap_rc; err = move _59" b = true :=
  Flow.precedesBy _ _ _ [29] (by decide +kernel) path

theorem profiler_stop_status_unchanged_after_snapshot {trace k}
    (path : Walk cupti_profiler_op_stop_pm 32 trace k) :
    ∀ b ∈ trace, (!containsOperand "err =" b && b.event != "rupti_cupti::profiler::collect_sample") = true :=
  regionAll_walk [32, 35, 36, 37, 38, 41, 42] (by decide +kernel) path (by decide +kernel)

theorem profiler_decode_buffer_before_pull :
    Requires cupti_profiler_op_decode 23 "rupti_cupti::profiler::pull_dma_samples" "Switch" :=
  requires_of_site _ _ _ _ 21 "buffered = move _70 | move _75"
    (List.range 22 ++ List.range' 73 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profiler_decode_buffered_intervals :
    let f := cupti_profiler_op_decode
    blockMatches f 20 "core::sync::atomic::load" [21, 81]
      ["_67 = copy (*ctrl_64).consumed", "_68 = copy (*ctrl_64).dma_overflow", "_63 = (move _67, move _68)",
       "ctrl_consumed = copy _63._0", "ctrl_overflow = copy _63._1", "_72 = &(*slot_3).published",
       "Ordering::SeqCst", "_71 = core::sync::atomic", "(move _72, move _73)"] ∧
    blockMatches f 32 "core::cell::get" [33, 81] ["&(*slot_3).cfg"] ∧
    blockMatches f 33 "core::cell::get" [34, 81] ["&(*slot_3).ctrl"] ∧
    blockMatches f 40 "core::sync::atomic::load" [41, 81] ["&(*slot_3).published", "end = core::sync::atomic"] ∧
    blockMatches f 41 "rupti::pma::catch_up" [42, 81] ["copy end", "next = catch_up"] := by
  decide +kernel

-- Pending peaks take priority even when the hardware only reported loss.
theorem profiler_decode_confirmed_samples_part1 :
    let f := cupti_profiler_has_confirmed_samples
    blockMatches f 0 "Switch" [1, 2] ["copy (*ctrl).peak_pending; if move _3"] ∧
    blockMatches f 1 "Goto" [7] ["_0 = const false"] ∧
    blockMatches f 2 "Switch" [3, 4] ["copy (*ctrl).dma_overflow; if move _4"] ∧
    blockMatches f 3 "Goto" [6] ["_0 = const true"] := by
  decide +kernel

theorem profiler_decode_confirmed_samples_part2 :
    let f := cupti_profiler_has_confirmed_samples
    blockMatches f 4 "core::sync::atomic::load" [5, 8]
      ["_6 = &(*slot).published", "Ordering::SeqCst", "_5 = core::sync::atomic"] ∧
    blockMatches f 5 "Goto" [6] ["copy (*ctrl).consumed; _0 = move _5 > move _8"] ∧
    blockMatches f 6 "Goto" [7] [] ∧
    blockMatches f 7 "Return" [] [] := by
  decide +kernel

theorem profiler_decode_overflow_output :
    let f := cupti_profiler_op_decode
    blockMatches f 42 "Goto" [43] ["(*ctrl_94).dma_overflow = const false", "ov = copy next.overflow"] ∧
    blockMatches f 65 "core::convert::num::from" [66, 81]
      ["_162 = &raw mut (*params).overflow", "_164 = copy ov", "_163 = impl_From_bool_for_u8::from(move _164)"] ∧
    blockMatches f 66 "core::ptr::mut_ptr::write" [67, 81] ["write<u8>", "(move _162, move _163)"] := by
  decide +kernel

theorem profiler_decode_skipped_checks_peaks_before_overflow {trace}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 22 true) trace 66) :
    ∃ b ∈ trace, chipCall "Switch" "copy (*ctrl_94).peak_pending" b = true :=
  Flow.precedesBy _ _ _ [32, 33, 34, 81] (by decide +kernel) path

theorem profiler_decode_pending_refresh_before_overflow {trace}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 34 true) trace 66) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::refresh_lts_peak" :=
  Flow.precedes _ _ _ [35] (by decide +kernel) path

theorem profiler_decode_confirmed_round_after_error :
    let f := cupti_profiler_op_decode
    blockMatches f 25 "core::cell::get" [26, 81] ["&(*slot_3).ctrl"] ∧
    blockMatches f 26 "rupti_cupti::profiler::has_confirmed_samples" [27, 81] ["_87 = has_confirmed_samples"] ∧
    blockMatches f 27 "Switch" [28, 29] ["if move _87"] ∧
    blockMatches f 28 "Goto" [31] [] ∧ blockMatches f 31 "Goto" [32] [] := by
  decide +kernel

theorem profiler_decode_check_before_pull_error :
    Requires cupti_profiler_op_decode 29 "Goto" "rupti_cupti::profiler::has_confirmed_samples" :=
  requires_of_cut _ _ _ _ (List.range 27 ++ List.range' 30 52) (by decide +kernel) (by decide +kernel)

theorem profiler_decode_copy_unread_part1 :
    let f := cupti_profiler_op_decode
    blockMatches f 42 "Goto" [43] ["(*ctrl_94).consumed = move _117"] ∧
    blockMatches f 43 "Switch" [44, 54] ["copy (*ctrl_94).consumed", "copy end; _120 = move _121 < move _122"] ∧
    blockMatches f 44 "Switch" [45, 53] ["copy header.count", "copy capacity; _123 = move _124 < move _126"] ∧
    blockMatches f 45 "rupti::cupti_ops::profiler_sample_offset" [46, 81] ["copy header.count"] := by
  decide +kernel

theorem profiler_decode_copy_unread_part2 :
    let f := cupti_profiler_op_decode
    blockMatches f 46 "Switch" [47, 52] ["1isize: bb47"] ∧
    blockMatches f 47 "core::ptr::mut_ptr::add" [48, 81] ["copy off"] ∧
    blockMatches f 48 "rupti_cupti::profiler::copy_sample" [49, 81] ["_132 = copy_sample"] ∧
    blockMatches f 49 "Switch" [50, 51] ["if move _132"] ∧
    blockMatches f 50 "Goto" [43] ["header.count = copy header.count wrap.+ const 1u32"] := by
  decide +kernel

theorem peaks_fb_indices :
    (counters_fb_bus_width.code[0]?).map
      (chipCall "rupti::counters::fb_info" "read FB_BUS_WIDTH") = some true ∧
    (counters_fb_lts_count.code[0]?).map
      (chipCall "rupti::counters::fb_info" "read FB_LTS_COUNT") = some true :=
  by decide +kernel

theorem profiler_unbounded_throughput_rejected :
    let f := cupti_profiler_select_metrics
    (f.code[29]?).map (chipCall "Switch" "const 31u32 <= copy id; if move _62 -> bb30") = some true ∧
    (f.code[30]?).map (chipCall "Switch" "copy id <= const 34u32; if move _63 -> bb31") = some true ∧
    (f.code[31]?).map (chipCall "Switch"
      "copy (*header).session; _67 = move _68 & read SESSION_UNBOUNDED; storage_dead(_68); _66 = move _67 != const 0u32; if move _66 -> bb32") = some true ∧
    (f.code[32]?).map (containsOperand "wrap_risk = const true; goto bb48") = some true ∧
    (f.code[48]?).map (chipCall "Switch" "copy wrap_risk; if move _79 -> bb49 else -> bb51") = some true ∧
    (f.code[49]?).map (containsOperand "_0 = const 27i32") = some true := by
  decide +kernel

-- Only known, nonzero rates enter a window check. The rate-specific paths
-- rejoin at the rejection test, before any per-metric evaluation.
theorem profiler_window_dispatch :
    let f := cupti_profiler_select_metrics
    (f.code[34]?).map (chipCall "Switch" "switch copy id -> 31u32: bb35, otherwise: bb40") = some true ∧
    (f.code[35]?).map (chipCall "Switch" "copy (*header).peak_lts_sps; _69 = move _70 != const 0u64") = some true ∧
    (f.code[40]?).map (chipCall "Switch" "const 32u32 <= copy id; if move _64 -> bb41") = some true ∧
    (f.code[41]?).map (chipCall "Switch" "copy id <= const 34u32; if move _65 -> bb42") = some true ∧
    (f.code[42]?).map (chipCall "Switch" "copy (*header).peak_dram_bps; _74 = move _75 != const 0u64") = some true ∧
    (f.code[51]?).map Block.event = some "rupti::pma::eval_metric_with_peaks" := by
  decide +kernel

theorem profiler_lts_window_before_eval {trace}
    (path : Walk cupti_profiler_select_metrics
      (branchTarget cupti_profiler_select_metrics 35 true) trace 51) :
    ∃ b ∈ trace, b.event = "rupti::pma::lts_window_representable" :=
  Flow.precedes _ _ _ [36] (by decide +kernel) path

theorem profiler_dram_window_before_eval {trace}
    (path : Walk cupti_profiler_select_metrics
      (branchTarget cupti_profiler_select_metrics 42 true) trace 51) :
    ∃ b ∈ trace, b.event = "rupti::pma::throughput_window_representable" :=
  Flow.precedes _ _ _ [43] (by decide +kernel) path

theorem profiler_window_rejection_no_eval_or_copy {trace k}
    (path : Walk cupti_profiler_select_metrics
      (branchTarget cupti_profiler_select_metrics 48 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti::pma::eval_metric_with_peaks" &&
      b.event != "core::ptr::copy_nonoverlapping") = true :=
  regionAll_walk [49, 50, 58, 60, 62, 67, 75] (by decide +kernel) path (by decide +kernel)

theorem profiler_window_rejection_status :
    let f := cupti_profiler_select_metrics
    (f.code[36]?).map (containsOperand "_71 = lts_window_representable(move _72, move _73) -> bb37") = some true ∧
    (f.code[37]?).map (containsOperand "wrap_risk = ~(move _71)") = some true ∧
    (f.code[37]?).map Block.next = some [39] ∧ (f.code[39]?).map Block.next = some [48] ∧
    (f.code[43]?).map (containsOperand "_76 = throughput_window_representable(move _77, move _78) -> bb44") = some true ∧
    (f.code[44]?).map (containsOperand "wrap_risk = ~(move _76)") = some true ∧
    (f.code[44]?).map Block.next = some [46] ∧ (f.code[46]?).map Block.next = some [48] ∧
    (f.code[48]?).map (chipCall "Switch" "copy wrap_risk; if move _79 -> bb49 else -> bb51") = some true ∧
    (f.code[49]?).map (containsOperand "_0 = const 27i32") = some true := by
  decide +kernel

theorem profiler_init_v2_signature_before_write :
    Requires «cupti_profiler_op_init_data» 9 "core::ptr::mut_ptr::write_unaligned" "core::ptr::mut_ptr::cast" :=
  requires_of_site _ _ _ _ 8 "signature: read IMAGE_SIGNATURE_V2" [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_reader_calls :
    counters_rupti_pm_peaks.code.map Block.event =
      ["rupti::common::valid", "Switch", "core::slice::get", "Switch",
       "rupti::counters::getpid", "core::iter::traits::collect::into_iter", "Goto",
       "core::iter::range::next", "Switch", "Goto", "core::sync::atomic::load",
       "Switch", "Goto", "core::sync::atomic::load", "Switch", "Assert", "Switch",
       "Goto", "Goto", "Goto",
       "core::sync::atomic::load", "core::sync::atomic::load", "core::sync::atomic::load",
       "core::sync::atomic::fence", "core::sync::atomic::load", "Switch", "Switch", "Goto",
       "core::ptr::mut_ptr::write", "Goto", "Goto",
       "Goto", "Goto", "UndefinedBehavior", "Goto", "Goto", "Return", "UnwindResume"] :=
  by decide +kernel

theorem peaks_reader_bounded_retry :
    let code := counters_rupti_pm_peaks.code
    (code[5]?).map (containsOperand "Range { start: const 0i32, end: const 4i32 }") = some true ∧
    (code[8]?).map Block.next = some [9, 10, 33] ∧
    (code[9]?).map (containsOperand "_0 = const -16i32") = some true ∧
    (code[11]?).map (fun b => (containsOperand "& const 1u64" b, b.next)) = some (true, [12, 13]) ∧
    (code[12]?).map Block.next = some [7] ∧
    (code[25]?).map (fun b => (containsOperand "copy seq1; _50 = move _51 == move _54" b, b.next)) =
      some (true, [26, 32]) ∧
    (code[32]?).map Block.next = some [7] := by decide +kernel

private def generationChange (ordering : String) (b : Block) : Bool :=
  chipCall "core::sync::atomic::fetch_add" ".peak_seq" b &&
    containsOperand ordering b && containsOperand "const 1u64" b

private def generationPair (f : Body) (enter exit : Nat) : Bool :=
  (f.code[enter]?).any (generationChange "Ordering::AcqRel") &&
    (f.code[exit]?).any (generationChange "Ordering::Release")

theorem peaks_generation_orderings :
    generationPair counters_publish_peaks 9 14 = true ∧
    generationPair counters_clear_peaks 0 5 = true ∧
    generationPair counters_auto_close_inner_call_once 3 6 = true ∧
    generationPair counters_update_lts_peak 2 4 = true := by decide +kernel

theorem peaks_reader_acquires :
    [10, 13, 20, 21, 22, 23, 24].all (fun i =>
      (counters_rupti_pm_peaks.code[i]?).any (containsOperand "Ordering::Acquire")) = true :=
  by decide +kernel

theorem peaks_load_discriminator_part1 :
    let g := counters_load_count
    blockMatches g 0 "core::mem::size_of" [1, 5] ["copy size", "size_of<PhdrInfo>"] ∧
    blockMatches g 1 "Switch" [2, 3] ["move _5 >= move _6"] ∧
    blockMatches g 2 "Goto" [4] ["copy (*info).adds; (*out) = move _7"] := by
  decide +kernel

theorem peaks_load_discriminator_part2 :
    let f := counters_next_peak_gen
    blockMatches f 2 "rupti::counters::dl_iterate_phdr" [3, 23] ["loads = const 0u64", "fn_def_to_fn_ptr(const load_count)", "&mut loads"] ∧
    blockMatches f 3 "Switch" [4, 6] ["copy loads; _13 = move _14 != const 0u64"] ∧
    blockMatches f 4 "Assert" [5, 23] ["_15 = copy loads"] ∧
    blockMatches f 5 "Goto" [12] ["epoch = move _15 wrap.<< const 1i32"] := by
  decide +kernel

theorem peaks_load_discriminator_part3 :
    let f := counters_next_peak_gen
    blockMatches counters_next_peak_gen_CLOCK_MONOTONIC 0 "Return" [] ["_0 = const 1i32"] ∧
    blockMatches f 6 "rupti::counters::clock_gettime" [7, 23] ["&mut ts", "clock_gettime(read CLOCK_MONOTONIC"] ∧
    blockMatches f 8 "core::num::wrapping_mul" [9, 23] ["copy ts[copy _25]", "const 1000000000u64"] ∧
    blockMatches f 10 "core::num::wrapping_add" [11, 23] ["copy ts[copy _29]", "epoch = core::num::{u64}::wrapping_add(move _22, move _27)"] ∧
    blockMatches f 11 "Goto" [12] [] := by
  decide +kernel

-- Both the load count and the clock fallback feed the same address mix.
theorem peaks_instance_seed_mix :
    let f := counters_next_peak_gen
    blockMatches f 12 "Assert" [13, 23]
      ["_35 = &PEAK_GEN_SEED; _34 = &(*_35); _33 = &raw const (*_34); _32 = cast_expose<usize>(move _33)",
       "instance = cast<u64>(move _32)", "_40 = copy epoch", "_41 = copy instance; _39 = move _40 ^ move _41",
       "_43 = copy instance"] ∧
    blockMatches f 13 "core::sync::atomic::compare_exchange" [14, 23]
      ["_42 = move _43 wrap.>> const 32i32", "_38 = move _39 ^ move _42",
       "_37 = move _38 & const 4294967295u64", "candidate = move _37 | const 1u64",
       "_49 = &PEAK_GEN_SEED; _48 = &(*_49)", "_50 = copy candidate", "(move _48, const 0u64, move _50, move _51, move _52)"] := by
  decide +kernel

theorem peaks_once_per_load_seed_part1 :
    let f := counters_next_peak_gen
    blockMatches counters_PEAK_GEN_SEED 0 "core::sync::atomic::new" [1, 2] ["new(const 0u64)"] ∧
    blockMatches f 0 "core::sync::atomic::load" [1, 23] ["&PEAK_GEN_SEED", "seed = core::sync::atomic"] ∧
    blockMatches f 1 "Switch" [2, 19] ["copy seed; _5 = move _6 == const 0u64"] ∧
    blockMatches f 14 "Switch" [15, 16, 18] ["@discriminant(_47)", "0isize: bb15, 1isize: bb16"] := by
  decide +kernel

theorem peaks_once_per_load_seed_part2 :
    let f := counters_next_peak_gen
    blockMatches f 15 "Goto" [17] ["_46 = copy candidate"] ∧
    blockMatches f 16 "Goto" [17] ["winner = copy (_47 as variant Result::Err)._0; _46 = copy winner"] ∧
    blockMatches f 17 "Goto" [20] ["seed = move _46"] ∧
    blockMatches f 19 "Goto" [20] [] := by
  decide +kernel

theorem peaks_fresh_generation_mix :
    let f := counters_next_peak_gen
    blockMatches counters_NEXT_PEAK_GEN 0 "core::sync::atomic::new" [1, 2] ["new(const 1u64)"] ∧
    blockMatches f 20 "core::sync::atomic::fetch_add" [21, 23]
      ["&NEXT_PEAK_GEN", "seq = fetch_add", "(move _56, const 1u64, move _58)"] ∧
    blockMatches f 21 "Assert" [22, 23] ["_60 = copy seed", "cast<u32>(const 32i32)"] ∧
    blockMatches f 22 "Return" []
      ["_59 = move _60 wrap.<< const 32i32", "_64 = copy seq; _63 = move _64 & const 4294967295u64", "_0 = move _59 | move _63"] := by
  decide +kernel

theorem peaks_seed_before_sequence :
    Requires counters_next_peak_gen 20 "core::sync::atomic::fetch_add" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem peaks_fetch_before_generation_return :
    Requires counters_next_peak_gen 22 "Return" "core::sync::atomic::fetch_add" :=
  requires_of_cut _ _ _ _ (List.range 21 ++ [23]) (by decide +kernel) (by decide +kernel)

-- The forced bit survives truncation and leaves the low sequence word intact.
theorem peaks_fresh_generation_skips_zero (epoch address seq : BitVec 64) :
    let seed := (epoch ^^^ address ^^^ (address >>> 32)) &&& 0xffffffff
    let gen := ((seed ||| 1) <<< 32) ||| (seq &&& 0xffffffff)
    gen[32] = true ∧ gen ≠ 0 ∧ gen.setWidth 32 = seq.setWidth 32 := by
  dsimp
  refine ⟨by simp, ?_, ?_⟩
  · intro zero
    have eq := congrArg (fun (x : BitVec 64) => x[32]) zero
    simp at eq
  · ext i hi
    simp
    intro _
    exact BitVec.getElem_allOnes i hi

theorem peaks_collector_publication :
    let f := counters_publish_peaks
    let g := counters_clear_peaks
    (f.code[8]?).map (containsOperand "generation = next_peak_gen() -> bb9") = some true ∧
    (f.code[12]?).map (chipCall "core::sync::atomic::store" "(*slot).peak_gen; storage_live(_42); _42 = copy generation") = some true ∧
    (f.code[12]?).map (containsOperand "Ordering::Release") = some true ∧
    (f.code[12]?).map (containsOperand "move _41, move _42, move _43) -> bb13") = some true ∧
    (g.code[2]?).map (chipCall "core::sync::atomic::store" "_9 = &(*slot).peak_gen") = some true ∧
    (g.code[2]?).map (containsOperand "Ordering::Release") = some true ∧
    (g.code[2]?).map (containsOperand "move _9, const 0u64, move _10) -> bb3") = some true := by
  decide +kernel

theorem peaks_update_preserves_identity :
    counters_update_lts_peak.code.all (fun b =>
      !containsOperand ".peak_gen" b && !containsOperand ".peak_dram_bps" b &&
      !containsOperand ".peak_pid" b) = true := by
  decide +kernel

theorem peaks_reader_identity :
    let f := counters_rupti_pm_peaks
    (f.code[14]?).map (chipCall "Switch" "copy pid; _31 = move _32 != move _33; if move _31 -> bb15 else -> bb20") = some true ∧
    (f.code[16]?).map (chipCall "Switch" "wrap.-(move _37); storage_dead(_37); _34 = move _35 == move _36; if move _34 -> bb17 else -> bb18") = some true ∧
    (f.code[17]?).map (containsOperand "_0 = const -16i32") = some true ∧
    (f.code[18]?).map (containsOperand "_0 = const -19i32") = some true ∧
    (f.code[22]?).map (chipCall "core::sync::atomic::load" "_46 = &(*slot).peak_gen") = some true ∧
    (f.code[22]?).map (containsOperand "generation = core::sync::atomic") = some true ∧
    (f.code[26]?).map (chipCall "Switch" "copy generation; _55 = move _56 == const 0u64; if move _55 -> bb27 else -> bb28") = some true ∧
    (f.code[27]?).map (containsOperand "_0 = const -19i32") = some true ∧
    (f.code[28]?).map (chipCall "core::ptr::mut_ptr::write"
      "_60 = copy dram; storage_live(_61); _61 = copy lts; storage_live(_62); _62 = copy generation; _59 = [move _60, move _61, move _62]") = some true := by
  decide +kernel

theorem memory_driver_before_lookup :
    Requires «counters_with_cuda» 8 "rupti::counters::cuda_device" "rupti::rm::dlopen" :=
  requires_of_cut _ _ _ _ [0, 1, 15, 16, 17] (by decide +kernel) (by decide +kernel)

theorem memory_device_before_dispatch :
    Requires «counters_with_cuda» 9 "Trait::call_once" "rupti::counters::cuda_device" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 15, 16, 17] (by decide +kernel) (by decide +kernel)

theorem memory_open_before_close :
    Requires «counters_with_cuda» 10 "rupti::rm::dlclose" "rupti::rm::dlopen" :=
  requires_of_cut _ _ _ _ [0, 1, 15, 16, 17] (by decide +kernel) (by decide +kernel)

theorem memory_lookup_before_device :
    Requires «counters_cuda_device» 8 "Indirect" "rupti::rm::dlsym" :=
  requires_of_site _ _ _ _ 4 "dlsym(move _11" [0, 1, 2, 3, 4, 16] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem memory_integrated_before_discrete_check :
    Requires «counters_memory_attributes» 2 "rupti::pma::is_discrete_dram_device" "rupti::counters::memory_attributes::call" :=
  requires_of_site _ _ _ _ 1 "read INTEGRATED" [0, 1, 14, 15] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem memory_unified_skips_clock_and_width {trace k}
    (path : Walk counters_memory_attributes (branchTarget counters_memory_attributes 3 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counters::memory_attributes::call" :=
  excludes_walk [12, 15] (by decide +kernel) path (by decide +kernel)

theorem memory_discrete_before_clock :
    Requires «counters_memory_attributes» 4 "rupti::counters::memory_attributes::call" "rupti::pma::is_discrete_dram_device" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 13, 14, 15] (by decide +kernel) (by decide +kernel)

theorem memory_discrete_before_width :
    Requires «counters_memory_attributes» 6 "Switch" "rupti::pma::is_discrete_dram_device" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 13, 14, 15] (by decide +kernel) (by decide +kernel)

theorem memory_clock_before_width :
    Requires «counters_memory_attributes» 8 "rupti::counters::memory_attributes::call" "rupti::counters::memory_attributes::call" :=
  requires_of_site _ _ _ _ 4 "read MEMORY_CLOCK_RATE" [0, 1, 2, 3, 4, 12, 13, 14, 15] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_attach_before_cuda :
    Requires «counters_attach_call_once» 4 "rupti::counters::with_cuda" "rupti::counter_ops::attach_slot_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 7] (by decide +kernel) (by decide +kernel)

-- access runs the closure after acquiring busy and checking the PID.
-- The normal return from the closure precedes release on the same slot.
theorem pm_access_lock_before_callback :
    Requires counters_access 11 "Indirect" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 21, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem pm_access_lock_scope_part1 :
    let f := counters_access
    blockMatches f 3 "core::sync::atomic::swap" [4, 19]
      ["&(*slot).busy", "Ordering::Acquire", "move _13, const true"] ∧
    blockMatches f 4 "Switch" [5, 7] ["if move _12"] ∧
    blockMatches f 5 "Drop" [6, 24] ["_0 = const -16i32"] ∧
    blockMatches f 10 "Switch" [11, 15] ["if move _20"] := by
  decide +kernel

theorem pm_access_lock_scope_part2 :
    let f := counters_access
    blockMatches f 11 "Indirect" [12, 13]
      ["_23 = move f", "_25 = &(*slot)", "_26 = &two-phase-mut (*state)", "call_once(move _23, move _24)"] ∧
    blockMatches f 12 "Goto" [16] [] ∧
    blockMatches f 16 "core::sync::atomic::store" [17, 19]
      ["&(*slot).busy", "Ordering::Release", "move _28, const false"] ∧
    blockMatches f 17 "Drop" [18, 24] ["_0 = copy rc"] := by
  decide +kernel


theorem pm_access_callback_before_unlock {trace}
    (path : Walk counters_access 12 trace 23) :
    ∃ b ∈ trace, chipCall "core::sync::atomic::store" "&(*slot).busy" b = true :=
  Flow.precedesBy _ _ _ [12, 16] (by decide +kernel) path

theorem pm_open_peaks_valid_before_access :
    Requires counters_rupti_pm_auto_open_peaks 2 "rupti::counters::access" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem pm_open_peaks_validation :
    let f := counters_rupti_pm_auto_open_peaks
    blockMatches f 0 "rupti::common::valid" [1, 6]
      ["copy out", "valid<[u64; 3usize]>", "move _4, const 1usize"] ∧
    blockMatches f 1 "Switch" [2, 4] ["if move _3"] ∧
    blockMatches f 2 "rupti::counters::access" [3, 6]
      ["_9 = &out", "_1: move _9", "access<rupti::counters::rupti_pm_auto_open_peaks::{closure}"] ∧
    blockMatches f 4 "Goto" [5] ["_0 = const -22i32"] ∧
    blockMatches f 5 "Return" [] [] := by
  decide +kernel

theorem pm_open_existing_or_create :
    let f := counters_auto_open_inner
    blockMatches f 0 "rupti::counters::closing" [1, 9] ["&(*state)"] ∧
    blockMatches f 1 "Switch" [2, 3] ["if move _4"] ∧
    blockMatches f 2 "Goto" [8] ["_0 = const -16i32"] ∧
    blockMatches f 3 "core::option::is_some" [4, 9] ["&(*state); _6 = is_some"] ∧
    blockMatches f 4 "Switch" [5, 6] ["if move _6"] ∧
    blockMatches f 5 "Goto" [8] ["_0 = const 0i32"] ∧
    blockMatches f 6 "rupti::counters::with_cuda" [7, 9] ["auto_open_inner::{closure}"] := by
  decide +kernel

theorem pm_open_publish_on_success :
    let f := counters_auto_open_inner_call_once
    blockMatches f 0 "rupti::counter_ops::auto_open_slot_ops" [1, 6] ["rc = auto_open_slot_ops"] ∧
    blockMatches f 1 "Switch" [2, 4] ["copy rc; _12 = move _13 == const 0i32"] ∧
    blockMatches f 2 "rupti::counters::publish_peaks" [3, 6] ["publish_peaks"] ∧
    blockMatches f 4 "Goto" [5] [] ∧
    blockMatches f 5 "Return" [] ["_0 = copy rc"] := by
  decide +kernel

theorem pm_open_peaks_open_before_write :
    Requires counters_rupti_pm_auto_open_peaks_call_once 15 "core::ptr::mut_ptr::write" "rupti::counters::auto_open_inner" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 17, 18] (by decide +kernel) (by decide +kernel)

theorem pm_open_peaks_load_before_write :
    Requires counters_rupti_pm_auto_open_peaks_call_once 15 "core::ptr::mut_ptr::write" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 17, 18] (by decide +kernel) (by decide +kernel)

theorem pm_open_peaks_success_guards_part1 :
    let f := counters_rupti_pm_auto_open_peaks_call_once
    blockMatches f 0 "rupti::counters::closing" [1, 18] ["&(*state)"] ∧
    blockMatches f 1 "Switch" [2, 3] ["if move _5"] ∧
    blockMatches f 2 "Goto" [17] ["_0 = const -16i32"] ∧
    blockMatches f 3 "core::option::is_some" [4, 18] ["&(*state); _7 = is_some"] ∧
    blockMatches f 4 "Switch" [5, 6] ["if move _7"] ∧
    blockMatches f 5 "Goto" [17] ["_0 = const -17i32"] ∧
    blockMatches f 17 "Return" [] [] ∧
    blockMatches f 6 "rupti::counters::auto_open_inner" [7, 18] ["rc = auto_open_inner"] := by
  decide +kernel

theorem pm_open_peaks_success_guards_part2 :
    let f := counters_rupti_pm_auto_open_peaks_call_once
    blockMatches f 7 "Switch" [8, 9] ["copy rc; _13 = move _14 != const 0i32"] ∧
    blockMatches f 8 "Goto" [12] ["_0 = copy rc"] ∧
    blockMatches f 9 "core::sync::atomic::load" [10, 18] ["&(*slot).peak_gen", "Ordering::Acquire", "generation = core"] ∧
    blockMatches f 10 "Switch" [11, 13] ["copy generation; _18 = move _19 == const 0u64"] ∧
    blockMatches f 11 "Goto" [12] ["_0 = const -19i32"] := by
  decide +kernel

theorem pm_open_peaks_output :
    let f := counters_rupti_pm_auto_open_peaks_call_once
    blockMatches f 13 "core::sync::atomic::load" [14, 18] ["&(*slot).peak_dram_bps", "Ordering::Acquire", "dram = core"] ∧
    blockMatches f 14 "core::sync::atomic::load" [15, 18] ["&(*slot).peak_lts_sps", "Ordering::Acquire", "lts = core"] ∧
    blockMatches f 15 "core::ptr::mut_ptr::write" [16, 18] ["_27 = copy (*_1._1)", "_29 = copy dram", "_30 = copy lts", "_31 = copy generation; _28 = [move _29, move _30, move _31]", "(move _27, move _28)"] ∧
    blockMatches f 16 "Goto" [17] ["_0 = const 0i32"] := by
  decide +kernel

theorem pm_open_peaks_error_no_write {pc trace k} (err : pc = 1 ∨ pc = 4 ∨ pc = 7 ∨ pc = 10)
    (path : Walk counters_rupti_pm_auto_open_peaks_call_once
      (branchTarget counters_rupti_pm_auto_open_peaks_call_once pc true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true := by
  rcases err with rfl | rfl | rfl | rfl <;>
    exact regionAll_walk [2, 5, 8, 11, 12, 17] (by decide +kernel) path (by decide +kernel)

-- All four wrappers reject zero before the first call. Each inner body
-- passes its nonzero argument and the corresponding operation to access_gen.
theorem pm_auto_close_gen_entry :
    let f := counters_rupti_pm_auto_close_gen
    blockMatches f 0 "Switch" [1, 2]
      ["_4 = copy expected_gen; _3 = move _4 == const 0u64; if move _3"] ∧
    blockMatches f 1 "Goto" [4] ["_0 = const -22i32"] ∧
    blockMatches f 4 "Return" [] [] ∧
    blockMatches f 2 "rupti::counters::auto_close_inner" [3, 5]
      ["_6 = copy expected_gen", "_0 = auto_close_inner(move _5, move _6)"] := by
  decide +kernel

theorem pm_auto_close_gen_guard :
    blockMatches counters_auto_close_inner 0 "rupti::counters::access_gen" [1, 2]
      ["_7 = copy expected_gen", "access_gen<rupti::counters::auto_close_inner::{closure}",
       "](move _6, move _7, move _8)"] ∧
    blockMatches counters_auto_close_inner_call_once 8 "rupti::counter_ops::auto_close_slot_ops" [9, 15] ["&two-phase-mut (*state)", "auto_close_slot_ops"] := by
  decide +kernel

theorem pm_auto_close_checks_owned_stream :
    let f := counter_ops_auto_close_slot_ops
    blockMatches f 1 "Switch" [2, 20] ["@discriminant(_4)"] ∧
    blockMatches f 2 "core::option::as_mut" [3, 22] ["&two-phase-mut (*active_3).owned"] ∧
    blockMatches f 3 "Switch" [4, 18] ["@discriminant(_8)"] ∧
    blockMatches f 4 "rupti::counter_ops::stream_stop_slot_ops" [5, 22] ["closing = const true", "stop = stream_stop_slot_ops", "const true"] ∧
    blockMatches f 5 "Switch" [6, 7] ["copy stop", "!= const 0i32"] ∧
    blockMatches f 6 "Goto" [13] ["_0 = copy stop"] ∧
    blockMatches f 7 "Switch" [8, 17] ["@discriminant((*slot))"] ∧
    blockMatches f 10 "rupti::counter_ops::client_release_ops" [11, 22] ["rc = client_release_ops"] ∧
    blockMatches f 11 "Switch" [12, 14] ["copy rc", "!= const 0i32"] ∧
    blockMatches f 12 "Goto" [13] ["_0 = copy rc"] ∧
    blockMatches f 14 "rupti::counter_ops::close_client_fds" [15, 22] ["close_client_fds"] ∧
    blockMatches f 17 "Goto" [21] ["Option::None", "(*slot) = move"] := by
  decide +kernel

theorem pm_auto_close_streaming_stop_before_release :
    Requires counter_ops_auto_close_slot_ops 10 "rupti::counter_ops::client_release_ops"
      "rupti::counter_ops::stream_stop_slot_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 18, 19, 20, 21, 22] (by decide +kernel) (by decide +kernel)

theorem pm_auto_close_stop_error_preserves_slot {trace k}
    (path : Walk counter_ops_auto_close_slot_ops (branchTarget counter_ops_auto_close_slot_ops 5 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [6, 13, 19, 21] (by decide +kernel) path (by decide +kernel)

theorem pm_auto_close_release_error_preserves_slot {trace k}
    (path : Walk counter_ops_auto_close_slot_ops (branchTarget counter_ops_auto_close_slot_ops 11 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [12, 13, 19, 21] (by decide +kernel) path (by decide +kernel)

theorem pm_stream_start_gen_entry :
    let f := counters_rupti_pm_stream_start_gen
    blockMatches f 0 "Switch" [1, 2]
      ["_6 = copy expected_gen; _5 = move _6 == const 0u64; if move _5"] ∧
    blockMatches f 1 "Goto" [4] ["_0 = const -22i32"] ∧
    blockMatches f 4 "Return" [] [] ∧
    blockMatches f 2 "rupti::counters::stream_start_inner" [3, 5]
      ["_9 = copy expected_gen", "_10 = copy required_mask", "_0 = stream_start_inner(move _7, move _8, move _9, move _10)"] ∧
    blockMatches counters_rupti_pm_stream_start 0 "rupti::counters::stream_start_inner" [1, 2]
      ["_0 = stream_start_inner(move _3, move _4, const 0u64, const 0u32)"] := by
  decide +kernel

theorem pm_stream_start_gen_guard :
    blockMatches counters_stream_start_inner 0 "rupti::counters::access_gen" [1, 2]
      ["fn_def_to_fn_ptr(const gpu_sample_clock)", "_6 = Option::Some { _0: move _7 }",
       "os = SysCounterOs { now: move _6", "_10 = copy expected_gen", "_14 = &required_mask", "_15 = &expected_gen", "_2: move _14, _3: move _15",
       "access_gen<rupti::counters::stream_start_inner::{closure}", "](move _9, move _10, move _11)"] ∧
    blockMatches counters_stream_start_inner_call_once 0 "rupti::counter_ops::stream_start_slot_ops" [1, 6]
      ["_10 = copy (*_1._2)", "_12 = copy (*_1._3); _11 = move _12 != const 0u64",
       "(move _6, move _8, move _9, move _10, move _11)"] := by
  decide +kernel

theorem pm_stream_stop_gen_entry :
    let f := counters_rupti_pm_stream_stop_gen
    blockMatches f 0 "Switch" [1, 2]
      ["_4 = copy expected_gen; _3 = move _4 == const 0u64; if move _3"] ∧
    blockMatches f 1 "Goto" [4] ["_0 = const -22i32"] ∧
    blockMatches f 4 "Return" [] [] ∧
    blockMatches f 2 "rupti::counters::stream_stop_inner" [3, 5]
      ["_6 = copy expected_gen", "_0 = stream_stop_inner(move _5, move _6)"] ∧
    blockMatches counters_rupti_pm_stream_stop 0 "rupti::counters::stream_stop_inner" [1, 2]
      ["_0 = stream_stop_inner(move _2, const 0u64)"] := by
  decide +kernel

theorem pm_stream_stop_gen_guard :
    blockMatches counters_stream_stop_inner 0 "rupti::counters::access_gen" [1, 2]
      ["_7 = copy expected_gen", "_10 = &expected_gen", "_1: move _10",
       "access_gen<rupti::counters::stream_stop_inner::{closure}",
       "](move _6, move _7, move _8)"] ∧
    blockMatches counters_stream_stop_inner_call_once 0 "rupti::counter_ops::stream_stop_slot_ops" [1, 2]
      ["_9 = copy (*_1._1); _8 = move _9 != const 0u64", "(move _5, move _7, move _8)"] := by
  decide +kernel

theorem pm_stream_drain_gen_entry :
    let f := counters_rupti_pm_stream_drain_gen
    blockMatches f 0 "Switch" [1, 2]
      ["_9 = copy expected_gen; _8 = move _9 == const 0u64; if move _8"] ∧
    blockMatches f 1 "Goto" [4] ["_0 = const -22i32"] ∧
    blockMatches f 4 "Return" [] [] ∧
    blockMatches f 2 "rupti::counters::stream_drain_inner" [3, 5]
      ["_11 = copy expected_gen", "_16 = copy lts_peak_out", "_0 = stream_drain_inner(move _10, move _11, move _12, move _13, move _14, move _15, move _16)"] := by
  decide +kernel

theorem pm_stream_drain_gen_guard :
    blockMatches counters_stream_drain_inner 16 "rupti::counters::access_gen" [17, 23]
      ["_29 = copy expected_gen", "_34 = &expected_gen", "_35 = &lts_peak_out", "_3: move _34, _4: move _35", "access_gen<rupti::counters::stream_drain_inner::{closure}",
       "](move _28, move _29, move _30)"] ∧
    blockMatches counters_stream_drain_inner_call_once 5 "rupti::counter_ops::stream_drain_slot_ops" [6, 25]
      ["_23 = copy (*_1._3); _22 = move _23 != const 0u64", "(move _18, move _20, move _21, move _22)"] := by
  decide +kernel

theorem pm_drain_gen_validation_part1 :
    let f := counters_stream_drain_inner
    blockMatches f 0 "rupti::common::valid" [1, 23]
      ["copy count_out", "valid<usize>", "move _9, const 1usize"] ∧
    blockMatches f 1 "Switch" [2, 20] ["if move _8"] ∧
    blockMatches f 2 "rupti::common::valid" [3, 23]
      ["copy overflow_out", "valid<i32>", "move _12, const 1usize"] ∧
    blockMatches f 3 "Switch" [4, 19] ["if move _11"] := by
  decide +kernel

theorem pm_drain_gen_validation_part2 :
    let f := counters_stream_drain_inner
    blockMatches f 4 "Switch" [5, 9] ["copy max_out; _14 = move _15 > const 0usize"] ∧
    blockMatches f 5 "rupti::common::valid" [6, 23]
      ["copy out", "_19 = copy max_out", "valid<FullSnapshot>", "move _17, move _19"] ∧
    blockMatches f 6 "Switch" [7, 8] ["if move _16"] ∧
    blockMatches f 10 "core::ptr::mut_ptr::is_null" [11, 23] ["copy lts_peak_out", "is_null<u64>(move _21)"] := by
  decide +kernel

theorem pm_drain_gen_validation_part3 :
    let f := counters_stream_drain_inner
    blockMatches f 11 "Switch" [12, 13] ["if move _20"] ∧
    blockMatches f 13 "rupti::common::valid" [14, 23] ["copy lts_peak_out", "valid<u64>", "move _23, const 1usize"] ∧
    blockMatches f 14 "Switch" [15, 18] ["if move _22"] ∧
    blockMatches f 18 "Goto" [22] ["_0 = const -22i32"] ∧
    blockMatches f 21 "Goto" [22] ["_0 = const -22i32"] := by
  decide +kernel

theorem pm_drain_gen_invalid_no_access {pc trace k} (bad : pc = 1 ∨ pc = 3 ∨ pc = 6 ∨ pc = 14)
    (path : Walk counters_stream_drain_inner (branchTarget counters_stream_drain_inner pc false) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true := by
  rcases bad with rfl | rfl | rfl | rfl <;>
    exact regionAll_walk [8, 18, 19, 20, 21, 22] (by decide +kernel) path (by decide +kernel)

theorem pm_drain_gen_count_before_lock {trace}
    (path : Walk counters_stream_drain_inner 0 trace 16) :
    ∃ b ∈ trace, chipCall "rupti::common::valid" "copy count_out" b = true :=
  Flow.precedesBy _ _ _ [0] (by decide +kernel) path

theorem pm_drain_gen_overflow_before_lock {trace}
    (path : Walk counters_stream_drain_inner 0 trace 16) :
    ∃ b ∈ trace, chipCall "rupti::common::valid" "copy overflow_out" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 20, 21, 22, 23] (by decide +kernel) path

theorem pm_drain_gen_nonempty_before_lock {trace}
    (path : Walk counters_stream_drain_inner (branchTarget counters_stream_drain_inner 4 true) trace 16) :
    ∃ b ∈ trace, chipCall "rupti::common::valid" "copy out" b = true :=
  Flow.precedesBy _ _ _ [5] (by decide +kernel) path

theorem pm_drain_gen_peak_before_lock {trace}
    (path : Walk counters_stream_drain_inner (branchTarget counters_stream_drain_inner 11 false) trace 16) :
    ∃ b ∈ trace, chipCall "rupti::common::valid" "copy lts_peak_out" b = true :=
  Flow.precedesBy _ _ _ [13] (by decide +kernel) path

theorem pm_generation_under_access :
    let f := counters_access_gen
    blockMatches f 0 "rupti::counters::access" [1, 3]
      ["_6 = &expected_gen", "access_gen::{closure} { _0: move _6, _1: move operation }", "_0 = access<rupti::counters::access_gen::{closure}"] := by
  decide +kernel

theorem pm_generation_compare_part1 :
    let f := counters_access_gen_call_once
    blockMatches f 0 "Switch" [1, 5] ["_6 = copy (*_1._0); _5 = move _6 != const 0u64; if move _5"] ∧
    blockMatches f 1 "core::sync::atomic::load" [2, 10]
      ["_9 = &(*slot).peak_gen", "_10 = core::sync::atomic::Ordering::Acquire", "_8 = core::sync::atomic", "(move _9, move _10)"] ∧
    blockMatches f 2 "Switch" [3, 4] ["_11 = copy (*_1._0); _7 = move _8 != move _11; if move _7"] := by
  decide +kernel

theorem pm_generation_compare_part2 :
    let f := counters_access_gen_call_once
    blockMatches f 3 "Drop" [8, 11] ["_0 = const -19i32"] ∧
    blockMatches f 4 "Goto" [6] [] ∧
    blockMatches f 5 "Goto" [6] [] ∧
    blockMatches f 6 "Indirect" [7, 9]
      ["_12 = move _1._1", "_14 = &(*slot)", "_15 = &two-phase-mut (*state)", "call_once(move _12, move _13)"] := by
  decide +kernel

-- The unchecked legacy edge is excluded by the nonzero argument above.
theorem pm_generation_load_before_operation {trace}
    (path : Walk counters_access_gen_call_once (branchTarget counters_access_gen_call_once 0 true) trace 6) :
    ∃ b ∈ trace, chipCall "core::sync::atomic::load" "&(*slot).peak_gen" b = true :=
  Flow.precedesBy _ _ _ [1] (by decide +kernel) path

theorem pm_generation_check_before_operation {trace}
    (path : Walk counters_access_gen_call_once (branchTarget counters_access_gen_call_once 0 true) trace 6) :
    ∃ b ∈ trace, chipCall "Switch" "move _8 != move _11" b = true :=
  Flow.precedesBy _ _ _ [1, 2, 10, 11, 12] (by decide +kernel) path

-- On mismatch only closure destruction and return/unwind remain. No
-- operation, slot field, output pointer or peak setter is reached.
theorem pm_generation_mismatch_no_effects {trace k}
    (path : Walk counters_access_gen_call_once (branchTarget counters_access_gen_call_once 2 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Drop" || b.event == "Return" || b.event == "UnwindResume") &&
      !containsOperand "(*" b && (!containsOperand "_0 =" b || containsOperand "_0 = const -19i32" b)) = true :=
  regionAll_walk [3, 8, 11] (by decide +kernel) path (by decide +kernel)

theorem peaks_open_before_publish :
    Requires counters_auto_open_inner_call_once 2 "rupti::counters::publish_peaks" "rupti::counter_ops::auto_open_slot_ops" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem peaks_width_before_attributes :
    Requires «counters_publish_peaks» 5 "rupti::counters::memory_attributes" "rupti::counters::fb_bus_width" :=
  requires_of_cut _ _ _ _ [0, 1, 17, 18] (by decide +kernel) (by decide +kernel)

theorem peaks_attributes_before_dram :
    Requires «counters_publish_peaks» 6 "rupti::pma::peak_dram_bytes_per_sec" "rupti::counters::memory_attributes" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 16, 17, 18] (by decide +kernel) (by decide +kernel)

theorem peaks_topology_before_slice_store :
    Requires «counters_publish_peaks» 7 "core::sync::atomic::store" "rupti::counters::fb_lts_count" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 16, 17, 18] (by decide +kernel) (by decide +kernel)

theorem peaks_dram_before_store :
    Requires «counters_publish_peaks» 10 "core::sync::atomic::store" "rupti::pma::peak_dram_bytes_per_sec" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 16, 17, 18] (by decide +kernel) (by decide +kernel)

theorem peaks_publish_odd_before_dram :
    Requires «counters_publish_peaks» 10 "core::sync::atomic::store" "core::sync::atomic::fetch_add" :=
  requires_of_site _ _ _ _ 9 ".peak_seq" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_dram_before_lts_reset :
    Requires «counters_publish_peaks» 11 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 10 ".peak_dram_bps" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_fresh_before_publish :
    Requires «counters_publish_peaks» 9 "core::sync::atomic::fetch_add" "rupti::counters::next_peak_gen" :=
  requires_of_site _ _ _ _ 8 "next_peak_gen" [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_odd_before_generation :
    Requires «counters_publish_peaks» 12 "core::sync::atomic::store" "core::sync::atomic::fetch_add" :=
  requires_of_site _ _ _ _ 9 ".peak_seq" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_lts_reset_before_generation :
    Requires «counters_publish_peaks» 12 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 11 ".peak_lts_sps" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_generation_before_pid :
    Requires «counters_publish_peaks» 13 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 12 ".peak_gen" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_generation_before_even :
    Requires «counters_publish_peaks» 14 "core::sync::atomic::fetch_add" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 12 ".peak_gen" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_dram_store_before_pid :
    Requires «counters_publish_peaks» 13 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 10 ".peak_dram_bps" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_lts_reset_before_pid :
    Requires «counters_publish_peaks» 13 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 11 ".peak_lts_sps" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_pid_before_publish_even :
    Requires «counters_publish_peaks» 14 "core::sync::atomic::fetch_add" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 13 ".peak_pid" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_update_odd_before_lts :
    Requires «counters_update_lts_peak» 3 "core::sync::atomic::store" "core::sync::atomic::fetch_add" :=
  requires_of_site _ _ _ _ 2 ".peak_seq" [0, 1, 2, 6, 7, 8] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_lts_before_update_even :
    Requires «counters_update_lts_peak» 4 "core::sync::atomic::fetch_add" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 3 ".peak_lts_sps" [0, 1, 2, 3, 6, 7, 8] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_start_before_reset :
    Requires counters_stream_start_inner_call_once 2 "rupti::counters::update_lts_peak" "rupti::counter_ops::stream_start_slot_ops" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem peaks_drain_before_lts :
    Requires counters_stream_drain_inner_call_once 14 "rupti::pma::peak_lts_sectors_per_sec" "rupti::counter_ops::stream_drain_slot_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 25] (by decide +kernel) (by decide +kernel)

theorem peaks_slices_before_lts :
    Requires counters_stream_drain_inner_call_once 14 "rupti::pma::peak_lts_sectors_per_sec" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ (List.range 14 ++ [23, 24, 25]) (by decide +kernel) (by decide +kernel)

theorem peaks_lts_before_update :
    Requires counters_stream_drain_inner_call_once 15 "rupti::counters::update_lts_peak" "rupti::pma::peak_lts_sectors_per_sec" :=
  requires_of_cut _ _ _ _ (List.range 15 ++ [23, 24, 25]) (by decide +kernel) (by decide +kernel)

theorem peaks_update_before_output :
    Requires counters_stream_drain_inner_call_once 19 "core::ptr::mut_ptr::write" "rupti::counters::update_lts_peak" :=
  requires_of_cut _ _ _ _ (List.range 16 ++ [23, 24, 25]) (by decide +kernel) (by decide +kernel)

theorem peaks_drain_locked_output_part1 :
    let f := counters_stream_drain_inner_call_once
    blockMatches f 6 "Switch" [7, 23] ["rc = copy _17._0", "copy rc; _24 = move _25 == const 0i32"] ∧
    blockMatches f 11 "Goto" [12] ["copy (*client).stream.lts_clk_khz; khz = move _37"] ∧
    blockMatches f 13 "core::sync::atomic::load" [14, 25] ["&(*slot).lts_count"] ∧
    blockMatches f 14 "rupti::pma::peak_lts_sectors_per_sec" [15, 25]
      ["_43 = copy slices", "_44 = copy khz", "lts_sps = peak_lts_sectors_per_sec(move _42, move _43, move _44)"] := by
  decide +kernel

theorem peaks_drain_locked_output_part2 :
    let f := counters_stream_drain_inner_call_once
    blockMatches f 15 "rupti::counters::update_lts_peak" [16, 25] ["_47 = copy lts_sps"] ∧
    blockMatches f 16 "core::ptr::mut_ptr::is_null" [17, 25] ["copy (*_1._4)"] ∧
    blockMatches f 17 "Switch" [18, 19] ["if move _48"] ∧
    blockMatches f 19 "core::ptr::mut_ptr::write" [20, 25]
      ["_51 = copy (*_1._4)", "_52 = copy lts_sps", "(move _51, move _52)"] := by
  decide +kernel

theorem peaks_detach_before_clear :
    Requires «counters_rupti_pm_detach_call_once» 6 "rupti::counters::clear_peaks" "rupti::counter_ops::detach_slot_ops" :=
  requires_of_cut _ _ _ _ [0,1,2,3,10,11] (by decide +kernel) (by decide +kernel)

theorem peaks_close_before_clear :
    Requires counters_auto_close_inner_call_once 11 "rupti::counters::clear_peaks" "rupti::counter_ops::auto_close_slot_ops" :=
  requires_of_cut _ _ _ _ [0,1,2,3,4,5,6,7,8,15] (by decide +kernel) (by decide +kernel)

theorem peaks_clear_odd_before_pid :
    Requires «counters_clear_peaks» 1 "core::sync::atomic::store" "core::sync::atomic::fetch_add" :=
  requires_of_site _ _ _ _ 0 ".peak_seq" [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_clear_odd_before_generation :
    Requires «counters_clear_peaks» 2 "core::sync::atomic::store" "core::sync::atomic::fetch_add" :=
  requires_of_site _ _ _ _ 0 ".peak_seq" [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_unpublish_before_clear_generation :
    Requires «counters_clear_peaks» 2 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 1 ".peak_pid" [0, 1, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_clear_generation_before_dram :
    Requires «counters_clear_peaks» 3 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 2 ".peak_gen" [0, 1, 2, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_clear_generation_before_even :
    Requires «counters_clear_peaks» 5 "core::sync::atomic::fetch_add" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 2 ".peak_gen" [0, 1, 2, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_unpublish_before_clear_dram :
    Requires «counters_clear_peaks» 3 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 1 ".peak_pid" [0, 1, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_unpublish_before_clear_lts :
    Requires «counters_clear_peaks» 4 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 1 ".peak_pid" [0, 1, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_clear_dram_before_lts :
    Requires «counters_clear_peaks» 4 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 3 ".peak_dram_bps" [0, 1, 2, 3, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_lts_before_clear_even :
    Requires «counters_clear_peaks» 5 "core::sync::atomic::fetch_add" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 4 ".peak_lts_sps" [0, 1, 2, 3, 4, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_valid_before_slot :
    Requires «counters_rupti_pm_peaks» 2 "core::slice::get" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem peaks_slot_before_pid :
    Requires «counters_rupti_pm_peaks» 4 "rupti::counters::getpid" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 35, 36, 37] (by decide +kernel) (by decide +kernel)

theorem peaks_pid_before_sequence :
    Requires «counters_rupti_pm_peaks» 10 "core::sync::atomic::load" "rupti::counters::getpid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel)

theorem peaks_attempt_before_sequence :
    Requires «counters_rupti_pm_peaks» 10 "core::sync::atomic::load" "core::iter::range::next" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel)

theorem peaks_sequence_before_pid_check :
    Requires «counters_rupti_pm_peaks» 13 "core::sync::atomic::load" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 10 ".peak_seq" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_check_before_dram :
    Requires «counters_rupti_pm_peaks» 20 "core::sync::atomic::load" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 13 ".peak_pid" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_dram_before_lts :
    Requires «counters_rupti_pm_peaks» 21 "core::sync::atomic::load" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 20 ".peak_dram_bps" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 31, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_sequence_before_generation :
    Requires «counters_rupti_pm_peaks» 22 "core::sync::atomic::load" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 10 ".peak_seq" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_lts_before_generation :
    Requires «counters_rupti_pm_peaks» 22 "core::sync::atomic::load" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 21 ".peak_lts_sps" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 31, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_generation_before_fence :
    Requires «counters_rupti_pm_peaks» 23 "core::sync::atomic::fence" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 22 ".peak_gen" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_generation_before_recheck :
    Requires «counters_rupti_pm_peaks» 24 "core::sync::atomic::load" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 22 ".peak_gen" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_lts_before_fence :
    Requires «counters_rupti_pm_peaks» 23 "core::sync::atomic::fence" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 21 ".peak_lts_sps" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 31, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_fence_before_recheck :
    Requires «counters_rupti_pm_peaks» 24 "core::sync::atomic::load" "core::sync::atomic::fence" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 31, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel)

theorem peaks_recheck_before_write :
    Requires «counters_rupti_pm_peaks» 28 "core::ptr::mut_ptr::write" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 24 ".peak_seq" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_resolve_before_query :
    Requires «cupti_profiler_image_peaks» 3 "Indirect" "rupti_cupti::fn_from_ptr" :=
  requires_of_cut _ _ _ _ [0, 1, 16] (by decide +kernel) (by decide +kernel)

theorem peaks_read_before_evaluate :
    Requires «cupti_profiler_op_evaluate» 3 "rupti_cupti::profiler::select_metrics" "rupti_cupti::profiler::read_sample" :=
  requires_of_cut _ _ _ _ [0, 1, 7] (by decide +kernel) (by decide +kernel)

theorem peaks_header_before_sample :
    Requires «cupti_profiler_read_sample» 10 "core::ptr::const_ptr::read_unaligned" "rupti_cupti::profiler::image_info" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem peaks_packet_before_clock :
    Requires «counter_ops_drain_span_ops» 32 "rupti::counter_ops::lts_clock_khz" "rupti::pma::decode_pma_packet" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem profiler_deinit_null_checks_before_unlock :
    Requires «cupti_profiler_op_deinitialize» 33 "core::sync::atomic::store" "core::ptr::const_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 36, 37, 38] (by decide +kernel) (by decide +kernel)

theorem profiler_cleanup_null_checks_before_disable :
    Requires cupti_profiler_cleanup_pm_slot_locked 7 "rupti_cupti::profiler::disable_pm_slot" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 10] (by decide +kernel) (by decide +kernel)

theorem profiler_open_reader_dlopen_before_dlclose :
    Requires cupti_profiler_open_reader 19 "rupti_cupti::ffi::dlclose_handle" "rupti_cupti::ffi::dlopen_local_nodelete" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem profiler_probe_before_auto_open :
    Requires cupti_profiler_open_reader 40 "rupti_cupti::profiler::try_auto_open" "rupti_cupti::profiler::take_snapshot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 75, 81, 82] (by decide +kernel) (by decide +kernel)

theorem profiler_publish_index_before_seq_store :
    Requires «cupti_profiler_publish_sample» 14 "core::sync::atomic::store" "rupti::pma::index" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 28, 29] (by decide +kernel) (by decide +kernel)

theorem profiler_copy_index_before_copy_out :
    Requires «cupti_profiler_copy_sample» 29 "core::ptr::copy_nonoverlapping" "rupti::pma::index" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 26, 31, 32] (by decide +kernel) (by decide +kernel)

theorem profiler_collect_snapshot_before_deltas :
    Requires «cupti_profiler_collect_sample» 17 "rupti::cupti_ops::profiler_sample_deltas" "rupti_cupti::profiler::take_snapshot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 21] (by decide +kernel) (by decide +kernel)

theorem profiler_collect_deltas_before_publish :
    Requires «cupti_profiler_collect_sample» 18 "rupti_cupti::profiler::publish_sample" "rupti::cupti_ops::profiler_sample_deltas" :=
  requires_of_cut _ _ _ _ (List.range 18 ++ [20, 21]) (by decide +kernel) (by decide +kernel)

theorem profiler_drain_null_check_before_prev_borrow :
    Requires «cupti_profiler_drain_dma_samples» 9 "core::cell::get" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 60, 61, 62, 63, 64, 65] (by decide +kernel) (by decide +kernel)

theorem profiler_drain_deltas_before_publish :
    Requires «cupti_profiler_drain_dma_samples» 38 "rupti_cupti::profiler::publish_sample" "rupti::cupti_ops::profiler_sample_deltas" :=
  requires_of_cut _ _ _ _ (List.range 38 ++ List.range' 40 26) (by decide +kernel) (by decide +kernel)

theorem profiler_worker_quit_no_collect {trace k}
    (path : Walk «cupti_profiler_sample_worker»
      (branchTarget «cupti_profiler_sample_worker» 18 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::collect_sample" :=
  excludes_walk [19, 22, 23, 42, 51] (by decide +kernel) path (by decide +kernel)

theorem profiler_worker_fork_check_before_collect :
    Requires «cupti_profiler_sample_worker» 32 "rupti_cupti::profiler::collect_sample" "rupti_cupti::ffi::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 40, 41, 42, 51] (by decide +kernel) (by decide +kernel)

-- The baseline replacement follows the time and warp checks and precedes
-- even the equal-time test. Its entire suffix is free of delta and ring calls.
theorem profiler_collect_reprime :
    let f := cupti_profiler_collect_sample
    blockMatches f 7 "Switch" [8, 9] ["copy current.time", "copy (*prev).time", "_22 = move _23 < move _24"] ∧
    blockMatches f 9 "Switch" [10, 12] ["copy current.peak_warps", "copy (*prev).peak_warps", "_25 = move _26 != move _27"] ∧
    blockMatches f 12 "Switch" [13, 14] ["copy reprime; if move _28"] ∧
    blockMatches f 13 "Goto" [16] ["_29 = copy current; (*prev) = move _29", "_0 = const 0i32"] ∧
    blockMatches f 16 "Goto" [20] [] ∧ blockMatches f 20 "Return" [] [] := by
  decide +kernel

theorem profiler_collect_reprime_no_interval {trace k}
    (path : Walk cupti_profiler_collect_sample (branchTarget cupti_profiler_collect_sample 12 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti::cupti_ops::profiler_sample_deltas" &&
      b.event != "rupti_cupti::profiler::publish_sample") = true :=
  regionAll_walk [13, 16, 20] (by decide +kernel) path (by decide +kernel)

theorem profiler_worker_busy_check_before_error :
    Requires cupti_profiler_sample_worker 38 "core::sync::atomic::store" "Switch" :=
  requires_of_site _ _ _ _ 34 "copy rc_45; _52 = move _53 == const 13i32; if move _52"
    (List.range 35 ++ List.range' 40 3 ++ List.range' 48 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profiler_worker_snapshot_status :
    let f := cupti_profiler_sample_worker
    blockMatches f 30 "Goto" [34] ["rc_45 = const 27i32"] ∧
    blockMatches f 31 "core::sync::atomic::load" [32, 51]
      ["_50 = &(*slot).reprime", "Ordering::SeqCst", "_49 = core::sync::atomic", "(move _50, move _51)"] ∧
    blockMatches f 32 "rupti_cupti::profiler::collect_sample" [33, 51]
      ["rc_45 = collect_sample", "(move _48, move _49)"] ∧
    blockMatches f 33 "Goto" [34] [] ∧
    blockMatches f 34 "Switch" [35, 37] ["copy rc_45; _52 = move _53 == const 13i32; if move _52"] ∧
    blockMatches f 37 "Switch" [38, 43] ["copy rc_45; _57 = move _58 != const 0i32; if move _57"] := by
  decide +kernel

theorem profiler_worker_error_exits :
    let f := cupti_profiler_sample_worker
    blockMatches f (branchTarget f 37 true) "core::sync::atomic::store" [39, 51]
      ["_60 = &(*slot).error", "_61 = copy rc_45", "Ordering::SeqCst", "(move _60, move _61, move _62)"] ∧
    blockMatches f 39 "Goto" [40] [] ∧ blockMatches f 40 "core::ptr::null_mut" [41, 51] [] ∧
    blockMatches f 41 "Goto" [42] [] ∧ blockMatches f 42 "Return" [] [] := by
  decide +kernel

-- Both nonfatal paths store only the baseline flag and resume the polling loop.
theorem profiler_worker_busy_retries_part1 :
    let f := cupti_profiler_sample_worker
    blockMatches f (branchTarget f 34 true) "core::sync::atomic::store" [36, 51]
      ["_55 = &(*slot).reprime", "Ordering::SeqCst", "(move _55, const true, move _56)"] ∧
    blockMatches f 36 "Goto" [45] [] ∧
    blockMatches f (branchTarget f 37 false) "core::sync::atomic::store" [44, 51]
      ["_64 = &(*slot).reprime", "Ordering::SeqCst", "(move _64, const false, move _65)"] ∧
    blockMatches f 44 "Goto" [45] [] := by
  decide +kernel

theorem profiler_worker_busy_retries_part2 :
    let f := cupti_profiler_sample_worker
    blockMatches f 45 "rupti_cupti::ffi::clock_ns" [46, 51] ["_67 = copy deadline", "_68 = clock_ns"] ∧
    blockMatches f 46 "rupti::cupti_ops::profiler_deadline_catchup" [47, 51]
      ["_69 = copy interval", "_66 = profiler_deadline_catchup(move _67, move _68, move _69)"] ∧
    blockMatches f 47 "Goto" [4] ["deadline = move _66"] ∧
    blockMatches f 4 "core::sync::atomic::load" [5, 51] ["&(*slot).quit"] := by
  decide +kernel

theorem profiler_worker_busy_before_next_poll {trace}
    (path : Walk cupti_profiler_sample_worker (branchTarget cupti_profiler_sample_worker 34 true) trace 4) :
    ∃ b ∈ trace, b.event = "rupti::cupti_ops::profiler_deadline_catchup" :=
  Flow.precedes _ _ _ [35, 36, 45, 46, 51] (by decide +kernel) path

theorem profiler_worker_sleep_before_catchup :
    Requires cupti_profiler_sample_worker 46 "rupti::cupti_ops::profiler_deadline_catchup" "rupti_cupti::ffi::sleep_abs" :=
  requires_of_cut _ _ _ _ (List.range 17 ++ [40, 41, 42, 51]) (by decide +kernel) (by decide +kernel)

theorem profiler_stop_worker_quit_before_join :
    Requires cupti_profiler_stop_worker 21 "rupti_cupti::ffi::thread_join" "core::sync::atomic::store" :=
  requires_of_cut _ _ _ _ (List.range 21 ++ [24, 33, 34, 35, 36]) (by decide +kernel) (by decide +kernel)


-- Batch 3 (PR E1): Verified QMD Hardware Graph-Kernel Timestamping (`cupti/src/graph/qmd.rs`, 62 theorems)

theorem qmd_build_cubin_params_before_put_bytes :
    Requires «cupti_qmd_build_cubin» 7 "rupti_cupti::qmd::put_bytes" "rupti::hw_stamp::qmd_cubin_params" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem qmd_table_fn_null_check_before_add :
    Requires «cupti_qmd_table_fn» 4 "core::ptr::mut_ptr::add" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 9] (by decide +kernel) (by decide +kernel)

theorem qmd_table_fn_null_check_before_fn_from_ptr :
    Requires «cupti_qmd_table_fn» 6 "rupti_cupti::fn_from_ptr" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 9] (by decide +kernel) (by decide +kernel)

theorem qmd_free_cache_null_check_before_munmap :
    Requires «cupti_qmd_qmd_free_cache» 4 "rupti_cupti::ffi::munmap_anon" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem qmd_reset_cache_null_check_before_write_bytes :
    Requires «cupti_qmd_qmd_reset_cache» 5 "core::ptr::write_bytes" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem qmd_get_cache_once_before_mmap :
    Requires «cupti_qmd_get_cache» 9 "rupti_cupti::ffi::mmap_anon" "rupti_cupti::ffi::call_once" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 23, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem qmd_get_cache_mmap_before_set_specific :
    Requires «cupti_qmd_get_cache» 15 "rupti_cupti::ffi::tls_set_specific" "rupti_cupti::ffi::mmap_anon" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 23, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem qmd_get_cache_set_specific_before_munmap_on_fail :
    Requires «cupti_qmd_get_cache» 17 "rupti_cupti::ffi::munmap_anon" "rupti_cupti::ffi::tls_set_specific" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 23, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem qmd_find_orig_hash_before_add :
    Requires «cupti_qmd_find_orig_slot» 3 "core::ptr::mut_ptr::add" "rupti::hw_stamp::qmd_hash_slot" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem qmd_orig_begin_lock_before_read :
    Requires «cupti_qmd_orig_begin_patch» 3 "rupti_cupti::qmd::read_qmd_words" "rupti_cupti::qmd::lock_orig" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 62] (by decide +kernel) (by decide +kernel)

theorem qmd_orig_begin_lock_before_cell_get :
    Requires «cupti_qmd_orig_begin_patch» 13 "core::cell::get" "rupti_cupti::qmd::lock_orig" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 62] (by decide +kernel) (by decide +kernel)

theorem qmd_orig_begin_need_record_before_mmap :
    Requires «cupti_qmd_orig_begin_patch» 18 "rupti_cupti::ffi::mmap_anon" "rupti::hw_stamp::qmd_orig_need_record" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 62] (by decide +kernel) (by decide +kernel)

theorem qmd_orig_begin_lock_before_find :
    Requires «cupti_qmd_orig_begin_patch» 30 "rupti_cupti::qmd::find_orig_slot" "rupti_cupti::qmd::lock_orig" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 62] (by decide +kernel) (by decide +kernel)

theorem qmd_orig_begin_unlock_before_yield :
    Requires «cupti_qmd_orig_begin_patch» 35 "rupti_cupti::ffi::yield_now" "rupti_cupti::qmd::unlock_orig" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 56, 58, 62] (by decide +kernel) (by decide +kernel)

theorem qmd_orig_begin_lock_before_live_add_existing :
    Requires «cupti_qmd_orig_begin_patch» 43 "core::sync::atomic::fetch_add" "rupti_cupti::qmd::lock_orig" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 62] (by decide +kernel) (by decide +kernel)

theorem qmd_orig_begin_lock_before_live_add_new :
    Requires «cupti_qmd_orig_begin_patch» 52 "core::sync::atomic::fetch_add" "rupti_cupti::qmd::lock_orig" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 62] (by decide +kernel) (by decide +kernel)

theorem qmd_orig_end_lock_before_cell_get :
    Requires «cupti_qmd_orig_end_patch» 1 "core::cell::get" "rupti_cupti::qmd::lock_orig" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem qmd_orig_end_null_check_before_find :
    Requires «cupti_qmd_orig_end_patch» 5 "rupti_cupti::qmd::find_orig_slot" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 18] (by decide +kernel) (by decide +kernel)

theorem qmd_orig_end_lock_before_live_sub :
    Requires «cupti_qmd_orig_end_patch» 11 "core::sync::atomic::fetch_sub" "rupti_cupti::qmd::lock_orig" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem qmd_orig_end_lock_before_unlock :
    Requires «cupti_qmd_orig_end_patch» 16 "rupti_cupti::qmd::unlock_orig" "rupti_cupti::qmd::lock_orig" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem qmd_orig_claim_lock_before_cell_get :
    Requires «cupti_qmd_orig_claim_disarm» 2 "core::cell::get" "rupti_cupti::qmd::lock_orig" :=
  requires_of_cut _ _ _ _ [0, 1] (by decide +kernel) (by decide +kernel)

theorem qmd_orig_claim_null_check_before_find :
    Requires «cupti_qmd_orig_claim_disarm» 6 "rupti_cupti::qmd::find_orig_slot" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 21] (by decide +kernel) (by decide +kernel)

theorem qmd_orig_claim_unlock_before_yield :
    Requires «cupti_qmd_orig_claim_disarm» 18 "rupti_cupti::ffi::yield_now" "rupti_cupti::qmd::unlock_orig" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21] (by decide +kernel) (by decide +kernel)

theorem qmd_t304_disarm_table_before_in_alloc :
    Requires «cupti_qmd_t304_write_disarm» 2 "rupti_cupti::ffi::etbl_set_in_alloc" "rupti_cupti::qmd::table_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem qmd_t304_disarm_in_alloc_before_prog_write :
    Requires «cupti_qmd_t304_write_disarm» 6 "Indirect" "rupti_cupti::ffi::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem qmd_t304_disarm_in_alloc_before_rel_write :
    Requires «cupti_qmd_t304_write_disarm» 11 "Indirect" "rupti_cupti::ffi::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem qmd_t304_disarm_write_before_restore_in_alloc :
    Requires «cupti_qmd_t304_write_disarm» 22 "rupti_cupti::ffi::etbl_set_in_alloc" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem qmd_disarm_claim_before_t304 :
    Requires «cupti_qmd_disarm_if_patched» 8 "rupti_cupti::qmd::t304_write_disarm" "rupti_cupti::qmd::orig_claim_disarm" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 49, 50] (by decide +kernel) (by decide +kernel)

theorem qmd_disarm_claim_before_cpu_write :
    Requires «cupti_qmd_disarm_if_patched» 13 "core::ptr::mut_ptr::write_unaligned" "rupti_cupti::qmd::orig_claim_disarm" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 49, 50] (by decide +kernel) (by decide +kernel)

theorem qmd_disarm_claim_before_relock :
    Requires «cupti_qmd_disarm_if_patched» 25 "rupti_cupti::qmd::lock_orig" "rupti_cupti::qmd::orig_claim_disarm" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 49, 50] (by decide +kernel) (by decide +kernel)

theorem qmd_disarm_lock_before_cell_get :
    Requires «cupti_qmd_disarm_if_patched» 26 "core::cell::get" "rupti_cupti::qmd::lock_orig" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 48, 49, 50] (by decide +kernel) (by decide +kernel)

theorem qmd_disarm_can_clear_before_live_sub :
    Requires «cupti_qmd_disarm_if_patched» 36 "core::sync::atomic::fetch_sub" "rupti::hw_stamp::qmd_disarm_can_clear" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50] (by decide +kernel) (by decide +kernel)

theorem qmd_disarm_unlock_before_gen_bump :
    Requires «cupti_qmd_disarm_if_patched» 44 "core::sync::atomic::fetch_add" "rupti_cupti::qmd::unlock_orig" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 48, 49, 50] (by decide +kernel) (by decide +kernel)

theorem qmd_lookup_cb0_va_before_ts_off :
    Requires «cupti_qmd_lookup_or_fill_cache» 44 "rupti::hw_stamp::qmd::qmd_cb0_ts_offset" "rupti::hw_stamp::qmd_cb0_va" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 87, 88, 90] (by decide +kernel) (by decide +kernel)

theorem qmd_lookup_in_alloc_before_kernel_info :
    Requires «cupti_qmd_lookup_or_fill_cache» 59 "rupti_cupti::ffi::qmd_kernel_info" "rupti_cupti::ffi::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] (by decide +kernel) (by decide +kernel)

theorem qmd_lookup_extract_before_clamp_dims :
    Requires «cupti_qmd_lookup_or_fill_cache» 68 "rupti::hw_stamp::qmd_clamp_dims" "rupti::hw_stamp::qmd_extract_dims" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] (by decide +kernel) (by decide +kernel)

theorem qmd_t304_patch_table_before_in_alloc :
    Requires «cupti_qmd_t304_write_patch» 2 "rupti_cupti::ffi::etbl_set_in_alloc" "rupti_cupti::qmd::table_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem qmd_t304_patch_in_alloc_before_ts_write :
    Requires «cupti_qmd_t304_write_patch» 4 "Indirect" "rupti_cupti::ffi::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 37, 38, 39] (by decide +kernel) (by decide +kernel)

theorem qmd_t304_patch_write_before_restore_in_alloc :
    Requires «cupti_qmd_t304_write_patch» 35 "rupti_cupti::ffi::etbl_set_in_alloc" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 37, 38, 39] (by decide +kernel) (by decide +kernel)

theorem qmd_abort_commit_before_orig_end :
    Requires «cupti_qmd_abort_slot» 3 "rupti_cupti::qmd::orig_end_patch" "rupti_cupti::ffi::qmd_commit_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 5] (by decide +kernel) (by decide +kernel)

theorem qmd_patch_read_before_can_patch_rel0 :
    Requires «cupti_qmd_patch_and_write» 2 "rupti::hw_stamp::qmd_can_patch_rel0" "rupti_cupti::qmd::read_qmd_words" :=
  requires_of_cut _ _ _ _ [0, 1, 71] (by decide +kernel) (by decide +kernel)

theorem qmd_patch_can_patch_before_begin_patch :
    Requires «cupti_qmd_patch_and_write» 13 "rupti_cupti::qmd::orig_begin_patch" "rupti::hw_stamp::qmd_can_patch_rel0" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 71] (by decide +kernel) (by decide +kernel)

theorem qmd_patch_begin_before_reserve_slot :
    Requires «cupti_qmd_patch_and_write» 24 "rupti_cupti::ffi::qmd_reserve_slot" "rupti_cupti::qmd::orig_begin_patch" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 66, 67, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem qmd_patch_reserve_before_prepare_slot :
    Requires «cupti_qmd_patch_and_write» 29 "rupti::hw_stamp::qmd_prepare_slot" "rupti_cupti::ffi::qmd_reserve_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem qmd_patch_prepare_before_t304_write :
    Requires «cupti_qmd_patch_and_write» 39 "rupti_cupti::qmd::t304_write_patch" "rupti::hw_stamp::qmd_prepare_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem qmd_patch_t304_before_abort_on_err :
    Requires «cupti_qmd_patch_and_write» 41 "rupti_cupti::qmd::abort_slot" "rupti_cupti::qmd::t304_write_patch" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem qmd_patch_t304_before_cpu_rel_write :
    Requires «cupti_qmd_patch_and_write» 45 "core::ptr::mut_ptr::write_unaligned" "rupti_cupti::qmd::t304_write_patch" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem qmd_patch_t304_before_orig_end :
    Requires «cupti_qmd_patch_and_write» 57 "rupti_cupti::qmd::orig_end_patch" "rupti_cupti::qmd::t304_write_patch" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem qmd_finish_match_before_commit :
    Requires «cupti_qmd_finish_work» 22 "rupti_cupti::ffi::qmd_commit_slot" "rupti_cupti::ffi::qmd_match_graph_node" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 24] (by decide +kernel) (by decide +kernel)

theorem qmd_init_ring_slot_before_dev_attr :
    Requires «cupti_qmd_qmd_init_ring» 15 "rupti_cupti::ffi::load_driver_sym" "rupti_cupti::qmd::ring_slot" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem qmd_init_arch_before_ring_va_valid :
    Requires «cupti_qmd_qmd_init_ring» 26 "rupti::hw_stamp::qmd_ring_va_valid" "rupti::hw_stamp::qmd::qmd_trampoline_arch" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 70, 71, 72, 73, 74, 75, 76, 77] (by decide +kernel) (by decide +kernel)

theorem qmd_init_ring_va_valid_before_build_cubin :
    Requires «cupti_qmd_qmd_init_ring» 33 "rupti_cupti::qmd::build_cubin" "rupti::hw_stamp::qmd_ring_va_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 70, 71, 72, 73, 74, 75, 76, 77] (by decide +kernel) (by decide +kernel)

theorem qmd_init_tramp_va_valid_before_publish :
    Requires «cupti_qmd_qmd_init_ring» 59 "core::sync::atomic::store" "rupti::hw_stamp::qmd_tramp_va_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] (by decide +kernel) (by decide +kernel)

theorem qmd_teardown_lock_before_cell_get :
    Requires «cupti_qmd_qmd_teardown_ring» 13 "core::cell::get" "rupti_cupti::qmd::lock_orig" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem qmd_teardown_unlock_before_munmap :
    Requires «cupti_qmd_qmd_teardown_ring» 22 "rupti_cupti::ffi::munmap_anon" "rupti_cupti::qmd::unlock_orig" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem qmd_entry_valid_pb_before_acquire_ring :
    Requires «cupti_qmd_qmd_on_graph_kernel» 41 "rupti_cupti::ffi::qmd_acquire_ring" "rupti_cupti::ffi::qmd_valid_pb" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 81, 82, 83, 84, 85, 86, 87] (by decide +kernel) (by decide +kernel)

theorem qmd_entry_acquire_before_disarm :
    Requires «cupti_qmd_qmd_on_graph_kernel» 46 "rupti_cupti::qmd::disarm_if_patched" "rupti_cupti::ffi::qmd_acquire_ring" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 81, 82, 83, 84, 85, 86, 87] (by decide +kernel) (by decide +kernel)

theorem qmd_entry_disarm_before_release :
    Requires «cupti_qmd_qmd_on_graph_kernel» 47 "rupti_cupti::ffi::qmd_release_ring" "rupti_cupti::qmd::disarm_if_patched" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] (by decide +kernel) (by decide +kernel)

theorem qmd_entry_offsets_before_lookup :
    Requires «cupti_qmd_qmd_on_graph_kernel» 64 "rupti_cupti::qmd::lookup_or_fill_cache" "rupti::hw_stamp::qmd_layout_offsets" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] (by decide +kernel) (by decide +kernel)

theorem qmd_entry_lookup_before_patch :
    Requires «cupti_qmd_qmd_on_graph_kernel» 66 "rupti_cupti::qmd::patch_and_write" "rupti_cupti::qmd::lookup_or_fill_cache" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] (by decide +kernel) (by decide +kernel)

theorem qmd_entry_patch_before_finish :
    Requires «cupti_qmd_qmd_on_graph_kernel» 68 "rupti_cupti::qmd::finish_work" "rupti_cupti::qmd::patch_and_write" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] (by decide +kernel) (by decide +kernel)

theorem qmd_entry_acquire_before_release_main :
    Requires «cupti_qmd_qmd_on_graph_kernel» 70 "rupti_cupti::ffi::qmd_release_ring" "rupti_cupti::ffi::qmd_acquire_ring" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 81, 82, 83, 84, 85, 86, 87] (by decide +kernel) (by decide +kernel)


-- PR E2a: cupti/src/graph/dyn_graph.rs (dynamic 64-bank PTX shadow-marker graph backend)

theorem dyn_load_fn_sym_before_cast :
    Requires «cupti_dyn_graph_load_fn» 1 "rupti_cupti::fn_from_ptr" "rupti_cupti::ffi::load_driver_sym" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dyn_lock_modules_swap_before_yield :
    Requires «cupti_dyn_graph_lock_modules» 3 "rupti_cupti::ffi::yield_now" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1] (by decide +kernel) (by decide +kernel)

theorem dyn_collect_edges_count_before_checked_mul :
    Requires «cupti_dyn_graph_collect_edges» 12 "core::num::checked_mul" "rupti_cupti::ffi::dyn_edges" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 78] (by decide +kernel) (by decide +kernel)

theorem dyn_collect_edges_checked_mul_before_mmap :
    Requires «cupti_dyn_graph_collect_edges» 14 "rupti_cupti::ffi::mmap_anon" "core::num::checked_mul" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 76, 77, 78] (by decide +kernel) (by decide +kernel)

theorem dyn_collect_edges_null_check_before_fill :
    Requires «cupti_dyn_graph_collect_edges» 20 "rupti_cupti::ffi::dyn_edges" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 75, 76, 77, 78] (by decide +kernel) (by decide +kernel)

theorem dyn_collect_edges_count_before_bucket :
    Requires «cupti_dyn_graph_collect_edges» 28 "rupti_cupti::dyn_graph::bucket_index" "rupti_cupti::ffi::dyn_edges" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 78] (by decide +kernel) (by decide +kernel)

theorem dyn_collect_edges_null_check_before_munmap :
    Requires «cupti_dyn_graph_collect_edges» 73 "rupti_cupti::ffi::munmap_anon" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 75, 76, 77, 78] (by decide +kernel) (by decide +kernel)

theorem dyn_topo_sort_per_node_before_bracket :
    Requires «cupti_dyn_graph_topo_sort» 14 "rupti::graph::scale::bracket" "rupti::graph::scale::per_node" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 46, 47] (by decide +kernel) (by decide +kernel)

theorem dyn_topo_sort_bracket_before_ready_words :
    Requires «cupti_dyn_graph_topo_sort» 19 "rupti::graph::ready_words" "rupti::graph::scale::bracket" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 44, 45, 46, 47, 48] (by decide +kernel) (by decide +kernel)

theorem dyn_collect_topology_nodes_before_bucket :
    Requires «cupti_dyn_graph_collect_topology» 27 "rupti_cupti::dyn_graph::bucket_index" "rupti_cupti::ffi::nodes" :=
  requires_of_cut _ _ _ _ [0, 1, 78] (by decide +kernel) (by decide +kernel)

theorem dyn_collect_topology_node_type_before_kind :
    Requires «cupti_dyn_graph_collect_topology» 42 "rupti::graph::dyn_node_kind" "rupti_cupti::ffi::node_type" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] (by decide +kernel) (by decide +kernel)

theorem dyn_collect_topology_edges_before_topo_sort :
    Requires «cupti_dyn_graph_collect_topology» 54 "rupti_cupti::dyn_graph::topo_sort" "rupti_cupti::dyn_graph::collect_edges" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 74, 75, 76, 77, 78] (by decide +kernel) (by decide +kernel)

theorem dyn_probe_timestamp_before_launch :
    Requires «cupti_dyn_graph_probe_module» 5 "Indirect" "rupti_cupti::ffi::timestamp" :=
  requires_of_cut _ _ _ _ [0, 1, 19] (by decide +kernel) (by decide +kernel)

theorem dyn_probe_sync_before_done_load :
    Requires «cupti_dyn_graph_probe_module» 14 "core::sync::atomic::load" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 19] (by decide +kernel) (by decide +kernel)

theorem dyn_probe_load_before_reset_store :
    Requires «cupti_dyn_graph_probe_module» 15 "core::sync::atomic::store" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19] (by decide +kernel) (by decide +kernel)

theorem dyn_probe_reset_before_offset :
    Requires «cupti_dyn_graph_probe_module» 16 "rupti::graph::dyn_probe_offset" "core::sync::atomic::store" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19] (by decide +kernel) (by decide +kernel)

theorem dyn_get_mod_lock_before_cell_scan :
    Requires «cupti_dyn_graph_get_or_load_module» 5 "core::cell::get" "rupti_cupti::dyn_graph::lock_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 46] (by decide +kernel) (by decide +kernel)

theorem dyn_get_mod_lock_before_fetch_add :
    Requires «cupti_dyn_graph_get_or_load_module» 11 "core::sync::atomic::fetch_add" "rupti_cupti::dyn_graph::lock_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 46] (by decide +kernel) (by decide +kernel)

theorem dyn_get_mod_fetch_add_before_unlock_hit :
    Requires «cupti_dyn_graph_get_or_load_module» 12 "rupti_cupti::dyn_graph::unlock_modules" "core::sync::atomic::fetch_add" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem dyn_get_mod_unlock_before_driver_load :
    Requires «cupti_dyn_graph_get_or_load_module» 29 "rupti_cupti::dyn_graph::load_dyn_module_inner" "rupti_cupti::dyn_graph::unlock_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 42, 46] (by decide +kernel) (by decide +kernel)

theorem dyn_get_mod_relock_after_driver_load :
    Requires «cupti_dyn_graph_get_or_load_module» 30 "rupti_cupti::dyn_graph::lock_modules" "rupti_cupti::dyn_graph::load_dyn_module_inner" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 42, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem dyn_get_mod_cell_write_before_unlock_ok :
    Requires «cupti_dyn_graph_get_or_load_module» 38 "rupti_cupti::dyn_graph::unlock_modules" "core::cell::get" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 37, 41, 42, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem dyn_get_mod_empty_before_unlock_fail :
    Requires «cupti_dyn_graph_get_or_load_module» 35 "rupti_cupti::dyn_graph::unlock_modules" "rupti_cupti::dyn_graph::empty" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem dyn_load_mod_load_fn_before_cu_load :
    Requires «cupti_dyn_graph_load_dyn_module_inner» 15 "Indirect" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dyn_load_mod_load_before_probe :
    Requires «cupti_dyn_graph_load_dyn_module_inner» 42 "rupti_cupti::dyn_graph::probe_module" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68] (by decide +kernel) (by decide +kernel)

theorem dyn_add_marker_load_fn_before_call :
    Requires «cupti_dyn_graph_add_marker_node» 13 "Indirect" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 21, 22] (by decide +kernel) (by decide +kernel)

theorem dyn_child_work_null_check_before_nodes :
    Requires «cupti_dyn_graph_child_work» 8 "rupti_cupti::ffi::nodes" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 45] (by decide +kernel) (by decide +kernel)

theorem dyn_child_work_nodes_before_node_type :
    Requires «cupti_dyn_graph_child_work» 19 "rupti_cupti::ffi::node_type" "rupti_cupti::ffi::nodes" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 43, 44, 45] (by decide +kernel) (by decide +kernel)

theorem dyn_child_work_load_fn_before_get_kp :
    Requires «cupti_dyn_graph_child_work» 32 "Indirect" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 42, 43, 44, 45] (by decide +kernel) (by decide +kernel)

theorem dyn_child_work_get_kp_before_kernel_name :
    Requires «cupti_dyn_graph_child_work» 34 "rupti_cupti::ffi::dyn_kernel_name" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 40, 41, 42, 43, 44, 45] (by decide +kernel) (by decide +kernel)

theorem dyn_fill_work_child_before_child_work :
    Requires «cupti_dyn_graph_fill_work» 6 "rupti_cupti::dyn_graph::child_work" "rupti_cupti::ffi::dyn_graph_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] (by decide +kernel) (by decide +kernel)

theorem dyn_fill_work_memcpy_dir_before_detail :
    Requires «cupti_dyn_graph_fill_work» 23 "rupti::activity::copy_detail" "rupti::graph::dyn_memcpy_dir" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] (by decide +kernel) (by decide +kernel)

theorem dyn_fill_work_memcpy_detail_before_bytes :
    Requires «cupti_dyn_graph_fill_work» 24 "rupti::graph::dyn_memcpy_bytes" "rupti::activity::copy_detail" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45] (by decide +kernel) (by decide +kernel)

theorem dyn_fill_work_memset_get_before_bytes :
    Requires «cupti_dyn_graph_fill_work» 36 "rupti::graph::dyn_memset_bytes" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 40, 41, 42, 43, 44, 45] (by decide +kernel) (by decide +kernel)

theorem dyn_release_mod_null_before_lock :
    Requires «cupti_dyn_graph_release_module_ref» 3 "rupti_cupti::dyn_graph::lock_modules" "core::ptr::const_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dyn_release_mod_lock_before_refs_check :
    Requires «cupti_dyn_graph_release_module_ref» 4 "core::sync::atomic::load" "rupti_cupti::dyn_graph::lock_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 28, 29] (by decide +kernel) (by decide +kernel)

theorem dyn_release_mod_refs_check_before_fetch_sub :
    Requires «cupti_dyn_graph_release_module_ref» 8 "core::sync::atomic::fetch_sub" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 28, 29] (by decide +kernel) (by decide +kernel)

theorem dyn_release_mod_fetch_sub_before_unlock :
    Requires «cupti_dyn_graph_release_module_ref» 21 "rupti_cupti::dyn_graph::unlock_modules" "core::sync::atomic::fetch_sub" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 28, 29] (by decide +kernel) (by decide +kernel)

theorem dyn_release_mod_unlock_before_unload :
    Requires «cupti_dyn_graph_release_module_ref» 25 "Indirect" "rupti_cupti::dyn_graph::unlock_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 28, 29] (by decide +kernel) (by decide +kernel)

theorem dyn_release_slot_null_before_munmap :
    Requires «cupti_dyn_graph_release_stamps_slot» 6 "rupti_cupti::ffi::munmap_anon" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dyn_release_slot_empty_before_find :
    Requires «cupti_dyn_graph_release_stamps_slot» 9 "rupti_cupti::dyn_graph::find_stamps_slot" "rupti_cupti::dyn_graph::empty" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 15] (by decide +kernel) (by decide +kernel)

theorem dyn_release_slot_find_before_in_use_release :
    Requires «cupti_dyn_graph_release_stamps_slot» 11 "core::sync::atomic::store" "rupti_cupti::dyn_graph::find_stamps_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15] (by decide +kernel) (by decide +kernel)

theorem dyn_free_partial_release_mod_before_slot :
    Requires «cupti_dyn_graph_free_partial» 11 "rupti_cupti::dyn_graph::release_stamps_slot" "rupti_cupti::dyn_graph::release_module_ref" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13] (by decide +kernel) (by decide +kernel)

theorem dyn_alloc_claim_before_mmap :
    Requires «cupti_dyn_graph_alloc_stamps» 6 "rupti_cupti::ffi::mmap_anon" "rupti_cupti::dyn_graph::claim_stamps_slot" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dyn_alloc_mmap_null_before_fill :
    Requires «cupti_dyn_graph_alloc_stamps» 25 "rupti_cupti::dyn_graph::fill_work" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 94, 95, 96, 97, 98, 99] (by decide +kernel) (by decide +kernel)

theorem dyn_alloc_pin_call_before_zero :
    Requires «cupti_dyn_graph_alloc_stamps» 70 "core::ptr::write_bytes" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 92, 93, 94, 95, 96, 97, 98, 99] (by decide +kernel) (by decide +kernel)

theorem dyn_alloc_zero_before_get_mod :
    Requires «cupti_dyn_graph_alloc_stamps» 85 "rupti_cupti::dyn_graph::get_or_load_module" "core::ptr::write_bytes" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 91, 92, 93, 94, 95, 96, 97, 98, 99] (by decide +kernel) (by decide +kernel)

theorem dyn_wire_start_begin_before_link_root :
    Requires «cupti_dyn_graph_wire_start_markers» 10 "rupti_cupti::ffi::dyn_link_nodes" "rupti_cupti::dyn_graph::add_marker_node" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 56, 57] (by decide +kernel) (by decide +kernel)

theorem dyn_wire_start_begin_before_link_fresh :
    Requires «cupti_dyn_graph_wire_start_markers» 43 "rupti_cupti::ffi::dyn_link_nodes" "rupti_cupti::dyn_graph::add_marker_node" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 56, 57] (by decide +kernel) (by decide +kernel)

theorem dyn_add_end_fill_before_add_marker :
    Requires «cupti_dyn_graph_add_end_markers» 44 "rupti_cupti::dyn_graph::add_marker_node" "core::slice::fill" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 63, 64] (by decide +kernel) (by decide +kernel)

theorem dyn_link_end_bridge_before_link :
    Requires «cupti_dyn_graph_link_end_bridges» 36 "rupti_cupti::ffi::dyn_link_nodes" "rupti::graph::bridge" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 39, 40, 42, 43, 44, 45, 46, 47, 48] (by decide +kernel) (by decide +kernel)

theorem dyn_wire_end_add_before_link_bridges :
    Requires «cupti_dyn_graph_wire_end_markers» 2 "rupti_cupti::dyn_graph::link_end_bridges" "rupti_cupti::dyn_graph::add_end_markers" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dyn_wire_end_link_bridges_before_join :
    Requires «cupti_dyn_graph_wire_end_markers» 6 "rupti_cupti::dyn_graph::add_marker_node" "rupti_cupti::dyn_graph::link_end_bridges" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 14, 15, 16] (by decide +kernel) (by decide +kernel)

theorem dyn_forget_bank_null_before_munmap :
    Requires «cupti_dyn_graph_forget_bank» 6 "rupti_cupti::ffi::munmap_anon" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 11] (by decide +kernel) (by decide +kernel)

theorem dyn_emit_bank_kind_enabled_before_graph_work :
    Requires «cupti_dyn_graph_emit_bank_records» 28 "rupti_cupti::graph_work_rs" "rupti::graph::dyn_kind_enabled" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 53, 54, 55] (by decide +kernel) (by decide +kernel)

theorem dyn_emit_bank_graph_work_before_hw_emit :
    Requires «cupti_dyn_graph_emit_bank_records» 39 "rupti_cupti::timing::hw_emit_raw_rs" "rupti_cupti::graph_work_rs" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 51, 52, 53, 54, 55] (by decide +kernel) (by decide +kernel)

theorem dyn_emit_bank_graph_work_before_resolve :
    Requires «cupti_dyn_graph_emit_bank_records» 45 "rupti::graph::dyn_resolve_timestamps" "rupti_cupti::graph_work_rs" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 51, 52, 53, 54, 55] (by decide +kernel) (by decide +kernel)

theorem dyn_emit_bank_resolve_before_emit_work :
    Requires «cupti_dyn_graph_emit_bank_records» 47 "rupti_cupti::emit_work_rs" "rupti::graph::dyn_resolve_timestamps" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 50, 51, 52, 53, 54, 55] (by decide +kernel) (by decide +kernel)

theorem dyn_strip_load_fn_before_destroy :
    Requires «cupti_dyn_graph_strip_injected_sc» 6 "Indirect" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dyn_order_null_before_collect :
    Requires «cupti_dyn_graph_dyn_order_nodes» 8 "rupti_cupti::dyn_graph::collect_topology" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dyn_splice_capturing_before_load_driver :
    Requires «cupti_dyn_graph_dyn_splice_graph» 15 "rupti_cupti::dyn_graph::load_driver_fns" "rupti_cupti::ffi::dyn_capturing" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem dyn_splice_driver_before_splice_fns :
    Requires «cupti_dyn_graph_dyn_splice_graph» 17 "rupti_cupti::dyn_graph::load_splice_fns" "rupti_cupti::dyn_graph::load_driver_fns" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem dyn_splice_splice_fns_before_topology :
    Requires «cupti_dyn_graph_dyn_splice_graph» 21 "rupti_cupti::dyn_graph::collect_topology" "rupti_cupti::dyn_graph::load_splice_fns" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 50, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem dyn_splice_topology_before_assign :
    Requires «cupti_dyn_graph_dyn_splice_graph» 26 "rupti_cupti::dyn_graph::assign_slots" "rupti_cupti::dyn_graph::collect_topology" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 48, 49, 50, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem dyn_splice_assign_before_alloc :
    Requires «cupti_dyn_graph_dyn_splice_graph» 28 "rupti_cupti::dyn_graph::alloc_stamps" "rupti_cupti::dyn_graph::assign_slots" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 45, 46, 47, 48, 49, 50, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem dyn_splice_alloc_before_wire_start :
    Requires «cupti_dyn_graph_dyn_splice_graph» 31 "rupti_cupti::dyn_graph::wire_start_markers" "rupti_cupti::dyn_graph::alloc_stamps" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem dyn_splice_wire_start_before_wire_end :
    Requires «cupti_dyn_graph_dyn_splice_graph» 33 "rupti_cupti::dyn_graph::wire_end_markers" "rupti_cupti::dyn_graph::wire_start_markers" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem dyn_splice_fail_strip_before_free_partial :
    Requires «cupti_dyn_graph_dyn_splice_graph» 39 "rupti_cupti::dyn_graph::free_partial" "rupti_cupti::dyn_graph::strip_injected_sc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem dyn_drain_null_before_load_driver :
    Requires «cupti_dyn_graph_dyn_drain» 17 "rupti_cupti::dyn_graph::load_driver_fns" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dyn_drain_load_before_enter_ctx :
    Requires «cupti_dyn_graph_dyn_drain» 20 "rupti_cupti::dyn_graph::enter_ctx" "rupti_cupti::dyn_graph::load_driver_fns" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem dyn_drain_enter_before_stamp_offset :
    Requires «cupti_dyn_graph_dyn_drain» 24 "rupti::hw_stamp::graph_stamp_offset" "rupti_cupti::dyn_graph::enter_ctx" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem dyn_drain_offset_before_copy_stamps :
    Requires «cupti_dyn_graph_dyn_drain» 30 "Indirect" "rupti::hw_stamp::graph_stamp_offset" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem dyn_drain_copy_before_emit_bank :
    Requires «cupti_dyn_graph_dyn_drain» 32 "rupti_cupti::dyn_graph::emit_bank_records" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem dyn_drain_forget_before_stamp_shift :
    Requires «cupti_dyn_graph_dyn_drain» 41 "rupti_cupti::timing::stamp_shift_rs" "rupti_cupti::dyn_graph::forget_bank" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem dyn_drain_enter_before_leave_ctx :
    Requires «cupti_dyn_graph_dyn_drain» 44 "rupti_cupti::dyn_graph::leave_ctx" "rupti_cupti::dyn_graph::enter_ctx" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem dyn_begin_launch_set_alloc_before_drain :
    Requires «cupti_dyn_graph_dyn_begin_launch» 6 "rupti_cupti::dyn_graph::dyn_drain" "rupti_cupti::ffi::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15] (by decide +kernel) (by decide +kernel)

theorem dyn_begin_launch_drain_before_restore_alloc :
    Requires «cupti_dyn_graph_dyn_begin_launch» 7 "rupti_cupti::ffi::etbl_set_in_alloc" "rupti_cupti::dyn_graph::dyn_drain" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 9, 12, 13, 14, 15] (by decide +kernel) (by decide +kernel)

theorem dyn_end_launch_null_before_forget :
    Requires «cupti_dyn_graph_dyn_end_launch» 10 "rupti_cupti::dyn_graph::forget_bank" "core::ptr::const_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 6, 22, 23] (by decide +kernel) (by decide +kernel)

theorem dyn_end_launch_forget_before_clock_check :
    Requires «cupti_dyn_graph_dyn_end_launch» 14 "rupti_cupti::ffi::dyn_clock_fn" "rupti_cupti::dyn_graph::forget_bank" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 22, 23] (by decide +kernel) (by decide +kernel)

theorem dyn_end_launch_clock_before_stamp_shift :
    Requires «cupti_dyn_graph_dyn_end_launch» 20 "rupti_cupti::timing::stamp_shift_rs" "rupti_cupti::ffi::dyn_clock_fn" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 22, 23] (by decide +kernel) (by decide +kernel)

theorem dyn_poll_null_before_drain :
    Requires «cupti_dyn_graph_dyn_poll» 3 "rupti_cupti::dyn_graph::dyn_drain" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dyn_poll_drain_before_drops :
    Requires «cupti_dyn_graph_dyn_poll» 5 "rupti_cupti::ffi::dyn_count_drops" "rupti_cupti::dyn_graph::dyn_drain" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 14, 15] (by decide +kernel) (by decide +kernel)

theorem dyn_poll_forget_before_stamp_shift :
    Requires «cupti_dyn_graph_dyn_poll» 9 "rupti_cupti::timing::stamp_shift_rs" "rupti_cupti::dyn_graph::forget_bank" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15] (by decide +kernel) (by decide +kernel)

theorem dyn_clear_banks_drops_before_forget :
    Requires «cupti_dyn_graph_clear_stamps_banks» 3 "rupti_cupti::dyn_graph::forget_bank" "rupti_cupti::ffi::dyn_count_drops" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dyn_release_null_before_load_driver :
    Requires «cupti_dyn_graph_dyn_release» 3 "rupti_cupti::dyn_graph::load_driver_fns" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dyn_release_enter_before_drain :
    Requires «cupti_dyn_graph_dyn_release» 18 "rupti_cupti::dyn_graph::dyn_drain" "rupti_cupti::dyn_graph::enter_ctx" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50] (by decide +kernel) (by decide +kernel)

theorem dyn_release_clear_before_mod_ref_live :
    Requires «cupti_dyn_graph_dyn_release» 31 "rupti_cupti::dyn_graph::release_module_ref" "rupti_cupti::dyn_graph::clear_stamps_banks" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 34, 35, 45, 49, 50] (by decide +kernel) (by decide +kernel)

theorem dyn_release_clear_before_mod_ref_dead :
    Requires «cupti_dyn_graph_dyn_release» 42 "rupti_cupti::dyn_graph::release_module_ref" "rupti_cupti::dyn_graph::clear_stamps_banks" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 34, 35, 45, 49, 50] (by decide +kernel) (by decide +kernel)

theorem dyn_release_mod_ref_before_leave_ctx :
    Requires «cupti_dyn_graph_dyn_release» 32 "rupti_cupti::dyn_graph::leave_ctx" "rupti_cupti::dyn_graph::release_module_ref" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 46, 47, 48, 49, 50] (by decide +kernel) (by decide +kernel)

theorem dyn_release_clear_before_slot_release :
    Requires «cupti_dyn_graph_dyn_release» 47 "rupti_cupti::dyn_graph::release_stamps_slot" "rupti_cupti::dyn_graph::clear_stamps_banks" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 34, 35, 45, 49, 50] (by decide +kernel) (by decide +kernel)

theorem dyn_retire_lock_before_cell_get :
    Requires «cupti_dyn_graph_dyn_retire_modules» 6 "core::cell::get" "rupti_cupti::dyn_graph::lock_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 31, 32, 33, 34] (by decide +kernel) (by decide +kernel)

theorem dyn_retire_cell_before_unlock_empty :
    Requires «cupti_dyn_graph_dyn_retire_modules» 9 "rupti_cupti::dyn_graph::unlock_modules" "core::cell::get" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 31, 32, 33, 34] (by decide +kernel) (by decide +kernel)

theorem dyn_retire_mark_retired_before_unlock :
    Requires «cupti_dyn_graph_dyn_retire_modules» 19 "rupti_cupti::dyn_graph::unlock_modules" "core::sync::atomic::store" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 31, 32, 33, 34] (by decide +kernel) (by decide +kernel)

theorem dyn_retire_unlock_before_enter_ctx :
    Requires «cupti_dyn_graph_dyn_retire_modules» 23 "rupti_cupti::dyn_graph::enter_ctx" "rupti_cupti::dyn_graph::unlock_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 31, 32, 33, 34] (by decide +kernel) (by decide +kernel)

theorem dyn_retire_enter_before_unload :
    Requires «cupti_dyn_graph_dyn_retire_modules» 25 "Indirect" "rupti_cupti::dyn_graph::enter_ctx" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 30, 31, 32, 33, 34] (by decide +kernel) (by decide +kernel)

theorem dyn_retire_unload_before_leave_ctx :
    Requires «cupti_dyn_graph_dyn_retire_modules» 26 "rupti_cupti::dyn_graph::leave_ctx" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34] (by decide +kernel) (by decide +kernel)

theorem dyn_update_null_before_history_mmap :
    Requires «cupti_dyn_graph_dyn_update_node» 16 "rupti_cupti::ffi::mmap_anon" "core::ptr::const_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 6, 60, 61] (by decide +kernel) (by decide +kernel)

theorem dyn_update_null_before_child_work :
    Requires «cupti_dyn_graph_dyn_update_node» 43 "rupti_cupti::dyn_graph::child_work" "core::ptr::const_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 6, 60, 61] (by decide +kernel) (by decide +kernel)

theorem dyn_update_memcpy_dir_before_detail :
    Requires «cupti_dyn_graph_dyn_update_node» 50 "rupti::activity::copy_detail" "rupti::graph::dyn_memcpy_dir" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 53, 54, 55, 56, 57, 58, 59, 60, 61] (by decide +kernel) (by decide +kernel)

theorem dyn_update_memcpy_detail_before_bytes :
    Requires «cupti_dyn_graph_dyn_update_node» 51 "rupti::graph::dyn_memcpy_bytes" "rupti::activity::copy_detail" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61] (by decide +kernel) (by decide +kernel)

theorem dyn_update_null_before_memset_bytes :
    Requires «cupti_dyn_graph_dyn_update_node» 54 "rupti::graph::dyn_memset_bytes" "core::ptr::const_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 6, 60, 61] (by decide +kernel) (by decide +kernel)

theorem graph_ffi_core_plan_new_before_ops :
    Requires «graph_ffi_core_plan_stamps» 1 "rupti::graph::plan_stamps_ops" "rupti::graph_ffi::new" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graph_ffi_core_inst_errno_before_valid :
    Requires «graph_ffi_core_instantiate» 1 "rupti::common::valid" "rupti::common::new" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graph_ffi_core_inst_valid_before_ops :
    Requires «graph_ffi_core_instantiate» 11 "rupti::graph::instantiate_ops" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 16] (by decide +kernel) (by decide +kernel)

theorem graph_ffi_core_launch_errno_before_ops :
    Requires «graph_ffi_core_launch» 1 "rupti::graph::launch_ops" "rupti::common::new" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graph_ffi_core_poll_errno_before_ops :
    Requires «graph_ffi_core_poll» 2 "rupti::graph::poll_ops" "rupti::common::new" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graph_ffi_core_destroy_errno_before_ops :
    Requires «graph_ffi_core_destroy» 1 "rupti::graph::destroy_ops" "rupti::common::new" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graph_ffi_core_release_errno_before_ops :
    Requires «graph_ffi_core_release» 2 "rupti::graph::release_ops" "rupti::common::new" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem ptx_lock_modules_swap_before_yield :
    Requires «cupti_ptx_graph_lock_stamp_modules» 3 "rupti_cupti::ffi::yield_now" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1] (by decide +kernel) (by decide +kernel)

theorem ptx_probe_load_fns_before_mod_load :
    Requires «cupti_ptx_graph_probe_stamp_module» 10 "Indirect" "rupti_cupti::ptx_graph::load_mod_entry_fns" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem ptx_probe_timestamp_before_offset :
    Requires «cupti_ptx_graph_probe_stamp_module» 65 "rupti::graph::dyn_probe_offset" "rupti_cupti::ffi::timestamp" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 75, 76, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem ptx_probe_offset_before_ticks_per_ns :
    Requires «cupti_ptx_graph_probe_stamp_module» 68 "rupti_cupti::ffi::ticks_per_ns" "rupti::graph::dyn_probe_offset" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 74, 75, 76, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem ptx_probe_ticks_before_clock_fn :
    Requires «cupti_ptx_graph_probe_stamp_module» 69 "rupti_cupti::ffi::dyn_clock_fn" "rupti_cupti::ffi::ticks_per_ns" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem ptx_probe_clock_before_tls_device :
    Requires «cupti_ptx_graph_probe_stamp_module» 70 "rupti_cupti::ffi::tls_device" "rupti_cupti::ffi::dyn_clock_fn" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem ptx_acquire_clock_before_lock :
    Requires «cupti_ptx_graph_acquire_stamp_module» 1 "rupti_cupti::ptx_graph::lock_stamp_modules" "rupti_cupti::ffi::dyn_clock_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem ptx_acquire_lock_before_unlock_scan :
    Requires «cupti_ptx_graph_acquire_stamp_module» 8 "rupti_cupti::ptx_graph::unlock_stamp_modules" "rupti_cupti::ptx_graph::lock_stamp_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 82] (by decide +kernel) (by decide +kernel)

theorem ptx_acquire_unlock_before_probe :
    Requires «cupti_ptx_graph_acquire_stamp_module» 11 "rupti_cupti::ptx_graph::probe_stamp_module" "rupti_cupti::ptx_graph::unlock_stamp_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 61, 62, 63, 64, 65, 66, 67, 68, 69, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem ptx_acquire_probe_before_relock :
    Requires «cupti_ptx_graph_acquire_stamp_module» 14 "rupti_cupti::ptx_graph::lock_stamp_modules" "rupti_cupti::ptx_graph::probe_stamp_module" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem ptx_acquire_probe_before_install_unlock :
    Requires «cupti_ptx_graph_acquire_stamp_module» 27 "rupti_cupti::ptx_graph::unlock_stamp_modules" "rupti_cupti::ptx_graph::probe_stamp_module" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem ptx_release_ref_bounds_before_lock :
    Requires «cupti_ptx_graph_release_stamp_module_ref» 2 "rupti_cupti::ptx_graph::lock_stamp_modules" "rupti_cupti::ptx_graph::stamp_module_slot" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem ptx_release_ref_lock_before_sat_sub :
    Requires «cupti_ptx_graph_release_stamp_module_ref» 4 "core::num::saturating_sub" "rupti_cupti::ptx_graph::lock_stamp_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem ptx_release_ref_sat_sub_before_unlock :
    Requires «cupti_ptx_graph_release_stamp_module_ref» 18 "rupti_cupti::ptx_graph::unlock_stamp_modules" "core::num::saturating_sub" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem ptx_release_ref_unlock_before_unload :
    Requires «cupti_ptx_graph_release_stamp_module_ref» 22 "Indirect" "rupti_cupti::ptx_graph::unlock_stamp_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem ptx_add_stamp_load_fn_before_call :
    Requires «cupti_ptx_graph_add_stamp» 9 "Indirect" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem ptx_splice_begin_before_link :
    Requires «cupti_ptx_graph_splice_stamps» 60 "rupti_cupti::graphs::link_nodes_raw" "rupti_cupti::ptx_graph::add_stamp" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 95, 96, 97, 98] (by decide +kernel) (by decide +kernel)

theorem ptx_splice_begin_before_linear_step :
    Requires «cupti_ptx_graph_splice_stamps» 65 "rupti::graph::ptx_is_linear_step" "rupti_cupti::ptx_graph::add_stamp" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 95, 96, 97, 98] (by decide +kernel) (by decide +kernel)

theorem ptx_splice_linear_step_before_end_stamp :
    Requires «cupti_ptx_graph_splice_stamps» 77 "rupti_cupti::ptx_graph::add_stamp" "rupti::graph::ptx_is_linear_step" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] (by decide +kernel) (by decide +kernel)

theorem ptx_alloc_null_check_before_zero :
    Requires «cupti_ptx_graph_alloc_stamp_buffers» 20 "core::ptr::write_bytes" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 17, 18, 37, 38] (by decide +kernel) (by decide +kernel)

theorem ptx_cleanup_null_check_before_munmap :
    Requires «cupti_ptx_graph_cleanup_failed_stamps» 19 "rupti_cupti::ffi::munmap_anon" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 24] (by decide +kernel) (by decide +kernel)

theorem ptx_cleanup_null_check_before_clear :
    Requires «cupti_ptx_graph_cleanup_failed_stamps» 21 "rupti_cupti::ptx_graph::clear" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 24] (by decide +kernel) (by decide +kernel)

theorem ptx_try_budget_before_env_eq :
    Requires «cupti_ptx_graph_try_stamps» 3 "rupti_cupti::ffi::env_eq" "rupti_cupti::graphs::graph_budget_val" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem ptx_try_env_before_valid_out :
    Requires «cupti_ptx_graph_try_stamps» 6 "rupti_cupti::common::valid" "rupti_cupti::ffi::env_eq" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 82, 83, 84, 85] (by decide +kernel) (by decide +kernel)

theorem ptx_try_valid_before_base_fns :
    Requires «cupti_ptx_graph_try_stamps» 12 "rupti_cupti::dyn_graph::load_base_fns" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 82, 83, 84, 85] (by decide +kernel) (by decide +kernel)

theorem ptx_try_base_before_current_ctx :
    Requires «cupti_ptx_graph_try_stamps» 15 "rupti_cupti::ffi::dyn_current_context" "rupti_cupti::dyn_graph::load_base_fns" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 78, 79, 80, 81, 82, 83, 84, 85] (by decide +kernel) (by decide +kernel)

theorem ptx_try_capturing_before_clone :
    Requires «cupti_ptx_graph_try_stamps» 24 "rupti_cupti::graphs::prepare_clone" "rupti_cupti::ffi::dyn_capturing" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] (by decide +kernel) (by decide +kernel)

theorem ptx_try_clone_before_plan :
    Requires «cupti_ptx_graph_try_stamps» 33 "rupti_cupti::graph_ffi::core_plan_stamps" "rupti_cupti::graphs::prepare_clone" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] (by decide +kernel) (by decide +kernel)

theorem ptx_try_plan_before_alloc :
    Requires «cupti_ptx_graph_try_stamps» 38 "rupti_cupti::ptx_graph::alloc_stamp_buffers" "rupti_cupti::graph_ffi::core_plan_stamps" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] (by decide +kernel) (by decide +kernel)

theorem ptx_try_alloc_before_acquire_mod :
    Requires «cupti_ptx_graph_try_stamps» 40 "rupti_cupti::ptx_graph::acquire_stamp_module" "rupti_cupti::ptx_graph::alloc_stamp_buffers" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] (by decide +kernel) (by decide +kernel)

theorem ptx_try_acquire_before_splice :
    Requires «cupti_ptx_graph_try_stamps» 49 "rupti_cupti::ptx_graph::splice_stamps" "rupti_cupti::ptx_graph::acquire_stamp_module" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] (by decide +kernel) (by decide +kernel)

theorem ptx_try_splice_before_inst :
    Requires «cupti_ptx_graph_try_stamps» 51 "rupti_cupti::graphs::call_build_inst" "rupti_cupti::ptx_graph::splice_stamps" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] (by decide +kernel) (by decide +kernel)

theorem ptx_try_plan_before_cleanup :
    Requires «cupti_ptx_graph_try_stamps» 67 "rupti_cupti::ptx_graph::cleanup_failed_stamps" "rupti_cupti::graph_ffi::core_plan_stamps" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] (by decide +kernel) (by decide +kernel)

theorem ptx_copy_split_before_base_fns :
    Requires «cupti_ptx_graph_copy_device_rows» 2 "rupti_cupti::dyn_graph::load_base_fns" "rupti::graph::ptx_drain_split" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem ptx_copy_base_before_dev_fns :
    Requires «cupti_ptx_graph_copy_device_rows» 4 "rupti_cupti::dyn_graph::load_dev_mem_fns" "rupti_cupti::dyn_graph::load_base_fns" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem ptx_copy_null_before_enter_ctx :
    Requires «cupti_ptx_graph_copy_device_rows» 10 "rupti_cupti::dyn_graph::enter_ctx_raw" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem ptx_copy_enter_before_dtoh :
    Requires «cupti_ptx_graph_copy_device_rows» 13 "Indirect" "rupti_cupti::dyn_graph::enter_ctx_raw" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem ptx_copy_dtoh_before_leave_ctx :
    Requires «cupti_ptx_graph_copy_device_rows» 23 "rupti_cupti::dyn_graph::leave_ctx_raw" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 25, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem ptx_drain_bounds_before_inner :
    Requires «cupti_ptx_graph_drain_stamps» 3 "rupti_cupti::ptx_graph::drain_stamps_inner" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem ptx_drain_count_before_copy :
    Requires «cupti_ptx_graph_drain_stamps_inner» 7 "rupti_cupti::ptx_graph::copy_device_rows" "rupti_cupti::ptx_graph::count_completed" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 58, 59, 60] (by decide +kernel) (by decide +kernel)

theorem ptx_drain_copy_before_drops :
    Requires «cupti_ptx_graph_drain_stamps_inner» 9 "rupti_cupti::ffi::dyn_count_drops" "rupti_cupti::ptx_graph::copy_device_rows" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] (by decide +kernel) (by decide +kernel)

theorem ptx_drain_drops_before_err_shift :
    Requires «cupti_ptx_graph_drain_stamps_inner» 16 "rupti_cupti::timing::stamp_shift_rs" "rupti_cupti::ffi::dyn_count_drops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] (by decide +kernel) (by decide +kernel)

theorem ptx_drain_graph_work_before_decode :
    Requires «cupti_ptx_graph_drain_stamps_inner» 50 "rupti_cupti::timing::stamp_decode_rs" "rupti_cupti::graph_work_rs" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 53, 54, 55, 56, 57, 58, 59, 60] (by decide +kernel) (by decide +kernel)

theorem ptx_drain_count_before_emit_shift :
    Requires «cupti_ptx_graph_drain_stamps_inner» 55 "rupti_cupti::timing::stamp_shift_rs" "rupti_cupti::ptx_graph::count_completed" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 58, 59, 60] (by decide +kernel) (by decide +kernel)

theorem ptx_poll_drain_before_drops :
    Requires «cupti_ptx_graph_poll_stamps» 5 "rupti_cupti::ffi::dyn_count_drops" "rupti_cupti::ptx_graph::drain_stamps" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem ptx_poll_drops_before_shift :
    Requires «cupti_ptx_graph_poll_stamps» 11 "rupti_cupti::timing::stamp_shift_rs" "rupti_cupti::ffi::dyn_count_drops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 14, 15, 16, 17, 18] (by decide +kernel) (by decide +kernel)

theorem ptx_launch_errno_before_drain :
    Requires «cupti_ptx_graph_launch_stamps» 5 "rupti_cupti::ptx_graph::drain_stamps" "rupti_cupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 32, 33, 34, 35] (by decide +kernel) (by decide +kernel)

theorem ptx_launch_errno_before_real :
    Requires «cupti_ptx_graph_launch_stamps» 9 "Indirect" "rupti_cupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 32, 33, 34, 35] (by decide +kernel) (by decide +kernel)

theorem ptx_launch_clock_before_shift :
    Requires «cupti_ptx_graph_launch_stamps» 26 "rupti_cupti::timing::stamp_shift_rs" "rupti_cupti::ffi::dyn_clock_fn" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 28, 29, 30, 31, 32, 33, 34, 35] (by decide +kernel) (by decide +kernel)

theorem ptx_release_enter_before_drain :
    Requires «cupti_ptx_graph_release_stamps» 17 "rupti_cupti::ptx_graph::drain_stamps_inner" "rupti_cupti::dyn_graph::enter_ctx_raw" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] (by decide +kernel) (by decide +kernel)

theorem ptx_release_drops_before_mod_ref_live :
    Requires «cupti_ptx_graph_release_stamps» 32 "rupti_cupti::ptx_graph::release_stamp_module_ref" "rupti_cupti::ffi::dyn_count_drops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 42, 43, 60, 61, 62] (by decide +kernel) (by decide +kernel)

theorem ptx_release_mod_ref_before_leave_ctx :
    Requires «cupti_ptx_graph_release_stamps» 33 "rupti_cupti::dyn_graph::leave_ctx_raw" "rupti_cupti::ptx_graph::release_stamp_module_ref" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] (by decide +kernel) (by decide +kernel)

theorem ptx_release_leave_before_clear_live :
    Requires «cupti_ptx_graph_release_stamps» 40 "rupti_cupti::ptx_graph::clear" "rupti_cupti::dyn_graph::leave_ctx_raw" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62] (by decide +kernel) (by decide +kernel)

theorem ptx_release_drops_before_mod_ref_dead :
    Requires «cupti_ptx_graph_release_stamps» 50 "rupti_cupti::ptx_graph::release_stamp_module_ref" "rupti_cupti::ffi::dyn_count_drops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 42, 43, 60, 61, 62] (by decide +kernel) (by decide +kernel)

theorem ptx_release_drops_before_clear_dead :
    Requires «cupti_ptx_graph_release_stamps» 58 "rupti_cupti::ptx_graph::clear" "rupti_cupti::ffi::dyn_count_drops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 42, 43, 60, 61, 62] (by decide +kernel) (by decide +kernel)

theorem ptx_retire_lock_before_unlock_empty :
    Requires «cupti_ptx_graph_retire_stamp_modules» 10 "rupti_cupti::ptx_graph::unlock_stamp_modules" "rupti_cupti::ptx_graph::lock_stamp_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 31, 32] (by decide +kernel) (by decide +kernel)

theorem ptx_retire_unlock_before_enter_ctx :
    Requires «cupti_ptx_graph_retire_stamp_modules» 23 "rupti_cupti::dyn_graph::enter_ctx_raw" "rupti_cupti::ptx_graph::unlock_stamp_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 31, 32] (by decide +kernel) (by decide +kernel)

theorem ptx_retire_enter_before_unload :
    Requires «cupti_ptx_graph_retire_stamp_modules» 25 "Indirect" "rupti_cupti::dyn_graph::enter_ctx_raw" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 30, 31, 32] (by decide +kernel) (by decide +kernel)

theorem ptx_retire_unload_before_leave_ctx :
    Requires «cupti_ptx_graph_retire_stamp_modules» 26 "rupti_cupti::dyn_graph::leave_ctx_raw" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 31, 32] (by decide +kernel) (by decide +kernel)

theorem ptx_ctx_gone_lock_before_unlock_scan :
    Requires «cupti_ptx_graph_context_gone_stamps» 19 "rupti_cupti::ptx_graph::unlock_stamp_modules" "rupti_cupti::ptx_graph::lock_stamp_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem ptx_ctx_gone_release_before_free_storage :
    Requires «cupti_ptx_graph_context_gone_stamps» 60 "rupti_cupti::graphs::graph_free_storage" "rupti_cupti::ptx_graph::release_stamps" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem ptx_ctx_gone_unlock_mods_before_unlock_slot :
    Requires «cupti_ptx_graph_context_gone_stamps» 62 "rupti_cupti::graphs::graph_unlock_idx" "rupti_cupti::ptx_graph::unlock_stamp_modules" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem graphs_lock_busy_swap_before_yield :
    Requires «cupti_graphs_lock_graph_busy» 3 "rupti_cupti::ffi::yield_now" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1] (by decide +kernel) (by decide +kernel)

theorem graphs_event_enter_swap_before_yield :
    Requires «cupti_graphs_event_enter» 3 "rupti_cupti::ffi::yield_now" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1] (by decide +kernel) (by decide +kernel)

theorem graphs_lock_capture_swap_before_yield :
    Requires «cupti_graphs_lock_capture» 3 "rupti_cupti::ffi::yield_now" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1] (by decide +kernel) (by decide +kernel)

theorem graphs_slot_index_null_before_rem :
    Requires «cupti_graphs_slot_index» 7 "core::num::checked_rem" "core::ptr::const_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_slot_index_rem_before_div :
    Requires «cupti_graphs_slot_index» 11 "core::num::checked_div" "core::num::checked_rem" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 19, 20, 22] (by decide +kernel) (by decide +kernel)

theorem graphs_slot_index_div_before_then_some :
    Requires «cupti_graphs_slot_index» 14 "core::bool::then_some" "core::num::checked_div" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 22] (by decide +kernel) (by decide +kernel)

theorem graphs_lock_null_before_live_load :
    Requires «cupti_graphs_graph_lock» 3 "core::sync::atomic::load" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_lock_swap_before_cell_get :
    Requires «cupti_graphs_graph_lock» 27 "core::cell::get" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 33, 34, 35, 36, 37, 38, 39, 40, 41] (by decide +kernel) (by decide +kernel)

theorem graphs_lock_swap_before_unlock_miss :
    Requires «cupti_graphs_graph_lock» 31 "core::sync::atomic::store" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 33, 34, 35, 36, 37, 38, 39, 40, 41] (by decide +kernel) (by decide +kernel)

theorem graphs_free_storage_null_before_bytes :
    Requires «cupti_graphs_graph_free_storage» 9 "rupti::graph::graph_storage_bytes" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 20] (by decide +kernel) (by decide +kernel)

theorem graphs_free_storage_bytes_before_munmap :
    Requires «cupti_graphs_graph_free_storage» 12 "rupti_cupti::ffi::munmap_anon" "rupti::graph::graph_storage_bytes" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20] (by decide +kernel) (by decide +kernel)

theorem graphs_storage_bytes_before_mmap :
    Requires «cupti_graphs_graph_storage» 3 "rupti_cupti::ffi::mmap_anon" "rupti::graph::graph_storage_bytes" :=
  requires_of_cut _ _ _ _ [0, 1, 14] (by decide +kernel) (by decide +kernel)

theorem graphs_storage_null_before_originals_add :
    Requires «cupti_graphs_graph_storage» 8 "core::ptr::mut_ptr::add" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 12, 13, 14] (by decide +kernel) (by decide +kernel)

theorem graphs_nodes_raw_load_before_call :
    Requires «cupti_graphs_nodes_raw» 3 "Indirect" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_node_type_raw_load_before_call :
    Requires «cupti_graphs_node_type_raw» 2 "Indirect" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_edges_raw_load_before_call :
    Requires «cupti_graphs_edges_raw» 4 "Indirect" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_link_nodes_raw_load_before_call :
    Requires «cupti_graphs_link_nodes_raw» 4 "Indirect" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_child_load_before_call :
    Requires «cupti_graphs_graph_child» 3 "Indirect" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_make_event_null_before_call :
    Requires «cupti_graphs_make_event_cb» 3 "rupti_cupti::timing::make_event" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_elapsed_null_before_call :
    Requires «cupti_graphs_elapsed_cb» 3 "rupti_cupti::timing::elapsed" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_params_cb_load_before_call :
    Requires «cupti_graphs_params_cb» 17 "Indirect" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_params_cb_call_before_kname :
    Requires «cupti_graphs_params_cb» 41 "rupti_cupti::ffi::dyn_kernel_name" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 51, 52, 53, 54, 55, 56, 57] (by decide +kernel) (by decide +kernel)

theorem graphs_add_event_cb_load_before_call :
    Requires «cupti_graphs_add_event_cb» 4 "Indirect" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_remove_node_cb_load_before_call :
    Requires «cupti_graphs_remove_node_cb» 11 "Indirect" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16] (by decide +kernel) (by decide +kernel)

theorem graphs_prepare_clone_load_before_nodes :
    Requires «cupti_graphs_prepare_clone» 15 "rupti_cupti::graphs::nodes_raw" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_prepare_clone_nodes_before_clone :
    Requires «cupti_graphs_prepare_clone» 39 "Indirect" "rupti_cupti::graphs::nodes_raw" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 59, 63, 64, 65, 66, 67, 68, 69] (by decide +kernel) (by decide +kernel)

theorem graphs_prepare_banks_val_before_copy_core :
    Requires «cupti_graphs_prepare_banks» 47 "rupti_cupti::graphs::copy_graph_core" "rupti_cupti::graphs::graph_banks_val" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] (by decide +kernel) (by decide +kernel)

theorem graphs_prepare_banks_copy_before_replace :
    Requires «cupti_graphs_prepare_banks» 58 "rupti_cupti::graphs::replacement_event" "rupti_cupti::graphs::copy_graph_core" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] (by decide +kernel) (by decide +kernel)

theorem graphs_prepare_banks_limit_before_rollback_drop :
    Requires «cupti_graphs_prepare_banks» 41 "rupti_cupti::timing::drop_event" "rupti_cupti::graphs::graph_banks_val" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] (by decide +kernel) (by decide +kernel)

theorem graphs_prepare_banks_get_mut_before_rollback_drop :
    Requires «cupti_graphs_prepare_banks» 41 "rupti_cupti::timing::drop_event" "core::slice::get_mut" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 30, 31, 32, 33, 34, 35, 36, 37, 38, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76] (by decide +kernel) (by decide +kernel)

theorem graphs_rotate_bank_mut_before_bank_next :
    Requires «cupti_graphs_rotate_bank» 5 "rupti::graph::bank_next" "rupti_cupti::graphs::bank_mut" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 45] (by decide +kernel) (by decide +kernel)

theorem graphs_rotate_bank_next_before_retarget :
    Requires «cupti_graphs_rotate_bank» 18 "Indirect" "rupti::graph::bank_next" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem graphs_capture_stream_bucket_before_lock :
    Requires «cupti_graphs_capture_stream_inner» 1 "rupti_cupti::graphs::lock_capture" "rupti::graph::capture_bucket_start" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_capture_stream_lock_before_cell :
    Requires «cupti_graphs_capture_stream_inner» 2 "core::cell::get" "rupti_cupti::graphs::lock_capture" :=
  requires_of_cut _ _ _ _ [0, 1, 34] (by decide +kernel) (by decide +kernel)

theorem graphs_capture_stream_cell_before_unlock :
    Requires «cupti_graphs_capture_stream_inner» 28 "rupti_cupti::graphs::unlock_capture" "core::cell::get" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 34] (by decide +kernel) (by decide +kernel)

theorem graphs_capture_forget_lock_before_cell :
    Requires «cupti_graphs_capture_forget» 1 "core::cell::get" "rupti_cupti::graphs::lock_capture" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_capture_forget_cell_before_unlock :
    Requires «cupti_graphs_capture_forget» 7 "rupti_cupti::graphs::unlock_capture" "core::cell::get" :=
  requires_of_cut _ _ _ _ [0, 1, 15] (by decide +kernel) (by decide +kernel)

theorem graphs_describe_nodes_raw_before_checked_mul :
    Requires «cupti_graphs_graph_describe_nodes» 12 "core::num::checked_mul" "rupti_cupti::graphs::nodes_raw" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 6, 85, 86, 87] (by decide +kernel) (by decide +kernel)

theorem graphs_describe_checked_mul_before_mmap :
    Requires «cupti_graphs_graph_describe_nodes» 14 "rupti_cupti::ffi::mmap_anon" "core::num::checked_mul" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 85, 86, 87] (by decide +kernel) (by decide +kernel)

theorem graphs_describe_mmap_before_order :
    Requires «cupti_graphs_graph_describe_nodes» 19 "rupti_cupti::graphs::graph_order_nodes" "rupti_cupti::ffi::mmap_anon" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 84, 85, 86, 87] (by decide +kernel) (by decide +kernel)

theorem graphs_describe_order_before_node_type :
    Requires «cupti_graphs_graph_describe_nodes» 26 "rupti_cupti::graphs::node_type_raw" "rupti_cupti::graphs::graph_order_nodes" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 84, 85, 86, 87] (by decide +kernel) (by decide +kernel)

theorem graphs_describe_type_before_kind :
    Requires «cupti_graphs_graph_describe_nodes» 40 "rupti::graph::graph_describe_kind" "rupti_cupti::graphs::node_type_raw" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] (by decide +kernel) (by decide +kernel)

theorem graphs_describe_kind_before_capture_lookup :
    Requires «cupti_graphs_graph_describe_nodes» 59 "rupti_cupti::graphs::capture_stream_lookup" "rupti::graph::graph_describe_kind" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 74, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] (by decide +kernel) (by decide +kernel)

theorem graphs_describe_order_before_munmap :
    Requires «cupti_graphs_graph_describe_nodes» 81 "rupti_cupti::ffi::munmap_anon" "rupti_cupti::graphs::graph_order_nodes" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 84, 85, 86, 87] (by decide +kernel) (by decide +kernel)

theorem graphs_metadata_budget_before_describe :
    Requires «cupti_graphs_graph_metadata» 10 "rupti_cupti::graphs::graph_describe_nodes" "rupti_cupti::graphs::graph_node_budget" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_update_child_null_before_slice :
    Requires «cupti_graphs_graph_update_child» 7 "core::slice::raw::from_raw_parts" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 24] (by decide +kernel) (by decide +kernel)

theorem graphs_update_child_slice_before_range :
    Requires «cupti_graphs_graph_update_child» 8 "rupti::graph::graph_child_range" "core::slice::raw::from_raw_parts" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 22, 23, 24] (by decide +kernel) (by decide +kernel)

theorem graphs_update_child_range_before_describe :
    Requires «cupti_graphs_graph_update_child» 13 "rupti_cupti::graphs::graph_describe_nodes" "rupti::graph::graph_child_range" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 22, 23, 24] (by decide +kernel) (by decide +kernel)

theorem graphs_drain_bank_pop_before_graph_work :
    Requires «cupti_graphs_drain_event_bank» 20 "rupti_cupti::graph_work_rs" "rupti::atomic::pop" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 32, 33, 34] (by decide +kernel) (by decide +kernel)

theorem graphs_drain_bank_work_before_emit :
    Requires «cupti_graphs_drain_event_bank» 22 "rupti_cupti::emit_work_rs" "rupti_cupti::graph_work_rs" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] (by decide +kernel) (by decide +kernel)

theorem graphs_drain_bank_pop_before_drops :
    Requires «cupti_graphs_drain_event_bank» 28 "rupti_cupti::ffi::dyn_count_drops" "rupti::atomic::pop" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 32, 33, 34] (by decide +kernel) (by decide +kernel)

theorem graphs_describe_nodes_before_format :
    Requires «cupti_graphs_describe_graph» 41 "rupti::graph::format_graph_label" "rupti_cupti::graphs::nodes_raw" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 54, 55, 57] (by decide +kernel) (by decide +kernel)

theorem graphs_budget_env_eq_before_getenv :
    Requires «cupti_graphs_graph_node_budget» 3 "rupti_cupti::ffi::getenv_raw" "rupti_cupti::ffi::env_eq" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_budget_null_before_parse_step :
    Requires «cupti_graphs_graph_node_budget» 11 "rupti::graph::parse_budget_step" "core::ptr::const_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 17, 18] (by decide +kernel) (by decide +kernel)

theorem graphs_fallback_valid_before_dyn_splice :
    Requires «cupti_graphs_instantiate_fallback» 11 "rupti_cupti::dyn_graph::dyn_splice_graph" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54] (by decide +kernel) (by decide +kernel)

theorem graphs_fallback_splice_before_build_inst :
    Requires «cupti_graphs_instantiate_fallback» 15 "rupti_cupti::graphs::call_build_inst" "rupti_cupti::dyn_graph::dyn_splice_graph" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54] (by decide +kernel) (by decide +kernel)

theorem graphs_fallback_build_inst_before_strip :
    Requires «cupti_graphs_instantiate_fallback» 16 "rupti_cupti::dyn_graph::dyn_strip_injected" "rupti_cupti::graphs::call_build_inst" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54] (by decide +kernel) (by decide +kernel)

theorem graphs_fallback_strip_before_release :
    Requires «cupti_graphs_instantiate_fallback» 23 "rupti_cupti::dyn_graph::dyn_release" "rupti_cupti::dyn_graph::dyn_strip_injected" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54] (by decide +kernel) (by decide +kernel)

theorem graphs_fallback_load_before_core_inst :
    Requires «cupti_graphs_instantiate_fallback» 48 "rupti_cupti::graph_ffi::core_instantiate" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_inst_swap_before_find_slot :
    Requires «cupti_graphs_instantiate_inner» 7 "rupti_cupti::graphs::find_free_graph_slot" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 5, 6, 81, 82] (by decide +kernel) (by decide +kernel)

theorem graphs_inst_find_before_reset :
    Requires «cupti_graphs_instantiate_inner» 9 "rupti_cupti::graphs::reset_header" "rupti_cupti::graphs::find_free_graph_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 81, 82] (by decide +kernel) (by decide +kernel)

theorem graphs_inst_reset_before_budget :
    Requires «cupti_graphs_instantiate_inner» 11 "rupti_cupti::graphs::graph_node_budget" "rupti_cupti::graphs::reset_header" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem graphs_inst_budget_before_try_stamps :
    Requires «cupti_graphs_instantiate_inner» 21 "rupti_cupti::ptx_graph::try_stamps" "rupti_cupti::graphs::graph_node_budget" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem graphs_inst_budget_before_prepare_banks :
    Requires «cupti_graphs_instantiate_inner» 41 "rupti_cupti::graphs::prepare_banks" "rupti_cupti::graphs::graph_node_budget" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem graphs_inst_errno_before_describe :
    Requires «cupti_graphs_instantiate_inner» 55 "rupti_cupti::graphs::describe_graph" "rupti_cupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem graphs_inst_errno_before_publish :
    Requires «cupti_graphs_instantiate_inner» 59 "rupti_cupti::graphs::graph_publish" "rupti_cupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem graphs_inst_publish_before_refresh :
    Requires «cupti_graphs_instantiate_inner» 63 "rupti_cupti::ffi::refresh" "rupti_cupti::graphs::graph_publish" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem graphs_inst_budget_before_release_stamps :
    Requires «cupti_graphs_instantiate_inner» 71 "rupti_cupti::ptx_graph::release_stamps" "rupti_cupti::graphs::graph_node_budget" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem graphs_inst_reset_before_unlock_main :
    Requires «cupti_graphs_instantiate_inner» 75 "rupti_cupti::graphs::unlock_graph_busy" "rupti_cupti::graphs::reset_header" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem graphs_inst_lost_before_unlock_full :
    Requires «cupti_graphs_instantiate_inner» 78 "rupti_cupti::graphs::unlock_graph_busy" "rupti_cupti::ffi::dyn_lost_graph" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 81, 82] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_bank_anchor_before_enter :
    Requires «cupti_graphs_replay_event_bank» 6 "rupti_cupti::graphs::event_enter" "rupti_cupti::timing::gpu_anchor" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 25, 26, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_bank_enter_before_launch :
    Requires «cupti_graphs_replay_event_bank» 10 "rupti_cupti::graph_ffi::core_launch" "rupti_cupti::graphs::event_enter" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 25, 26, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_bank_launch_before_drain :
    Requires «cupti_graphs_replay_event_bank» 15 "rupti_cupti::graphs::drain_event_bank" "rupti_cupti::graph_ffi::core_launch" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_bank_launch_before_leave :
    Requires «cupti_graphs_replay_event_bank» 21 "rupti_cupti::graphs::event_leave" "rupti_cupti::graph_ffi::core_launch" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 25, 26, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_bank_leave_before_unlock :
    Requires «cupti_graphs_replay_event_bank» 22 "rupti_cupti::graphs::graph_unlock_idx" "rupti_cupti::graphs::event_leave" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_whole_null_before_gpu_begin :
    Requires «cupti_graphs_replay_whole_fallback» 10 "rupti_cupti::timing::gpu_begin" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 19, 20] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_lock_before_launch_stamps :
    Requires «cupti_graphs_graph_replay» 10 "rupti_cupti::ptx_graph::launch_stamps" "rupti_cupti::graphs::graph_lock" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 56] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_stamps_before_unlock :
    Requires «cupti_graphs_graph_replay» 11 "rupti_cupti::graphs::graph_unlock_idx" "rupti_cupti::ptx_graph::launch_stamps" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_lock_before_dyn_begin :
    Requires «cupti_graphs_graph_replay» 33 "rupti_cupti::dyn_graph::dyn_begin_launch" "rupti_cupti::graphs::graph_lock" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 56] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_dyn_begin_before_real :
    Requires «cupti_graphs_graph_replay» 35 "Indirect" "rupti_cupti::dyn_graph::dyn_begin_launch" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_real_before_dyn_end :
    Requires «cupti_graphs_graph_replay» 37 "rupti_cupti::dyn_graph::dyn_end_launch" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_dyn_begin_before_unlock :
    Requires «cupti_graphs_graph_replay» 47 "rupti_cupti::graphs::graph_unlock_idx" "rupti_cupti::dyn_graph::dyn_begin_launch" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_route_before_rotate :
    Requires «cupti_graphs_graph_replay» 20 "rupti_cupti::graphs::rotate_bank" "rupti::graph::route" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 55, 56] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_rotate_before_event_bank :
    Requires «cupti_graphs_graph_replay» 22 "rupti_cupti::graphs::replay_event_bank" "rupti_cupti::graphs::rotate_bank" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) (by decide +kernel)

theorem graphs_replay_unlock_before_whole_fallback :
    Requires «cupti_graphs_graph_replay» 30 "rupti_cupti::graphs::replay_whole_fallback" "rupti_cupti::graphs::graph_unlock_idx" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) (by decide +kernel)

theorem graphs_destroy_event_enter_before_destroy :
    Requires «cupti_graphs_destroy_slot_event_graph» 9 "rupti_cupti::graph_ffi::core_destroy" "rupti_cupti::graphs::event_enter" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_destroy_event_destroy_before_drain :
    Requires «cupti_graphs_destroy_slot_event_graph» 11 "rupti_cupti::graphs::drain_event_bank" "rupti_cupti::graph_ffi::core_destroy" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem graphs_destroy_event_drain_before_release :
    Requires «cupti_graphs_destroy_slot_event_graph» 32 "rupti_cupti::graph_ffi::core_release" "rupti_cupti::graphs::drain_event_bank" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem graphs_destroy_event_drain_before_leave :
    Requires «cupti_graphs_destroy_slot_event_graph» 37 "rupti_cupti::graphs::event_leave" "rupti_cupti::graphs::drain_event_bank" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem graphs_destroy_notice_before_registered :
    Requires «cupti_graphs_graph_destroy_exec» 3 "rupti_cupti::graphs::graph_registered" "rupti_cupti::activities::exec_destroy_notice" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_destroy_registered_before_lock_busy :
    Requires «cupti_graphs_graph_destroy_exec» 5 "rupti_cupti::graphs::lock_graph_busy" "rupti_cupti::graphs::graph_registered" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 87, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem graphs_destroy_swap_before_cell_get :
    Requires «cupti_graphs_graph_destroy_exec» 34 "core::cell::get" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 31, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem graphs_destroy_drain_stamps_before_release :
    Requires «cupti_graphs_graph_destroy_exec» 42 "rupti_cupti::ptx_graph::release_stamps" "rupti_cupti::ptx_graph::drain_stamps" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem graphs_destroy_dyn_drain_before_release :
    Requires «cupti_graphs_graph_destroy_exec» 60 "rupti_cupti::dyn_graph::dyn_release" "rupti_cupti::dyn_graph::dyn_drain" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem graphs_destroy_free_before_shrink_high :
    Requires «cupti_graphs_graph_destroy_exec» 69 "rupti_cupti::graphs::shrink_graph_high" "rupti_cupti::graphs::graph_free_storage" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem graphs_destroy_refresh_before_unlock_slot :
    Requires «cupti_graphs_graph_destroy_exec» 73 "rupti_cupti::graphs::graph_unlock_idx" "rupti_cupti::graphs::refresh_live_graphs" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem graphs_destroy_unlock_slot_before_unlock_busy :
    Requires «cupti_graphs_graph_destroy_exec» 74 "rupti_cupti::graphs::unlock_graph_busy" "rupti_cupti::graphs::graph_unlock_idx" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem graphs_poll_swap_before_cell_get :
    Requires «cupti_graphs_poll_graphs» 30 "core::cell::get" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 78, 79, 80, 81] (by decide +kernel) (by decide +kernel)

theorem graphs_poll_swap_before_poll_stamps :
    Requires «cupti_graphs_poll_graphs» 32 "rupti_cupti::ptx_graph::poll_stamps" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 78, 79, 80, 81] (by decide +kernel) (by decide +kernel)

theorem graphs_poll_swap_before_dyn_poll :
    Requires «cupti_graphs_poll_graphs» 64 "rupti_cupti::dyn_graph::dyn_poll" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 78, 79, 80, 81] (by decide +kernel) (by decide +kernel)

theorem graphs_poll_event_enter_before_core_poll :
    Requires «cupti_graphs_poll_graphs» 49 "rupti_cupti::graph_ffi::core_poll" "rupti_cupti::graphs::event_enter" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] (by decide +kernel) (by decide +kernel)

theorem graphs_poll_event_enter_before_leave :
    Requires «cupti_graphs_poll_graphs» 42 "rupti_cupti::graphs::event_leave" "rupti_cupti::graphs::event_enter" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] (by decide +kernel) (by decide +kernel)

theorem graphs_poll_swap_before_unlock_busy :
    Requires «cupti_graphs_poll_graphs» 75 "rupti_cupti::graphs::unlock_graph_busy" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 78, 79, 80, 81] (by decide +kernel) (by decide +kernel)

theorem graphs_retire_ptx_before_dyn :
    Requires «cupti_graphs_retire_modules» 1 "rupti_cupti::dyn_graph::dyn_retire_modules" "rupti_cupti::ptx_graph::retire_stamp_modules" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_ctx_gone_budget_before_swap :
    Requires «cupti_graphs_context_gone» 3 "core::sync::atomic::swap" "rupti_cupti::graphs::graph_budget_val" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_ctx_gone_swap_before_stamps :
    Requires «cupti_graphs_context_gone» 8 "rupti_cupti::ptx_graph::context_gone_stamps" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 6, 13, 14] (by decide +kernel) (by decide +kernel)

theorem graphs_ctx_gone_stamps_before_shrink :
    Requires «cupti_graphs_context_gone» 9 "rupti_cupti::graphs::shrink_graph_high" "rupti_cupti::ptx_graph::context_gone_stamps" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14] (by decide +kernel) (by decide +kernel)

theorem graphs_ctx_gone_shrink_before_refresh :
    Requires «cupti_graphs_context_gone» 10 "rupti_cupti::graphs::refresh_live_graphs" "rupti_cupti::graphs::shrink_graph_high" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14] (by decide +kernel) (by decide +kernel)

theorem graphs_ctx_gone_refresh_before_unlock :
    Requires «cupti_graphs_context_gone» 11 "rupti_cupti::graphs::unlock_graph_busy" "rupti_cupti::graphs::refresh_live_graphs" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_inst_begin_swap_before_find :
    Requires «cupti_graphs_etbl_graph_inst_begin» 21 "rupti_cupti::graphs::find_free_graph_slot" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 46, 47, 48] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_inst_begin_reset_before_in_alloc :
    Requires «cupti_graphs_etbl_graph_inst_begin» 27 "rupti_cupti::ffi::etbl_set_in_alloc" "rupti_cupti::graphs::reset_header" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 44, 45, 46, 47, 48] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_inst_begin_in_alloc_before_meta :
    Requires «cupti_graphs_etbl_graph_inst_begin» 29 "rupti_cupti::graphs::graph_metadata" "rupti_cupti::ffi::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 44, 45, 46, 47, 48] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_inst_begin_in_alloc_before_splice :
    Requires «cupti_graphs_etbl_graph_inst_begin» 31 "rupti_cupti::dyn_graph::dyn_splice_graph" "rupti_cupti::ffi::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 44, 45, 46, 47, 48] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_inst_end_slot_before_in_alloc :
    Requires «cupti_graphs_etbl_graph_inst_end» 2 "rupti_cupti::ffi::etbl_set_in_alloc" "rupti_cupti::graphs::slot_index" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_inst_end_in_alloc_before_strip :
    Requires «cupti_graphs_etbl_graph_inst_end» 6 "rupti_cupti::dyn_graph::dyn_strip_injected" "rupti_cupti::ffi::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_inst_end_in_alloc_before_publish :
    Requires «cupti_graphs_etbl_graph_inst_end» 15 "rupti_cupti::graphs::graph_publish" "rupti_cupti::ffi::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_inst_end_release_before_free :
    Requires «cupti_graphs_etbl_graph_inst_end» 20 "rupti_cupti::graphs::graph_free_storage" "rupti_cupti::dyn_graph::dyn_release" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_inst_end_restore_before_unlock :
    Requires «cupti_graphs_etbl_graph_inst_end» 23 "rupti_cupti::graphs::unlock_graph_busy" "rupti_cupti::ffi::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_launch_dyn_slot_before_begin :
    Requires «cupti_graphs_etbl_graph_launch_begin_dyn» 7 "rupti_cupti::dyn_graph::dyn_begin_launch" "rupti_cupti::graphs::slot_index" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_launch_end_slot_before_dyn_end :
    Requires «cupti_graphs_etbl_graph_launch_end» 6 "rupti_cupti::dyn_graph::dyn_end_launch" "rupti_cupti::graphs::slot_index" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_launch_end_dyn_end_before_lost :
    Requires «cupti_graphs_etbl_graph_launch_end» 12 "rupti_cupti::ffi::lost_etbl" "rupti_cupti::dyn_graph::dyn_end_launch" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 15, 16, 17, 18, 19, 20] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_launch_end_slot_before_unlock :
    Requires «cupti_graphs_etbl_graph_launch_end» 16 "rupti_cupti::graphs::graph_unlock_idx" "rupti_cupti::graphs::slot_index" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_unlock_slot_before_idx :
    Requires «cupti_graphs_etbl_graph_unlock» 2 "rupti_cupti::graphs::graph_unlock_idx" "rupti_cupti::graphs::slot_index" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_destroy_reg_before_lock_busy :
    Requires «cupti_graphs_etbl_graph_destroy_exec» 7 "rupti_cupti::graphs::lock_graph_busy" "rupti_cupti::graphs::graph_registered" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_destroy_busy_before_lock :
    Requires «cupti_graphs_etbl_graph_destroy_exec» 8 "rupti_cupti::graphs::graph_lock" "rupti_cupti::graphs::lock_graph_busy" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_destroy_release_before_free :
    Requires «cupti_graphs_etbl_graph_destroy_exec» 13 "rupti_cupti::graphs::graph_free_storage" "rupti_cupti::dyn_graph::dyn_release" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_destroy_free_before_unlock_slot :
    Requires «cupti_graphs_etbl_graph_destroy_exec» 14 "rupti_cupti::graphs::graph_unlock_idx" "rupti_cupti::graphs::graph_free_storage" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_destroy_lock_before_unlock_busy :
    Requires «cupti_graphs_etbl_graph_destroy_exec» 20 "rupti_cupti::graphs::unlock_graph_busy" "rupti_cupti::graphs::graph_lock" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_attr_slot_before_match :
    Requires «cupti_graphs_etbl_graph_attribute_node» 8 "rupti_cupti::graphs::match_hardware_node" "rupti_cupti::graphs::slot_index" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_qmd_match_null_before_slot :
    Requires «cupti_graphs_etbl_graph_qmd_match» 7 "rupti_cupti::graphs::slot_index" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_qmd_match_slot_before_hw_match :
    Requires «cupti_graphs_etbl_graph_qmd_match» 28 "rupti_cupti::graphs::match_hardware_node" "rupti_cupti::graphs::slot_index" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 44, 45] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_upd_begin_null_before_lock_busy :
    Requires «cupti_graphs_etbl_graph_update_begin» 10 "rupti_cupti::graphs::lock_graph_busy" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_upd_begin_lock_busy_before_lock :
    Requires «cupti_graphs_etbl_graph_update_begin» 11 "rupti_cupti::graphs::graph_lock" "rupti_cupti::graphs::lock_graph_busy" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 31, 32, 33, 34, 35] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_upd_begin_in_alloc_before_splice :
    Requires «cupti_graphs_etbl_graph_update_begin» 26 "rupti_cupti::dyn_graph::dyn_splice_graph" "rupti_cupti::ffi::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 29, 30, 31, 32, 33, 34, 35] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_upd_commit_slot_before_strip :
    Requires «cupti_graphs_etbl_graph_update_commit» 6 "rupti_cupti::dyn_graph::dyn_strip_injected" "rupti_cupti::graphs::slot_index" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_upd_commit_release_before_gen :
    Requires «cupti_graphs_etbl_graph_update_commit» 11 "rupti_cupti::qmd::qmd_bump_cache_gen" "rupti_cupti::dyn_graph::dyn_release" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 19, 20, 21] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_upd_commit_unlock_slot_before_busy :
    Requires «cupti_graphs_etbl_graph_update_commit» 17 "rupti_cupti::graphs::unlock_graph_busy" "rupti_cupti::graphs::graph_unlock_idx" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_upd_node_in_alloc_before_lock :
    Requires «cupti_graphs_etbl_graph_update_node» 7 "rupti_cupti::graphs::graph_lock" "rupti_cupti::ffi::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_upd_node_lock_before_meta :
    Requires «cupti_graphs_etbl_graph_update_node» 11 "rupti_cupti::graphs::graph_metadata" "rupti_cupti::graphs::graph_lock" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 51] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_upd_node_lock_before_dyn_upd :
    Requires «cupti_graphs_etbl_graph_update_node» 18 "rupti_cupti::dyn_graph::dyn_update_node" "rupti_cupti::graphs::graph_lock" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 51] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_upd_node_lock_before_hw_kp :
    Requires «cupti_graphs_etbl_graph_update_node» 29 "rupti_cupti::graphs::update_hw_kernel_node" "rupti_cupti::graphs::graph_lock" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 51] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_upd_node_lock_before_child :
    Requires «cupti_graphs_etbl_graph_update_node» 35 "rupti_cupti::graphs::graph_update_child" "rupti_cupti::graphs::graph_lock" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 51] (by decide +kernel) (by decide +kernel)

theorem graphs_etbl_upd_node_gen_before_unlock_slot :
    Requires «cupti_graphs_etbl_graph_update_node» 42 "rupti_cupti::graphs::graph_unlock_idx" "rupti_cupti::qmd::qmd_bump_cache_gen" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 51] (by decide +kernel) (by decide +kernel)

theorem graphs_upd_hw_kp_read_before_null :
    Requires «cupti_graphs_update_hw_kernel_node» 3 "core::ptr::mut_ptr::is_null" "core::ptr::read_unaligned" :=
  requires_of_cut _ _ _ _ [0, 1, 23] (by decide +kernel) (by decide +kernel)

theorem graphs_upd_hw_kp_null_before_add :
    Requires «cupti_graphs_update_hw_kernel_node» 15 "core::ptr::mut_ptr::add" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 23] (by decide +kernel) (by decide +kernel)

theorem etbl_lock_sync_swap_before_yield :
    Requires «cupti_etbl_lock_sync» 3 "rupti_cupti::ffi::yield_now" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1] (by decide +kernel) (by decide +kernel)

theorem etbl_test_bit_pos_before_load :
    Requires «cupti_etbl_test_bit» 6 "core::sync::atomic::load" "rupti::hw_stamp::etbl_bit_pos" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_set_bit_raw_pos_before_or :
    Requires «cupti_etbl_set_bit_raw» 7 "core::sync::atomic::fetch_or" "rupti::hw_stamp::etbl_bit_pos" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_set_bit_raw_pos_before_and :
    Requires «cupti_etbl_set_bit_raw» 9 "core::sync::atomic::fetch_and" "rupti::hw_stamp::etbl_bit_pos" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_set_bit_alias_raw_before_alias :
    Requires «cupti_etbl_set_bit_with_alias» 1 "rupti::hw_stamp::etbl_cbid_alias" "rupti_cupti::etbl::set_bit_raw" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_set_bit_alias_before_gen_bump :
    Requires «cupti_etbl_set_bit_with_alias» 5 "core::sync::atomic::fetch_add" "rupti::hw_stamp::etbl_cbid_alias" :=
  requires_of_cut _ _ _ _ [0, 1, 7] (by decide +kernel) (by decide +kernel)

theorem etbl_cached_name_bounds_before_load :
    Requires «cupti_etbl_etbl_cached_cb_name» 6 "core::sync::atomic::load" "core::ops::range::contains" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_remember_name_null_before_store :
    Requires «cupti_etbl_remember_cb_name» 15 "core::sync::atomic::store" "core::ptr::const_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 19, 20, 21, 22] (by decide +kernel) (by decide +kernel)

theorem etbl_calibrate_ring_at_before_table :
    Requires «cupti_etbl_calibrate_ring» 2 "rupti_cupti::etbl::table_fn" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_calibrate_table_before_timestamp :
    Requires «cupti_etbl_calibrate_ring» 4 "rupti_cupti::ffi::timestamp" "rupti_cupti::etbl::table_fn" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem etbl_calibrate_timestamp_before_ptimer :
    Requires «cupti_etbl_calibrate_ring» 5 "Indirect" "rupti_cupti::ffi::timestamp" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 42, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem etbl_calibrate_ptimer_before_clock_cal :
    Requires «cupti_etbl_calibrate_ring» 29 "rupti_cupti::timing::hw_clock_calibrate" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 42, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem etbl_calibrate_clock_cal_before_store_clk :
    Requires «cupti_etbl_calibrate_ring» 31 "rupti_cupti::ffi::dyn_clock_fn" "rupti_cupti::timing::hw_clock_calibrate" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 38, 39, 40, 41, 42, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem etbl_find_ring_null_before_tls :
    Requires «cupti_etbl_find_ring» 3 "rupti_cupti::etbl::tls_ptr" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_default_stream_null_before_find :
    Requires «cupti_etbl_etbl_is_default_stream» 6 "rupti_cupti::etbl::find_ring" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_default_stream_find_before_ring_at :
    Requires «cupti_etbl_etbl_is_default_stream» 7 "rupti_cupti::etbl::ring_at" "rupti_cupti::etbl::find_ring" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 12, 13] (by decide +kernel) (by decide +kernel)

theorem etbl_stream_prio_lookup_before_load :
    Requires «cupti_etbl_ensure_stream_prio» 10 "rupti_cupti::dyn_graph::load_fn" "rupti_cupti::ffi::lookup_stream_prio" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 9, 21] (by decide +kernel) (by decide +kernel)

theorem etbl_stream_prio_in_alloc_before_query :
    Requires «cupti_etbl_ensure_stream_prio» 13 "Indirect" "rupti_cupti::etbl::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 19, 20, 21, 22] (by decide +kernel) (by decide +kernel)

theorem etbl_stream_prio_query_before_restore :
    Requires «cupti_etbl_ensure_stream_prio» 17 "rupti_cupti::etbl::etbl_set_in_alloc" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22] (by decide +kernel) (by decide +kernel)

theorem etbl_stream_prio_lookup_before_remember :
    Requires «cupti_etbl_ensure_stream_prio» 19 "rupti_cupti::ffi::remember_stream_prio" "rupti_cupti::ffi::lookup_stream_prio" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 9, 21] (by decide +kernel) (by decide +kernel)

theorem etbl_resolve_stream_def_before_resolve :
    Requires «cupti_etbl_resolve_stream» 21 "rupti::activity::resolve_stream_id" "rupti_cupti::ffi::ctx_default_stream_id" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23] (by decide +kernel) (by decide +kernel)

theorem etbl_stream_cap_depth_before_tls :
    Requires «cupti_etbl_etbl_stream_capturing» 3 "rupti_cupti::etbl::tls_ptr" "rupti_cupti::ffi::capture_depth" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_acquire_ring_find_before_ring_at :
    Requires «cupti_etbl_acquire_ring» 1 "rupti_cupti::etbl::ring_at" "rupti_cupti::etbl::find_ring" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_acquire_ring_at_before_pin :
    Requires «cupti_etbl_acquire_ring» 3 "core::sync::atomic::fetch_add" "rupti_cupti::etbl::ring_at" :=
  requires_of_cut _ _ _ _ [0, 1, 17] (by decide +kernel) (by decide +kernel)

theorem etbl_acquire_pin_before_ctx_verify :
    Requires «cupti_etbl_acquire_ring» 4 "core::sync::atomic::load" "core::sync::atomic::fetch_add" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 14, 15, 16, 17] (by decide +kernel) (by decide +kernel)

theorem etbl_acquire_verify_before_unpin :
    Requires «cupti_etbl_acquire_ring» 6 "core::sync::atomic::fetch_sub" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 14, 15, 16, 17] (by decide +kernel) (by decide +kernel)

theorem etbl_abort_held_ring_at_before_storage :
    Requires «cupti_etbl_abort_held_ring» 3 "core::cell::get" "rupti_cupti::etbl::ring_at" :=
  requires_of_cut _ _ _ _ [0, 1, 17, 18] (by decide +kernel) (by decide +kernel)

theorem etbl_abort_held_ring_at_before_release :
    Requires «cupti_etbl_abort_held_ring» 12 "rupti_cupti::etbl::release_ring" "rupti_cupti::etbl::ring_at" :=
  requires_of_cut _ _ _ _ [0, 1, 17, 18] (by decide +kernel) (by decide +kernel)

theorem etbl_init_ring_bounds_before_load_fn :
    Requires «cupti_etbl_init_claimed_ring» 2 "rupti_cupti::dyn_graph::load_fn" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_init_ring_load_before_alloc :
    Requires «cupti_etbl_init_claimed_ring» 9 "Indirect" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 87, 88, 89] (by decide +kernel) (by decide +kernel)

theorem etbl_init_ring_alloc_before_zero :
    Requires «cupti_etbl_init_claimed_ring» 36 "core::ptr::write_bytes" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 84, 85, 86, 87, 88, 89] (by decide +kernel) (by decide +kernel)

theorem etbl_init_ring_zero_before_mmap :
    Requires «cupti_etbl_init_claimed_ring» 38 "rupti_cupti::ffi::mmap_anon" "core::ptr::write_bytes" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 83, 84, 85, 86, 87, 88, 89] (by decide +kernel) (by decide +kernel)

theorem etbl_init_ring_mmap_before_calibrate :
    Requires «cupti_etbl_init_claimed_ring» 48 "rupti_cupti::etbl::calibrate_ring" "rupti_cupti::ffi::mmap_anon" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 83, 84, 85, 86, 87, 88, 89] (by decide +kernel) (by decide +kernel)

theorem etbl_init_ring_cal_before_remember_ctx :
    Requires «cupti_etbl_init_claimed_ring» 50 "rupti_cupti::ffi::remember_context" "rupti_cupti::etbl::calibrate_ring" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] (by decide +kernel) (by decide +kernel)

theorem etbl_init_ring_remember_before_qmd_init :
    Requires «cupti_etbl_init_claimed_ring» 57 "rupti_cupti::qmd::qmd_init_ring" "rupti_cupti::ffi::remember_context" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] (by decide +kernel) (by decide +kernel)

theorem etbl_init_ring_qmd_init_before_tls :
    Requires «cupti_etbl_init_claimed_ring» 62 "rupti_cupti::etbl::tls_ptr" "rupti_cupti::qmd::qmd_init_ring" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] (by decide +kernel) (by decide +kernel)

theorem etbl_ensure_ring_fork_before_errno :
    Requires «cupti_etbl_ensure_ring_stream» 26 "rupti_cupti::common::new" "rupti_cupti::ffi::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 25, 46, 47, 54] (by decide +kernel) (by decide +kernel)

theorem etbl_ensure_ring_cap_before_errno :
    Requires «cupti_etbl_ensure_ring_stream» 26 "rupti_cupti::common::new" "rupti_cupti::etbl::etbl_stream_capturing" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 46, 47, 54] (by decide +kernel) (by decide +kernel)

theorem etbl_ensure_ring_cas_before_init :
    Requires «cupti_etbl_ensure_ring_stream» 42 "rupti_cupti::etbl::init_claimed_ring" "core::sync::atomic::compare_exchange" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54] (by decide +kernel) (by decide +kernel)

theorem etbl_drain_lock_swap_before_yield :
    Requires «cupti_etbl_acquire_drain_lock» 4 "rupti_cupti::ffi::yield_now" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 7] (by decide +kernel) (by decide +kernel)

theorem etbl_drain_slot_state_before_qmd_emit :
    Requires «cupti_etbl_drain_one_slot» 26 "rupti_cupti::timing::hw_emit_qmd_pair" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 53] (by decide +kernel) (by decide +kernel)

theorem etbl_drain_slot_state_before_hw_emit :
    Requires «cupti_etbl_drain_one_slot» 45 "rupti_cupti::timing::hw_emit_pair" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 53] (by decide +kernel) (by decide +kernel)

theorem etbl_drain_slot_state_before_abort_zero :
    Requires «cupti_etbl_drain_one_slot» 11 "rupti_cupti::etbl::zero_host_slot" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 53] (by decide +kernel) (by decide +kernel)

theorem etbl_drain_inner_null_before_lock :
    Requires «cupti_etbl_drain_ring_inner» 18 "rupti_cupti::etbl::acquire_drain_lock" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem etbl_drain_inner_lock_before_scan :
    Requires «cupti_etbl_drain_ring_inner» 22 "rupti::hw_stamp::scan_limit" "rupti_cupti::etbl::acquire_drain_lock" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 67, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem etbl_drain_inner_scan_before_slot :
    Requires «cupti_etbl_drain_ring_inner» 35 "rupti_cupti::etbl::drain_one_slot" "rupti::hw_stamp::scan_limit" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 66, 67, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem etbl_drain_inner_slot_before_next_state :
    Requires «cupti_etbl_drain_ring_inner» 57 "rupti::hw_stamp::etbl_ring_next_state" "rupti_cupti::etbl::drain_one_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 65, 66, 67, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem etbl_drain_ring_pin_before_inner :
    Requires «cupti_etbl_drain_ring» 5 "rupti_cupti::etbl::drain_ring_inner" "core::sync::atomic::fetch_add" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 10, 11, 12] (by decide +kernel) (by decide +kernel)

theorem etbl_drain_ring_ctx_before_inner :
    Requires «cupti_etbl_drain_ring» 5 "rupti_cupti::etbl::drain_ring_inner" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 10, 11, 12] (by decide +kernel) (by decide +kernel)

theorem etbl_drain_ring_pin_before_unpin :
    Requires «cupti_etbl_drain_ring» 8 "core::sync::atomic::fetch_sub" "core::sync::atomic::fetch_add" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 10, 11, 12] (by decide +kernel) (by decide +kernel)

theorem etbl_drain_active_before_ring :
    Requires «cupti_etbl_etbl_drain» 13 "rupti_cupti::etbl::drain_ring" "rupti_cupti::etbl::etbl_active" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_recal_active_before_in_alloc :
    Requires «cupti_etbl_etbl_recalibrate_all» 4 "rupti_cupti::etbl::etbl_set_in_alloc" "rupti_cupti::etbl::etbl_active" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_recal_in_alloc_before_calibrate :
    Requires «cupti_etbl_etbl_recalibrate_all» 16 "rupti_cupti::etbl::calibrate_ring" "rupti_cupti::etbl::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem etbl_reclaim_cas_before_qmd_teardown :
    Requires «cupti_etbl_reclaim_deferred» 23 "rupti_cupti::qmd::qmd_teardown_ring" "core::sync::atomic::compare_exchange" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 22, 46, 47] (by decide +kernel) (by decide +kernel)

theorem etbl_reclaim_teardown_before_munmap :
    Requires «cupti_etbl_reclaim_deferred» 35 "rupti_cupti::ffi::munmap_anon" "rupti_cupti::qmd::qmd_teardown_ring" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 46, 47] (by decide +kernel) (by decide +kernel)

theorem etbl_reclaim_teardown_before_clear_tls :
    Requires «cupti_etbl_reclaim_deferred» 44 "rupti_cupti::etbl::clear_tls_ring_cache" "rupti_cupti::qmd::qmd_teardown_ring" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 46, 47] (by decide +kernel) (by decide +kernel)

theorem etbl_wait_quiescent_load_before_action :
    Requires «cupti_etbl_wait_ring_quiescent» 10 "rupti::hw_stamp::retire_wait_action" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1] (by decide +kernel) (by decide +kernel)

theorem etbl_wait_quiescent_action_before_yield :
    Requires «cupti_etbl_wait_ring_quiescent» 16 "rupti_cupti::ffi::yield_now" "rupti::hw_stamp::retire_wait_action" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 18] (by decide +kernel) (by decide +kernel)

theorem etbl_retire_one_wait_before_drain :
    Requires «cupti_etbl_retire_one_ring» 5 "rupti_cupti::etbl::drain_ring_inner" "rupti_cupti::etbl::wait_ring_quiescent" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_retire_one_drain_before_teardown :
    Requires «cupti_etbl_retire_one_ring» 6 "rupti_cupti::qmd::qmd_teardown_ring" "rupti_cupti::etbl::drain_ring_inner" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 48, 49] (by decide +kernel) (by decide +kernel)

theorem etbl_retire_one_teardown_before_in_alloc :
    Requires «cupti_etbl_retire_one_ring» 13 "rupti_cupti::etbl::etbl_set_in_alloc" "rupti_cupti::qmd::qmd_teardown_ring" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 48, 49] (by decide +kernel) (by decide +kernel)

theorem etbl_retire_one_in_alloc_before_munmap :
    Requires «cupti_etbl_retire_one_ring» 36 "rupti_cupti::ffi::munmap_anon" "rupti_cupti::etbl::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 48, 49] (by decide +kernel) (by decide +kernel)

theorem etbl_retire_ctx_active_before_reclaim :
    Requires «cupti_etbl_etbl_retire_ctx» 4 "rupti_cupti::etbl::reclaim_deferred" "rupti_cupti::etbl::etbl_active" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_retire_ctx_cas_before_retire_one :
    Requires «cupti_etbl_etbl_retire_ctx» 37 "rupti_cupti::etbl::retire_one_ring" "core::sync::atomic::compare_exchange" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 39, 40, 41, 42, 43, 44, 45] (by decide +kernel) (by decide +kernel)

theorem etbl_reserve_slot_head_load_before_cache_store :
    Requires «cupti_etbl_reserve_slot_inner» 12 "core::sync::atomic::store" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_commit_slot_ring_before_storage :
    Requires «cupti_etbl_commit_slot» 4 "core::cell::get" "rupti_cupti::etbl::ring_at" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_graph_inst_budget_before_ensure :
    Requires «cupti_etbl_graph_begin_inst» 26 "rupti_cupti::etbl::ensure_ring" "rupti_cupti::graphs::graph_budget_val" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 37, 39, 40] (by decide +kernel) (by decide +kernel)

theorem etbl_graph_inst_ensure_before_begin :
    Requires «cupti_etbl_graph_begin_inst» 32 "rupti_cupti::graphs::etbl_graph_inst_begin" "rupti_cupti::etbl::ensure_ring" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 36, 37, 39, 40] (by decide +kernel) (by decide +kernel)

theorem etbl_graph_whole_cap_before_gpu_begin :
    Requires «cupti_etbl_graph_launch_whole» 18 "rupti_cupti::timing::gpu_begin" "rupti_cupti::ffi::dyn_capturing" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem etbl_graph_whole_in_alloc_before_begin :
    Requires «cupti_etbl_graph_launch_whole» 18 "rupti_cupti::timing::gpu_begin" "rupti_cupti::etbl::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem etbl_graph_qmd_ring_before_has_tramp :
    Requires «cupti_etbl_graph_launch_qmd» 7 "rupti_cupti::qmd::qmd_has_tramp" "rupti_cupti::etbl::ring_at" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 32] (by decide +kernel) (by decide +kernel)

theorem etbl_graph_begin_lock_before_whole :
    Requires «cupti_etbl_graph_begin_launch» 24 "rupti_cupti::etbl::graph_launch_whole" "rupti_cupti::graphs::etbl_graph_launch_lock" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 67, 68, 69, 70] (by decide +kernel) (by decide +kernel)

theorem etbl_graph_begin_lock_before_qmd :
    Requires «cupti_etbl_graph_begin_launch» 35 "rupti_cupti::etbl::graph_launch_qmd" "rupti_cupti::graphs::etbl_graph_launch_lock" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 67, 68, 69, 70] (by decide +kernel) (by decide +kernel)

theorem etbl_graph_begin_lock_before_dyn :
    Requires «cupti_etbl_graph_begin_launch» 43 "rupti_cupti::graphs::etbl_graph_launch_begin_dyn" "rupti_cupti::graphs::etbl_graph_launch_lock" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 67, 68, 69, 70] (by decide +kernel) (by decide +kernel)

theorem etbl_graph_end_in_alloc_before_gpu_end :
    Requires «cupti_etbl_graph_end_launch» 3 "rupti_cupti::timing::gpu_end_rs" "rupti_cupti::etbl::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14] (by decide +kernel) (by decide +kernel)

theorem etbl_update_end_null_before_update_node :
    Requires «cupti_etbl_update_end» 62 "rupti_cupti::graphs::etbl_graph_update_node" "core::ptr::const_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 19, 20, 21, 22, 23, 24, 25, 26, 33, 34, 64, 65, 66, 67, 68] (by decide +kernel) (by decide +kernel)

theorem etbl_api_stream_slot_before_ptsz :
    Requires «cupti_etbl_api_stream» 9 "rupti::hw_stamp::etbl_is_ptsz_api" "rupti::activity::etbl_stream_arg_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 37, 38] (by decide +kernel) (by decide +kernel)

theorem etbl_capture_leaf_stream_before_load :
    Requires «cupti_etbl_capture_leaf» 24 "rupti_cupti::dyn_graph::load_fn" "rupti_cupti::etbl::api_stream" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 49, 50] (by decide +kernel) (by decide +kernel)

theorem etbl_capture_leaf_in_alloc_before_call :
    Requires «cupti_etbl_capture_leaf» 29 "Indirect" "rupti_cupti::etbl::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 46, 47, 48, 49, 50] (by decide +kernel) (by decide +kernel)

theorem etbl_capture_leaf_call_before_capture :
    Requires «cupti_etbl_capture_leaf» 39 "rupti_cupti::graphs::capture_stream" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 46, 47, 48, 49, 50] (by decide +kernel) (by decide +kernel)

theorem etbl_check_cap_in_alloc_before_query :
    Requires «cupti_etbl_check_stream_capture_add» 1 "rupti_cupti::ffi::dyn_capturing" "rupti_cupti::etbl::etbl_set_in_alloc" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_check_cap_query_before_add :
    Requires «cupti_etbl_check_stream_capture_add» 4 "rupti_cupti::etbl::cap_stream_add" "rupti_cupti::ffi::dyn_capturing" :=
  requires_of_cut _ _ _ _ [0, 1, 8] (by decide +kernel) (by decide +kernel)

theorem etbl_drv_exit_cap_rm_before_del :
    Requires «cupti_etbl_driver_exit_capture» 27 "rupti_cupti::etbl::cap_stream_del" "rupti::activity::capture_should_remove_stream" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] (by decide +kernel) (by decide +kernel)

theorem etbl_drv_exit_cap_change_before_sync :
    Requires «cupti_etbl_driver_exit_capture» 14 "rupti_cupti::etbl::etbl_sync_domains" "rupti_cupti::ffi::capture_change" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] (by decide +kernel) (by decide +kernel)

theorem etbl_emit_sync_ptsz_before_resolve :
    Requires «cupti_etbl_emit_sync» 28 "rupti_cupti::etbl::resolve_stream" "rupti::hw_stamp::etbl_is_ptsz_api" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 66] (by decide +kernel) (by decide +kernel)

theorem etbl_emit_sync_ptsz_before_emit_work :
    Requires «cupti_etbl_emit_sync» 42 "rupti_cupti::emit_work_rs" "rupti::hw_stamp::etbl_is_ptsz_api" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 66] (by decide +kernel) (by decide +kernel)

theorem etbl_invoke_sub_enter_before_call :
    Requires «cupti_etbl_invoke_sub» 2 "rupti_cupti::ffi::invoke_subscriber" "rupti_cupti::ffi::callback_enter" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_invoke_sub_call_before_leave :
    Requires «cupti_etbl_invoke_sub» 3 "rupti_cupti::ffi::callback_leave" "rupti_cupti::ffi::invoke_subscriber" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 5, 6, 7] (by decide +kernel) (by decide +kernel)

theorem etbl_api_enter_name_before_frame :
    Requires «cupti_etbl_on_api_enter» 22 "rupti_cupti::etbl::record_api_frame" "rupti_cupti::etbl::remember_cb_name" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_api_enter_frame_before_drv_hooks :
    Requires «cupti_etbl_on_api_enter» 32 "rupti_cupti::etbl::driver_enter_hooks" "rupti_cupti::etbl::record_api_frame" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 44] (by decide +kernel) (by decide +kernel)

theorem etbl_api_enter_can_call_before_sub :
    Requires «cupti_etbl_on_api_enter» 40 "rupti_cupti::etbl::invoke_sub" "rupti_cupti::ffi::can_call" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 42, 43, 44] (by decide +kernel) (by decide +kernel)

theorem etbl_api_exit_can_call_before_sub :
    Requires «cupti_etbl_on_api_exit» 64 "rupti_cupti::etbl::invoke_sub" "rupti_cupti::ffi::can_call" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 66, 67, 68, 69, 70] (by decide +kernel) (by decide +kernel)

theorem etbl_finish_hw_ring_before_va :
    Requires «cupti_etbl_finish_hw_stamp» 4 "rupti::hw_stamp::slot_va" "rupti_cupti::etbl::ring_at" :=
  requires_of_cut _ _ _ _ [0, 1, 32, 33] (by decide +kernel) (by decide +kernel)

theorem etbl_finish_hw_va_before_valid_pb :
    Requires «cupti_etbl_finish_hw_stamp» 8 "rupti_cupti::etbl::valid_pb" "rupti::hw_stamp::slot_va" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem etbl_finish_hw_valid_pb_before_wfi :
    Requires «cupti_etbl_finish_hw_stamp» 12 "Indirect" "rupti_cupti::etbl::valid_pb" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem etbl_finish_hw_valid_pb_before_rel :
    Requires «cupti_etbl_finish_hw_stamp» 15 "Indirect" "rupti_cupti::etbl::valid_pb" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem etbl_finish_hw_va_before_release :
    Requires «cupti_etbl_finish_hw_stamp» 28 "rupti_cupti::etbl::release_ring" "rupti::hw_stamp::slot_va" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem etbl_prepare_hw_valid_before_acquire :
    Requires «cupti_etbl_prepare_hw_slot» 8 "rupti_cupti::etbl::acquire_ring" "rupti_cupti::etbl::valid_pb" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem etbl_prepare_hw_acquire_before_reserve :
    Requires «cupti_etbl_prepare_hw_slot» 12 "rupti_cupti::etbl::reserve_slot_inner" "rupti_cupti::etbl::acquire_ring" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem etbl_prepare_hw_reserve_before_release :
    Requires «cupti_etbl_prepare_hw_slot» 14 "rupti_cupti::etbl::release_ring" "rupti_cupti::etbl::reserve_slot_inner" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20, 21, 22, 23, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem etbl_commit_hw_stamp_before_va :
    Requires «cupti_etbl_commit_hw_begin» 6 "rupti::hw_stamp::slot_va" "rupti_cupti::ffi::stamp_metadata" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_commit_hw_va_before_rel :
    Requires «cupti_etbl_commit_hw_begin» 9 "Indirect" "rupti::hw_stamp::slot_va" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 21] (by decide +kernel) (by decide +kernel)

theorem etbl_commit_hw_va_before_abort_rel :
    Requires «cupti_etbl_commit_hw_begin» 17 "rupti_cupti::etbl::release_ring" "rupti::hw_stamp::slot_va" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 21] (by decide +kernel) (by decide +kernel)

theorem etbl_kbegin_abort_before_prepare :
    Requires «cupti_etbl_on_kernel_begin» 22 "rupti_cupti::etbl::prepare_hw_slot" "rupti_cupti::etbl::abort_held_ring" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_kbegin_prepare_before_commit :
    Requires «cupti_etbl_on_kernel_begin» 41 "rupti_cupti::etbl::commit_hw_begin" "rupti_cupti::etbl::prepare_hw_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem etbl_mcbegin_abort_before_prepare :
    Requires «cupti_etbl_on_memcpy_begin» 15 "rupti_cupti::etbl::prepare_hw_slot" "rupti_cupti::etbl::abort_held_ring" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_mcbegin_prepare_before_commit :
    Requires «cupti_etbl_on_memcpy_begin» 35 "rupti_cupti::etbl::commit_hw_begin" "rupti_cupti::etbl::prepare_hw_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 38, 39, 40] (by decide +kernel) (by decide +kernel)

theorem etbl_msbegin_abort_before_prepare :
    Requires «cupti_etbl_on_memset_begin» 15 "rupti_cupti::etbl::prepare_hw_slot" "rupti_cupti::etbl::abort_held_ring" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_msbegin_prepare_before_commit :
    Requires «cupti_etbl_on_memset_begin» 33 "rupti_cupti::etbl::commit_hw_begin" "rupti_cupti::etbl::prepare_hw_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 36, 37, 38] (by decide +kernel) (by decide +kernel)

theorem etbl_on_cb_fork_before_tls :
    Requires «cupti_etbl_etbl_on_callback» 8 "rupti_cupti::etbl::tls_ptr" "rupti_cupti::ffi::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_on_cb_exiting_before_tls :
    Requires «cupti_etbl_etbl_on_callback» 8 "rupti_cupti::etbl::tls_ptr" "rupti_cupti::ffi::users_exiting" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 7, 29, 30] (by decide +kernel) (by decide +kernel)

theorem etbl_on_cb_tid_before_on_api :
    Requires «cupti_etbl_etbl_on_callback» 17 "rupti_cupti::etbl::on_api" "rupti_cupti::ffi::ensure_tid_pid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 29, 30] (by decide +kernel) (by decide +kernel)

theorem etbl_on_cb_tid_before_hw_domain :
    Requires «cupti_etbl_etbl_on_callback» 23 "rupti_cupti::etbl::on_hw_domain" "rupti_cupti::ffi::ensure_tid_pid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 29, 30] (by decide +kernel) (by decide +kernel)

theorem etbl_on_cb_tid_before_aux_domain :
    Requires «cupti_etbl_etbl_on_callback» 25 "rupti_cupti::etbl::on_aux_domain" "rupti_cupti::ffi::ensure_tid_pid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 29, 30] (by decide +kernel) (by decide +kernel)

theorem etbl_fetch_core_tables_before_probe :
    Requires «cupti_etbl_fetch_core_tables» 9 "rupti_cupti::etbl::probe_ptimer" "rupti_cupti::etbl::fetch_table" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_init_qmd_tables_before_configure :
    Requires «cupti_etbl_init_qmd_tables» 33 "rupti_cupti::qmd::qmd_configure_tables" "rupti_cupti::etbl::fetch_table" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_ensure_init_cas_before_load_et :
    Requires «cupti_etbl_etbl_ensure_init» 29 "rupti_cupti::dyn_graph::load_fn" "core::sync::atomic::compare_exchange" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem etbl_ensure_init_load_before_fetch :
    Requires «cupti_etbl_etbl_ensure_init» 31 "rupti_cupti::etbl::fetch_core_tables" "rupti_cupti::dyn_graph::load_fn" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem etbl_ensure_init_fetch_before_sub :
    Requires «cupti_etbl_etbl_ensure_init» 39 "Indirect" "rupti_cupti::etbl::fetch_core_tables" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 86, 87, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem etbl_ensure_init_sub_before_lock_sync :
    Requires «cupti_etbl_etbl_ensure_init» 54 "rupti_cupti::etbl::lock_sync" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem etbl_ensure_init_lock_before_reset :
    Requires «cupti_etbl_etbl_ensure_init» 56 "rupti_cupti::etbl::reset" "rupti_cupti::etbl::lock_sync" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem etbl_ensure_init_reset_before_unlock :
    Requires «cupti_etbl_etbl_ensure_init» 57 "rupti_cupti::etbl::unlock_sync" "rupti_cupti::etbl::reset" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem etbl_ensure_init_unlock_before_budget :
    Requires «cupti_etbl_etbl_ensure_init» 59 "rupti_cupti::graphs::graph_node_budget" "rupti_cupti::etbl::unlock_sync" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem etbl_ensure_init_budget_before_set :
    Requires «cupti_etbl_etbl_ensure_init» 60 "rupti_cupti::graphs::graph_set_budget" "rupti_cupti::graphs::graph_node_budget" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem etbl_ensure_init_budget_before_qmd :
    Requires «cupti_etbl_etbl_ensure_init» 68 "rupti_cupti::etbl::init_qmd_tables" "rupti_cupti::graphs::graph_set_budget" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] (by decide +kernel) (by decide +kernel)

theorem etbl_sync_once_sigs_before_want_fixed :
    Requires «cupti_etbl_sync_domains_once» 25 "rupti::hw_stamp::etbl_want_fixed_mask" "rupti_cupti::etbl::compute_sigs" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 67, 68, 69] (by decide +kernel) (by decide +kernel)

theorem etbl_sync_once_fixed_before_want_api :
    Requires «cupti_etbl_sync_domains_once» 26 "rupti_cupti::etbl::build_want_api" "rupti::hw_stamp::etbl_want_fixed_mask" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 67, 68, 69] (by decide +kernel) (by decide +kernel)

theorem etbl_sync_once_want_api_before_diff :
    Requires «cupti_etbl_sync_domains_once» 35 "rupti_cupti::etbl::diff_api_domain" "rupti_cupti::etbl::build_want_api" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 67, 68, 69] (by decide +kernel) (by decide +kernel)

theorem etbl_sync_domains_sigs_before_lock :
    Requires «cupti_etbl_etbl_sync_domains» 16 "rupti_cupti::etbl::lock_sync" "rupti_cupti::etbl::compute_sigs" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 29, 30, 31, 32] (by decide +kernel) (by decide +kernel)

theorem etbl_sync_domains_lock_before_step :
    Requires «cupti_etbl_etbl_sync_domains» 23 "rupti_cupti::etbl::sync_domains_once" "rupti_cupti::etbl::lock_sync" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 29, 30, 31, 32] (by decide +kernel) (by decide +kernel)

theorem etbl_sync_domains_lock_before_unlock :
    Requires «cupti_etbl_etbl_sync_domains» 27 "rupti_cupti::etbl::unlock_sync" "rupti_cupti::etbl::lock_sync" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 29, 30, 31, 32] (by decide +kernel) (by decide +kernel)

theorem etbl_finalize_clear_before_active :
    Requires «cupti_etbl_etbl_finalize» 2 "rupti_cupti::etbl::etbl_active" "rupti_cupti::etbl::cap_stream_clear" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_finalize_active_before_lock_sync :
    Requires «cupti_etbl_etbl_finalize» 6 "rupti_cupti::etbl::lock_sync" "rupti_cupti::etbl::etbl_active" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 23] (by decide +kernel) (by decide +kernel)

theorem etbl_finalize_lock_before_en_all :
    Requires «cupti_etbl_etbl_finalize» 10 "Indirect" "rupti_cupti::etbl::lock_sync" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem etbl_finalize_lock_before_reset :
    Requires «cupti_etbl_etbl_finalize» 13 "rupti_cupti::etbl::reset" "rupti_cupti::etbl::lock_sync" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem etbl_finalize_reset_before_unlock :
    Requires «cupti_etbl_etbl_finalize» 16 "rupti_cupti::etbl::unlock_sync" "rupti_cupti::etbl::reset" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem etbl_finalize_unlock_before_drain :
    Requires «cupti_etbl_etbl_finalize» 17 "rupti_cupti::etbl::etbl_drain" "rupti_cupti::etbl::unlock_sync" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem etbl_finalize_drain_before_reclaim :
    Requires «cupti_etbl_etbl_finalize» 18 "rupti_cupti::etbl::reclaim_deferred" "rupti_cupti::etbl::etbl_drain" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem etbl_finalize_reclaim_before_detach :
    Requires «cupti_etbl_etbl_finalize» 19 "rupti_cupti::ffi::detach_driver" "rupti_cupti::etbl::reclaim_deferred" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem etbl_unsub_table_before_call :
    Requires «cupti_etbl_etbl_unsubscribe_driver» 3 "Indirect" "rupti_cupti::etbl::table_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem etbl_unsub_call_before_qmd_off :
    Requires «cupti_etbl_etbl_unsubscribe_driver» 6 "rupti_cupti::qmd::qmd_set_ready" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 10, 11, 12] (by decide +kernel) (by decide +kernel)



-- PR F2: CUPTI shim modules (state, buffers, registries, symbols, loader, dispatch, api)

theorem state_begin_inside_before_fork :
    Requires «cupti_state_begin» 2 "rupti_cupti::state::in_fork_child" "rupti_cupti::state::inside_or_resolve" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem state_begin_fork_before_claim :
    Requires «cupti_state_begin» 6 "rupti_cupti::state::claim_user" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 4, 11, 12] (by decide +kernel) (by decide +kernel)

theorem state_finish_gate_before_sub :
    Requires «cupti_state_finish» 1 "core::sync::atomic::fetch_sub" "rupti::ring::gate_operand" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem state_finish_sub_before_inside_clear :
    Requires «cupti_state_finish» 2 "rupti_cupti::state::inside_store" "core::sync::atomic::fetch_sub" :=
  requires_of_cut _ _ _ _ [0, 1, 4] (by decide +kernel) (by decide +kernel)

theorem state_claim_user_gate_before_cas :
    Requires «cupti_state_claim_user» 6 "core::sync::atomic::compare_exchange_weak" "rupti::ring::gate" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 12] (by decide +kernel) (by decide +kernel)

theorem state_can_call_loads_before_callback_open :
    Requires «cupti_state_can_call» 2 "rupti::ring::callback_open" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem state_on_fork_event_before_store :
    Requires «cupti_state_on_fork» 2 "core::sync::atomic::store" "rupti::ring::fork_event" :=
  requires_of_cut _ _ _ _ [0, 1, 4] (by decide +kernel) (by decide +kernel)

theorem state_cb_enter_sub_check_before_inc :
    Requires «cupti_state_callback_enter» 2 "core::sync::atomic::fetch_add" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem state_cb_enter_inc_before_rollback :
    Requires «cupti_state_callback_enter» 9 "core::sync::atomic::fetch_sub" "core::sync::atomic::fetch_add" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 11, 12, 13] (by decide +kernel) (by decide +kernel)

theorem state_dispatch_cb_can_call_before_indirect :
    Requires «cupti_state_dispatch_cb» 6 "Indirect" "rupti_cupti::state::can_call" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem state_invoke_sub_ptr_eq_before_indirect :
    Requires «cupti_state_invoke_subscriber» 8 "Indirect" "core::ptr::eq" :=
  requires_of_cut _ _ _ _ [0, 1, 14] (by decide +kernel) (by decide +kernel)

theorem state_timestamp_can_call_before_indirect :
    Requires «cupti_state_timestamp» 5 "Indirect" "rupti_cupti::state::can_call" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem state_measure_clock_can_call_before_first_read :
    Requires «cupti_state_measure_clock_rate» 3 "Indirect" "rupti_cupti::state::can_call" :=
  requires_of_cut _ _ _ _ [0, 1, 42] (by decide +kernel) (by decide +kernel)

theorem state_init_foreign_pid_before_atfork :
    Requires «cupti_state_rust_cupti_init» 3 "rupti_cupti::state::pthread_atfork" "rupti_cupti::state::foreign_pid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem state_init_foreign_pid_before_nvtx_env :
    Requires «cupti_state_rust_cupti_init» 27 "rupti_cupti::state::configure_nvtx_injection_env" "rupti_cupti::state::foreign_pid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem state_shutdown_gate_before_fetch_or :
    Requires «cupti_state_rust_cupti_shutdown» 1 "core::sync::atomic::fetch_or" "rupti::ring::gate_operand" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem state_shutdown_fetch_or_before_nvtx :
    Requires «cupti_state_rust_cupti_shutdown» 3 "rupti_cupti::nvtx::nvtx_shutdown" "core::sync::atomic::fetch_or" :=
  requires_of_cut _ _ _ _ [0, 1, 12] (by decide +kernel) (by decide +kernel)

theorem state_shutdown_fetch_or_before_fork_check :
    Requires «cupti_state_rust_cupti_shutdown» 6 "rupti_cupti::state::in_fork_child" "core::sync::atomic::fetch_or" :=
  requires_of_cut _ _ _ _ [0, 1, 12] (by decide +kernel) (by decide +kernel)

theorem state_shutdown_fork_check_before_profiler :
    Requires «cupti_state_rust_cupti_shutdown» 9 "rupti_cupti::profiler::profiler_shutdown" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 12] (by decide +kernel) (by decide +kernel)

theorem state_shutdown_parent_only :
    let f := cupti_state_rust_cupti_shutdown
    blockMatches f 6 "rupti_cupti::state::in_fork_child" [7, 12] ["_10 = rupti_cupti::state::in_fork_child()"] ∧
    blockMatches f 7 "Switch" [8, 9] ["if move _10"] ∧
    blockMatches f 9 "rupti_cupti::profiler::profiler_shutdown" [10, 12] ["profiler_shutdown()"] := by
  decide +kernel

theorem state_shutdown_child_skips_profiler {trace k}
    (path : Walk cupti_state_rust_cupti_shutdown (branchTarget cupti_state_rust_cupti_shutdown 7 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::profiler_shutdown" :=
  excludes_walk [8, 11] (by decide +kernel) path (by decide +kernel)

theorem state_tls_alloc_tls_core_before_setspecific :
    Requires «cupti_state_tls_page_alloc» 57 "rupti_cupti::ffi::tls_set_specific" "rupti_cupti::state::tls_core" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 62, 63, 64, 65, 66, 67] (by decide +kernel) (by decide +kernel)

theorem state_tls_alloc_null_check_before_mmap :
    Requires «cupti_state_tls_page_alloc» 39 "rupti_cupti::ffi::mmap_anon" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 62, 63, 64, 65, 66, 67] (by decide +kernel) (by decide +kernel)

theorem state_tls_dtor_null_check_before_zero :
    Requires «cupti_state_tls_page_dtor» 13 "core::ptr::write_bytes" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 26] (by decide +kernel) (by decide +kernel)

theorem state_tls_dtor_zero_before_clear_slot :
    Requires «cupti_state_tls_page_dtor» 16 "core::sync::atomic::store" "core::ptr::write_bytes" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 21, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem state_tls_dtor_null_check_before_munmap :
    Requires «cupti_state_tls_page_dtor» 22 "rupti_cupti::ffi::munmap_anon" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 26] (by decide +kernel) (by decide +kernel)

theorem state_flush_all_begin_before_etbl_drain :
    Requires «cupti_state_activity_flush_all_rs» 7 "rupti_cupti::etbl::etbl_drain" "rupti_cupti::state::begin" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem state_flush_all_begin_before_gpu_flush :
    Requires «cupti_state_activity_flush_all_rs» 8 "rupti_cupti::timing::gpu_flush" "rupti_cupti::state::begin" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem state_flush_all_gpu_flush_before_flush_buffers :
    Requires «cupti_state_activity_flush_all_rs» 14 "rupti_cupti::buffers::flush_buffers" "rupti_cupti::timing::gpu_flush" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 21, 22, 23, 24, 25] (by decide +kernel) (by decide +kernel)

theorem state_flush_all_flush_buffers_before_finish :
    Requires «cupti_state_activity_flush_all_rs» 15 "rupti_cupti::state::finish" "rupti_cupti::buffers::flush_buffers" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21, 22, 23, 24, 25] (by decide +kernel) (by decide +kernel)

theorem state_reg_cbs_inside_before_fork :
    Requires «cupti_state_rs_cupti_activity_reg_callbacks» 8 "rupti_cupti::state::in_fork_child" "rupti_cupti::state::inside_or_resolve" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 13, 14, 33, 34] (by decide +kernel) (by decide +kernel)

theorem state_reg_cbs_fork_before_flush :
    Requires «cupti_state_rs_cupti_activity_reg_callbacks» 24 "rupti_cupti::state::activity_flush_all_rs" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 33, 34] (by decide +kernel) (by decide +kernel)

theorem state_reg_ts_fn_ptr_before_begin :
    Requires «cupti_state_rs_cupti_activity_reg_timestamp_cb» 2 "rupti_cupti::state::begin" "rupti_cupti::fn_from_ptr" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem state_reg_ts_begin_before_etbl_drain :
    Requires «cupti_state_rs_cupti_activity_reg_timestamp_cb» 7 "rupti_cupti::etbl::etbl_drain" "rupti_cupti::state::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem state_reg_ts_etbl_drain_before_poll_graphs :
    Requires «cupti_state_rs_cupti_activity_reg_timestamp_cb» 8 "rupti_cupti::graphs::poll_graphs" "rupti_cupti::etbl::etbl_drain" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem state_reg_ts_poll_graphs_before_gpu_flush :
    Requires «cupti_state_rs_cupti_activity_reg_timestamp_cb» 9 "rupti_cupti::timing::gpu_flush" "rupti_cupti::graphs::poll_graphs" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem state_reg_ts_gpu_flush_before_measure_clock :
    Requires «cupti_state_rs_cupti_activity_reg_timestamp_cb» 10 "rupti_cupti::state::measure_clock_rate" "rupti_cupti::timing::gpu_flush" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem state_reg_ts_measure_before_ticks_store :
    Requires «cupti_state_rs_cupti_activity_reg_timestamp_cb» 12 "core::sync::atomic::store" "rupti_cupti::state::measure_clock_rate" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem state_reg_ts_begin_before_recalibrate :
    Requires «cupti_state_rs_cupti_activity_reg_timestamp_cb» 16 "rupti_cupti::etbl::etbl_recalibrate_all" "rupti_cupti::state::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem state_reg_ts_begin_before_finish :
    Requires «cupti_state_rs_cupti_activity_reg_timestamp_cb» 18 "rupti_cupti::state::finish" "rupti_cupti::state::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem state_push_ext_fork_before_exiting :
    Requires «cupti_state_rs_cupti_activity_push_ext_corr» 2 "rupti_cupti::state::users_exiting" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem state_push_ext_inside_before_stack :
    Requires «cupti_state_rs_cupti_activity_push_ext_corr» 9 "rupti_cupti::state::ext_stack" "rupti_cupti::state::inside_or_resolve" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 6, 7, 13, 14] (by decide +kernel) (by decide +kernel)

theorem state_push_ext_stack_before_push :
    Requires «cupti_state_rs_cupti_activity_push_ext_corr» 10 "rupti::correlation::push" "rupti_cupti::state::ext_stack" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14] (by decide +kernel) (by decide +kernel)

theorem state_pop_ext_inside_before_stack :
    Requires «cupti_state_rs_cupti_activity_pop_ext_corr» 13 "rupti_cupti::state::ext_stack" "rupti_cupti::state::inside_or_resolve" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem state_pop_ext_stack_before_pop :
    Requires «cupti_state_rs_cupti_activity_pop_ext_corr» 14 "rupti::correlation::pop" "rupti_cupti::state::ext_stack" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 23, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem buffers_deliver_can_call_before_indirect :
    Requires «cupti_buffers_deliver» 8 "Indirect" "rupti_cupti::state::can_call" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11, 12, 13] (by decide +kernel) (by decide +kernel)

theorem buffers_refill_deliver_before_can_call :
    Requires «cupti_buffers_refill_buffer» 5 "rupti_cupti::state::can_call" "rupti_cupti::buffers::deliver" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem buffers_refill_can_call_before_indirect :
    Requires «cupti_buffers_refill_buffer» 7 "Indirect" "rupti_cupti::state::can_call" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide +kernel) (by decide +kernel)

theorem buffers_append_to_null_before_fast_copy :
    Requires «cupti_buffers_append_to_buffer» 18 "core::ptr::copy_nonoverlapping" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21, 22, 23, 24, 25, 26, 27, 28, 37, 38, 39] (by decide +kernel) (by decide +kernel)

theorem buffers_append_to_reserve_before_loop_copy :
    Requires «cupti_buffers_append_to_buffer» 32 "core::ptr::copy_nonoverlapping" "rupti::activity::reserve" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 37, 38, 39] (by decide +kernel) (by decide +kernel)

theorem buffers_append_to_reserve_before_refill :
    Requires «cupti_buffers_append_to_buffer» 26 "rupti_cupti::buffers::refill_buffer" "rupti::activity::reserve" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 37, 38, 39] (by decide +kernel) (by decide +kernel)

theorem buffers_append_record_tid_before_probe_count :
    Requires «cupti_buffers_append_record_rs» 6 "rupti::activity::buffer_probe_count" "rupti_cupti::state::ensure_tid_pid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 63, 64, 65, 66] (by decide +kernel) (by decide +kernel)

theorem buffers_append_record_probe_count_before_slot :
    Requires «cupti_buffers_append_record_rs» 16 "rupti::activity::buffer_probe_slot" "rupti::activity::buffer_probe_count" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 63, 64, 65, 66] (by decide +kernel) (by decide +kernel)

theorem buffers_append_record_slot_before_acquire :
    Requires «cupti_buffers_append_record_rs» 19 "rupti_cupti::buffers::acquire_buffer_timed" "rupti::activity::buffer_probe_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 33, 34, 35, 36, 37, 38, 39, 40, 58, 59, 62, 63, 64, 65, 66] (by decide +kernel) (by decide +kernel)

theorem buffers_append_record_acquire_before_append :
    Requires «cupti_buffers_append_record_rs» 23 "rupti_cupti::buffers::append_to_buffer" "rupti_cupti::buffers::acquire_buffer_timed" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66] (by decide +kernel) (by decide +kernel)

theorem buffers_flush_tid_before_acquire :
    Requires «cupti_buffers_flush_buffers» 8 "rupti_cupti::buffers::acquire_buffer_timed" "rupti_cupti::state::ensure_tid_pid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem buffers_flush_acquire_before_deliver :
    Requires «cupti_buffers_flush_buffers» 15 "rupti_cupti::buffers::deliver" "rupti_cupti::buffers::acquire_buffer_timed" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 23, 24] (by decide +kernel) (by decide +kernel)

theorem buffers_flush_deliver_before_unlock_main :
    Requires «cupti_buffers_flush_buffers» 20 "core::sync::atomic::store" "rupti_cupti::buffers::deliver" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23, 24] (by decide +kernel) (by decide +kernel)

theorem buffers_dropped_valid_before_swap :
    Requires «cupti_buffers_rs_cupti_activity_get_num_dropped» 2 "core::sync::atomic::swap" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem buffers_debug_backend_enabled_before_write :
    Requires «cupti_buffers_debug_log_backend» 15 "rupti_cupti::state::write_stderr" "rupti_cupti::buffers::rupti_debug_enabled" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem buffers_debug_finalize_enabled_before_write :
    Requires «cupti_buffers_debug_log_finalize» 27 "rupti_cupti::state::write_stderr" "rupti_cupti::buffers::rupti_debug_enabled" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem registries_mapped_id_fork_before_hash :
    Requires «cupti_registries_mapped_id» 5 "rupti_cupti::registries::handle_hash" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 4, 56, 57] (by decide +kernel) (by decide +kernel)

theorem registries_mapped_id_hash_before_lock :
    Requires «cupti_registries_mapped_id» 10 "core::sync::atomic::swap" "rupti_cupti::registries::handle_hash" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 56, 57, 58] (by decide +kernel) (by decide +kernel)

theorem registries_mapped_id_lock_before_alloc :
    Requires «cupti_registries_mapped_id» 43 "rupti_cupti::registries::alloc_handle_id" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 55, 56, 57, 58] (by decide +kernel) (by decide +kernel)

theorem registries_ctx_dev_fork_before_hash :
    Requires «cupti_registries_context_device» 7 "rupti_cupti::registries::handle_hash" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 6, 60] (by decide +kernel) (by decide +kernel)

theorem registries_ctx_dev_hash_before_cas :
    Requires «cupti_registries_context_device» 49 "core::sync::atomic::compare_exchange" "rupti_cupti::registries::handle_hash" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 60, 62] (by decide +kernel) (by decide +kernel)

theorem registries_forget_ctx_null_before_epoch :
    Requires «cupti_registries_forget_context» 23 "core::sync::atomic::fetch_add" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem registries_forget_ctx_epoch_before_clear_tls :
    Requires «cupti_registries_forget_context» 24 "rupti_cupti::state::clear_cached_ctx" "core::sync::atomic::fetch_add" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem registries_forget_ctx_clear_tls_before_forget_id :
    Requires «cupti_registries_forget_context» 25 "rupti_cupti::registries::forget_id" "rupti_cupti::state::clear_cached_ctx" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem registries_remember_prio_hash_before_cas :
    Requires «cupti_registries_remember_stream_prio» 20 "core::sync::atomic::compare_exchange" "rupti_cupti::registries::handle_hash" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 27] (by decide +kernel) (by decide +kernel)

theorem registries_lookup_prio_hash_before_load :
    Requires «cupti_registries_lookup_stream_prio» 10 "core::sync::atomic::load" "rupti_cupti::registries::handle_hash" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 13] (by decide +kernel) (by decide +kernel)

theorem registries_event_seq_store_slice_before_store :
    Requires «cupti_registries_event_seq_store» 3 "core::sync::atomic::store" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0, 1, 7] (by decide +kernel) (by decide +kernel)

theorem symbols_bind_fork_before_lock :
    Requires «cupti_symbols_bind_symbol» 10 "rupti_cupti::symbols::lock_symbols" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem symbols_bind_lock_before_find :
    Requires «cupti_symbols_bind_symbol» 11 "rupti_cupti::symbols::find_binding" "rupti_cupti::symbols::lock_symbols" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 29, 30] (by decide +kernel) (by decide +kernel)

theorem symbols_bind_find_before_get :
    Requires «cupti_symbols_bind_symbol» 13 "core::slice::get" "rupti_cupti::symbols::find_binding" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 29, 30] (by decide +kernel) (by decide +kernel)

theorem symbols_bind_lock_before_unlock :
    Requires «cupti_symbols_bind_symbol» 27 "rupti_cupti::symbols::unlock_symbols" "rupti_cupti::symbols::lock_symbols" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 29, 30] (by decide +kernel) (by decide +kernel)

theorem symbols_invalidate_fork_before_lock :
    Requires «cupti_symbols_invalidate_symbols» 3 "rupti_cupti::symbols::lock_symbols" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem symbols_invalidate_lock_before_clear_symbol :
    Requires «cupti_symbols_invalidate_symbols» 32 "core::sync::atomic::store" "rupti_cupti::symbols::lock_symbols" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11, 39] (by decide +kernel) (by decide +kernel)

theorem symbols_invalidate_lock_before_epoch :
    Requires «cupti_symbols_invalidate_symbols» 8 "core::sync::atomic::fetch_add" "rupti_cupti::symbols::lock_symbols" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11, 39] (by decide +kernel) (by decide +kernel)

theorem symbols_invalidate_epoch_before_unlock :
    Requires «cupti_symbols_invalidate_symbols» 9 "rupti_cupti::symbols::unlock_symbols" "core::sync::atomic::fetch_add" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] (by decide +kernel) (by decide +kernel)

theorem symbols_invalidate_lock_before_unlock :
    Requires «cupti_symbols_invalidate_symbols» 9 "rupti_cupti::symbols::unlock_symbols" "rupti_cupti::symbols::lock_symbols" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11, 39] (by decide +kernel) (by decide +kernel)

theorem symbols_kernel_symbol_fork_before_lock :
    Requires «cupti_symbols_kernel_symbol» 29 "rupti_cupti::symbols::lock_symbols" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 6, 7, 78, 79, 80] (by decide +kernel) (by decide +kernel)

theorem symbols_kernel_symbol_lock_before_find_locked :
    Requires «cupti_symbols_kernel_symbol» 30 "rupti_cupti::symbols::find_binding" "rupti_cupti::symbols::lock_symbols" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 77, 78, 79, 80] (by decide +kernel) (by decide +kernel)

theorem symbols_kernel_symbol_unlock_before_lookup_name :
    Requires «cupti_symbols_kernel_symbol» 52 "rupti_cupti::symbols::lookup_name" "rupti_cupti::symbols::unlock_symbols" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 75, 77, 78, 79, 80] (by decide +kernel) (by decide +kernel)

theorem symbols_kernel_symbol_unlock_before_query_res :
    Requires «cupti_symbols_kernel_symbol» 55 "rupti_cupti::symbols::query_resources" "rupti_cupti::symbols::unlock_symbols" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 75, 77, 78, 79, 80] (by decide +kernel) (by decide +kernel)

theorem symbols_kernel_symbol_query_res_before_commit :
    Requires «cupti_symbols_kernel_symbol» 56 "rupti_cupti::symbols::commit_kernel_snapshot" "rupti_cupti::symbols::query_resources" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] (by decide +kernel) (by decide +kernel)

theorem symbols_commit_snapshot_lock_before_snapshot :
    Requires «cupti_symbols_commit_kernel_snapshot» 6 "rupti_cupti::symbols::kernel_snapshot_locked" "rupti_cupti::symbols::lock_symbols" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem symbols_commit_snapshot_snapshot_before_store :
    Requires «cupti_symbols_commit_kernel_snapshot» 7 "core::sync::atomic::store" "rupti_cupti::symbols::kernel_snapshot_locked" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13] (by decide +kernel) (by decide +kernel)

theorem symbols_commit_snapshot_lock_before_unlock :
    Requires «cupti_symbols_commit_kernel_snapshot» 11 "rupti_cupti::symbols::unlock_symbols" "rupti_cupti::symbols::lock_symbols" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem symbols_query_resources_fork_before_attrs :
    Requires «cupti_symbols_query_resources» 24 "rupti_cupti::symbols::query_func_attrs" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 82] (by decide +kernel) (by decide +kernel)

theorem symbols_query_attrs_by_func_fn_ptr_before_indirect :
    Requires «cupti_symbols_query_attrs_by_func» 8 "Indirect" "rupti_cupti::fn_from_ptr" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem symbols_query_attrs_by_kern_fn_ptr_before_indirect :
    Requires «cupti_symbols_query_attrs_by_kern» 8 "Indirect" "rupti_cupti::fn_from_ptr" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem symbols_query_func_attrs_is_null_before_by_func :
    Requires «cupti_symbols_query_func_attrs» 9 "rupti_cupti::symbols::query_attrs_by_func" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 12] (by decide +kernel) (by decide +kernel)

theorem symbols_query_func_attrs_is_null_before_by_kern :
    Requires «cupti_symbols_query_func_attrs» 7 "rupti_cupti::symbols::query_attrs_by_kern" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 12] (by decide +kernel) (by decide +kernel)

theorem symbols_refresh_cache_enter_before_indirect_shmem :
    Requires «cupti_symbols_refresh_ctx_cache_cfg» 5 "Indirect" "rupti_cupti::etbl::enter" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 30] (by decide +kernel) (by decide +kernel)

theorem symbols_refresh_cache_enter_before_indirect_cache :
    Requires «cupti_symbols_refresh_ctx_cache_cfg» 14 "Indirect" "rupti_cupti::etbl::enter" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 30] (by decide +kernel) (by decide +kernel)

theorem symbols_refresh_cache_enter_before_leave :
    Requires «cupti_symbols_refresh_ctx_cache_cfg» 23 "rupti_cupti::etbl::leave" "rupti_cupti::etbl::enter" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 30] (by decide +kernel) (by decide +kernel)

theorem symbols_stack_limit_fork_before_hw_cb :
    Requires «cupti_symbols_query_stack_limit» 5 "rupti_cupti::etbl::etbl_in_hw_cb" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 7, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem symbols_stack_limit_hw_cb_before_load :
    Requires «cupti_symbols_query_stack_limit» 8 "rupti_cupti::loader::load_driver_sym" "rupti_cupti::etbl::etbl_in_hw_cb" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 7, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem symbols_stack_limit_load_before_enter :
    Requires «cupti_symbols_query_stack_limit» 11 "rupti_cupti::etbl::enter" "rupti_cupti::loader::load_driver_sym" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem symbols_stack_limit_enter_before_indirect :
    Requires «cupti_symbols_query_stack_limit» 12 "Indirect" "rupti_cupti::etbl::enter" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 26, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem symbols_stack_limit_indirect_before_leave :
    Requires «cupti_symbols_query_stack_limit» 19 "rupti_cupti::etbl::leave" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 26, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem symbols_probe_cga_load_before_enter :
    Requires «cupti_symbols_probe_cga_driver» 18 "rupti_cupti::etbl::enter" "rupti_cupti::loader::load_driver_sym" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem symbols_probe_cga_enter_before_indirect_pot :
    Requires «cupti_symbols_probe_cga_driver» 20 "Indirect" "rupti_cupti::etbl::enter" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 30, 47, 52] (by decide +kernel) (by decide +kernel)

theorem symbols_probe_cga_enter_before_indirect_act :
    Requires «cupti_symbols_probe_cga_driver» 23 "Indirect" "rupti_cupti::etbl::enter" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 30, 47, 52] (by decide +kernel) (by decide +kernel)

theorem symbols_probe_cga_enter_before_leave :
    Requires «cupti_symbols_probe_cga_driver» 25 "rupti_cupti::etbl::leave" "rupti_cupti::etbl::enter" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 30, 47, 52] (by decide +kernel) (by decide +kernel)

theorem symbols_query_cga_fork_before_key :
    Requires «cupti_symbols_query_cga_occupancy» 12 "rupti::cupti_ops::cga_cache_key" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 9, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem symbols_query_cga_key_before_hw_cb :
    Requires «cupti_symbols_query_cga_occupancy» 26 "rupti_cupti::etbl::etbl_in_hw_cb" "rupti::cupti_ops::cga_cache_key" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem symbols_query_cga_hw_cb_before_probe :
    Requires «cupti_symbols_query_cga_occupancy» 29 "rupti_cupti::symbols::probe_cga_driver" "rupti_cupti::etbl::etbl_in_hw_cb" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 41, 42, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem symbols_query_cga_probe_before_write_miss :
    Requires «cupti_symbols_query_cga_occupancy» 38 "rupti_cupti::symbols::write_cga_out" "rupti_cupti::symbols::probe_cga_driver" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 41, 42, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem symbols_kernel_extra_sym_before_sanitize :
    Requires «cupti_symbols_kernel_extra_rs» 1 "rupti::activity::sanitize_shared_memory_config" "rupti_cupti::symbols::symbol_from_name" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem symbols_kernel_extra_dev_props_before_shlim :
    Requires «cupti_symbols_kernel_extra_rs» 9 "rupti::activity::kernel_shmem_limit_config" "rupti_cupti::symbols::get_dev_props" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 47] (by decide +kernel) (by decide +kernel)

theorem symbols_kernel_extra_shlim_before_cga :
    Requires «cupti_symbols_kernel_extra_rs» 42 "rupti_cupti::symbols::query_cga_occupancy" "rupti::activity::kernel_shmem_limit_config" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 47] (by decide +kernel) (by decide +kernel)

theorem symbols_graph_cluster_fork_before_lock :
    Requires «cupti_symbols_graph_cluster_rs» 12 "rupti_cupti::symbols::lock_graph_clusters" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 9, 47] (by decide +kernel) (by decide +kernel)

theorem symbols_graph_cluster_unlock_before_load :
    Requires «cupti_symbols_graph_cluster_rs» 24 "rupti_cupti::loader::load_driver_sym" "rupti_cupti::symbols::unlock_graph_clusters" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 47, 48] (by decide +kernel) (by decide +kernel)

theorem symbols_graph_cluster_load_before_indirect :
    Requires «cupti_symbols_graph_cluster_rs» 29 "Indirect" "rupti_cupti::loader::load_driver_sym" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 47, 48] (by decide +kernel) (by decide +kernel)

theorem loader_real_dlsym_dlvsym_before_cas :
    Requires «cupti_loader_real_dlsym_fn» 18 "core::sync::atomic::compare_exchange" "rupti_cupti::loader::dlvsym" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 24, 25, 26, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem loader_resolve_real_dlsym_before_indirect :
    Requires «cupti_loader_resolve» 15 "Indirect" "rupti_cupti::loader::real_dlsym_fn" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 81, 82] (by decide +kernel) (by decide +kernel)

theorem loader_resolve_in_resolve_before_indirect :
    Requires «cupti_loader_resolve» 15 "Indirect" "rupti_cupti::state::in_resolve_store" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem loader_resolve_indirect_before_cas :
    Requires «cupti_loader_resolve» 72 "core::sync::atomic::compare_exchange" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem loader_resolve_dlopen_before_sibling :
    Requires «cupti_loader_resolve» 36 "rupti_cupti::loader::dlopen_sibling" "rupti_cupti::loader::dlopen" :=
  requires_of_cut _ _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
     47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66,
     67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82]
    (by decide +kernel) (by decide +kernel)

theorem loader_dlopen_local_nodelete_dlopen_before_sibling :
    Requires «cupti_loader_dlopen_local_nodelete» 5 "rupti_cupti::loader::dlopen_sibling" "rupti_cupti::loader::dlopen" :=
  requires_of_cut _ _ _ _ [0, 1, 9] (by decide +kernel) (by decide +kernel)

theorem loader_dlopen_sibling_null_check_before_dladdr :
    Requires «cupti_loader_dlopen_sibling» 8 "rupti_cupti::loader::dladdr" "core::ptr::const_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 40] (by decide +kernel) (by decide +kernel)

theorem loader_dlopen_sibling_dladdr_before_format :
    Requires «cupti_loader_dlopen_sibling» 28 "rupti::cupti_ops::format_sibling_path" "rupti_cupti::loader::dladdr" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 39, 40] (by decide +kernel) (by decide +kernel)

theorem loader_dlopen_sibling_cstr_len_before_format :
    Requires «cupti_loader_dlopen_sibling» 28 "rupti::cupti_ops::format_sibling_path" "rupti_cupti::loader::cstr_len_bounded" :=
  requires_of_cut _ _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 34, 39, 40]
    (by decide +kernel) (by decide +kernel)

theorem loader_dlopen_sibling_format_before_dlopen :
    Requires «cupti_loader_dlopen_sibling» 37 "rupti_cupti::loader::dlopen" "rupti::cupti_ops::format_sibling_path" :=
  requires_of_cut _ _ _ _
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 33, 34, 39, 40]
    (by decide +kernel) (by decide +kernel)

theorem loader_current_ctx_fork_before_load :
    Requires «cupti_loader_current_context» 13 "rupti_cupti::loader::load_driver_sym" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem loader_current_ctx_load_before_fn_ptr :
    Requires «cupti_loader_current_context» 14 "rupti_cupti::fn_from_ptr" "rupti_cupti::loader::load_driver_sym" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem loader_current_ctx_fn_ptr_before_indirect :
    Requires «cupti_loader_current_context» 17 "Indirect" "rupti_cupti::fn_from_ptr" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem loader_current_ctx_indirect_before_query_dev :
    Requires «cupti_loader_current_context» 24 "rupti_cupti::loader::query_ctx_device" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 26, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem loader_query_ctx_dev_load_before_fn_ptr :
    Requires «cupti_loader_query_ctx_device» 1 "rupti_cupti::fn_from_ptr" "rupti_cupti::loader::load_driver_sym" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem loader_query_ctx_dev_fn_ptr_before_indirect :
    Requires «cupti_loader_query_ctx_device» 3 "Indirect" "rupti_cupti::fn_from_ptr" :=
  requires_of_cut _ _ _ _ [0, 1, 10] (by decide +kernel) (by decide +kernel)

theorem loader_query_ctx_dev_indirect_before_remember :
    Requires «cupti_loader_query_ctx_device» 6 "rupti_cupti::registries::remember_context" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 8, 9, 10] (by decide +kernel) (by decide +kernel)

theorem loader_redirect_admissible_valid_before_foreign :
    Requires «cupti_loader_redirect_admissible» 17 "rupti_cupti::state::foreign_pid" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem loader_redirect_admissible_foreign_before_fork :
    Requires «cupti_loader_redirect_admissible» 19 "rupti_cupti::state::in_fork_child" "rupti_cupti::state::foreign_pid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23, 24, 25, 26, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem loader_match_hook_suffix_before_resolve :
    Requires «cupti_loader_match_driver_hook» 16 "rupti_cupti::loader::resolve_site_target" "rupti::cupti_ops::hook_suffix_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 32, 33, 34, 35] (by decide +kernel) (by decide +kernel)

theorem loader_redirect_admissible_before_len :
    Requires «cupti_loader_redirect» 2 "rupti_cupti::loader::cstr_len_bounded" "rupti_cupti::loader::redirect_admissible" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem loader_redirect_len_before_match :
    Requires «cupti_loader_redirect» 21 "rupti_cupti::loader::match_driver_hook" "rupti_cupti::loader::cstr_len_bounded" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 46, 47, 48] (by decide +kernel) (by decide +kernel)

theorem loader_redirect_len_before_cas :
    Requires «cupti_loader_redirect» 35 "core::sync::atomic::compare_exchange" "rupti_cupti::loader::cstr_len_bounded" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 46, 47, 48] (by decide +kernel) (by decide +kernel)

theorem loader_intercept_dlsym_real_before_indirect :
    Requires «cupti_loader_rust_intercept_dlsym» 2 "Indirect" "rupti_cupti::loader::real_dlsym_fn" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem loader_intercept_dlsym_inside_before_redirect :
    Requires «cupti_loader_rust_intercept_dlsym» 25 "rupti_cupti::loader::dlsym_redirect" "rupti_cupti::state::inside_or_resolve" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 24, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem loader_intercept_dlsym_foreign_before_redirect :
    Requires «cupti_loader_rust_intercept_dlsym» 25 "rupti_cupti::loader::dlsym_redirect" "rupti_cupti::state::foreign_pid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 24, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem loader_intercept_dlsym_fork_before_redirect :
    Requires «cupti_loader_rust_intercept_dlsym» 25 "rupti_cupti::loader::dlsym_redirect" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 24, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem loader_intercept_dlsym_exiting_before_redirect :
    Requires «cupti_loader_rust_intercept_dlsym» 25 "rupti_cupti::loader::dlsym_redirect" "rupti_cupti::state::users_exiting" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 24, 27, 28, 29] (by decide +kernel) (by decide +kernel)

theorem loader_make_event_load_before_indirect :
    Requires «cupti_loader_make_event_rs» 4 "Indirect" "rupti_cupti::loader::load_driver_sym" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem loader_drop_event_load_before_indirect :
    Requires «cupti_loader_drop_event_rs» 8 "Indirect" "rupti_cupti::loader::load_driver_sym" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem loader_put_event_load_before_indirect :
    Requires «cupti_loader_put_event_rs» 3 "Indirect" "rupti_cupti::loader::load_driver_sym" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem loader_ready_event_load_before_indirect :
    Requires «cupti_loader_ready_event_rs» 3 "Indirect" "rupti_cupti::loader::load_driver_sym" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem loader_elapsed_load_before_indirect :
    Requires «cupti_loader_elapsed_rs» 3 "Indirect" "rupti_cupti::loader::load_driver_sym" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dispatch_enter_tid_before_scoped_mask :
    Requires «cupti_dispatch_enter» 12 "rupti_cupti::scopes::scoped_mask" "rupti_cupti::state::ensure_tid_pid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 39, 40] (by decide +kernel) (by decide +kernel)

theorem dispatch_enter_scoped_mask_before_select :
    Requires «cupti_dispatch_enter» 27 "rupti::activity::select" "rupti_cupti::scopes::scoped_mask" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 39, 40] (by decide +kernel) (by decide +kernel)

theorem dispatch_enter_select_before_populate :
    Requires «cupti_dispatch_enter» 34 "rupti_cupti::dispatch::populate_enter_work" "rupti::activity::select" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 39, 40] (by decide +kernel) (by decide +kernel)

theorem dispatch_enter_populate_before_cb :
    Requires «cupti_dispatch_enter» 35 "rupti_cupti::dispatch::invoke_enter_callback" "rupti_cupti::dispatch::populate_enter_work" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 39, 40] (by decide +kernel) (by decide +kernel)

theorem dispatch_enter_cb_before_timing :
    Requires «cupti_dispatch_enter» 36 "rupti_cupti::dispatch::start_gpu_timing" "rupti_cupti::dispatch::invoke_enter_callback" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 40] (by decide +kernel) (by decide +kernel)

theorem dispatch_enter_timing_before_timestamp :
    Requires «cupti_dispatch_enter» 37 "rupti_cupti::state::timestamp" "rupti_cupti::dispatch::start_gpu_timing" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 39, 40] (by decide +kernel) (by decide +kernel)

theorem dispatch_invoke_enter_cb_can_call_before_indirect :
    Requires «cupti_dispatch_invoke_enter_callback» 6 "Indirect" "rupti_cupti::state::can_call" :=
  requires_of_cut _ _ _ _ [0, 1, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel)

theorem dispatch_start_timing_capturing_before_begin :
    Requires «cupti_dispatch_start_gpu_timing» 5 "rupti_cupti::timing::gpu_begin" "rupti_cupti::dispatch::capturing" :=
  requires_of_cut _ _ _ _ [0, 1, 12, 13] (by decide +kernel) (by decide +kernel)

theorem dispatch_start_timing_begin_before_lost :
    Requires «cupti_dispatch_start_gpu_timing» 7 "rupti_cupti::buffers::lost" "rupti_cupti::timing::gpu_begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 11, 12, 13] (by decide +kernel) (by decide +kernel)

theorem dispatch_leave_ts_before_gpu_end :
    Requires «cupti_dispatch_leave» 6 "rupti_cupti::timing::gpu_end_rs" "rupti_cupti::state::timestamp" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 70, 71] (by decide +kernel) (by decide +kernel)

theorem dispatch_leave_ts_before_emit_api :
    Requires «cupti_dispatch_leave» 15 "rupti_cupti::emit_api_rs" "rupti_cupti::state::timestamp" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 70, 71] (by decide +kernel) (by decide +kernel)

theorem dispatch_leave_sync_event_before_report :
    Requires «cupti_dispatch_leave» 27 "rupti_cupti::scopes::report_callback" "rupti::cupti_ops::sync_callback_event" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem dispatch_leave_can_call_before_indirect :
    Requires «cupti_dispatch_leave» 63 "Indirect" "rupti_cupti::state::can_call" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 65, 66, 67, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem dispatch_leave_load_sub_before_cb_leave :
    Requires «cupti_dispatch_leave» 66 "rupti_cupti::state::callback_leave" "rupti_cupti::dispatch::load_subscriber_cb" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 68, 69, 70, 71] (by decide +kernel) (by decide +kernel)

theorem dispatch_etbl_fork_before_begin :
    Requires «cupti_dispatch_etbl_dispatch» 5 "rupti_cupti::state::begin" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 41, 42, 43] (by decide +kernel) (by decide +kernel)

theorem dispatch_etbl_begin_before_reader_inc :
    Requires «cupti_dispatch_etbl_dispatch» 7 "core::sync::atomic::fetch_add" "rupti_cupti::state::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 41, 42, 43] (by decide +kernel) (by decide +kernel)

theorem dispatch_etbl_reader_inc_before_detaching_load :
    Requires «cupti_dispatch_etbl_dispatch» 8 "core::sync::atomic::load" "core::sync::atomic::fetch_add" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 41, 42, 43] (by decide +kernel) (by decide +kernel)

theorem dispatch_etbl_detaching_load_before_on_cb :
    Requires «cupti_dispatch_etbl_dispatch» 36 "rupti_cupti::etbl::etbl_on_callback" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 41, 42, 43] (by decide +kernel) (by decide +kernel)

theorem dispatch_etbl_detaching_load_before_meta :
    Requires «cupti_dispatch_etbl_dispatch» 33 "rupti_cupti::dispatch::dispatch_metadata" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 41, 42, 43] (by decide +kernel) (by decide +kernel)

theorem dispatch_etbl_reader_inc_before_finish :
    Requires «cupti_dispatch_etbl_dispatch» 39 "rupti_cupti::state::finish" "core::sync::atomic::fetch_add" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 41, 42, 43] (by decide +kernel) (by decide +kernel)

theorem dispatch_detach_store_before_wait_load :
    Requires «cupti_dispatch_detach_driver» 2 "core::sync::atomic::load" "core::sync::atomic::store" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dispatch_detach_wait_before_unsub :
    Requires «cupti_dispatch_detach_driver» 7 "rupti_cupti::etbl::etbl_unsubscribe_driver" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 10] (by decide +kernel) (by decide +kernel)

theorem dispatch_exit_depth_before_transfer :
    Requires «cupti_dispatch_dispatch_exit» 21 "rupti_cupti::dispatch::dispatch_exit_transfer" "rupti_cupti::etbl::etbl_tls_depth" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 46] (by decide +kernel) (by decide +kernel)

theorem dispatch_exit_transfer_before_async_alloc :
    Requires «cupti_dispatch_dispatch_exit» 29 "rupti_cupti::dispatch::dispatch_exit_async_alloc" "rupti_cupti::dispatch::dispatch_exit_transfer" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem dispatch_exit_aflags_before_async_alloc :
    Requires «cupti_dispatch_dispatch_exit» 29 "rupti_cupti::dispatch::dispatch_exit_async_alloc" "rupti::cupti_ops::async_alloc_flags" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 42, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem dispatch_exit_sync_kind_before_sync_mem :
    Requires «cupti_dispatch_dispatch_exit» 33 "rupti_cupti::dispatch::dispatch_sync_memory" "rupti::activity::sync_mem_op_kind" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 35, 42, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem dispatch_exit_stream_kind_before_stream :
    Requires «cupti_dispatch_dispatch_exit» 38 "rupti_cupti::dispatch::dispatch_exit_stream" "rupti::cupti_ops::stream_lifecycle_kind" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 42, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)

theorem dispatch_sync_mem_decode_before_alloc :
    Requires «cupti_dispatch_dispatch_sync_memory» 3 "rupti_cupti::activities::allocation_event_rs" "rupti_cupti::dispatch::decode_sync_mem_extent" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dispatch_ptr_mem_fork_before_load :
    Requires «cupti_dispatch_etbl_ptr_mem_kind» 6 "rupti_cupti::loader::load_driver_sym" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 5, 20, 21] (by decide +kernel) (by decide +kernel)

theorem dispatch_ptr_mem_load_before_fn_ptr :
    Requires «cupti_dispatch_etbl_ptr_mem_kind» 7 "rupti_cupti::fn_from_ptr" "rupti_cupti::loader::load_driver_sym" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 20, 21] (by decide +kernel) (by decide +kernel)

theorem dispatch_ptr_mem_fn_ptr_before_enter :
    Requires «cupti_dispatch_etbl_ptr_mem_kind» 9 "rupti_cupti::etbl::enter" "rupti_cupti::fn_from_ptr" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 20, 21] (by decide +kernel) (by decide +kernel)

theorem dispatch_ptr_mem_enter_before_query :
    Requires «cupti_dispatch_etbl_ptr_mem_kind» 10 "rupti_cupti::dispatch::query_ptr_managed_and_type" "rupti_cupti::etbl::enter" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 19, 20, 21] (by decide +kernel) (by decide +kernel)

theorem dispatch_ptr_mem_query_before_leave :
    Requires «cupti_dispatch_etbl_ptr_mem_kind» 11 "rupti_cupti::etbl::leave" "rupti_cupti::dispatch::query_ptr_managed_and_type" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 19, 20, 21] (by decide +kernel) (by decide +kernel)

theorem dispatch_ptr_mem_leave_before_classify :
    Requires «cupti_dispatch_etbl_ptr_mem_kind» 12 "rupti::cupti_ops::ptr_mem_kind" "rupti_cupti::etbl::leave" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 18, 19, 20, 21] (by decide +kernel) (by decide +kernel)

theorem dispatch_capturing_load_before_indirect :
    Requires «cupti_dispatch_capturing» 6 "Indirect" "rupti_cupti::loader::load_driver_sym" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 12, 13] (by decide +kernel) (by decide +kernel)

theorem dispatch_init_injection_fork_before_etbl :
    Requires «cupti_dispatch_rs_init_injection» 3 "rupti_cupti::etbl::etbl_ensure_init" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem dispatch_launch_dims_kind_before_cga :
    Requires «cupti_dispatch_record_launch_dims_enter» 21 "rupti_cupti::symbols::query_cga_occupancy" "rupti::cupti_ops::launch_dims_kind" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 45, 46] (by decide +kernel) (by decide +kernel)

theorem dispatch_driver_meta_action_before_forget_ctx :
    Requires «cupti_dispatch_driver_metadata» 5 "rupti_cupti::registries::forget_context" "rupti::cupti_ops::driver_meta_action" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 31, 32] (by decide +kernel) (by decide +kernel)

theorem dispatch_driver_meta_action_before_invalidate :
    Requires «cupti_dispatch_driver_metadata» 12 "rupti_cupti::symbols::invalidate_symbols" "rupti::cupti_ops::driver_meta_action" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 31, 32] (by decide +kernel) (by decide +kernel)

theorem api_refresh_sites_before_active :
    Requires «cupti_api_refresh» 18 "rupti_cupti::etbl::etbl_active" "rupti_cupti::state::sites_ptr" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 56] (by decide +kernel) (by decide +kernel)

theorem api_refresh_active_before_sync_domains :
    Requires «cupti_api_refresh» 20 "rupti_cupti::etbl::etbl_sync_domains" "rupti_cupti::etbl::etbl_active" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 56] (by decide +kernel) (by decide +kernel)

theorem api_refresh_active_before_site_mask :
    Requires «cupti_api_refresh» 43 "rupti::activity::site_mask" "rupti_cupti::etbl::etbl_active" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 56] (by decide +kernel) (by decide +kernel)

theorem api_set_activity_fork_before_size :
    Requires «cupti_api_set_activity» 5 "rupti::activity::size" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem api_set_activity_size_before_refresh :
    Requires «cupti_api_set_activity» 59 "rupti_cupti::api::refresh" "rupti::activity::size" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 8, 61, 62] (by decide +kernel) (by decide +kernel)

theorem api_set_callbacks_fork_before_cb_all :
    Requires «cupti_api_set_callbacks» 28 "rupti_cupti::etbl::etbl_set_cb_all" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem api_set_callbacks_fork_before_cb_bit :
    Requires «cupti_api_set_callbacks» 30 "rupti_cupti::etbl::etbl_set_cb_bit" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem api_set_callbacks_fork_before_refresh :
    Requires «cupti_api_set_callbacks» 55 "rupti_cupti::api::refresh" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem api_subscribe_fork_before_valid :
    Requires «cupti_api_subscribe» 2 "rupti_cupti::common::valid" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem api_subscribe_valid_before_serial :
    Requires «cupti_api_subscribe» 16 "rupti_cupti::state::next_serial" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 39, 40, 41] (by decide +kernel) (by decide +kernel)

theorem api_subscribe_serial_before_cas :
    Requires «cupti_api_subscribe» 17 "core::sync::atomic::compare_exchange" "rupti_cupti::state::next_serial" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 36, 37, 38, 39, 40, 41] (by decide +kernel) (by decide +kernel)

theorem api_subscribe_cas_before_refresh :
    Requires «cupti_api_subscribe» 34 "rupti_cupti::api::refresh" "core::sync::atomic::compare_exchange" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 36, 37, 38, 39, 40, 41] (by decide +kernel) (by decide +kernel)

theorem api_unsubscribe_tls_before_fork :
    Requires «cupti_api_rs_cupti_unsubscribe» 8 "rupti_cupti::state::in_fork_child" "rupti_cupti::state::tls_core" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem api_unsubscribe_fork_before_swap_sub :
    Requires «cupti_api_rs_cupti_unsubscribe» 16 "core::sync::atomic::swap" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 35, 36] (by decide +kernel) (by decide +kernel)

theorem api_unsubscribe_swap_before_set_cbs :
    Requires «cupti_api_rs_cupti_unsubscribe» 18 "rupti_cupti::api::set_callbacks" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 33, 34, 35, 36] (by decide +kernel) (by decide +kernel)

theorem api_unsubscribe_set_cbs_before_active_wait :
    Requires «cupti_api_rs_cupti_unsubscribe» 22 "rupti_cupti::ffi::yield_now" "rupti_cupti::api::set_callbacks" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 32, 33, 34, 35, 36] (by decide +kernel) (by decide +kernel)

theorem profiler_cleanup_null_checks_before_retry :
    Requires cupti_profiler_cleanup_pm_slot_locked 5 "rupti_cupti::profiler::retry_pending_close" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 10] (by decide +kernel) (by decide +kernel)

theorem profiler_cleanup_slot_dispatch_part1 :
    let f := cupti_profiler_cleanup_pm_slot_locked
    blockMatches f 0 "core::sync::atomic::load" [1, 10] ["&(*p).object", "Ordering::Acquire"] ∧
    blockMatches f 1 "core::ptr::mut_ptr::is_null" [2, 10] ["_3 = core::ptr::mut_ptr"] ∧
    blockMatches f 2 "Switch" [3, 7] ["if move _3"] := by
  decide +kernel

theorem profiler_cleanup_slot_dispatch_part2 :
    let f := cupti_profiler_cleanup_pm_slot_locked
    blockMatches f 3 "core::cell::get" [4, 10] ["&(*p).cfg"] ∧
    blockMatches f 4 "core::cell::get" [5, 10] ["&(*p).ctrl"] ∧
    blockMatches f 5 "rupti_cupti::profiler::retry_pending_close" [6, 10]
      ["_0 = retry_pending_close"] ∧
    blockMatches f 7 "rupti_cupti::profiler::disable_pm_slot" [8, 10] ["_8 = copy unloading", "_0 = disable_pm_slot", "(move _7, move _8)"] := by
  decide +kernel

-- A busy slot takes the short edge straight back to its iterator. A claimed
-- slot remains held across the entire bounded cleanup, including sleeps.
theorem profiler_shutdown_claim_slots_part1 :
    let f := cupti_profiler_profiler_shutdown
    blockMatches f 0 "core::array::into_iter" [1, 27] ["&PROFILERS"] ∧
    blockMatches f 1 "Goto" [2] ["iter_4 = move _1"] ∧
    blockMatches f 2 "core::slice::iter::next" [3, 27] ["&mut iter_4", "_5 = impl_Iterator"] ∧
    blockMatches f 3 "Switch" [4, 19, 26] ["@discriminant(_5)", "1isize: bb19"] ∧
    blockMatches f 19 "core::sync::atomic::swap" [20, 27]
      ["p = copy (_5 as variant Option::Some)", "_11 = &(*p).busy", "_12 = core::sync::atomic::Ordering::AcqRel",
       "_10 = core::sync::atomic", "(move _11, const true, move _12)"] := by
  decide +kernel

theorem profiler_shutdown_claim_slots_part2 :
    let f := cupti_profiler_profiler_shutdown
    blockMatches f 20 "Switch" [21, 22] ["if move _10"] ∧
    blockMatches f 21 "Goto" [25] [] ∧
    blockMatches f 22 "rupti_cupti::profiler::shutdown_pm_slot_locked" [23, 27]
      ["_14 = &(*p)", "shutdown_pm_slot_locked", "(move _14)"] ∧
    blockMatches f 23 "core::sync::atomic::store" [24, 27]
      ["_16 = &(*p).busy", "Ordering::Release", "(move _16, const false, move _17)"] ∧
    blockMatches f 24 "Goto" [25] [] ∧
    blockMatches f 25 "Goto" [2] [] := by
  decide +kernel

theorem profiler_shutdown_claim_hosts_part1 :
    let f := cupti_profiler_profiler_shutdown
    blockMatches f 4 "core::array::into_iter" [5, 27] ["&HOSTS"] ∧
    blockMatches f 5 "Goto" [6] ["iter_21 = move _18"] ∧
    blockMatches f 6 "core::slice::iter::next" [7, 27] ["&mut iter_21", "_22 = impl_Iterator"] ∧
    blockMatches f 7 "Switch" [8, 10, 18] ["@discriminant(_22)", "1isize: bb10"] ∧
    blockMatches f 10 "core::sync::atomic::swap" [11, 27]
      ["h = copy (_22 as variant Option::Some)", "_28 = &(*h).busy", "_29 = core::sync::atomic::Ordering::AcqRel",
       "_27 = core::sync::atomic", "(move _28, const true, move _29)"] ∧
    blockMatches f 11 "Switch" [12, 13] ["if move _27"] := by
  decide +kernel

theorem profiler_shutdown_claim_hosts_part2 :
    let f := cupti_profiler_profiler_shutdown
    blockMatches f 12 "Goto" [17] [] ∧
    blockMatches f 13 "core::ptr::null_mut" [14, 27] ["_31 = &(*h).object", "_32 = null_mut"] ∧
    blockMatches f 14 "core::sync::atomic::store" [15, 27]
      ["Ordering::Release", "(move _31, move _32, move _33)"] ∧
    blockMatches f 15 "core::sync::atomic::store" [16, 27]
      ["_35 = &(*h).busy", "Ordering::Release", "(move _35, const false, move _36)"] ∧
    blockMatches f 16 "Goto" [17] [] ∧
    blockMatches f 17 "Goto" [6] [] := by
  decide +kernel

theorem profiler_shutdown_claim_before_cleanup :
    Requires cupti_profiler_profiler_shutdown 22 "rupti_cupti::profiler::shutdown_pm_slot_locked"
      "core::sync::atomic::swap" :=
  requires_of_site _ _ _ _ 19 "&(*p).busy" (List.range 20 ++ [26, 27])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profiler_shutdown_claim_before_host_clear :
    Requires cupti_profiler_profiler_shutdown 14 "core::sync::atomic::store" "core::sync::atomic::swap" :=
  requires_of_site _ _ _ _ 10 "&(*h).busy" (List.range 11 ++ List.range' 18 10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profiler_shutdown_unlock_before_next {trace}
    (path : Walk cupti_profiler_profiler_shutdown 22 trace 2) :
    ∃ b ∈ trace, chipCall "core::sync::atomic::store" "&(*p).busy" b = true :=
  Flow.precedesBy _ _ _ [22, 23, 27] (by decide +kernel) path

theorem profiler_shutdown_host_unlock_before_next {trace}
    (path : Walk cupti_profiler_profiler_shutdown 13 trace 6) :
    ∃ b ∈ trace, chipCall "core::sync::atomic::store" "&(*h).busy" b = true :=
  Flow.precedesBy _ _ _ [13, 14, 15, 27] (by decide +kernel) path

theorem profiler_shutdown_clear_initialized :
    blockMatches cupti_profiler_profiler_shutdown 8 "core::sync::atomic::store" [9, 27]
      ["_39 = &PROFILER_INITIALIZED", "_38 = &(*_39)", "Ordering::SeqCst", "(move _38, const false, move _40)"] ∧
    blockMatches cupti_profiler_profiler_shutdown 9 "Return" [] [] := by
  decide +kernel

theorem profiler_shutdown_clear_before_return :
    Requires cupti_profiler_profiler_shutdown 9 "Return" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 8 "&PROFILER_INITIALIZED" (List.range 9 ++ List.range' 10 18)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profiler_shutdown_retry_guards_part1 :
    let f := cupti_profiler_shutdown_pm_slot_locked
    blockMatches cupti_profiler_SHUTDOWN_RETRIES 0 "Return" [] ["_0 = const 8usize"] ∧
    blockMatches f 0 "Goto" [1] ["attempt = const 0usize", "status = const 0i32"] ∧
    blockMatches f 1 "Switch" [2, 14] ["copy attempt; _4 = move _5 < read SHUTDOWN_RETRIES; if move _4"] ∧
    blockMatches f 2 "rupti_cupti::profiler::cleanup_pm_slot_locked" [3, 28]
      ["_7 = &(*p); _6 = cleanup_pm_slot_locked", "(move _7, const true)"] ∧
    blockMatches f 3 "Switch" [4, 5] ["status = move _6", "copy status; _8 = move _9 != const 13i32; if move _8"] := by
  decide +kernel

theorem profiler_shutdown_retry_guards_part2 :
    let f := cupti_profiler_shutdown_pm_slot_locked
    blockMatches f 4 "Goto" [15] [] ∧
    blockMatches f 5 "Switch" [6, 12] ["attempt = copy attempt wrap.+ const 1usize",
      "copy attempt; _10 = move _11 < read SHUTDOWN_RETRIES; if move _10"] ∧
    blockMatches f 12 "Goto" [13] [] ∧
    blockMatches f 13 "Goto" [1] [] ∧
    blockMatches f 14 "Goto" [15] [] := by
  decide +kernel

theorem profiler_shutdown_sleep_between_attempts_part1 :
    let f := cupti_profiler_shutdown_pm_slot_locked
    blockMatches cupti_profiler_SHUTDOWN_RETRY_NS 0 "Return" [] ["_0 = const 1000000u64"] ∧
    blockMatches f 6 "rupti_cupti::ffi::clock_ns" [7, 28] ["_13 = clock_ns(read rupti_cupti::profiler::CLOCK_MONOTONIC)"] ∧
    blockMatches f 7 "core::num::saturating_add" [8, 28] ["saturating_add(move _13, read SHUTDOWN_RETRY_NS)"] := by
  decide +kernel

theorem profiler_shutdown_sleep_between_attempts_part2 :
    let f := cupti_profiler_shutdown_pm_slot_locked
    blockMatches f 8 "Assert" [9, 28] ["_17 = copy until"] ∧
    blockMatches f 9 "Assert" [10, 28] ["move _17 ub./ const 1000000000u64", "_21 = copy until"] ∧
    blockMatches f 10 "rupti_cupti::ffi::sleep_abs" [11, 28]
      ["move _21 ub.% const 1000000000u64", "wake = Timespec", "&wake",
       "read rupti_cupti::profiler::CLOCK_MONOTONIC, read TIMER_ABSTIME, move _24"] ∧
    blockMatches f 11 "Goto" [13] [] := by
  decide +kernel

theorem profiler_shutdown_retry_advances {trace}
    (path : Walk cupti_profiler_shutdown_pm_slot_locked 3 trace 2) :
    ∃ b ∈ trace, containsOperand "attempt = copy attempt wrap.+ const 1usize" b = true :=
  Flow.precedesBy _ _ _ ([3, 4, 5] ++ List.range' 15 16) (by decide +kernel) path

theorem profiler_shutdown_retry_rechecks_bound {trace}
    (path : Walk cupti_profiler_shutdown_pm_slot_locked 5 trace 2) :
    ∃ b ∈ trace, chipCall "Switch" "_4 = move _5 < read SHUTDOWN_RETRIES" b = true :=
  Flow.precedesBy _ _ _ ([1] ++ List.range' 5 9 ++ [28]) (by decide +kernel) path

theorem profiler_shutdown_nonbusy_or_exhausted {pc trace k}
    (exitEdge : pc = branchTarget cupti_profiler_shutdown_pm_slot_locked 3 true ∨
                pc = branchTarget cupti_profiler_shutdown_pm_slot_locked 1 false)
    (path : Walk cupti_profiler_shutdown_pm_slot_locked pc trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::cleanup_pm_slot_locked" &&
      b.event != "rupti_cupti::ffi::sleep_abs") = true := by
  rcases exitEdge with rfl | rfl <;>
    exact regionAll_walk ([4] ++ List.range' 14 17) (by decide +kernel) path (by decide +kernel)

-- Refine the two loop branches above with their tested values. An unrestricted
-- Walk alone allows arbitrary choices at the loop head, even after exhaustion.
private def shutdownCalls (attempt : Nat) : List Int → Nat
  | [] => 0
  | status :: rest =>
    if branchTarget cupti_profiler_shutdown_pm_slot_locked 1 (decide (attempt < 8)) = 2 then
      if branchTarget cupti_profiler_shutdown_pm_slot_locked 3 (status != 13) = 5 then
        1 + shutdownCalls (attempt + 1) rest
      else 1
    else 0

theorem profiler_shutdown_calls_bound (results : List Int) (attempt : Nat) :
    shutdownCalls attempt results ≤ 8 - attempt := by
  induction results generalizing attempt with
  | nil => exact Nat.zero_le _
  | cons status rest ih =>
    rw [shutdownCalls]
    by_cases h : attempt < 8
    · have enter : branchTarget cupti_profiler_shutdown_pm_slot_locked 1 true = 2 := by decide +kernel
      rw [decide_eq_true h, ite_eq_left enter]
      have remaining := ih (attempt + 1)
      split <;> omega
    · have stop : branchTarget cupti_profiler_shutdown_pm_slot_locked 1 false ≠ 2 := by decide +kernel
      rw [decide_eq_false h, ite_eq_right stop]
      exact Nat.zero_le _

theorem profiler_shutdown_error_release_guard :
    let f := cupti_profiler_shutdown_pm_slot_locked
    blockMatches f 15 "Switch" [16, 29] ["copy status; _26 = move _27 != const 0i32; if move _26"] ∧
    blockMatches f 16 "core::cell::get" [17, 28] ["_30 = &(*p).ctrl", "_29 = core::cell"] ∧
    blockMatches f 17 "Switch" [18, 19] ["ctrl = &(*_29)", "copy (*ctrl).running; if move _31"] ∧
    blockMatches f 18 "Switch" [19, 23] ["copy (*ctrl).dma_stream; if move _32"] ∧
    blockMatches f 19 "rupti_cupti::profiler::release_ring" [20, 28] ["&(*p)", "(move _34)"] ∧
    blockMatches f 29 "Goto" [30] [] := by
  decide +kernel

theorem profiler_shutdown_live_polling_keeps_ring {trace k}
    (path : Walk cupti_profiler_shutdown_pm_slot_locked
      (branchTarget cupti_profiler_shutdown_pm_slot_locked 18 false) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::release_ring" &&
      b.event != "rupti_cupti::profiler::empty" && !containsOperand ".cfg" b &&
      !containsOperand ".reader" b && !containsOperand "RunConfig" b) = true :=
  regionAll_walk (List.range' 23 8) (by decide +kernel) path (by decide +kernel)

theorem profiler_shutdown_error_reset_part1 :
    let f := cupti_profiler_shutdown_pm_slot_locked
    blockMatches f 20 "rupti_cupti::profiler::empty" [21, 28]
      ["_35 = rupti_cupti::profiler::{Reader}::empty()"] ∧
    blockMatches f 21 "core::cell::get" [22, 28] ["_37 = &(*p).cfg", "_36 = core::cell"] ∧
    blockMatches f 22 "Goto" [23] ["(*_36).reader = move _35"] ∧
    blockMatches f 23 "rupti_cupti::profiler::new" [24, 28] ["_38 = rupti_cupti::profiler::{CtrlState}::new()"] := by
  decide +kernel

theorem profiler_shutdown_error_reset_part2 :
    let f := cupti_profiler_shutdown_pm_slot_locked
    blockMatches f 24 "core::cell::get" [25, 28] ["_40 = &(*p).ctrl", "_39 = core::cell"] ∧
    blockMatches f 25 "core::ptr::null_mut" [26, 28]
      ["(*_39) = move _38", "_42 = &(*p).object", "_43 = null_mut"] ∧
    blockMatches f 26 "core::sync::atomic::store" [27, 28]
      ["Ordering::Release", "(move _42, move _43, move _44)"] ∧
    blockMatches f 27 "Goto" [30] [] ∧
    blockMatches f 30 "Return" [] [] := by
  decide +kernel

theorem profiler_shutdown_error_clears_object {trace}
    (path : Walk cupti_profiler_shutdown_pm_slot_locked
      (branchTarget cupti_profiler_shutdown_pm_slot_locked 15 true) trace 30) :
    ∃ b ∈ trace, chipCall "core::sync::atomic::store" "(move _42, move _43, move _44)" b = true :=
  Flow.precedesBy _ _ _ (List.range' 16 11 ++ [28]) (by decide +kernel) path

theorem profiler_cleanup_claim_before_slot :
    Requires cupti_profiler_profiler_cleanup 25 "rupti_cupti::profiler::cleanup_pm_slot_locked"
      "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ (List.range 11 ++ [21, 22, 32, 33]) (by decide +kernel) (by decide +kernel)

theorem profiler_cleanup_claim_profiler_part1 :
    let f := cupti_profiler_profiler_cleanup
    blockMatches f 0 "core::array::into_iter" [1, 33] ["rc = const 0i32", "&PROFILERS"] ∧
    blockMatches f 3 "Switch" [4, 22, 32] ["@discriminant(_6)"] ∧
    blockMatches f 22 "core::sync::atomic::swap" [23, 33]
      ["p = copy (_6 as variant Option::Some)", "_13 = &(*p).busy", "Ordering::AcqRel",
       "_12 = core::sync::atomic", "(move _13, const true, move _14)"] ∧
    blockMatches f 23 "Switch" [24, 25] ["if move _12"] := by
  decide +kernel

theorem profiler_cleanup_claim_profiler_part2 :
    let f := cupti_profiler_profiler_cleanup
    blockMatches f 24 "Goto" [28] ["status_11 = const 12i32"] ∧
    blockMatches f 25 "rupti_cupti::profiler::cleanup_pm_slot_locked" [26, 33]
      ["_16 = &(*p); status_15 = cleanup_pm_slot_locked", "(move _16, const false)"] ∧
    blockMatches f 26 "core::sync::atomic::store" [27, 33]
      ["_18 = &(*p).busy", "Ordering::Release", "(move _18, const false, move _19)"] ∧
    blockMatches f 27 "Goto" [28] ["status_11 = copy status_15"] := by
  decide +kernel

theorem profiler_cleanup_claim_host_part1 :
    let f := cupti_profiler_profiler_cleanup
    blockMatches f 4 "core::array::into_iter" [5, 33] ["&HOSTS"] ∧
    blockMatches f 7 "Switch" [8, 10, 21] ["@discriminant(_27)"] ∧
    blockMatches f 10 "core::sync::atomic::swap" [11, 33]
      ["h = copy (_27 as variant Option::Some)", "_33 = &(*h).busy", "Ordering::AcqRel",
       "_32 = core::sync::atomic", "(move _33, const true, move _34)"] ∧
    blockMatches f 11 "Switch" [12, 16] ["if move _32"] := by
  decide +kernel

theorem profiler_cleanup_claim_host_part2 :
    let f := cupti_profiler_profiler_cleanup
    blockMatches f 16 "core::ptr::null_mut" [17, 33] ["_38 = &(*h).object", "_39 = null_mut"] ∧
    blockMatches f 17 "core::sync::atomic::store" [18, 33]
      ["Ordering::Release", "(move _38, move _39, move _40)"] ∧
    blockMatches f 18 "core::sync::atomic::store" [19, 33]
      ["_42 = &(*h).busy", "Ordering::Release", "(move _42, const false, move _43)"] ∧
    blockMatches f 19 "Goto" [20] [] := by
  decide +kernel

-- Busy branches only record status and advance the iterator. Neither
-- dereferences the claimed slot nor calls a cleanup or unlock operation.
theorem profiler_cleanup_busy_skips_slot :
    let f := cupti_profiler_profiler_cleanup
    [24, 28, 29, 30, 31, 12, 13, 14, 15, 20].all (fun pc =>
      (f.code[pc]?).any fun b =>
        (b.event == "Goto" || b.event == "Switch") && !containsOperand "(*" b) = true := by
  decide +kernel

theorem profiler_cleanup_releases_before_next {trace}
    (path : Walk cupti_profiler_profiler_cleanup 25 trace 2) :
    ∃ b ∈ trace, chipCall "core::sync::atomic::store" "&(*p).busy" b = true :=
  Flow.precedesBy _ _ _ [25, 26, 33] (by decide +kernel) path

theorem profiler_cleanup_releases_host_before_next {trace}
    (path : Walk cupti_profiler_profiler_cleanup 17 trace 6) :
    ∃ b ∈ trace, chipCall "core::sync::atomic::store" "&(*h).busy" b = true :=
  Flow.precedesBy _ _ _ [17, 18, 33] (by decide +kernel) path

theorem profiler_cleanup_first_error_part1 :
    let f := cupti_profiler_profiler_cleanup
    blockMatches f 28 "Switch" [29, 30] ["copy rc; _20 = move _21 == const 0i32"] ∧
    blockMatches f 29 "Goto" [31] ["copy status_11; rc = move _22"] ∧
    blockMatches f 30 "Goto" [31] [] ∧
    blockMatches f 31 "Goto" [2] [] ∧
    blockMatches f 12 "Switch" [13, 14] ["copy rc; _35 = move _36 == const 0i32"] := by
  decide +kernel

theorem profiler_cleanup_first_error_part2 :
    let f := cupti_profiler_profiler_cleanup
    blockMatches f 13 "Goto" [15] ["rc = const 12i32"] ∧
    blockMatches f 14 "Goto" [15] [] ∧
    blockMatches f 15 "Goto" [20] [] ∧
    blockMatches f 20 "Goto" [6] [] ∧
    blockMatches f 8 "rupti_cupti::profiler::finish_cleanup" [9, 33]
      ["copy rc; _0 = finish_cleanup(move _44)"] := by
  decide +kernel

theorem profiler_cleanup_preserves_first_error :
    (cupti_profiler_profiler_cleanup.code[30]?).map (containsOperand "rc =") = some false ∧
    (cupti_profiler_profiler_cleanup.code[14]?).map (containsOperand "rc =") = some false :=
  by decide +kernel

theorem profiler_cleanup_continues_after_error {trace}
    (path : Walk cupti_profiler_profiler_cleanup 28 trace 9) :
    ∃ b ∈ trace, b.event = "core::slice::iter::next" :=
  Flow.precedes _ _ _ [28, 29, 30, 31, 2] (by decide +kernel) path

theorem profiler_cleanup_initialized_only_cleared_on_success :
    let f := cupti_profiler_finish_cleanup
    blockMatches f 0 "Switch" [1, 4] ["copy rc; _2 = move _3 == const 0i32"] ∧
    blockMatches f 1 "core::sync::atomic::store" [2, 3]
      ["&PROFILER_INITIALIZED", "Ordering::SeqCst", "move _5, const false, move _7"] ∧
    blockMatches f 4 "Goto" [5] [] ∧ blockMatches f 5 "Return" [] ["_0 = copy rc"] := by
  decide +kernel

theorem profiler_cleanup_failure_no_store {trace k}
    (path : Walk cupti_profiler_finish_cleanup (branchTarget cupti_profiler_finish_cleanup 0 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "core::sync::atomic::store" :=
  excludes_walk [4, 5] (by decide +kernel) path (by decide +kernel)

theorem profiler_deinitialize_locked_dispatch_part1 :
    let f := cupti_profiler_op_deinitialize
    blockMatches f 7 "core::sync::atomic::swap" [8, 38] ["&(*h).busy", "Ordering::AcqRel", "const true"] ∧
    blockMatches f 8 "Switch" [9, 10] ["if move _25"] ∧
    blockMatches f 13 "core::sync::atomic::swap" [14, 38] ["&(*p).busy", "Ordering::AcqRel", "const true"] ∧
    blockMatches f 14 "Switch" [15, 17] ["if move _35"] := by
  decide +kernel

theorem profiler_deinitialize_locked_dispatch_part2 :
    let f := cupti_profiler_op_deinitialize
    blockMatches f 23 "Switch" [24, 25]
      ["_47 = copy n", "_48 = const 2usize wrap.* read PM_MAX_GPUS; _46 = move _47 == move _48"] ∧
    blockMatches f 24 "rupti_cupti::profiler::profiler_cleanup_locked" [26, 38]
      ["rc = profiler_cleanup_locked()"] ∧
    blockMatches f 25 "Goto" [26] ["rc = const 12i32"] ∧
    blockMatches f 33 "core::sync::atomic::store" [34, 38]
      ["&(*ptr).busy", "Ordering::Release", "const false"] := by
  decide +kernel

theorem profiler_deinitialize_no_reclaim :
    let f := cupti_profiler_profiler_cleanup_locked
    f.code.all (fun b => b.event != "core::sync::atomic::swap") = true ∧
    blockMatches f 14 "rupti_cupti::profiler::cleanup_pm_slot_locked" [15, 20] ["&(*p)"] ∧
    blockMatches f 15 "Switch" [16, 17] ["copy rc; _13 = move _14 == const 0i32"] ∧
    blockMatches f 16 "Goto" [18] ["copy status; rc = move _15"] ∧
    blockMatches f 10 "core::ptr::null_mut" [11, 20] ["&(*h).object"] ∧
    blockMatches f 11 "core::sync::atomic::store" [12, 20] ["Ordering::Release"] ∧
    blockMatches f 8 "rupti_cupti::profiler::finish_cleanup" [9, 20]
      ["copy rc; _0 = finish_cleanup(move _29)"] := by
  decide +kernel

theorem api_finalize_cleanup_status :
    let f := cupti_api_rs_cupti_finalize
    (f.code[10]?).map (chipCall "rupti_cupti::profiler::profiler_cleanup" "rc = profiler_cleanup() -> bb11") = some true ∧
    (f.code[11]?).map (chipCall "Switch" "copy rc; _9 = move _10 != const 0i32; if move _9 -> bb12 else -> bb18") = some true ∧
    blockMatches f 12 "rupti::ring::gate_operand" [13, 48] ["&USERS", "_14 = gate_operand(read REOPEN)"] ∧
    blockMatches f 13 "core::sync::atomic::fetch_and" [14, 48] ["Ordering::AcqRel", "move _12, move _14, move _15"] ∧
    blockMatches f 14 "rupti_cupti::state::inside_store" [15, 48] ["Ordering::Release", "inside_store(const false, move _17)"] ∧
    blockMatches f 15 "rupti_cupti::state::set_last_error" [16, 48] ["_18 = copy rc; _0 = set_last_error(move _18)"] := by
  decide +kernel

theorem api_finalize_failure_preserves_status {trace k}
    (path : Walk cupti_api_rs_cupti_finalize (branchTarget cupti_api_rs_cupti_finalize 11 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::api::reset_finalize_state" &&
      (!containsOperand "_0 =" b || containsOperand "_0 = set_last_error(move _18)" b)) = true :=
  regionAll_walk [12, 13, 14, 15, 16, 17, 48, 49, 52, 53] (by decide +kernel) path (by decide +kernel)

theorem api_finalize_failure_reopens_gate {trace}
    (path : Walk cupti_api_rs_cupti_finalize (branchTarget cupti_api_rs_cupti_finalize 11 true) trace 52) :
    ∃ b ∈ trace, b.event = "core::sync::atomic::fetch_and" :=
  Flow.precedes _ _ _ [12, 13, 48, 49, 53] (by decide +kernel) path

theorem api_finalize_failure_release_before_publication {trace}
    (path : Walk cupti_api_rs_cupti_finalize (branchTarget cupti_api_rs_cupti_finalize 11 true) trace 15) :
    ∃ b ∈ trace, b.event = "rupti_cupti::state::inside_store" :=
  Flow.precedes _ _ _ [12, 13, 14, 48, 49, 53] (by decide +kernel) path

theorem api_finalize_failure_publish_before_return {trace}
    (path : Walk cupti_api_rs_cupti_finalize (branchTarget cupti_api_rs_cupti_finalize 11 true) trace 52) :
    ∃ b ∈ trace, b.event = "rupti_cupti::state::set_last_error" :=
  Flow.precedes _ _ _ [12, 13, 14, 15, 48, 49, 53] (by decide +kernel) path

theorem api_finalize_failure_reopen_before_release :
    Requires cupti_api_rs_cupti_finalize 14 "rupti_cupti::state::inside_store" "core::sync::atomic::fetch_and" :=
  requires_of_cut _ _ _ _ (List.range 14 ++ [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53]) (by decide +kernel) (by decide +kernel)

theorem api_finalize_inside_before_foreign :
    Requires «cupti_api_rs_cupti_finalize» 2 "rupti_cupti::state::foreign_pid" "rupti_cupti::state::inside_or_resolve" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem api_finalize_foreign_before_fork :
    Requires «cupti_api_rs_cupti_finalize» 4 "rupti_cupti::state::in_fork_child" "rupti_cupti::state::foreign_pid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 50, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem api_finalize_fork_before_claim :
    Requires «cupti_api_rs_cupti_finalize» 6 "rupti_cupti::state::claim_user" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 50, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem api_finalize_claim_before_reset_scopes :
    Requires «cupti_api_rs_cupti_finalize» 19 "rupti_cupti::scopes::reset_scopes" "rupti_cupti::state::claim_user" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 50, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem api_finalize_claim_before_profiler :
    Requires «cupti_api_rs_cupti_finalize» 10 "rupti_cupti::profiler::profiler_cleanup" "rupti_cupti::state::claim_user" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 50, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem api_finalize_profiler_before_clear_sites :
    Requires «cupti_api_rs_cupti_finalize» 22 "rupti_cupti::api::clear_all_sites" "rupti_cupti::profiler::profiler_cleanup" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 48, 49, 50, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem api_finalize_clear_sites_before_refresh :
    Requires «cupti_api_rs_cupti_finalize» 23 "rupti_cupti::api::refresh" "rupti_cupti::api::clear_all_sites" :=
  requires_of_cut _ _ _ _ (List.range 23 ++ [48, 49, 50, 51, 52, 53]) (by decide +kernel) (by decide +kernel)

theorem api_finalize_refresh_before_etbl_finalize :
    Requires «cupti_api_rs_cupti_finalize» 36 "rupti_cupti::etbl::etbl_finalize" "rupti_cupti::api::refresh" :=
  requires_of_cut _ _ _ _ (List.range 24 ++ [48, 49, 50, 51, 52, 53]) (by decide +kernel) (by decide +kernel)

theorem api_finalize_etbl_before_poll_graphs :
    Requires «cupti_api_rs_cupti_finalize» 37 "rupti_cupti::graphs::poll_graphs" "rupti_cupti::etbl::etbl_finalize" :=
  requires_of_cut _ _ _ _ (List.range 37 ++ [48, 49, 50, 51, 52, 53]) (by decide +kernel) (by decide +kernel)

theorem api_finalize_poll_before_retire_modules :
    Requires «cupti_api_rs_cupti_finalize» 38 "rupti_cupti::graphs::retire_modules" "rupti_cupti::graphs::poll_graphs" :=
  requires_of_cut _ _ _ _ (List.range 38 ++ [48, 49, 50, 51, 52, 53]) (by decide +kernel) (by decide +kernel)

theorem api_finalize_retire_before_gpu_flush :
    Requires «cupti_api_rs_cupti_finalize» 39 "rupti_cupti::timing::gpu_flush" "rupti_cupti::graphs::retire_modules" :=
  requires_of_cut _ _ _ _ (List.range 39 ++ [48, 49, 50, 51, 52, 53]) (by decide +kernel) (by decide +kernel)

theorem api_finalize_gpu_flush_before_flush_buffers :
    Requires «cupti_api_rs_cupti_finalize» 41 "rupti_cupti::buffers::flush_buffers" "rupti_cupti::timing::gpu_flush" :=
  requires_of_cut _ _ _ _ (List.range 40 ++ [48, 49, 50, 51, 52, 53]) (by decide +kernel) (by decide +kernel)

theorem api_finalize_flush_before_reset_state :
    Requires «cupti_api_rs_cupti_finalize» 42 "rupti_cupti::api::reset_finalize_state" "rupti_cupti::buffers::flush_buffers" :=
  requires_of_cut _ _ _ _ (List.range 42 ++ [48, 49, 50, 51, 52, 53]) (by decide +kernel) (by decide +kernel)

theorem api_finalize_reset_state_before_reopen :
    Requires «cupti_api_rs_cupti_finalize» 44 "core::sync::atomic::fetch_and" "rupti_cupti::api::reset_finalize_state" :=
  requires_of_cut _ _ _ _ (List.range 43 ++ [48, 49, 50, 51, 52, 53]) (by decide +kernel) (by decide +kernel)

theorem api_finalize_profiler_before_reset_scopes :
    Requires «cupti_api_rs_cupti_finalize» 19 "rupti_cupti::scopes::reset_scopes" "rupti_cupti::profiler::profiler_cleanup" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 48, 49, 50, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem api_set_attr_valid_before_fork :
    Requires «cupti_api_rs_cupti_activity_set_attribute» 7 "rupti_cupti::state::in_fork_child" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem api_set_attr_fork_before_bound :
    Requires «cupti_api_rs_cupti_activity_set_attribute» 38 "rupti::activity::buffer_bound" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 52, 53, 54, 55, 56] (by decide +kernel) (by decide +kernel)

theorem api_result_string_valid_before_index :
    Requires «cupti_api_rs_cupti_get_result_string» 2 "rupti::cupti_ops::cupti_result_index" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem api_callback_name_valid_before_cached :
    Requires «cupti_api_rs_cupti_get_callback_name» 16 "rupti_cupti::etbl::etbl_cached_cb_name" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem api_callback_name_cached_before_static :
    Requires «cupti_api_rs_cupti_get_callback_name» 19 "rupti_cupti::cbid_names::cbid_static_name" "rupti_cupti::etbl::etbl_cached_cb_name" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 27, 28, 29, 30, 31] (by decide +kernel) (by decide +kernel)

theorem error_message_validate_before_lookup :
    Requires «cupti_api_rs_cupti_get_error_message» 2 "rupti::cupti_ops::cupti_result_index" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem domains_validate_before_count :
    Requires «cupti_api_rs_cupti_supported_domains» 5 "core::ptr::mut_ptr::write" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem domains_count_before_table :
    Requires «cupti_api_rs_cupti_supported_domains» 7 "core::ptr::mut_ptr::write" "core::ptr::mut_ptr::write" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14] (by decide +kernel) (by decide +kernel)

theorem domains_update_before_status :
    Requires «cupti_api_rs_cupti_enable_all_domains» 1 "rupti_cupti::state::set_last_error" "rupti_cupti::api::set_callbacks" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem callback_state_fork_before_handle :
    Requires «cupti_api_rs_cupti_get_callback_state» 7 "core::sync::atomic::load" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem callback_state_handle_before_bounds :
    Requires «cupti_api_rs_cupti_get_callback_state» 12 "rupti::cupti_ops::callback_query_valid" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem callback_state_bounds_before_bit :
    Requires «cupti_api_rs_cupti_get_callback_state» 15 "rupti_cupti::etbl::etbl_cb_bit" "rupti::cupti_ops::callback_query_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem callback_state_bounds_before_scope :
    Requires «cupti_api_rs_cupti_get_callback_state» 17 "rupti_cupti::scopes::domain_bits" "rupti::cupti_ops::callback_query_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem callback_state_valid_output_before_write :
    Requires «cupti_api_rs_cupti_get_callback_state» 20 "core::ptr::mut_ptr::write" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem subscriber_claim_before_name :
    Requires «cupti_api_subscribe» 30 "rupti_cupti::api::store_subscriber_name" "core::sync::atomic::compare_exchange" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 36, 37, 38, 39, 40, 41] (by decide +kernel) (by decide +kernel)

theorem subscriber_claim_before_conflict :
    Requires «cupti_api_subscribe» 23 "rupti_cupti::api::copy_subscriber_name" "core::sync::atomic::compare_exchange" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 36, 37, 38, 39, 40, 41] (by decide +kernel) (by decide +kernel)

theorem subscriber_name_before_publish :
    Requires «cupti_api_subscribe» 31 "core::sync::atomic::store" "rupti_cupti::api::store_subscriber_name" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 36, 37, 38, 39, 40, 41] (by decide +kernel) (by decide +kernel)

theorem subscriber_output_valid_before_copy :
    Requires «cupti_api_copy_subscriber_name» 18 "core::ptr::mut_ptr::add" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem subscribe_v2_before_status :
    Requires «cupti_api_rs_cupti_subscribe_v2» 1 "rupti_cupti::state::set_last_error" "rupti_cupti::api::subscribe" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem subscribe_before_status :
    Requires «cupti_api_rs_cupti_subscribe» 2 "rupti_cupti::state::set_last_error" "rupti_cupti::api::subscribe" :=
  requires_of_cut _ _ _ _ [0, 1, 4] (by decide +kernel) (by decide +kernel)

theorem context_id_fork_before_registry :
    Requires «cupti_metadata_rs_cupti_get_context_id» 10 "rupti_cupti::registries::uid" "rupti_cupti::ffi::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem context_id_valid_before_registry :
    Requires «cupti_metadata_rs_cupti_get_context_id» 10 "rupti_cupti::registries::uid" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 18, 19] (by decide +kernel) (by decide +kernel)

theorem context_id_registry_before_output :
    Requires «cupti_metadata_rs_cupti_get_context_id» 14 "core::ptr::mut_ptr::write" "rupti_cupti::registries::uid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 19] (by decide +kernel) (by decide +kernel)

theorem flush_delegates_before_return :
    Requires «cupti_state_rs_cupti_activity_flush» 1 "Return" "rupti_cupti::state::rs_cupti_activity_flush_all" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem attr_valid_before_fork :
    Requires «cupti_api_rs_cupti_activity_get_attribute» 5 "rupti_cupti::state::in_fork_child" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem attr_fork_before_size :
    Requires «cupti_api_rs_cupti_activity_get_attribute» 9 "rupti::cupti_ops::activity_attr_size" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 43, 44, 45, 46, 47] (by decide +kernel) (by decide +kernel)

theorem attr_size_before_required_output :
    Requires «cupti_api_rs_cupti_activity_get_attribute» 12 "core::ptr::mut_ptr::write" "rupti::cupti_ops::activity_attr_size" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 43, 44, 45, 46, 47] (by decide +kernel) (by decide +kernel)

theorem attr_size_before_flag :
    Requires «cupti_api_rs_cupti_activity_get_attribute» 22 "core::sync::atomic::load" "rupti::cupti_ops::activity_attr_size" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 43, 44, 45, 46, 47] (by decide +kernel) (by decide +kernel)

theorem attr_size_before_buffer :
    Requires «cupti_api_rs_cupti_activity_get_attribute» 33 "core::sync::atomic::load" "rupti::cupti_ops::activity_attr_size" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 43, 44, 45, 46, 47] (by decide +kernel) (by decide +kernel)

theorem attr_flag_before_output :
    Requires «cupti_api_rs_cupti_activity_get_attribute» 23 "core::ptr::mut_ptr::write" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] (by decide +kernel) (by decide +kernel)

theorem attr_buffer_before_output :
    Requires «cupti_api_rs_cupti_activity_get_attribute» 34 "core::ptr::mut_ptr::write" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] (by decide +kernel) (by decide +kernel)

theorem flush_period_fork_before_store :
    Requires «cupti_api_rs_cupti_activity_flush_period» 4 "core::sync::atomic::store" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem last_error_taken_before_return :
    Requires «cupti_api_rs_cupti_get_last_error» 1 "Return" "rupti_cupti::state::take_last_error" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem last_error_slot_before_clear :
    Requires «cupti_state_take_last_error» 1 "core::sync::atomic::swap" "rupti_cupti::state::last_error_slot" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem last_error_slot_before_store :
    Requires «cupti_state_set_last_error» 2 "core::sync::atomic::store" "rupti_cupti::state::last_error_slot" :=
  requires_of_cut _ _ _ _ [0, 1, 5, 6] (by decide +kernel) (by decide +kernel)

theorem thread_id_fork_before_store :
    Requires «cupti_api_rs_cupti_set_thread_id_type» 6 "core::sync::atomic::store" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem thread_id_valid_before_store :
    Requires «cupti_api_rs_cupti_set_thread_id_type» 6 "core::sync::atomic::store" "rupti::cupti_ops::thread_id_type_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 10, 11] (by decide +kernel) (by decide +kernel)

theorem thread_id_validate_before_load :
    Requires «cupti_api_rs_cupti_get_thread_id_type» 2 "core::sync::atomic::load" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem capability_validate_before_classify :
    Requires «cupti_metadata_rs_cupti_compute_capability_supported» 6 "rupti::cupti_ops::compute_capability_supported" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem capability_classify_before_output :
    Requires «cupti_metadata_rs_cupti_compute_capability_supported» 7 "core::ptr::mut_ptr::write" "rupti::cupti_ops::compute_capability_supported" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13] (by decide +kernel) (by decide +kernel)

theorem device_support_fork_before_lookup :
    Requires «cupti_metadata_rs_cupti_device_supported» 10 "rupti_cupti::metadata::load_dev_attr" "rupti_cupti::ffi::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem device_support_validate_before_lookup :
    Requires «cupti_metadata_rs_cupti_device_supported» 10 "rupti_cupti::metadata::load_dev_attr" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 36, 37] (by decide +kernel) (by decide +kernel)

theorem device_support_lookup_before_major :
    Requires «cupti_metadata_rs_cupti_device_supported» 12 "Indirect" "rupti_cupti::metadata::load_dev_attr" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel)

theorem device_support_attributes_before_classify :
    Requires «cupti_metadata_rs_cupti_device_supported» 20 "rupti::cupti_ops::compute_capability_supported" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel)

theorem device_support_validate_before_fallback :
    Requires «cupti_metadata_rs_cupti_device_supported» 22 "rupti_cupti::metadata::device_in_range" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 36, 37] (by decide +kernel) (by decide +kernel)

theorem virtualization_fork_before_count :
    Requires «cupti_metadata_rs_cupti_device_virtualization_mode» 9 "rupti_cupti::metadata::device_in_range" "rupti_cupti::ffi::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem virtualization_validate_before_count :
    Requires «cupti_metadata_rs_cupti_device_virtualization_mode» 9 "rupti_cupti::metadata::device_in_range" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 22, 23] (by decide +kernel) (by decide +kernel)

theorem virtualization_count_before_output :
    Requires «cupti_metadata_rs_cupti_device_virtualization_mode» 11 "core::ptr::mut_ptr::write" "rupti_cupti::metadata::device_in_range" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem device_count_lookup_before_call :
    Requires «cupti_metadata_device_in_range» 3 "Indirect" "rupti_cupti::ffi::load_driver_sym" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem flag_fork_before_store :
    Requires «cupti_api_set_activity_flag» 5 "core::sync::atomic::store" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem flag_valid_before_store :
    Requires «cupti_api_set_activity_flag» 5 "core::sync::atomic::store" "rupti::cupti_ops::activity_flag_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 8, 9] (by decide +kernel) (by decide +kernel)

theorem base_metrics_group_before_names :
    Requires «cupti_profiler_op_base_metrics» 3 "core::slice::as_ptr" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0, 1, 9] (by decide +kernel) (by decide +kernel)

theorem sub_metrics_group_before_name :
    Requires «cupti_profiler_op_sub_metrics» 6 "rupti_cupti::profiler::read_cstr_bounded" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0, 1, 23] (by decide +kernel) (by decide +kernel)

theorem sub_metrics_lookup_before_output :
    Requires «cupti_profiler_op_sub_metrics» 12 "core::slice::as_ptr" "core::slice::iter::find" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 19, 20, 21, 22, 23] (by decide +kernel) (by decide +kernel)

theorem metric_properties_bounded_name_before_output :
    Requires «cupti_profiler_op_metric_properties» 19 "core::ffi::c_str::as_ptr" "rupti_cupti::profiler::read_cstr_bounded" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem max_metrics_validate_before_chip :
    Requires «cupti_profiler_op_max_metrics» 8 "rupti_cupti::profiler::read_cstr_bounded" "rupti::cupti_ops::profiler_type_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 22] (by decide +kernel) (by decide +kernel)

theorem max_metrics_bounded_name_before_search :
    Requires «cupti_profiler_op_max_metrics» 12 "core::slice::iter::any" "rupti_cupti::profiler::read_cstr_bounded" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 19, 20, 21, 22] (by decide +kernel) (by decide +kernel)

theorem range_check_image_before_null :
    Requires «cupti_profiler_op_range_name» 7 "core::ptr::null" "core::ptr::const_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 10] (by decide +kernel) (by decide +kernel)

theorem all_sync_records_update_before_status :
    Requires «cupti_api_rs_cupti_enable_all_sync_records» 1 "rupti_cupti::state::set_last_error" "rupti_cupti::api::set_activity_flag" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem latency_timestamps_update_before_status :
    Requires «cupti_api_rs_cupti_enable_latency_timestamps» 1 "rupti_cupti::state::set_last_error" "rupti_cupti::api::set_activity_flag" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem launch_attributes_update_before_status :
    Requires «cupti_api_rs_cupti_enable_launch_attributes» 1 "rupti_cupti::state::set_last_error" "rupti_cupti::api::set_activity_flag" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem host_chips_dispatch_before_status :
    Requires «cupti_profiler_rs_host_chips» 4 "rupti_cupti::state::set_last_error" "rupti_cupti::profiler::run_entry" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 6] (by decide +kernel) (by decide +kernel)

theorem host_base_metrics_dispatch_before_status :
    Requires «cupti_profiler_rs_host_base_metrics» 4 "rupti_cupti::state::set_last_error" "rupti_cupti::profiler::run_entry" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 6] (by decide +kernel) (by decide +kernel)

theorem host_sub_metrics_dispatch_before_status :
    Requires «cupti_profiler_rs_host_sub_metrics» 4 "rupti_cupti::state::set_last_error" "rupti_cupti::profiler::run_entry" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 6] (by decide +kernel) (by decide +kernel)

theorem host_metric_properties_dispatch_before_status :
    Requires «cupti_profiler_rs_host_metric_properties» 4 "rupti_cupti::state::set_last_error" "rupti_cupti::profiler::run_entry" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 6] (by decide +kernel) (by decide +kernel)

theorem host_max_metrics_dispatch_before_status :
    Requires «cupti_profiler_rs_host_max_metrics» 4 "rupti_cupti::state::set_last_error" "rupti_cupti::profiler::run_entry" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 6] (by decide +kernel) (by decide +kernel)

theorem host_range_name_dispatch_before_status :
    Requires «cupti_profiler_rs_host_range_name» 4 "rupti_cupti::state::set_last_error" "rupti_cupti::profiler::run_entry" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 6] (by decide +kernel) (by decide +kernel)

end Flow.RuntimeOrder
