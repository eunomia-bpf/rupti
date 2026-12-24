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

theorem pm_stream_drain_validates_before_slice :
    Requires «counters_rupti_pm_stream_drain» 13 "core::slice::raw::from_raw_parts_mut" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem pm_stream_drain_validates_before_access :
    Requires «counters_rupti_pm_stream_drain» 15 "rupti::counters::access" "rupti::common::valid" :=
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
    Requires «cupti_emit_work_rs» 11 "rupti::activity::size" "rupti::activity::encode_work" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15] (by decide +kernel) (by decide +kernel)

theorem cupti_emit_work_sizes_before_ordered :
    Requires «cupti_emit_work_rs» 12 "rupti::activity::buffer_is_ordered_kind" "rupti::activity::size" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15] (by decide +kernel) (by decide +kernel)

theorem cupti_emit_work_ordered_before_append :
    Requires «cupti_emit_work_rs» 13 "rupti_cupti::append_record" "rupti::activity::buffer_is_ordered_kind" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15] (by decide +kernel) (by decide +kernel)

theorem cupti_graph_work_before_cluster :
    Requires «cupti_graph_work_rs» 1 "rupti_cupti::graph_cluster" "rupti::activity::graph_work" :=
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
    Requires «cupti_emit_api» 3 "rupti_cupti::append_record" "rupti::activity::pack_api_records" :=
  requires_of_cut _ _ _ _ [0, 1, 5, 6, 7, 8, 9] (by decide +kernel) (by decide +kernel)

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
    Requires «cupti_timing_gpu_end» 3 "core::cell::get" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0, 1, 9] (by decide +kernel) (by decide +kernel)

theorem cupti_gpu_end_finish_before_release :
    Requires «cupti_timing_gpu_end» 5 "core::sync::atomic::store" "rupti::timeline::finish_ops" :=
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
    Requires «cupti_timing_stamp_decode» 4 "rupti_cupti::emit_work" "rupti::graph::decode_slot" :=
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
    Requires «cupti_timing_hw_emit_raw_rs» 7 "rupti_cupti::emit_work" "rupti::hw_stamp::calibrate_pair" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 10, 11, 12] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_emit_pair_decodes_before_raw :
    Requires «cupti_timing_hw_emit_pair» 2 "rupti_cupti::timing::hw_emit_raw" "rupti::hw_stamp::decode_pair" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_emit_qmd_pair_decodes_before_raw :
    Requires «cupti_timing_hw_emit_qmd_pair» 2 "rupti_cupti::timing::hw_emit_raw" "rupti::hw_stamp::decode_qmd_pair" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_dom3_decode_null_checks_before_decode :
    Requires «cupti_timing_hw_dom3_decode_dims» 3 "rupti::hw_stamp::dom3_decode_dims" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_dom3_decode_decodes_before_write :
    Requires «cupti_timing_hw_dom3_decode_dims» 4 "core::ptr::mut_ptr::write" "rupti::hw_stamp::dom3_decode_dims" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 6, 7] (by decide +kernel) (by decide +kernel)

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
    Requires «cupti_metadata_rs_cupti_device_get_chip_name» 21 "rupti_cupti::metadata::query_chip" "rupti::cupti_ops::chip_query_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 45] (by decide +kernel) (by decide +kernel)

theorem cupti_metadata_chip_name_index_before_cstr :
    Requires «cupti_metadata_rs_cupti_device_get_chip_name» 35 "rupti_cupti::cbid_names::cstr_at" "rupti::cupti_ops::chip_name_index" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 30, 31, 32, 33, 42, 43, 44, 45] (by decide +kernel) (by decide +kernel)

theorem cupti_metadata_device_id_validates_before_begin :
    Requires «cupti_metadata_rs_cupti_get_device_id» 27 "rupti_cupti::ffi::begin" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem cupti_metadata_device_id_begin_before_finish :
    Requires «cupti_metadata_rs_cupti_get_device_id» 45 "rupti_cupti::ffi::finish" "rupti_cupti::ffi::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 48, 49, 50, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem cupti_metadata_device_id_pop_before_clear_ctx :
    Requires «cupti_metadata_rs_cupti_get_device_id» 42 "rupti_cupti::ffi::clear_cached_ctx" "Indirect" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 47, 48, 49, 50, 51, 52, 53] (by decide +kernel) (by decide +kernel)

theorem cupti_metadata_stream_id_validates_before_route :
    Requires «cupti_metadata_rs_cupti_get_stream_id_ex» 10 "rupti::cupti_ops::stream_id_route" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_metadata_graph_id_validates_before_status :
    Requires «cupti_metadata_rs_cupti_get_graph_id» 11 "rupti::cupti_ops::metadata_handle_status" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 16] (by decide +kernel) (by decide +kernel)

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


-- Batch 2 (PR D): Verified CUPTI Profiler & PM Sampling (`cupti/src/profiler.rs`, 62 theorems)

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

theorem profiler_image_info_cap_before_read :
    Requires «cupti_profiler_image_info» 4 "core::ptr::const_ptr::read_unaligned" "rupti_cupti::profiler::capacity_of" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem profiler_image_info_read_before_valid :
    Requires «cupti_profiler_image_info» 5 "rupti::cupti_ops::profiler_image_header_valid" "core::ptr::const_ptr::read_unaligned" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 8, 9, 10, 11, 12] (by decide +kernel) (by decide +kernel)

theorem profiler_read_sample_info_before_offset :
    Requires «cupti_profiler_read_sample» 5 "rupti::cupti_ops::profiler_sample_offset" "rupti_cupti::profiler::image_info" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem profiler_read_sample_offset_before_read :
    Requires «cupti_profiler_read_sample» 10 "core::ptr::const_ptr::read_unaligned" "rupti::cupti_ops::profiler_sample_offset" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 14, 16, 17, 18, 19, 20] (by decide +kernel) (by decide +kernel)

theorem profiler_select_metrics_valid_before_read_cstr :
    Requires «cupti_profiler_select_metrics» 19 "rupti_cupti::profiler::read_cstr_bounded" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 47, 48] (by decide +kernel) (by decide +kernel)

theorem profiler_select_metrics_valid_before_eval :
    Requires «cupti_profiler_select_metrics» 25 "rupti::pma::eval_metric" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 47, 48] (by decide +kernel) (by decide +kernel)

theorem profiler_select_metrics_valid_before_copy_out :
    Requires «cupti_profiler_select_metrics» 42 "core::ptr::copy_nonoverlapping" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 47, 48] (by decide +kernel) (by decide +kernel)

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

theorem profiler_availability_open_before_close :
    Requires «cupti_profiler_op_availability» 8 "rupti_cupti::profiler::close_reader" "rupti_cupti::profiler::open_reader" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem profiler_availability_valid_before_write :
    Requires «cupti_profiler_op_availability» 25 "core::ptr::mut_ptr::write_unaligned" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27, 28, 30, 31, 32, 33] (by decide +kernel) (by decide +kernel)

theorem profiler_enable_open_before_serial :
    Requires «cupti_profiler_op_enable_pm» 11 "rupti_cupti::ffi::next_serial" "rupti_cupti::profiler::open_reader" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 18] (by decide +kernel) (by decide +kernel)

theorem profiler_configure_valid_before_read :
    Requires «cupti_profiler_op_configure_pm» 20 "core::ptr::const_ptr::read_unaligned" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem profiler_configure_read_before_check :
    Requires «cupti_profiler_op_configure_pm» 21 "rupti::cupti_ops::profiler_configure_check" "core::ptr::const_ptr::read_unaligned" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 26, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem profiler_configure_check_before_cfg_borrow :
    Requires «cupti_profiler_op_configure_pm» 24 "core::cell::get" "rupti::cupti_ops::profiler_configure_check" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem profiler_start_valid_plan_before_cfg_borrow :
    Requires «cupti_profiler_op_start_pm» 5 "core::cell::get" "rupti::cupti_ops::profiler_valid_plan" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem profiler_start_valid_plan_before_prev_borrow :
    Requires «cupti_profiler_op_start_pm» 6 "core::cell::get" "rupti::cupti_ops::profiler_valid_plan" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem profiler_start_valid_plan_before_snapshot :
    Requires «cupti_profiler_op_start_pm» 7 "rupti_cupti::profiler::take_snapshot" "rupti::cupti_ops::profiler_valid_plan" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem profiler_start_snapshot_before_mmap :
    Requires «cupti_profiler_op_start_pm» 18 "rupti_cupti::ffi::mmap_anon" "rupti_cupti::profiler::take_snapshot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 46, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem profiler_start_mmap_before_continuous :
    Requires «cupti_profiler_op_start_pm» 40 "rupti_cupti::profiler::start_continuous_backend" "rupti_cupti::ffi::mmap_anon" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 23, 46, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem profiler_continuous_mmap_before_release_on_oom :
    Requires «cupti_profiler_start_continuous_backend» 16 "rupti_cupti::profiler::release_ring" "rupti_cupti::ffi::mmap_anon" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide +kernel) (by decide +kernel)

theorem profiler_continuous_thread_before_release_on_fail :
    Requires «cupti_profiler_start_continuous_backend» 25 "rupti_cupti::profiler::release_ring" "rupti_cupti::ffi::thread_create" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 30, 31] (by decide +kernel) (by decide +kernel)

theorem profiler_stop_worker_before_drain :
    Requires «cupti_profiler_op_stop_pm» 7 "rupti_cupti::profiler::drain_dma_samples" "rupti_cupti::profiler::stop_worker" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 31, 32, 33, 34] (by decide +kernel) (by decide +kernel)

theorem profiler_stop_worker_before_collect :
    Requires «cupti_profiler_op_stop_pm» 28 "rupti_cupti::profiler::collect_sample" "rupti_cupti::profiler::stop_worker" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 31, 32, 33, 34] (by decide +kernel) (by decide +kernel)

theorem profiler_disable_stop_before_release :
    Requires «cupti_profiler_disable_pm_slot» 3 "rupti_cupti::profiler::release_ring" "rupti_cupti::profiler::stop_worker" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem profiler_disable_release_before_close :
    Requires «cupti_profiler_disable_pm_slot» 6 "rupti_cupti::profiler::close_reader" "rupti_cupti::profiler::release_ring" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11, 12] (by decide +kernel) (by decide +kernel)

theorem profiler_disable_clear_config_before_release_object :
    Requires «cupti_profiler_disable_pm_slot» 9 "core::sync::atomic::store" "rupti_cupti::profiler::default" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 11, 12] (by decide +kernel) (by decide +kernel)

theorem profiler_decode_info_before_pull :
    Requires «cupti_profiler_op_decode» 13 "rupti_cupti::profiler::decode_pull_source" "rupti_cupti::profiler::image_info" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 56] (by decide +kernel) (by decide +kernel)

theorem profiler_decode_pull_before_catchup :
    Requires «cupti_profiler_op_decode» 19 "rupti::pma::catch_up" "rupti_cupti::profiler::decode_pull_source" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 51, 52, 53, 54, 55, 56] (by decide +kernel) (by decide +kernel)

theorem profiler_decode_catchup_before_copy :
    Requires «cupti_profiler_op_decode» 30 "rupti_cupti::profiler::copy_sample" "rupti::pma::catch_up" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 51, 52, 53, 54, 55, 56] (by decide +kernel) (by decide +kernel)

theorem profiler_decode_offset_before_copy :
    Requires «cupti_profiler_op_decode» 30 "rupti_cupti::profiler::copy_sample" "rupti::cupti_ops::profiler_sample_offset" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide +kernel) (by decide +kernel)

theorem profiler_decode_catchup_before_write_hdr :
    Requires «cupti_profiler_op_decode» 41 "core::ptr::mut_ptr::write_unaligned" "rupti::pma::catch_up" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 51, 52, 53, 54, 55, 56] (by decide +kernel) (by decide +kernel)

theorem profiler_decode_write_hdr_before_release :
    Requires «cupti_profiler_op_decode» 47 "rupti_cupti::profiler::release_ring" "core::ptr::mut_ptr::write_unaligned" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 51, 52, 53, 54, 55, 56] (by decide +kernel) (by decide +kernel)

theorem profiler_deinit_null_checks_before_unlock :
    Requires «cupti_profiler_op_deinitialize» 33 "core::sync::atomic::store" "core::ptr::const_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 36, 37, 38] (by decide +kernel) (by decide +kernel)

theorem profiler_cleanup_null_checks_before_disable :
    Requires «cupti_profiler_profiler_cleanup» 9 "rupti_cupti::profiler::disable_pm_slot" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 15, 16, 17, 18, 19, 20, 21, 22] (by decide +kernel) (by decide +kernel)

theorem profiler_open_reader_dlopen_before_dlclose :
    Requires «cupti_profiler_open_reader» 19 "rupti_cupti::ffi::dlclose_handle" "rupti_cupti::ffi::dlopen_local_nodelete" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49] (by decide +kernel) (by decide +kernel)

theorem profiler_publish_index_before_seq_store :
    Requires «cupti_profiler_publish_sample» 14 "core::sync::atomic::store" "rupti::pma::index" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 28, 29] (by decide +kernel) (by decide +kernel)

theorem profiler_copy_index_before_copy_out :
    Requires «cupti_profiler_copy_sample» 29 "core::ptr::copy_nonoverlapping" "rupti::pma::index" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 26, 31, 32] (by decide +kernel) (by decide +kernel)

theorem profiler_collect_snapshot_before_deltas :
    Requires «cupti_profiler_collect_sample» 20 "rupti::cupti_ops::profiler_sample_deltas" "rupti_cupti::profiler::take_snapshot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 24] (by decide +kernel) (by decide +kernel)

theorem profiler_collect_deltas_before_publish :
    Requires «cupti_profiler_collect_sample» 21 "rupti_cupti::profiler::publish_sample" "rupti::cupti_ops::profiler_sample_deltas" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24] (by decide +kernel) (by decide +kernel)

theorem profiler_drain_null_check_before_prev_borrow :
    Requires «cupti_profiler_drain_dma_samples» 7 "core::cell::get" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 36, 37, 38, 39, 40, 41] (by decide +kernel) (by decide +kernel)

theorem profiler_drain_deltas_before_publish :
    Requires «cupti_profiler_drain_dma_samples» 25 "rupti_cupti::profiler::publish_sample" "rupti::cupti_ops::profiler_sample_deltas" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41] (by decide +kernel) (by decide +kernel)

theorem profiler_worker_fork_check_before_collect :
    Requires «cupti_profiler_sample_worker» 27 "rupti_cupti::profiler::collect_sample" "rupti_cupti::ffi::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 33, 34, 39] (by decide +kernel) (by decide +kernel)

theorem profiler_worker_sleep_before_catchup :
    Requires «cupti_profiler_sample_worker» 36 "rupti::cupti_ops::profiler_deadline_catchup" "rupti_cupti::ffi::sleep_abs" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 33, 34, 39] (by decide +kernel) (by decide +kernel)

theorem profiler_stop_worker_quit_before_join :
    Requires «cupti_profiler_stop_worker» 9 "rupti_cupti::ffi::thread_join" "core::sync::atomic::store" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16] (by decide +kernel) (by decide +kernel)


-- Batch 3 (PR E1): Verified QMD Hardware Graph-Kernel Timestamping (`cupti/src/qmd.rs`, 62 theorems)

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
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 82, 83, 84, 85, 86, 87, 88] (by decide +kernel) (by decide +kernel)

theorem qmd_entry_acquire_before_disarm :
    Requires «cupti_qmd_qmd_on_graph_kernel» 46 "rupti_cupti::qmd::disarm_if_patched" "rupti_cupti::ffi::qmd_acquire_ring" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 81, 82, 83, 84, 85, 86, 87, 88] (by decide +kernel) (by decide +kernel)

theorem qmd_entry_disarm_before_release :
    Requires «cupti_qmd_qmd_on_graph_kernel» 47 "rupti_cupti::ffi::qmd_release_ring" "rupti_cupti::qmd::disarm_if_patched" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] (by decide +kernel) (by decide +kernel)

theorem qmd_entry_offsets_before_lookup :
    Requires «cupti_qmd_qmd_on_graph_kernel» 64 "rupti_cupti::qmd::lookup_or_fill_cache" "rupti::hw_stamp::qmd_layout_offsets" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] (by decide +kernel) (by decide +kernel)

theorem qmd_entry_lookup_before_patch :
    Requires «cupti_qmd_qmd_on_graph_kernel» 66 "rupti_cupti::qmd::patch_and_write" "rupti_cupti::qmd::lookup_or_fill_cache" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] (by decide +kernel) (by decide +kernel)

theorem qmd_entry_patch_before_finish :
    Requires «cupti_qmd_qmd_on_graph_kernel» 68 "rupti_cupti::qmd::finish_work" "rupti_cupti::qmd::patch_and_write" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] (by decide +kernel) (by decide +kernel)

theorem qmd_entry_acquire_before_release_main :
    Requires «cupti_qmd_qmd_on_graph_kernel» 70 "rupti_cupti::ffi::qmd_release_ring" "rupti_cupti::ffi::qmd_acquire_ring" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 81, 82, 83, 84, 85, 86, 87, 88] (by decide +kernel) (by decide +kernel)


-- PR E2a: cupti/src/dyn_graph.rs (dynamic 64-bank PTX shadow-marker graph backend)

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

end Flow.RuntimeOrder
