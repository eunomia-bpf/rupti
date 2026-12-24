-- Machine-checked MIR call-ordering proofs on every unsafe OS/FFI/ioctl/atomic/DMA boundary.
-- Complements the Aeneas value-semantics proofs with full-crate Charon ULLBC CFG
-- coverage across all 24 production Rust files under src/ and cupti/src/ (zero unmodeled files).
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
    Requires «cupti_graph_work» 1 "rupti_cupti::graph_cluster" "rupti::activity::graph_work" :=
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
    Requires «cupti_timing_hw_emit_raw» 2 "rupti_cupti::timing::acquire_hw_clock" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_emit_raw_locks_before_cell :
    Requires «cupti_timing_hw_emit_raw» 3 "core::cell::get" "rupti_cupti::timing::acquire_hw_clock" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 10, 11, 12] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_emit_raw_unlocks_before_calibrate :
    Requires «cupti_timing_hw_emit_raw» 5 "rupti::hw_stamp::calibrate_pair" "core::sync::atomic::store" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 10, 11, 12] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_emit_raw_calibrates_before_emit :
    Requires «cupti_timing_hw_emit_raw» 7 "rupti_cupti::emit_work" "rupti::hw_stamp::calibrate_pair" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 10, 11, 12] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_emit_pair_decodes_before_raw :
    Requires «cupti_timing_hw_emit_pair» 2 "rupti_cupti::timing::hw_emit_raw" "rupti::hw_stamp::decode_pair" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_hw_emit_qmd_pair_decodes_before_raw :
    Requires «cupti_timing_hw_emit_qmd_pair» 2 "rupti_cupti::timing::hw_emit_raw" "rupti::hw_stamp::decode_qmd_pair" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_graph_ready_per_node_before_bracket :
    Requires «cupti_timing_graph_ready» 2 "rupti::graph::scale::bracket" "rupti::graph::scale::per_node" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem cupti_graph_ready_bracket_before_slice :
    Requires «cupti_timing_graph_ready» 6 "core::slice::raw::from_raw_parts" "rupti::graph::scale::bracket" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 10, 11, 12, 13] (by decide +kernel) (by decide +kernel)

theorem cupti_graph_ready_slice_before_words :
    Requires «cupti_timing_graph_ready» 7 "rupti::graph::ready_words" "core::slice::raw::from_raw_parts" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13] (by decide +kernel) (by decide +kernel)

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

end Flow.RuntimeOrder
