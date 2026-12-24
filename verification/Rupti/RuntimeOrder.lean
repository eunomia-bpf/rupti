-- Machine-checked MIR call-ordering proofs on every unsafe OS/FFI/ioctl/atomic/DMA boundary.
-- Complements the Aeneas value-semantics proofs with full-crate Charon ULLBC CFG
-- coverage across all 22 production Rust files under src/ (zero unmodeled files).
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

end Flow.RuntimeOrder
