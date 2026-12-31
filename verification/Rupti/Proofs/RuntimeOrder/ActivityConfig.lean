import Rupti.Proofs.RuntimeOrder.OperandBytes

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

-- Pin the forwarding operands, including the stream and forced-flush bit.
theorem activity_flush_coordinates :
    blockMatches cupti_state_rs_cupti_activity_flush 0 "rupti_cupti::state::flush_scope" [1,3]
      ["copy ctx", "copy stream", "copy flags", "flush_scope(move _5, move _6, move _7)"] ∧
    blockMatches cupti_state_flush_scope 38 "rupti_cupti::buffers::flush_buffers" [39,45]
      ["copy context", "copy stream", "_42 = (move _43, move _44)", "flush_buffers(move _42)"] := by
  decide +kernel

-- A rejected key cannot reach a client copy without testing another key.
theorem activity_filter_branch :
    let f := cupti_buffers_flush_slot
    blockMatches f 26 "rupti_cupti::buffers::selected" [27,57]
      ["copy filter", "copy key", "_59 = selected(move _60, move _61)"] ∧
    blockMatches f 27 "Switch" [28,40] ["if move _59"] := by
  decide +kernel

theorem activity_deadline_branch :
    let f := cupti_periodic_run
    blockMatches f 19 "rupti::cupti_ops::flush_due" [20,29]
      ["copy period", "copy generation", "copy current", "copy now", "copy deadline", "_30 = flush_due"] ∧
    blockMatches f 20 "Switch" [21,25] ["if move _30"] ∧
    blockMatches f 21 "rupti_cupti::state::activity_flush_all_rs" [22,29] ["const 0u32"] := by
  decide +kernel

theorem activity_timestamp_sources :
    blockMatches cupti_timing_gpu_end_rs 4 "core::sync::atomic::load" [5,24] ["&LATENCY_TIMESTAMPS"] ∧
    blockMatches cupti_timing_gpu_end_rs 14 "Goto" [16]
      ["copy entry; (*w).bytes = move _33", "copy submit; (*w).node = move _34"] ∧
    blockMatches cupti_etbl_on_kernel_begin 39 "core::sync::atomic::load" [40,54] ["&LATENCY_TIMESTAMPS"] ∧
    blockMatches cupti_etbl_on_kernel_begin 43 "rupti_cupti::ffi::timestamp" [44,54]
      ["copy (*tls).api_start", "work.bytes = move _86"] := by
  decide +kernel

theorem activity_filter_before_refill :
    Requires cupti_buffers_can_stage 6 "rupti_cupti::buffers::flush_slot" "rupti_cupti::state::drain_filter" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 13, 14] (by decide +kernel) (by decide +kernel)

theorem activity_claim_before_staging :
    Requires cupti_buffers_append_record_rs 46 "rupti_cupti::buffers::can_stage" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 62, 63, 64, 65, 66, 67, 68, 69, 70] (by decide +kernel) (by decide +kernel)

theorem activity_filter_owner :
    Requires cupti_state_flush_scope 17 "rupti_cupti::state::set_drain_filter" "rupti_cupti::state::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 48] (by decide +kernel) (by decide +kernel)

theorem activity_flush_before_finish :
    Requires cupti_state_flush_scope 39 "rupti_cupti::state::finish" "rupti_cupti::buffers::flush_buffers" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 45, 46, 47, 48, 49] (by decide +kernel) (by decide +kernel)

theorem activity_fork_marker_setup :
    Requires cupti_state_install_fork_marker 12 "core::sync::atomic::store" "rupti_cupti::state::madvise" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 8, 14, 15] (by decide +kernel) (by decide +kernel)

theorem activity_fork_marker_read :
    Requires cupti_state_in_fork_child 6 "rupti_cupti::state::on_fork" "core::ptr::mut_ptr::read_volatile" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 9, 10, 11, 12] (by decide +kernel) (by decide +kernel)

theorem activity_controller_claim :
    Requires cupti_periodic_configure 6 "rupti_cupti::periodic::change" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 14, 15, 16] (by decide +kernel) (by decide +kernel)

theorem activity_pin_worker :
    Requires cupti_periodic_change 14 "rupti_cupti::ffi::thread_create" "rupti_cupti::loader::pin_self_noload" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 20, 24, 25, 26, 27, 28] (by decide +kernel) (by decide +kernel)

theorem activity_worker_generation :
    Requires cupti_periodic_change 14 "rupti_cupti::ffi::thread_create" "rupti_cupti::state::generation" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 24, 25, 26, 27, 28] (by decide +kernel) (by decide +kernel)

theorem activity_check_worker_owner :
    Requires cupti_periodic_run 21 "rupti_cupti::state::activity_flush_all_rs" "rupti_cupti::state::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 29] (by decide +kernel) (by decide +kernel)

theorem activity_worker_deadline :
    Requires cupti_periodic_run 21 "rupti_cupti::state::activity_flush_all_rs" "rupti::cupti_ops::flush_due" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 29] (by decide +kernel) (by decide +kernel)

theorem activity_signal_before_join :
    Requires cupti_periodic_join 10 "rupti_cupti::periodic::pthread_tryjoin_np" "core::sync::atomic::store" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem activity_join_before_unpin :
    Requires cupti_periodic_join 15 "rupti_cupti::ffi::dlclose_handle" "rupti_cupti::periodic::pthread_tryjoin_np" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 18, 21, 22] (by decide +kernel) (by decide +kernel)

theorem activity_stop_before_epoch :
    Requires cupti_api_reset_finalize_state 33 "rupti::ring::fork_gen" "rupti_cupti::periodic::stop" :=
  requires_of_cut _ _ _ _ [0, 1, 37] (by decide +kernel) (by decide +kernel)

theorem activity_scope_before_copy :
    Requires cupti_buffers_flush_slot 38 "core::ptr::copy_nonoverlapping" "rupti_cupti::buffers::selected" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 50, 51, 52, 53, 54, 55, 56, 57] (by decide +kernel) (by decide +kernel)

theorem activity_scope_before_retain :
    Requires cupti_buffers_flush_slot 43 "core::ptr::copy" "rupti_cupti::buffers::selected" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 50, 51, 52, 53, 54, 55, 56, 57] (by decide +kernel) (by decide +kernel)

theorem activity_scope_predicate :
    Requires cupti_buffers_selected 1 "Return" "rupti::activity::flush_matches" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem activity_thread_mode :
    Requires cupti_state_record_tid 2 "rupti::cupti_ops::activity_thread_id" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem activity_thread_value :
    Requires cupti_state_record_tid 2 "rupti::cupti_ops::activity_thread_id" "rupti_cupti::state::pthread_self" :=
  requires_of_cut _ _ _ _ [0, 1, 4] (by decide +kernel) (by decide +kernel)

theorem activity_thread_before_enter_callback :
    Requires cupti_dispatch_enter 36 "rupti_cupti::dispatch::invoke_enter_callback" "rupti_cupti::state::record_tid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 40, 41] (by decide +kernel) (by decide +kernel)

theorem activity_thread_before_api :
    Requires cupti_etbl_emit_api_record 3 "rupti_cupti::emit_api_rs" "rupti_cupti::state::record_tid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem activity_launch_before_encoding :
    Requires cupti_emit_work_rs 15 "rupti::activity::kernel_fields" "rupti::activity::encode_work" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 30] (by decide +kernel) (by decide +kernel)

theorem activity_driver_launch_config :
    Requires cupti_dispatch_driver_launch 6 "rupti_cupti::symbols::launch_attributes" "rupti_cupti::dispatch::kernel" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 8, 9] (by decide +kernel) (by decide +kernel)

theorem activity_runtime_launch_config :
    Requires cupti_dispatch_runtime_launch 6 "rupti_cupti::symbols::launch_attributes" "rupti_cupti::dispatch::kernel" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 8, 9] (by decide +kernel) (by decide +kernel)

theorem activity_launch_flag_before_parse :
    Requires cupti_symbols_launch_attributes 5 "rupti_cupti::common::valid" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 30] (by decide +kernel) (by decide +kernel)

theorem activity_cooperative_before_read :
    Requires cupti_symbols_launch_attributes 16 "core::ptr::const_ptr::read" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem activity_cluster_before_read :
    Requires cupti_symbols_launch_attributes 19 "core::ptr::const_ptr::read" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem activity_policy_before_read :
    Requires cupti_symbols_launch_attributes 22 "core::ptr::const_ptr::read" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 27, 28, 29, 30] (by decide +kernel) (by decide +kernel)

theorem activity_latency_before_commit :
    Requires cupti_timing_gpu_end_rs 19 "rupti::timeline::finish_ops" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 22, 23, 24] (by decide +kernel) (by decide +kernel)

theorem activity_sync_mode :
    Requires cupti_dispatch_implicit 1 "rupti::cupti_ops::implicit_sync" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem activity_sync_before_record :
    Requires cupti_dispatch_emit_implicit 4 "rupti_cupti::emit_work_rs" "rupti_cupti::dispatch::implicit" :=
  requires_of_cut _ _ _ _ [0, 1, 8] (by decide +kernel) (by decide +kernel)

theorem activity_sync_before_explicit :
    Requires cupti_etbl_record_api_frame 12 "rupti::hw_stamp::sync_action" "rupti_cupti::dispatch::implicit" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem activity_attr_width_before_span :
    Requires cupti_api_rs_cupti_activity_set_attribute 15 "rupti::ring::valid_span" "rupti::cupti_ops::activity_attr_size" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 65, 66, 67, 68, 69] (by decide +kernel) (by decide +kernel)

theorem activity_attr_span_before_byte :
    Requires cupti_api_rs_cupti_activity_set_attribute 19 "core::ptr::mut_ptr::read" "rupti::ring::valid_span" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 61, 62, 63, 64, 65, 66, 67, 68, 69] (by decide +kernel) (by decide +kernel)

theorem activity_attr_span_before_enum :
    Requires cupti_api_rs_cupti_activity_set_attribute 22 "core::ptr::mut_ptr::read" "rupti::ring::valid_span" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 61, 62, 63, 64, 65, 66, 67, 68, 69] (by decide +kernel) (by decide +kernel)

theorem activity_attr_span_before_word :
    Requires cupti_api_rs_cupti_activity_set_attribute 25 "core::ptr::mut_ptr::read" "rupti::ring::valid_span" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 61, 62, 63, 64, 65, 66, 67, 68, 69] (by decide +kernel) (by decide +kernel)

theorem activity_attr_validate_byte :
    Requires cupti_api_rs_cupti_activity_set_attribute 35 "core::sync::atomic::store" "rupti::cupti_ops::activity_attr_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69] (by decide +kernel) (by decide +kernel)

theorem activity_attr_validate_enum :
    Requires cupti_api_rs_cupti_activity_set_attribute 37 "core::sync::atomic::store" "rupti::cupti_ops::activity_attr_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69] (by decide +kernel) (by decide +kernel)

theorem activity_attr_validate_word :
    Requires cupti_api_rs_cupti_activity_set_attribute 44 "core::sync::atomic::store" "rupti::cupti_ops::activity_attr_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69] (by decide +kernel) (by decide +kernel)

theorem activity_retained_recheck {trace}
    (path : Walk cupti_buffers_flush_slot (branchTarget cupti_buffers_flush_slot 27 false) trace 38) :
    ∃ b ∈ trace, b.event = "rupti_cupti::buffers::selected" :=
  Flow.precedes _ _ _ [18, 19, 20, 21, 22, 23, 24, 25, 26, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 56, 57] (by decide +kernel) path

theorem activity_deadline_recheck {trace}
    (path : Walk cupti_periodic_run (branchTarget cupti_periodic_run 20 false) trace 21) :
    ∃ b ∈ trace, b.event = "rupti::cupti_ops::flush_due" :=
  Flow.precedes _ _ _ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 26, 27, 28, 29] (by decide +kernel) path

theorem activity_no_attrs {trace k}
    (path : Walk cupti_symbols_launch_attributes (branchTarget cupti_symbols_launch_attributes 2 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "core::ptr::const_ptr::add" :=
  excludes_walk [27, 28, 29] (by decide +kernel) path (by decide +kernel)

theorem activity_explicit_only {trace k}
    (path : Walk cupti_dispatch_emit_implicit (branchTarget cupti_dispatch_emit_implicit 2 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::emit_work_rs" :=
  excludes_walk [6, 7] (by decide +kernel) path (by decide +kernel)

theorem activity_no_latency {trace k}
    (path : Walk cupti_etbl_on_kernel_begin (branchTarget cupti_etbl_on_kernel_begin 40 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::ffi::timestamp" :=
  excludes_walk [46, 47, 48, 49, 50, 53, 54] (by decide +kernel) path (by decide +kernel)

end Flow.RuntimeOrder
