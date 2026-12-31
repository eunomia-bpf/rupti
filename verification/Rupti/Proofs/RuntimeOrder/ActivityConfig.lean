import Rupti.Proofs.RuntimeOrder.ActivityCallbacks

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

-- Pin the forwarding operands, including the stream and forced-flush bit.
theorem activity_flush_coordinates :
    blockMatches cupti_state_rs_cupti_activity_flush 0 "rupti_cupti::state::flush_scope" [1,3]
      ["_5 = copy ctx", "_6 = copy stream", "_7 = copy flags", "_4 = flush_scope(move _5, move _6, move _7)"] ∧
    blockMatches cupti_state_flush_scope 42 "rupti_cupti::buffers::flush_buffers" [43,55]
      ["_66 = copy context", "_67 = copy stream", "_65 = (move _66, move _67)", "flush_buffers(move _65)"] := by
  decide +kernel

-- A rejected key cannot reach a client copy without testing another key.
theorem activity_filter_branch :
    let f := cupti_buffers_flush_slot
    blockMatches f 23 "rupti_cupti::buffers::selected" [24,52]
      ["_53 = copy filter", "_54 = copy key", "_52 = selected(move _53, move _54)"] ∧
    blockMatches f 24 "Switch" [25,37] ["if move _52"] := by
  decide +kernel

theorem activity_deadline_branch :
    let f := cupti_periodic_run
    blockMatches f 19 "rupti::cupti_ops::flush_due" [20,29]
      ["_31 = copy period", "_32 = copy generation", "_33 = copy current", "_34 = copy now",
       "_35 = copy deadline", "_30 = flush_due(move _31, move _32, move _33, move _34, move _35)"] ∧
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
    Requires cupti_buffers_append_record_rs 69 "rupti_cupti::buffers::can_stage" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 86, 87, 88, 89, 90, 91, 92] (by decide +kernel) (by decide +kernel)

theorem activity_filter_owner :
    Requires cupti_state_flush_scope 20 "rupti_cupti::state::set_drain_filter" "rupti_cupti::state::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 58] (by decide +kernel) (by decide +kernel)

theorem activity_flush_before_finish :
    Requires cupti_state_flush_scope 43 "rupti_cupti::state::finish" "rupti_cupti::buffers::flush_buffers" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59] (by decide +kernel) (by decide +kernel)

theorem activity_fork_marker_setup :
    Requires cupti_state_install_fork_marker 12 "core::sync::atomic::store" "rupti_cupti::state::madvise" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 8, 14, 15] (by decide +kernel) (by decide +kernel)

theorem activity_fork_marker_read :
    Requires cupti_state_in_fork_child 6 "rupti_cupti::state::on_fork" "core::ptr::mut_ptr::read_volatile" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 9, 10, 11] (by decide +kernel) (by decide +kernel)

-- Null, wiped (after on_fork), and intact markers all reach the same load at bb9.
theorem activity_fork_generation :
    let f := cupti_state_in_fork_child
    blockMatches f 0 "core::sync::atomic::load" [1, 11]
      ["_3 = &FORK_MARKER", "_2 = &(*_3)", "_4 = core::sync::atomic::Ordering::Acquire",
       "marker = core::sync::atomic::", "(move _2, move _4)"] ∧
    blockMatches f 1 "core::ptr::mut_ptr::is_null" [2, 11]
      ["_6 = copy marker", "_5 = core::ptr::mut_ptr::", "is_null<u8>(move _6)"] ∧
    blockMatches f 2 "Switch" [3, 4] ["if move _5"] ∧
    blockMatches f 3 "Goto" [9] ["goto bb9"] ∧
    blockMatches f 4 "core::ptr::mut_ptr::read_volatile" [5, 11]
      ["_9 = copy marker", "_8 = read_volatile<u8>", "(move _9)"] ∧
    blockMatches f 5 "Switch" [6, 8] ["_7 = move _8 == const 0u8", "if move _7"] ∧
    blockMatches f 6 "rupti_cupti::state::on_fork" [7, 11] ["on_fork()"] ∧
    blockMatches f 7 "Goto" [9] ["goto bb9"] ∧
    blockMatches f 8 "Goto" [9] ["goto bb9"] ∧
    blockMatches f 9 "core::sync::atomic::load" [10, 11]
      ["_13 = &GENERATION", "_12 = &(*_13)", "_14 = core::sync::atomic::Ordering::Relaxed",
       "_11 = core::sync::atomic::", "(move _12, move _14)"] ∧
    blockMatches f 10 "Return" [] ["_0 = move _11 == read core::num::{u32}::MAX", "return;"] := by
  decide +kernel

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
    Requires cupti_periodic_join 16 "rupti_cupti::periodic::pthread_tryjoin_np" "core::sync::atomic::store" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 27, 31] (by decide +kernel) (by decide +kernel)

theorem activity_join_before_unpin :
    Requires cupti_periodic_join 21 "rupti_cupti::ffi::dlclose_handle" "rupti_cupti::periodic::pthread_tryjoin_np" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 26, 27, 30, 31] (by decide +kernel) (by decide +kernel)

theorem activity_stop_before_reset :
    Requires cupti_api_rs_cupti_finalize 48 "rupti_cupti::api::reset_finalize_state" "rupti_cupti::periodic::stop" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 70, 71, 72, 73, 74, 75] (by decide +kernel) (by decide +kernel)

theorem activity_scope_before_copy :
    Requires cupti_buffers_flush_slot 35 "core::ptr::copy_nonoverlapping" "rupti_cupti::buffers::selected" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 47, 48, 49, 50, 51, 52] (by decide +kernel) (by decide +kernel)

theorem activity_scope_before_retain :
    Requires cupti_buffers_flush_slot 40 "core::ptr::copy" "rupti_cupti::buffers::selected" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 47, 48, 49, 50, 51, 52] (by decide +kernel) (by decide +kernel)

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

-- Tie the extracted slot table to the pointer load and the frame used at exit.
theorem activity_stream_argument :
    let f := cupti_etbl_api_stream
    blockMatches f 4 "rupti::activity::etbl_stream_arg_slot" [5, 38]
      ["_10 = copy domain", "_11 = copy id", "slot = etbl_stream_arg_slot(move _10, move _11)"] ∧
    blockMatches f 5 "Switch" [6, 16] ["_13 = copy slot", "_12 = move _13 >= const 0i32", "if move _12"] ∧
    blockMatches f 6 "core::ptr::const_ptr::add" [7, 38]
      ["_16 = copy args", "_18 = copy slot", "_17 = cast<usize>(move _18)", "(move _16, move _17)"] ∧
    blockMatches f 7 "core::ptr::mut_ptr::is_null" [8, 38] ["raw = copy (*_15)", "_21 = copy raw"] ∧
    blockMatches f 8 "Switch" [9, 13] ["if move _20"] ∧
    blockMatches f 13 "Goto" [14] ["goto bb14"] ∧
    blockMatches f 14 "Goto" [15] ["_19 = copy raw"] ∧
    blockMatches f 15 "Goto" [35] ["(*out) = move _19", "_0 = const true"] := by
  decide +kernel

theorem activity_stream_frame :
    let f := cupti_etbl_init_outer_stream
    let g := cupti_etbl_record_api_frame
    blockMatches f 1 "rupti_cupti::etbl::api_stream" [2, 43]
      ["_7 = copy domain", "_8 = copy norm_cbid", "_9 = copy (*cb).function_params", "_11 = &mut api_s"] ∧
    blockMatches f 2 "Switch" [3, 22] ["if move _6"] ∧
    blockMatches f 3 "Switch" [4, 10] ["_12 = copy api_s", "(*tls).api_stream_handle = move _12"] ∧
    blockMatches g 42 "Switch" [43, 45]
      ["frame_stream = copy (*tls).api_stream_handle", "_69 = copy di", "_68 = move _69 != const 0usize"] ∧
    blockMatches g 43 "rupti_cupti::etbl::api_stream" [44, 60]
      ["_72 = copy pub_dom", "_73 = copy norm_cbid", "_74 = copy (*cb).function_params", "_76 = &mut frame_stream"] ∧
    blockMatches g 46 "Assert" [47, 60] ["_77 = copy frame_stream", "_78 = copy di"] ∧
    blockMatches g 47 "core::convert::num::from" [48, 60] ["(*tls).frame_stream[copy _78] = move _77"] := by
  decide +kernel

theorem activity_sync_skips_capture_leaf :
    let f := cupti_etbl_capture_leaf
    blockMatches f 6 "rupti::activity::etbl_sync_stream_arg_slot" [7, 39]
      ["_10 = copy domain", "_11 = copy id", "_9 = etbl_sync_stream_arg_slot(move _10, move _11)"] ∧
    blockMatches f 7 "Switch" [8, 10] ["_8 = move _9 >= const 0i32", "if move _8"] ∧
    blockMatches f 8 "Goto" [9] ["goto bb9"] ∧
    blockMatches f 9 "Goto" [38] ["goto bb38"] ∧
    blockMatches f 38 "Return" [] ["return;"] := by
  decide +kernel

theorem activity_capture_update :
    let f := cupti_dispatch_capture_change_call_mut
    blockMatches cupti_dispatch_capture_change 0 "core::sync::atomic::try_update" [1, 2]
      ["_5 = &CAPTURE_DEPTH", "_9 = &rc", "_10 = &begin", "_0: move _9, _1: move _10"] ∧
    blockMatches f 0 "rupti::activity::capture" [1, 3]
      ["_5 = copy depth", "_6 = copy (*(*_1)._0)", "_7 = copy (*(*_1)._1)", "next = capture(move _5, move _6, move _7)"] ∧
    blockMatches f 1 "core::bool::then_some" [2, 3]
      ["_9 = copy next", "_10 = copy depth", "_8 = move _9 != move _10", "_11 = copy next", "(move _8, move _11)"] := by
  decide +kernel

theorem activity_saturating_drops :
    let f := cupti_buffers_count_drops
    blockMatches f 7 "core::sync::atomic::store" [8, 20]
      ["_32 = &DROPS", "move _31, read core::num::{usize}::MAX, move _33"] ∧
    blockMatches f 11 "core::num::saturating_add" [12, 20]
      ["_18 = copy prev", "_19 = copy count", "saturating_add(move _18, move _19)"] ∧
    blockMatches f 12 "core::sync::atomic::compare_exchange" [13, 20]
      ["_22 = &DROPS", "_23 = copy prev", "_24 = copy next", "move _21, move _23, move _24"] := by
  decide +kernel

theorem activity_private_frame_entry :
    let f := cupti_etbl_record_api_frame
    blockMatches f 40 "rupti_cupti::state::current_record_tid" [41, 60]
      ["_64 = current_record_tid()"] ∧
    blockMatches f 41 "Assert" [42, 60] ["_65 = copy di", "_66 = copy _65 < const 4usize"] ∧
    blockMatches f 42 "Switch" [43, 45] ["(*tls).api_tid[copy _65] = move _64"] := by
  decide +kernel

theorem activity_private_frame_exit :
    let f := cupti_etbl_on_api_exit
    blockMatches f 49 "Switch" [50, 52]
      ["_106 = copy d; _105 = move _106 < const 4u32; if move _105"] ∧
    blockMatches f 50 "Assert" [51, 81] ["_107 = copy di", "_108 = copy _107 < const 4usize"] ∧
    blockMatches f 51 "Goto" [54] ["_104 = copy (*tls).api_tid[copy _107]"] ∧
    blockMatches f 54 "rupti_cupti::etbl::ctx_uid" [55, 81] ["_110 = copy corr_id"] ∧
    blockMatches f 55 "rupti_cupti::etbl::emit_api_record" [56, 81]
      ["emit_api_record(move _99, move _100, move _101, move _102, move _103, move _104, move _110, move _111, move _112, move _113)"] := by
  decide +kernel

theorem activity_thread_capture_before_frame :
    Requires cupti_etbl_record_api_frame 53 "rupti_cupti::etbl::extract_sync_args" "rupti_cupti::state::current_record_tid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 59, 60] (by decide +kernel) (by decide +kernel)

theorem activity_launch_before_encoding :
    Requires cupti_emit_work_rs 22 "rupti::activity::kernel_fields" "rupti::activity::encode_work" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 37] (by decide +kernel) (by decide +kernel)

theorem activity_driver_launch_config :
    Requires cupti_dispatch_driver_launch 6 "rupti_cupti::symbols::launch_attributes" "rupti_cupti::dispatch::kernel" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 8, 9] (by decide +kernel) (by decide +kernel)

theorem activity_runtime_launch_config :
    Requires cupti_dispatch_runtime_launch 6 "rupti_cupti::symbols::launch_attributes" "rupti_cupti::dispatch::kernel" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 8, 9] (by decide +kernel) (by decide +kernel)

theorem activity_launch_flag_before_parse :
    Requires cupti_symbols_launch_attributes 5 "rupti_cupti::common::valid" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 36] (by decide +kernel) (by decide +kernel)

theorem activity_cooperative_before_read :
    Requires cupti_symbols_launch_attributes 19 "core::ptr::const_ptr::read" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 33, 34, 35, 36] (by decide +kernel) (by decide +kernel)

theorem activity_cluster_before_read :
    Requires cupti_symbols_launch_attributes 22 "core::ptr::const_ptr::read" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 33, 34, 35, 36] (by decide +kernel) (by decide +kernel)

theorem activity_policy_before_read :
    Requires cupti_symbols_launch_attributes 25 "core::ptr::const_ptr::read" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 33, 34, 35, 36] (by decide +kernel) (by decide +kernel)

theorem activity_latency_before_commit :
    Requires cupti_timing_gpu_end_rs 19 "rupti::timeline::finish_ops" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 22, 23, 24] (by decide +kernel) (by decide +kernel)

theorem activity_sync_mode :
    Requires cupti_dispatch_implicit 6 "rupti::cupti_ops::implicit_sync" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem activity_sync_before_record :
    Requires cupti_dispatch_emit_implicit 5 "rupti_cupti::emit_work_rs" "rupti_cupti::dispatch::implicit" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 8, 9, 10, 11] (by decide +kernel) (by decide +kernel)

theorem activity_sync_before_explicit :
    Requires cupti_etbl_record_api_frame 12 "rupti::hw_stamp::sync_action" "rupti_cupti::dispatch::implicit" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] (by decide +kernel) (by decide +kernel)

theorem activity_attr_width_before_span :
    Requires cupti_api_rs_cupti_activity_set_attribute 16 "rupti::ring::valid_span" "rupti::cupti_ops::activity_attr_size" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem activity_attr_span_before_byte :
    Requires cupti_api_rs_cupti_activity_set_attribute 20 "core::ptr::mut_ptr::read" "rupti::ring::valid_span" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 43, 44, 45, 46, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem activity_attr_span_before_enum :
    Requires cupti_api_rs_cupti_activity_set_attribute 23 "core::ptr::mut_ptr::read" "rupti::ring::valid_span" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 43, 44, 45, 46, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem activity_attr_span_before_word :
    Requires cupti_api_rs_cupti_activity_set_attribute 26 "core::ptr::mut_ptr::read" "rupti::ring::valid_span" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 43, 44, 45, 46, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem activity_attr_validate_byte :
    Requires cupti_api_rs_cupti_activity_set_attribute 32 "core::sync::atomic::store" "rupti::cupti_ops::activity_attr_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem activity_attr_validate_enum :
    Requires cupti_api_rs_cupti_activity_set_attribute 34 "core::sync::atomic::store" "rupti::cupti_ops::activity_attr_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem activity_attr_validate_word :
    Requires cupti_api_rs_cupti_activity_set_attribute 37 "core::sync::atomic::store" "rupti::cupti_ops::activity_attr_valid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] (by decide +kernel) (by decide +kernel)

theorem activity_retained_recheck {trace}
    (path : Walk cupti_buffers_flush_slot (branchTarget cupti_buffers_flush_slot 24 false) trace 35) :
    ∃ b ∈ trace, b.event = "rupti_cupti::buffers::selected" :=
  Flow.precedes _ _ _ [15, 16, 17, 18, 19, 20, 21, 22, 23, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52] (by decide +kernel) path

theorem activity_deadline_recheck {trace}
    (path : Walk cupti_periodic_run (branchTarget cupti_periodic_run 20 false) trace 21) :
    ∃ b ∈ trace, b.event = "rupti::cupti_ops::flush_due" :=
  Flow.precedes _ _ _ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 26, 27, 28, 29] (by decide +kernel) path

theorem activity_no_attrs {trace k}
    (path : Walk cupti_symbols_launch_attributes (branchTarget cupti_symbols_launch_attributes 2 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "core::ptr::const_ptr::add" :=
  excludes_walk [33, 34, 35] (by decide +kernel) path (by decide +kernel)

theorem activity_explicit_only {trace k}
    (path : Walk cupti_dispatch_emit_implicit (branchTarget cupti_dispatch_emit_implicit 3 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::emit_work_rs" :=
  excludes_walk [7, 10, 11] (by decide +kernel) path (by decide +kernel)

theorem activity_no_latency {trace k}
    (path : Walk cupti_etbl_on_kernel_begin (branchTarget cupti_etbl_on_kernel_begin 40 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::ffi::timestamp" :=
  excludes_walk [46, 47, 48, 49, 50, 53, 54] (by decide +kernel) path (by decide +kernel)

theorem activity_selected_coordinates :
    let f := cupti_buffers_selected
    blockMatches f 0 "rupti::activity::flush_matches" [1, 2]
      ["_3 = copy filter._0", "_4 = copy filter._1", "_5 = copy key._0", "_6 = copy key._1", "_0 = flush_matches(move _3, move _4, move _5, move _6)"] := by
  decide +kernel

theorem activity_controller_edges :
    let f := cupti_periodic_configure
    blockMatches f 3 "core::sync::atomic::swap" [4, 12]
      ["_7 = &CONTROL; _6 = &(*_7)", "_8 = core::sync::atomic::Ordering::Acquire", "_5 = core::sync::atomic::", "move _6, const true, move _8"] ∧
    blockMatches f 4 "Switch" [5, 6]
      ["if move _5 -> bb5 else -> bb6"] ∧
    blockMatches f 5 "Goto" [9]
      ["result = const 12i32"] ∧
    blockMatches f 6 "rupti_cupti::periodic::change" [7, 12]
      ["_10 = copy ms; rc = change(move _10)"] ∧
    blockMatches f 7 "core::sync::atomic::store" [8, 12]
      ["_13 = &CONTROL; _12 = &(*_13)", "_14 = core::sync::atomic::Ordering::Release", "move _12, const false, move _14"] ∧
    blockMatches f 8 "Goto" [9]
      ["result = copy rc"] ∧
    blockMatches f 9 "rupti_cupti::state::finish" [10, 12] ["fake_read(result)"] ∧
    blockMatches f 10 "Drop" [11, 16] ["_0 = copy result"] := by
  decide +kernel

theorem activity_busy_controller {trace k}
    (path : Walk cupti_periodic_configure (branchTarget cupti_periodic_configure 4 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::periodic::change" :=
  excludes_walk [5, 9, 10, 11, 12, 13, 15, 16] (by decide +kernel) path (by decide +kernel)

theorem activity_join_edges :
    let f := cupti_periodic_join
    blockMatches f 0 "rupti_cupti::state::in_fork_child" [1, 31]
      ["_1 = rupti_cupti::state::in_fork_child()"] ∧
    blockMatches f 1 "Switch" [2, 3]
      ["if move _1"] ∧
    blockMatches f 2 "Goto" [27]
      ["_0 = const 12i32"] ∧
    blockMatches f 3 "core::sync::atomic::store" [4, 31]
      ["_4 = &PERIOD; _3 = &(*_4)", "_5 = core::sync::atomic::Ordering::Release", "move _3, const 0u32, move _5"] ∧
    blockMatches f 4 "core::sync::atomic::load" [5, 31]
      ["_8 = &THREAD; _7 = &(*_8)", "thread = core::sync::atomic::", "(move _7, move _9)"] ∧
    blockMatches f 5 "Switch" [6, 7]
      ["_11 = copy thread; _10 = move _11 == const 0usize; if move _10"] ∧
    blockMatches f 6 "Goto" [26] ["_0 = const 0i32"] ∧
    blockMatches f 7 "rupti_cupti::periodic::pthread_self" [8, 31]
      ["_13 = copy thread", "_14 = rupti_cupti::periodic::pthread_self()"] ∧
    blockMatches f 8 "Switch" [9, 10]
      ["_12 = move _13 == move _14; if move _12"] ∧
    blockMatches f 9 "Goto" [26]
      ["_0 = const 12i32"] ∧
    blockMatches f 10 "core::iter::traits::collect::into_iter" [11, 31]
      ["end: const 200i32"] ∧
    blockMatches f 14 "Goto" [27]
      ["_0 = const 12i32"] ∧
    blockMatches f 15 "core::ptr::null_mut" [16, 31]
      ["_23 = copy thread"] ∧
    blockMatches f 16 "rupti_cupti::periodic::pthread_tryjoin_np" [17, 31]
      ["rc = pthread_tryjoin_np(move _23, move _24)"] ∧
    blockMatches f 17 "Switch" [18, 23]
      ["_26 = copy rc; _25 = move _26 == const 0i32; if move _25 -> bb18 else -> bb23"] ∧
    blockMatches f 18 "core::sync::atomic::store" [19, 31]
      ["_29 = &THREAD; _28 = &(*_29)", "move _28, const 0usize, move _30"] ∧
    blockMatches f 19 "core::ptr::null_mut" [20, 31]
      ["_34 = &PIN; _33 = &(*_34)", "_35 = null_mut"] ∧
    blockMatches f 20 "core::sync::atomic::swap" [21, 31]
      ["_32 = core::sync::atomic::", "move _33, move _35, move _36"] ∧
    blockMatches f 21 "rupti_cupti::ffi::dlclose_handle" [22, 31]
      ["dlclose_handle(move _32)"] ∧
    blockMatches f 22 "Goto" [25]
      ["_0 = const 0i32"] ∧
    blockMatches f 23 "Switch" [24, 28]
      ["_38 = copy rc; _37 = move _38 != const 16i32; if move _37"] ∧
    blockMatches f 24 "Goto" [25]
      ["_0 = const 12i32"] := by
  dsimp only [blockMatches]
  literal_ops cupti_periodic_join
  decide +kernel

theorem activity_join_budget :
    let f := cupti_periodic_join
    blockMatches f 11 "Goto" [12] ["iter = move _15"] ∧
    blockMatches f 12 "core::iter::range::next" [13, 31]
      ["_20 = &mut iter; _19 = &two-phase-mut (*_20)", "_18 = impl_Iterator_for_Range::next", "(move _19)"] ∧
    blockMatches f 13 "Switch" [14, 15, 30]
      ["_21 = @discriminant(_18); switch move _21 -> 0isize: bb14, 1isize: bb15"] ∧
    blockMatches f 28 "rupti_cupti::periodic::sleep" [29, 31] ["sleep(const 1000000u64)"] ∧
    blockMatches f 29 "Goto" [12] ["goto bb12"] ∧
    blockMatches f 27 "Return" [] ["return;"] := by
  decide +kernel

theorem activity_no_child_join {trace k}
    (path : Walk cupti_periodic_join (branchTarget cupti_periodic_join 1 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::periodic::pthread_tryjoin_np" :=
  excludes_walk [2, 27] (by decide +kernel) path (by decide +kernel)

theorem activity_no_self_join {trace k}
    (path : Walk cupti_periodic_join (branchTarget cupti_periodic_join 8 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::periodic::pthread_tryjoin_np" :=
  excludes_walk [9, 26, 27] (by decide +kernel) path (by decide +kernel)

-- Even on a retry, the path from a failed join to unpin must retest the join.
theorem activity_join_retry {trace}
    (path : Walk cupti_periodic_join (branchTarget cupti_periodic_join 17 false) trace 21) :
    ∃ b ∈ trace, b.event = "rupti_cupti::periodic::pthread_tryjoin_np" :=
  Flow.precedes _ _ _ [12, 13, 14, 15, 16, 23, 24, 25, 26, 27, 28, 29, 30, 31] (by decide +kernel) path

theorem activity_stop_edges :
    let f := cupti_periodic_stop
    blockMatches f 0 "rupti_cupti::state::in_fork_child" [1, 5]
      ["_1 = rupti_cupti::state::in_fork_child()"] ∧
    blockMatches f 1 "Switch" [2, 3]
      ["if move _1"] ∧
    blockMatches f 2 "Goto" [4]
      ["_0 = const 12i32"] ∧
    blockMatches f 3 "rupti_cupti::periodic::join" [4, 5]
      ["_0 = join()"] := by
  decide +kernel

theorem activity_priority_decode :
    let f := cupti_symbols_launch_attributes
    blockMatches f 17 "Switch" [18, 21, 24, 27, 30]
      ["_33 = copy (*a).id; switch copy _33", "8u32: bb27"] ∧
    blockMatches f 27 "core::ptr::const_ptr::cast" [28, 36]
      ["_46 = copy value", "_45 = core::ptr::const_ptr::", "u32>", "(move _46)"] ∧
    blockMatches f 28 "core::ptr::const_ptr::read" [29, 36]
      ["_44 = core::ptr::const_ptr::", "read<u32>", "(move _45)"] ∧
    blockMatches f 29 "Goto" [30]
      ["_43 = Option::Some { _0: move _44 }; storage_dead(_44); priority = move _43"] := by
  decide +kernel

theorem activity_priority_presence :
    let f := cupti_symbols_launch_attributes
    blockMatches f 11 "rupti::activity::launch_flags" [12, 36]
      ["_49 = copy cooperative", "_50 = copy policy", "_48 = launch_flags(move _49, move _50)"] ∧
    blockMatches f 12 "core::option::is_some" [13, 36]
      ["_54 = &priority; _53 = is_some", "(move _54)"] ∧
    blockMatches f 13 "core::convert::num::from" [14, 36]
      ["_52 = impl_From_bool_for_u32::from(move _53)"] ∧
    blockMatches f 14 "core::option::unwrap_or" [15, 36]
      ["_51 = move _52 wrap.<< const 16i32", "flags = move _48 | move _51",
       "_56 = copy flags", "_58 = copy priority; _57 =", "(move _58, const 0u32)"] ∧
    blockMatches f 15 "Goto" [35] ["_0 = (move _55, move _56, move _57)"] := by
  dsimp only [blockMatches]
  literal_ops cupti_symbols_launch_attributes
  decide +kernel

theorem activity_priority_output :
    let f := cupti_emit_work_rs
    blockMatches f 9 "Switch" [10, 11]
      ["_30 = copy (*w_1).graph; _29 = move _30 == const 0u32; if move _29"] ∧
    blockMatches f 10 "Goto" [12]
      ["_32 = copy (*w_1).event", "_33 = const 1u32 wrap.<< const 16i32; _31 = move _32 & move _33",
       "_28 = move _31 != const 0u32"] ∧
    blockMatches f 11 "Goto" [12] ["_28 = const false"] ∧
    blockMatches f 12 "rupti::activity::launch_priority" [13, 37]
      ["_34 = copy (*w_1).detail", "_35 = copy kext.priority",
       "_27 = launch_priority(move _28, move _34, move _35)"] ∧
    blockMatches f 13 "rupti::activity::set_kernel" [14, 37] ["kext.priority = move _27"] ∧
    blockMatches f 14 "Goto" [16] ["w_8 = &packet"] ∧
    blockMatches f 16 "rupti::activity::encode_work" [17, 37]
      ["_43 = &(*w_8)", "_48 = &kext; _47 = &(*_48)", "(move _43, move _44, move _45, move _46, move _47)"] ∧
    blockMatches f 22 "rupti::activity::kernel_fields" [23, 37]
      ["_57 = copy (*input).event; _56 = move _57 & const 65535u32",
       "kernel_fields(move _53, move _54, move _55, move _56)"] := by
  dsimp only [blockMatches]
  literal_ops cupti_emit_work_rs
  decide +kernel

theorem activity_force_coordinates :
    let f := cupti_state_flush_scope
    blockMatches f 32 "rupti_cupti::etbl::etbl_drain" [33, 55]
      ["_42 = copy flags; _41 = move _42 & const 1u32; storage_dead(_42); _40 = move _41 != const 0u32", "etbl_drain(move _40)"] ∧
    blockMatches f 33 "rupti_cupti::timing::gpu_flush" [34, 55]
      ["_45 = copy context", "_46 = copy stream", "_44 = (move _45, move _46)", "_49 = copy flags; _48 = move _49 & const 1u32; storage_dead(_49); _47 = move _48 != const 0u32", "gpu_flush(const false, move _44, move _47)"] ∧
    blockMatches f 34 "rupti_cupti::graphs::poll_graphs" [35, 55]
      ["_52 = copy context", "_53 = copy stream", "_51 = (move _52, move _53)", "_56 = copy flags; _55 = move _56 & const 1u32; storage_dead(_56); _54 = move _55 != const 0u32", "poll_graphs(const false, move _51, move _54)"] := by
  decide +kernel

theorem activity_sync_success :
    let f := cupti_dispatch_emit_implicit
    blockMatches f 0 "Switch" [1, 9]
      ["_3 = copy (*c).api.result; _2 = move _3 == const 0i32; if move _2"] := by
  decide +kernel

theorem activity_failed_implicit {trace k}
    (path : Walk cupti_dispatch_emit_implicit (branchTarget cupti_dispatch_emit_implicit 0 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::emit_work_rs" :=
  excludes_walk [9, 10, 11] (by decide +kernel) path (by decide +kernel)

-- The stream used by the selector is also the one written to the record.
theorem activity_graph_node_scope :
    let f := cupti_dyn_graph_emit_bank_records
    blockMatches f 30 "Switch" [31, 32]
      ["_76 = copy w.stream", "_75 = move _76 != const 0u32", "if move _75"] ∧
    blockMatches f 31 "Goto" [33] ["strm = copy w.stream"] ∧
    blockMatches f 32 "Goto" [33] ["strm = copy (*launch).stream"] ∧
    blockMatches f 33 "rupti_cupti::buffers::selected" [34, 90]
      ["_78 = copy filter", "_80 = copy (*launch).context", "_81 = copy strm",
       "_79 = (move _80, move _81)", "_77 = selected(move _78, move _79)"] ∧
    blockMatches f 34 "Switch" [35, 85] ["if move _77"] ∧
    blockMatches f 85 "Goto" [87] ["retained = const true"] ∧
    blockMatches f 12 "Goto" [84] ["_167 = copy retained", "_0 = ~(move _167)"] ∧
    blockMatches f 54 "rupti_cupti::graph_work_rs" [55, 90]
      ["_136 = copy strm", "(move _132, move _134, move _135, move _136)"] := by
  decide +kernel

theorem activity_graph_cached_row :
    let f := cupti_dyn_graph_emit_bank_records
    blockMatches f 16 "rupti_cupti::dyn_graph::bank_is_cached" [17, 90]
      ["_53 = &(*ds).cached", "_54 = copy bank_6", "_51 = bank_is_cached"] ∧
    blockMatches f 18 "Switch" [19, 20]
      ["_57 = copy (*word)", "_58 = copy bit", "_56 = move _57 & move _58",
       "_55 = move _56 != const 0u64", "if move _55"] ∧
    blockMatches f 19 "Goto" [88] ["goto bb88"] ∧
    blockMatches f 88 "Goto" [10] ["goto bb10"] ∧
    blockMatches f 35 "rupti_cupti::dyn_graph::bank_is_cached" [36, 90]
      ["_84 = &(*ds).cached", "_85 = copy bank_6", "_82 = bank_is_cached"] ∧
    blockMatches f 36 "Switch" [37, 38] ["if move _82"] ∧
    blockMatches f 37 "Goto" [44] ["goto bb44"] ∧
    blockMatches f 38 "core::option::is_some_and" [39, 90]
      ["_89 = &(*ds)", "_90 = &bank_6", "_91 = &raw", "_86 = is_some_and"] ∧
    blockMatches cupti_dyn_graph_emit_bank_records_call_once 0 "rupti_cupti::dyn_graph::copy_bank" [1, 2]
      ["_7 = copy f", "(move _4, move _5, move _6, move _7)"] ∧
    blockMatches f 39 "Switch" [40, 77] ["if move _86"] ∧
    blockMatches f 42 "rupti_cupti::dyn_graph::bank_set_cached" [43, 90]
      ["_103 = &mut (*ds).cached", "_104 = copy bank_6", "_101 = bank_set_cached"] ∧
    blockMatches f 43 "Goto" [44] ["goto bb44"] ∧
    blockMatches f 44 "core::cmp::impls::min" [45, 90] ["_105 = copy bit", "(*word) = copy (*word) | move _105"] := by
  decide +kernel

theorem activity_graph_wrapped_head :
    let f := cupti_dyn_graph_drain_selected
    blockMatches cupti_dyn_graph_DYN_BANKS 0 "Return" [] ["_0 = read STAMP_REPLAY_CAP"] ∧
    blockMatches f 30 "core::num::wrapping_add" [31, 46]
      ["_60 = copy head", "_61 = copy j", "wrapping_add(move _60, move _61)"] ∧
    blockMatches f 31 "core::bool::then_some" [32, 46]
      ["_58 = cast<usize>(move _59)", "_62 = read DYN_BANKS wrap.- const 1usize",
       "bank_57 = move _58 & move _62", "_65 = copy bank_57", "_67 = copy filter", "_69 = copy entered"] ∧
    blockMatches f 32 "rupti_cupti::dyn_graph::emit_bank_records" [33, 46]
      ["_63 = emit_bank_records", "(move _64, move _65, move _66, move _67, move _68)"] ∧
    blockMatches f 33 "Switch" [34, 41] ["if move _63"] ∧
    blockMatches f 41 "Goto" [23] ["goto bb23"] ∧
    blockMatches f 36 "Switch" [37, 39]
      ["_78 = copy (*ds).ring.head", "_77 = cast<usize>(move _78)", "_79 = copy bank_57",
       "_76 = move _77 == move _79", "if move _76"] ∧
    blockMatches f 37 "rupti_cupti::timing::stamp_shift_rs" [38, 46]
      ["_82 = &mut (*ds).ring", "(move _81, const false)"] := by
  decide +kernel

theorem activity_destroy_context_only :
    let f := cupti_dispatch_driver_metadata
    blockMatches f 4 "Switch" [5, 7, 9, 11, 14, 21, 24] ["1u8: bb5"] ∧
    blockMatches f 5 "rupti_cupti::registries::forget_context" [6, 27]
      ["_8 = copy (*p)", "_7 = cast_with_exposed<*mut c_void>(move _8)", "forget_context(move _7)"] ∧
    blockMatches f 6 "Goto" [25] ["goto bb25"] ∧
    blockMatches f 25 "Goto" [26] ["goto bb26"] ∧
    blockMatches f 26 "Return" [] ["return;"] := by
  decide +kernel

-- The runtime frame enters the same timing hook as the driver frame.
theorem activity_runtime_graph_launch :
    let f := cupti_etbl_on_api_enter
    let g := cupti_etbl_runtime_exit_hooks
    blockMatches f 37 "Switch" [38, 39] ["311u32: bb38, 312u32: bb38"] ∧
    blockMatches f 38 "Goto" [40] ["_70 = const true"] ∧
    blockMatches f 40 "Switch" [41, 44] ["if move _70"] ∧
    blockMatches f 41 "rupti_cupti::etbl::graph_begin_launch" [42, 61]
      ["_72 = copy domain", "_73 = copy norm_cbid", "(move _72, move _73, move _74, move _75, move _76)"] ∧
    blockMatches g 0 "Switch" [1, 2] ["311u32: bb1, 312u32: bb1"] ∧
    blockMatches g 1 "Goto" [3] ["_6 = const true"] ∧
    blockMatches g 3 "Switch" [4, 6] ["if move _6"] ∧
    blockMatches g 4 "rupti_cupti::etbl::graph_end_launch" [5, 72]
      ["_8 = copy rc", "graph_end_launch(move _8)"] := by
  decide +kernel

theorem activity_graph_launch_owner :
    let f := cupti_etbl_graph_begin_launch
    let g := cupti_etbl_graph_end_launch
    blockMatches f 0 "Switch" [1, 2]
      ["_7 = copy (*tls).g_launch_depth", "_6 = move _7 != const 0u32", "if move _6"] ∧
    blockMatches f 1 "Goto" [70] ["goto bb70"] ∧
    blockMatches f 70 "Return" [] ["return;"] ∧
    blockMatches f 9 "core::ptr::null_mut" [10, 71]
      ["_23 = copy (*tls).depth", "(*tls).g_launch_depth = move _23"] ∧
    blockMatches g 2 "Switch" [3, 4]
      ["_6 = copy (*tls).g_launch_depth", "_7 = copy (*tls).depth", "_5 = move _6 != move _7", "if move _5"] ∧
    blockMatches g 3 "Goto" [18] ["goto bb18"] ∧
    blockMatches g 18 "Return" [] ["return;"] ∧
    blockMatches g 4 "Switch" [5, 9] ["(*tls).g_launch_depth = const 0u32"] := by
  decide +kernel

theorem activity_graph_copy_retry :
    let f := cupti_dyn_graph_emit_bank_records
    blockMatches f 39 "Switch" [40, 77] ["if move _86"] ∧
    blockMatches cupti_dyn_graph_emit_bank_records_PromotedConst 0 "Return" []
      ["_1 = (const 0u32, const 0u32)", "_0 = &_1"] ∧
    blockMatches f 77 "core::tuple::ne" [78, 90]
      ["_93 = &filter", "_168 = read rupti_cupti::dyn_graph::emit_bank_records::{promoted_const}",
       "_94 = &(*_168)", "_92 = impl_PartialEq_tuple_for_tuple::ne", "(move _93, move _94)"] ∧
    blockMatches f 78 "Switch" [79, 80] ["if move _92"] ∧
    blockMatches f 79 "Goto" [82] ["_0 = const false"] ∧
    blockMatches f 80 "rupti_cupti::ffi::dyn_lost_graph" [81, 90] ["dyn_lost_graph()"] ∧
    blockMatches f 81 "Goto" [82] ["_0 = const true"] ∧
    blockMatches f 82 "Goto" [83] ["goto bb83"] ∧
    blockMatches f 83 "Goto" [84] ["goto bb84"] ∧
    blockMatches f 84 "Return" [] ["return;"] := by
  decide +kernel

theorem activity_ptx_undelivered :
    let f := cupti_ptx_graph_drain_stamps_inner
    let pred := cupti_ptx_graph_undelivered_call_mut
    blockMatches f 10 "Switch" [11, 12] ["if move _23"] ∧
    blockMatches f 12 "rupti_cupti::ptx_graph::undelivered" [13, 75]
      ["_28 = &(*ts)", "_29 = copy count", "_27 = undelivered", "(move _28, move _29)"] ∧
    blockMatches f 13 "rupti_cupti::ffi::dyn_count_drops" [14, 75] ["dyn_count_drops(move _27)"] ∧
    blockMatches pred 0 "Assert" [1, 2]
      ["_8 = copy (*(*_1)._1)", "_9 = copy j", "_7 = move _8 wrap.+ move _9",
       "_10 = read STAMP_REPLAYS wrap.- const 1usize", "_6 = move _7 & move _10"] ∧
    blockMatches pred 1 "Return" []
      ["_5 = copy (*(*_1)._0).work[copy _6].kind", "_0 = move _5 != const 0u32"] := by
  decide +kernel

theorem activity_handle_namespaces :
    let f := cupti_registries_mapped_id
    let g := cupti_registries_forget_context
    blockMatches cupti_registries_context_id 0 "rupti_cupti::registries::mapped_id" [1, 2]
      ["_3 = HandleKind::Context", "mapped_id(move _2, move _3, const false)"] ∧
    blockMatches cupti_registries_uid 6 "rupti_cupti::registries::mapped_id" [7, 9]
      ["_10 = HandleKind::Object", "mapped_id(move _9, move _10, const false)"] ∧
    blockMatches f 28 "core::cmp::PartialEq::ne" [29, 60]
      ["_64 = &(*slot_49).kind", "_65 = &kind", "_63 = core::cmp::PartialEq::ne", "(move _64, move _65)"] ∧
    blockMatches f 29 "Switch" [30, 31] ["if move _63"] ∧
    blockMatches f 30 "Goto" [15] ["goto bb15"] ∧
    blockMatches f 31 "rupti::activity::lookup_handle" [32, 60] ["_68 = copy key"] ∧
    blockMatches g 25 "rupti_cupti::scopes::retire_context" [26, 31]
      ["_49 = copy ctx", "retire_context(move _49)"] ∧
    blockMatches g 26 "rupti_cupti::registries::mapped_id" [27, 31]
      ["_52 = HandleKind::DefaultStream", "mapped_id(move _51, move _52, const true)"] ∧
    blockMatches g 27 "rupti_cupti::registries::mapped_id" [28, 31]
      ["_55 = HandleKind::Context", "mapped_id(move _54, move _55, const true)"] := by
  decide +kernel

end Flow.RuntimeOrder
