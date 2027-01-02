import Rupti.Proofs.RuntimeOrder.Common

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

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
    blockMatches f 7 "Switch" [8, 43] ["copy (*ctrl).running; if move _16"] ∧
    blockMatches f 8 "Switch" [9, 28] ["copy (*ctrl).dma_stream; if move _17"] ∧
    blockMatches f 9 "Switch" [27, 10] ["copy (*ctrl).dma_terminal; if move _18"] ∧
    blockMatches f 10 "Switch" [11, 22] ["copy (*ctrl).peaks_ok"] ∧
    blockMatches f 11 "core::option::is_none" [12, 45] ["&(*cfg).reader.stream_stop_gen"] ∧
    blockMatches f 12 "Switch" [13, 14] ["if move _20"] ∧
    blockMatches f 13 "Goto" [17] [] := by
  decide +kernel

theorem profiler_worker_ownership_dispatch_part2 :
    let f := cupti_profiler_stop_worker
    blockMatches f 14 "Switch" [22, 15] ["copy disabling; if move _22"] ∧
    blockMatches f 15 "Switch" [16, 21]
      ["copy (*ctrl).config.mask", "_24 = move _25 & read PM_PEAK_SLOT_MASK",
       "_23 = move _24 != const 0u32; if move _23"] ∧
    blockMatches f 16 "Goto" [17] [] ∧
    blockMatches f 17 "rupti_cupti::profiler::collector_status" [18, 45]
      ["&(*ctrl)", "status = collector_status"] ∧
    blockMatches f 18 "Switch" [19, 20] ["copy status", "_29 = move _30 != const 0i32; if move _29"] ∧
    blockMatches f 19 "Goto" [25] ["_0 = copy status"] := by
  decide +kernel

-- With a saved identity and no checked callback, even SM-only Stop takes this edge.
theorem profiler_identity_before_unchecked_stop {trace}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 8 true) trace 18) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::collector_status" :=
  Flow.precedes _ _ _ [9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 32, 33, 42, 43, 44, 45]
    (by decide +kernel) path

theorem profiler_busy_or_lost_no_hardware_stop {trace k}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 18 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [19, 25, 32, 33, 44] (by decide +kernel) path (by decide +kernel)

theorem profiler_generation_bound_sm_stop_no_query {trace k}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 15 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::collector_status" :=
  excludes_walk [21, 22, 23, 24, 25, 26, 27, 32, 33, 42, 43, 44, 45]
    (by decide +kernel) path (by decide +kernel)

theorem profiler_generation_bound_disable_no_query {trace k}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 14 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::collector_status" :=
  excludes_walk [22, 23, 24, 25, 26, 27, 32, 33, 42, 43, 44, 45]
    (by decide +kernel) path (by decide +kernel)

theorem profiler_worker_stop_status :
    let f := cupti_profiler_stop_worker
    blockMatches f 22 "rupti_cupti::profiler::stop_stream" [23, 45] ["&(*cfg).reader"] ∧
    blockMatches f 23 "Switch" [24, 26] ["_37 = copy rc", "_36 = move _37 != const 0i32; if move _36"] ∧
    blockMatches f 24 "Goto" [25] ["_0 = copy rc"] ∧
    blockMatches f 42 "Goto" [43] ["(*ctrl).stopped = const true",
      "_50 = copy (*ctrl).dma_stream", "_52 = copy (*ctrl).dma_terminal",
      "(*ctrl).dma_more = move _50 & move _51", "(*ctrl).running = const false"] ∧
    blockMatches f 43 "Goto" [44] ["_0 = const 0i32"] := by
  decide +kernel

-- Only streams that have not reported a terminal gap still require a provider Stop.
theorem profiler_dma_stop_check_before_idle {trace}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 9 false) trace 42) :
    ∃ b ∈ trace, chipCall "Switch" "_37 = copy rc; _36 = move _37 != const 0i32" b = true :=
  Flow.precedesBy _ _ _ [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 32, 33, 44, 45]
    (by decide +kernel) path

private def returnsStatusUnchanged (b : Block) : Bool :=
  (b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b &&
    (!containsOperand "_0 =" b || containsOperand "_0 = copy rc" b)

-- A mismatched collector returns 27 along this suffix, before any output or cursor write.
theorem profiler_decode_error_preserves_samples {trace k}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 36 true) trace k) :
    ∀ b ∈ trace, (returnsStatusUnchanged b && !containsOperand "header." b) = true :=
  regionAll_walk [37, 38, 77, 79, 80] (by decide +kernel) path (by decide +kernel)

theorem profiler_failed_dma_stop_keeps_running {trace k}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 23 true) trace k) :
    ∀ b ∈ trace, returnsStatusUnchanged b = true :=
  regionAll_walk [24, 25, 32, 33, 44] (by decide +kernel) path (by decide +kernel)

theorem counter_disarm_strict_status :
    let f := counter_ops_disarm_stream_units_ops
    blockMatches f 0 "Switch" [1, 2] ["_6 = copy count", "_5 = move _6 == const 0usize", "if move _5 -> bb1 else -> bb2"] ∧
    blockMatches f 1 "Goto" [5] ["_0 = const 0i32"] ∧
    blockMatches f 2 "rupti::rm_proto::empty" [3, 6] ["_7 = &two-phase-mut (*os)", "_8 = copy profiler", "_9 = &(*armed)", "_10 = copy count", "_11 = rupti::rm_proto::{Batch}::empty(const 0u32) -> bb3 (unwind: bb6)"] ∧
    blockMatches f 3 "rupti::counter_ops::disarm_batches" [4, 6] ["_0 = disarm_batches<'12, '13, O>[TraitClause0, TraitClause1](move _7, move _8, move _9, move _10, move _11) -> bb4 (unwind: bb6)"] := by
  decide +kernel

theorem counter_disarm_batches_strict :
    let f := counter_ops_disarm_batches
    blockMatches f 0 "Switch" [1, 2] ["_7 = copy count", "_6 = move _7 > read MAX_ARMED", "if move _6 -> bb1 else -> bb2"] ∧
    blockMatches f 1 "Goto" [11] ["_0 = const -22i32"] ∧
    blockMatches f 3 "rupti::counter_ops::append_disarm_writes" [4, 14] ["_10 = &mut batch", "_9 = &two-phase-mut (*_10)", "_11 = &(*armed)", "_12 = copy count", "_8 = append_disarm_writes<'17, '18>(move _9, move _11, move _12) -> bb4 (unwind: bb14)"] ∧
    blockMatches f 4 "rupti::counter_ops::exec_batch_ops" [5, 14] ["_14 = &two-phase-mut (*os)", "_15 = copy profiler", "_17 = &mut batch", "_16 = &two-phase-mut (*_17)", "rc = exec_batch_ops<'25, '26, O>[TraitClause0, TraitClause1](move _14, move _15, move _16, const true) -> bb5 (unwind: bb14)"] ∧
    blockMatches f 5 "rupti::counter_ops::disarm_remainder" [6, 14] ["_19 = copy count", "_18 = disarm_remainder(move _19) -> bb6 (unwind: bb14)"] ∧
    blockMatches f 6 "Switch" [7, 8] ["count = move _18", "_21 = copy rc", "_20 = move _21 != const 0i32", "if move _20 -> bb7 else -> bb8"] ∧
    blockMatches f 7 "Goto" [10] [] ∧
    blockMatches f 8 "Switch" [9, 12] ["_23 = copy count", "_22 = move _23 == const 0usize", "if move _22 -> bb9 else -> bb12"] ∧
    blockMatches f 10 "Goto" [11] ["_0 = copy rc"] ∧
    blockMatches f 12 "rupti::rm_proto::empty" [13, 14] ["_24 = rupti::rm_proto::{Batch}::empty(const 0u32) -> bb13 (unwind: bb14)"] ∧
    blockMatches f 13 "Goto" [3] ["batch = move _24"] := by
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
    blockMatches f 7 "Switch" [8, 31] ["_27 = copy rec.kind", "_26 = move _27 == const 1u8", "if move _26 -> bb8 else -> bb31"] ∧
    blockMatches f 8 "Switch" [9, 11] ["_29 = copy rec.timestamp_ns", "_30 = copy (*acc).min_ts", "_28 = move _29 < move _30", "if move _28 -> bb9 else -> bb11"] ∧
    blockMatches f 11 "Switch" [12, 17] ["_33 = copy (*acc).has_pending", "if move _33 -> bb12 else -> bb17"] ∧
    blockMatches f 12 "rupti::pma::complete_tick" [13, 63] ["_36 = &(*acc).tick", "_35 = &(*_36)", "_34 = complete_tick<'49>(move _35) -> bb13 (unwind: bb63)"] ∧
    blockMatches f 13 "Switch" [14, 15] ["if move _34 -> bb14 else -> bb15"] ∧
    blockMatches f 15 "core::num::saturating_add" [16, 63] ["(*acc).overflow_pending = const true", "_37 = copy off", "_0 = core::num::{u64}::saturating_add(move _37, const 32u64) -> bb16 (unwind: bb63)"] ∧
    blockMatches f 16 "Goto" [50] [] ∧
    blockMatches f 31 "Switch" [32, 56] ["_68 = copy rec.kind", "_67 = move _68 == const 2u8", "if move _67 -> bb32 else -> bb56"] ∧
    blockMatches f 32 "Switch" [33, 51] ["_69 = copy (*acc).has_pending", "if move _69 -> bb33 else -> bb51"] ∧
    blockMatches f 33 "rupti::pma::accept_packet" [34, 63] ["_72 = &mut (*acc).tick", "_71 = &two-phase-mut (*_72)", "_74 = &rec", "_73 = &(*_74)", "_75 = copy (*acc).required", "_70 = accept_packet<'56, '57>(move _71, move _73, move _75) -> bb34 (unwind: bb63)"] ∧
    blockMatches f 34 "Switch" [35, 48] ["if move _70 -> bb35 else -> bb48"] ∧
    blockMatches f 35 "rupti::pma::pma_record_apply" [36, 63] ["_79 = &mut (*acc).cur_words", "_78 = &two-phase-mut (*_79)", "_81 = &rec", "_80 = &(*_81)", "_77 = pma_record_apply<'68, '69>(move _78, move _80) -> bb36 (unwind: bb63)"] ∧
    blockMatches f 48 "core::num::saturating_add" [49, 63] ["(*acc).overflow_pending = const true", "_76 = copy off", "_0 = core::num::{u64}::saturating_add(move _76, const 32u64) -> bb49 (unwind: bb63)"] ∧
    blockMatches f 49 "Goto" [50] [] := by
  decide +kernel

theorem counter_drain_late_trigger :
    let f := counter_ops_drain_span_ops
    blockMatches f 17 "Switch" [18, 26] ["_38 = copy (*acc).has_pending", "if move _38 -> bb18 else -> bb26"] ∧
    blockMatches f 21 "rupti::pma::begin_tick" [22, 63] ["(*emitted) = move _49", "_52 = copy rec.seq", "_53 = copy (*acc).required", "_54 = copy (*acc).tpcs", "_51 = begin_tick(move _52, move _53, move _54) -> bb22 (unwind: bb63)"] ∧
    blockMatches f 22 "core::num::saturating_add" [23, 63] ["(*acc).tick = move _51", "(*acc).cur_sm0_parts = const 0u32", "_55 = copy (*acc).cur_ts", "(*acc).prev_ts = move _55", "_56 = copy rec.timestamp_ns", "(*acc).cur_ts = move _56", "(*acc).has_pending = const true", "_58 = copy off", "_57 = core::num::{u64}::saturating_add(move _58, const 32u64) -> bb23 (unwind: bb63)"] ∧
    blockMatches f 26 "rupti::pma::begin_tick" [27, 63] ["_60 = copy rec.seq", "_61 = copy (*acc).required", "_62 = copy (*acc).tpcs", "_59 = begin_tick(move _60, move _61, move _62) -> bb27 (unwind: bb63)"] ∧
    blockMatches f 27 "core::num::saturating_add" [28, 63] ["(*acc).tick = move _59", "(*acc).cur_sm0_parts = const 0u32", "_63 = copy (*acc).cur_ts", "(*acc).prev_ts = move _63", "_64 = copy rec.timestamp_ns", "(*acc).cur_ts = move _64", "(*acc).has_pending = const true", "_66 = copy off", "_65 = core::num::{u64}::saturating_add(move _66, const 32u64) -> bb28 (unwind: bb63)"] := by
  decide +kernel

theorem counter_drain_delayed_counter :
    let f := counter_ops_drain_span_ops
    blockMatches f 51 "Switch" [52, 53] ["_97 = copy (*acc).cur_ts", "_96 = move _97 != const 0u64", "if move _96 -> bb52 else -> bb53"] ∧
    blockMatches f 52 "Goto" [54] ["(*acc).overflow_pending = const true", "full = const true"] ∧
    blockMatches f 53 "Goto" [54] [] ∧
    blockMatches f 54 "Goto" [55] [] ∧
    blockMatches f 55 "Goto" [57] [] := by
  decide +kernel

theorem counter_drain_delayed_counter_stops :
    let f := counter_ops_drain_span_ops
    blockMatches f 57 "core::num::saturating_add" [58, 63] ["_99 = copy off", "_98 = core::num::{u64}::saturating_add(move _99, const 32u64) -> bb58 (unwind: bb63)"] ∧
    blockMatches f 58 "Goto" [59] ["off = move _98"] ∧
    blockMatches f 59 "Goto" [1] [] ∧
    blockMatches f 1 "Switch" [61, 2] ["_12 = copy full", "if move _12 -> bb61 else -> bb2"] ∧
    blockMatches f 61 "Goto" [62] ["_0 = copy off"] ∧
    blockMatches f 62 "Return" [] ["return"] := by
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

end Flow.RuntimeOrder
