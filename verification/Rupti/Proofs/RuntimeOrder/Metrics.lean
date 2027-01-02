import Rupti.Proofs.RuntimeOrder.Common

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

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
    (f.code[29]?).map (chipCall "Switch" "_62 = const 31u32 <= copy id; if move _62 -> bb30") = some true ∧
    (f.code[30]?).map (chipCall "Switch" "copy id <= const 34u32; if move _63 -> bb31") = some true ∧
    blockMatches f 31 "Switch" [32, 33] ["copy (*header).session", "& read SESSION_UNBOUNDED", "!= const 0u32"] ∧
    blockMatches f 34 "Switch" [35, 38, 44] ["switch copy id -> 41u32: bb35, 56u32: bb38"] ∧
    blockMatches f 35 "Switch" [36, 37] ["copy (*header).session", "& read SESSION_UNBOUNDED", "!= const 0u32"] ∧
    blockMatches f 32 "Goto" [40] [] ∧ blockMatches f 36 "Goto" [40] [] ∧
    blockMatches f 40 "Goto" [58] ["wrap_risk = const true"] ∧
    blockMatches f 58 "Switch" [59, 61] ["copy wrap_risk; if move _88"] ∧
    blockMatches f 59 "Goto" [60] ["_0 = const 27i32"] := by
  decide +kernel

theorem profiler_lts_rate_always_checks_bound :
    let f := cupti_profiler_select_metrics
    blockMatches f 35 "Switch" [36, 37] ["& read SESSION_UNBOUNDED"] ∧
    blockMatches f 37 "Goto" [42] [] ∧
    blockMatches f 42 "rupti::pma::lts_window_representable" [43, 87]
      ["_76 = copy (*header).peak_lts_sps", "_77 = copy elapsed_ns", "_75 = lts_window_representable"] ∧
    blockMatches f 43 "Goto" [58] ["wrap_risk = ~(move _75)"] := by
  decide +kernel

theorem profiler_window_dispatch :
    let f := cupti_profiler_select_metrics
    (f.code[44]?).map (chipCall "Switch" "switch copy id -> 31u32: bb45, otherwise: bb50") = some true ∧
    (f.code[45]?).map (chipCall "Switch" "_79 = copy (*header).peak_lts_sps; _78 = move _79 != const 0u64") = some true ∧
    (f.code[50]?).map (chipCall "Switch" "const 32u32 <= copy id; if move _64 -> bb51") = some true ∧
    (f.code[51]?).map (chipCall "Switch" "copy id <= const 34u32; if move _65 -> bb52") = some true ∧
    (f.code[52]?).map (chipCall "Switch" "copy (*header).peak_dram_bps; _83 = move _84 != const 0u64") = some true ∧
    (f.code[61]?).map Block.event = some "rupti::pma::eval_formula" := by
  decide +kernel

theorem profiler_lts_window_before_eval {trace}
    (path : Walk cupti_profiler_select_metrics
      (branchTarget cupti_profiler_select_metrics 45 true) trace 61) :
    ∃ b ∈ trace, b.event = "rupti::pma::lts_window_representable" :=
  Flow.precedes _ _ _ [46, 87] (by decide +kernel) path

theorem profiler_dram_window_before_eval {trace}
    (path : Walk cupti_profiler_select_metrics
      (branchTarget cupti_profiler_select_metrics 52 true) trace 61) :
    ∃ b ∈ trace, b.event = "rupti::pma::dram_window_representable" :=
  Flow.precedes _ _ _ [53, 87] (by decide +kernel) path

-- Metric IDs 41 and 56 use the unconditional LTS window check at block 42
-- (after the `41|56` dispatch at block 34), then reach `eval_formula` at 61.
-- The dispatch is a three-way Switch, so the two successors are named
-- directly: ID 41 enters at block 35 and ID 56 at block 38.
theorem profiler_lts_window_41_before_eval {trace}
    (path : Walk cupti_profiler_select_metrics 35 trace 61) :
    ∃ b ∈ trace, (b.event == "rupti::pma::lts_window_representable" ||
      containsOperand "wrap_risk = const true" b) = true :=
  Flow.precedesBy _ (fun b => b.event == "rupti::pma::lts_window_representable" ||
    containsOperand "wrap_risk = const true" b) 61
    [35, 36, 37, 40, 42, 87] (by decide +kernel) path

theorem profiler_lts_window_56_before_eval {trace}
    (path : Walk cupti_profiler_select_metrics 38 trace 61) :
    ∃ b ∈ trace, (b.event == "rupti::pma::lts_window_representable" ||
      containsOperand "wrap_risk = const true" b) = true :=
  Flow.precedesBy _ (fun b => b.event == "rupti::pma::lts_window_representable" ||
    containsOperand "wrap_risk = const true" b) 61
    [38, 39, 40, 41, 42, 87] (by decide +kernel) path

theorem profiler_lts_window_41_56_dispatch :
    let f := cupti_profiler_select_metrics
    blockMatches f 34 "Switch" [35, 38, 44]
      ["switch copy id -> 41u32: bb35, 56u32: bb38, otherwise: bb44"] ∧
    blockMatches f 35 "Switch" [36, 37] ["& read SESSION_UNBOUNDED"] ∧
    blockMatches f 38 "Switch" [39, 41] ["& read SESSION_UNBOUNDED"] ∧
    blockMatches f 41 "Goto" [42] [] ∧
    blockMatches f 42 "rupti::pma::lts_window_representable" [43, 87]
      ["_76 = copy (*header).peak_lts_sps", "_77 = copy elapsed_ns",
       "_75 = lts_window_representable"] := by
  decide +kernel

theorem profiler_window_rejection_no_eval_or_copy {trace k}
    (path : Walk cupti_profiler_select_metrics
      (branchTarget cupti_profiler_select_metrics 58 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti::pma::eval_formula" &&
      b.event != "core::ptr::copy_nonoverlapping") = true :=
  regionAll_walk [59, 60, 68, 70, 72, 78, 86] (by decide +kernel) path (by decide +kernel)

theorem profiler_window_rejection_status :
    let f := cupti_profiler_select_metrics
    (f.code[42]?).map (containsOperand "_75 = lts_window_representable") = some true ∧
    (f.code[43]?).map (containsOperand "wrap_risk = ~(move _75)") = some true ∧
    (f.code[43]?).map Block.next = some [58] ∧
    (f.code[46]?).map (containsOperand "_80 = lts_window_representable") = some true ∧
    (f.code[47]?).map (containsOperand "wrap_risk = ~(move _80)") = some true ∧
    (f.code[47]?).map Block.next = some [49] ∧ (f.code[49]?).map Block.next = some [58] ∧
    (f.code[53]?).map (containsOperand "_85 = dram_window_representable") = some true ∧
    (f.code[54]?).map (containsOperand "wrap_risk = ~(move _85)") = some true ∧
    (f.code[54]?).map Block.next = some [56] ∧ (f.code[56]?).map Block.next = some [58] ∧
    (f.code[58]?).map (chipCall "Switch" "copy wrap_risk; if move _88 -> bb59 else -> bb61") = some true ∧
    (f.code[59]?).map (containsOperand "_0 = const 27i32") = some true := by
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

end Flow.RuntimeOrder
