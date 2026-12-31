import Rupti.Proofs.RuntimeOrder.Common

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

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
    blockMatches f 0 "Switch" [1, 5] ["_5 = copy (*client).stream.has_pending", "if move _5 -> bb1 else -> bb5"] ∧
    blockMatches f 1 "rupti::pma::complete_tick" [2, 21] ["_8 = &(*client).stream.tick", "_7 = &(*_8)", "_6 = complete_tick<'28>(move _7) -> bb2 (unwind: bb21)"] ∧
    blockMatches f 2 "Switch" [3, 4] ["if move _6 -> bb3 else -> bb4"] ∧
    blockMatches f 4 "Goto" [12] ["(*client).stream.overflow_pending = const true"] ∧
    blockMatches f 5 "Switch" [6, 11] ["_9 = copy (*client).stream.has_pending", "if move _9 -> bb6 else -> bb11"] ∧
    blockMatches f 6 "core::slice::get_mut" [7, 21] ["_11 = &two-phase-mut (*out) with_metadata(read out.metadata)", "_12 = copy (*emitted)", "(move _11, move _12) -> bb7 (unwind: bb21)"] ∧
    blockMatches f 7 "Switch" [8, 10] ["_13 = @discriminant(_10)", "switch move _13 -> 1isize: bb8, otherwise: bb10"] ∧
    blockMatches f 8 "core::num::saturating_add" [9, 21] ["slot = move (_10 as variant Option::Some)._0", "_16 = copy (*client).stream.cur_ts", "_17 = copy (*client).stream.cur_words", "_18 = copy peak", "_19 = copy (*client).stream.cur_sm0_parts", "_15 = FullSnapshot { time: move _16, words: move _17, peak_warps: move _18, reserved: move _19 }", "(*slot) = move _15", "_21 = copy (*emitted)", "_20 = core::num::{usize}::saturating_add(move _21, const 1usize) -> bb9 (unwind: bb21)"] ∧
    blockMatches f 9 "Goto" [10] ["(*emitted) = move _20", "(*client).stream.has_pending = const false", "(*client).stream.cur_sm0_parts = const 0u32"] := by
  decide +kernel

theorem counter_drain_clean_tail_guard :
    let f := counter_ops_flush_stopped_tail_ops
    blockMatches f 12 "core::slice::is_empty" [13, 21] ["_23 = core::slice::{[T]}::is_empty<'36, FullSnapshot>[{built_in impl Sized for FullSnapshot}](move _24) -> bb13 (unwind: bb21)"] ∧
    blockMatches f 13 "Switch" [14, 15] ["if move _23 -> bb14 else -> bb15"] ∧
    blockMatches f 14 "Switch" [18, 16] ["_25 = copy (*client).stream.tail_pending", "if move _25 -> bb18 else -> bb16"] ∧
    blockMatches f 16 "Switch" [17, 19] ["_27 = copy (*emitted)", "_26 = move _27 != const 0usize", "if move _26 -> bb17 else -> bb19"] ∧
    blockMatches f 19 "Goto" [20] ["_22 = copy (*client).stream.has_pending"] ∧
    blockMatches f 20 "Return" [] ["(*client).stream.tail_pending = move _22", "_0 = ()", "return"] := by
  decide +kernel

theorem counter_drain_capacity_before_tail_update :
    Requires counter_ops_flush_stopped_tail_ops 20 "Return" "core::slice::is_empty" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 21] (by decide +kernel) (by decide +kernel)

theorem counter_drain_count_before_tail_update {trace}
    (path : Walk counter_ops_flush_stopped_tail_ops
      (branchTarget counter_ops_flush_stopped_tail_ops 13 false) trace 20) :
    ∃ b ∈ trace, chipCall "Switch" "_26 = move _27 != const 0usize" b = true :=
  Flow.precedesBy _ _ _ [15, 16] (by decide +kernel) path

theorem counter_drain_zero_preserves_guard {trace}
    (path : Walk counter_ops_flush_stopped_tail_ops
      (branchTarget counter_ops_flush_stopped_tail_ops 14 true) trace 20) :
    ∃ b ∈ trace, chipCall "Goto" "_22 = const true" b = true :=
  Flow.precedesBy _ _ _ [18] (by decide +kernel) path

theorem counter_drain_nonempty_blocks_restart {trace}
    (path : Walk counter_ops_flush_stopped_tail_ops
      (branchTarget counter_ops_flush_stopped_tail_ops 16 true) trace 20) :
    ∃ b ∈ trace, chipCall "Goto" "_22 = const true" b = true :=
  Flow.precedesBy _ _ _ [17, 18] (by decide +kernel) path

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
    blockMatches f 13 "rupti_cupti::profiler::load_generation_drain" [14, 53]
      ["(*r).stream_stop_gen = move _27", "_33 = load_generation_drain()"] ∧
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

theorem profiler_prefers_status_drain :
    let f := cupti_profiler_load_generation_drain
    blockMatches f 0 "rupti_cupti::ffi::load_rupti_sym" [1, 7] ["&SYM_STREAM_DRAIN_STATUS_GEN", "status ="] ∧
    blockMatches f 1 "core::ptr::mut_ptr::is_null" [2, 7] ["copy status"] ∧
    blockMatches f 2 "Switch" [3, 5] ["if move _5"] ∧
    blockMatches f 3 "rupti_cupti::ffi::load_rupti_sym" [4, 7] ["&SYM_STREAM_DRAIN_GEN"] ∧
    blockMatches f 5 "Goto" [6] ["_0 = copy status"] := by
  decide +kernel

theorem profiler_generation_only_requires_atomic_open :
    let f := cupti_profiler_try_auto_open
    blockMatches f 19 "core::option::is_none" [20, 53] ["&stop", "_47 = is_none"] ∧
    blockMatches f 20 "Switch" [21, 29] ["if move _47"] ∧
    blockMatches f 21 "core::option::is_none" [22, 53] ["&close_gen", "_49 = is_none"] ∧
    blockMatches f 22 "Switch" [23, 24] ["if move _49"] ∧
    blockMatches f 24 "core::option::is_none" [25, 53] ["&(*r).auto_open_peaks", "_51 = is_none"] ∧
    blockMatches f 25 "Switch" [26, 28] ["if move _51"] ∧
    blockMatches f 27 "Goto" [51] ["_0 = wrap.-(read ENODEV)"] := by
  decide +kernel

theorem profiler_open_peaks_callback_part1 :
    let f := cupti_profiler_try_auto_open
    blockMatches f 30 "Switch" [31, 42] ["@discriminant((*r).auto_open_peaks)", "1isize: bb31, otherwise: bb42"] ∧
    blockMatches f 31 "Indirect" [32, 53] ["((*r).auto_open_peaks as variant Option::Some)", "_58 = copy ordinal", "_59 = &raw mut (*peaks); status = (move _57)(move _58, move _59)"] ∧
    blockMatches f 32 "Switch" [33, 40] ["copy status; _60 = move _61 == const 0i32"] ∧
    blockMatches f 33 "Assert" [34, 53] ["_64 = const 2usize"] := by
  decide +kernel

theorem profiler_open_peaks_callback_part2 :
    let f := cupti_profiler_try_auto_open
    blockMatches f 34 "Switch" [35, 39] ["copy (*peaks)[copy _64]; _62 = move _63 == const 0u64"] ∧
    blockMatches f 35 "Switch" [36, 38] ["@discriminant(stop)"] ∧
    blockMatches f 36 "Indirect" [37, 53] ["_69 = copy stop_fn", "_70 = copy ordinal; _68 = (move _69)(move _70)"] ∧
    blockMatches f 37 "Goto" [38] [] ∧
    blockMatches f 38 "Goto" [50] ["_0 = wrap.-(read ENODEV)"] ∧
    blockMatches f 39 "Goto" [41] [] ∧
    blockMatches f 40 "Goto" [41] [] ∧
    blockMatches f 41 "Goto" [45] ["rc = copy status"] := by
  decide +kernel

theorem profiler_open_fallback_and_publication_part1 :
    let f := cupti_profiler_try_auto_open
    blockMatches f 42 "Switch" [43, 49] ["@discriminant(start)"] ∧
    blockMatches f 43 "Indirect" [44, 53] ["copy ordinal; rc = (move _73)(move _74)"] ∧
    blockMatches f 44 "Goto" [45] [] ∧
    blockMatches f 45 "Switch" [46, 47] ["copy rc; _75 = move _76 == const 0i32"] := by
  decide +kernel

theorem profiler_open_fallback_and_publication_part2 :
    let f := cupti_profiler_try_auto_open
    blockMatches f 46 "Goto" [48] ["(*r).close = move _77", "copy close_gen; (*r).close_gen = move _78"] ∧
    blockMatches f 47 "Goto" [48] [] ∧
    blockMatches f 48 "Goto" [52] ["_0 = copy rc"] ∧
    blockMatches f 49 "Goto" [50] ["_0 = wrap.-(read ENODEV)"] := by
  decide +kernel

theorem profiler_zero_generation_close_before_return {trace}
    (path : Walk cupti_profiler_try_auto_open (branchTarget cupti_profiler_try_auto_open 35 true) trace 52) :
    ∃ b ∈ trace, chipCall "Indirect" "_69 = copy stop_fn" b = true :=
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

end Flow.RuntimeOrder
