import Rupti.Proofs.RuntimeOrder.Common

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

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
    ∀ b ∈ trace, (b.event != "Indirect" || containsOperand "_69 = copy stop_fn" b) = true :=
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
    blockMatches cupti_profiler_op_configure_pm 8 "Goto" [50] ["_0 = const 13i32"] := by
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
    (f.code[24]?).map (chipCall "Switch" "copy rc_50; _59 = move _60 != const 0i32; if move _59 -> bb25 else -> bb28") = some true ∧
    (f.code[28]?).map (containsOperand
      "copy count; _62 = move _63 != const 0usize; storage_dead(_63); (*drained_out) = copy (*drained_out) | move _62") = some true := by
  decide +kernel

theorem profiler_dma_error_preserves_rounds {trace k}
    (path : Walk cupti_profiler_drain_dma_samples (branchTarget cupti_profiler_drain_dma_samples 24 true) trace k) :
    ∀ b ∈ trace, (!containsOperand "(*" b) = true :=
  regionAll_walk [25, 26, 27, 65, 67, 68, 69] (by decide +kernel) path (by decide +kernel)

theorem profiler_pull_peak_guards :
    let f := cupti_profiler_pull_dma_samples
    (f.code[3]?).map (chipCall "Switch" "copy (*ctrl_4).stopped; if move _13 -> bb4 else -> bb6") = some true ∧
    (f.code[4]?).map (chipCall "Switch" "copy (*ctrl_4).dma_more; if move _14 -> bb6 else -> bb5") = some true ∧
    (f.code[5]?).map (containsOperand "_0 = const 0i32") = some true ∧
    blockMatches f 6 "Switch" [7, 9] ["copy (*ctrl_4).peaks_ok; if move _16"] ∧
    blockMatches f 7 "core::option::is_none" [8, 20]
      ["_17 = &(*cfg).reader.stream_drain_gen; check_owner = is_none", "(move _17) -> bb8"] ∧
    blockMatches f 8 "Goto" [10] [] ∧
    blockMatches f 9 "Goto" [10] ["check_owner = const false"] := by
  decide +kernel

theorem profiler_pull_ownership_dispatch :
    let f := cupti_profiler_pull_dma_samples
    (cupti_profiler_op_stop_pm.code[11]?).map (containsOperand "move _29, const false) -> bb12") = some true ∧
    (cupti_profiler_op_decode.code[23]?).map (containsOperand "move _84, const true) -> bb24") = some true ∧
    blockMatches f 10 "rupti_cupti::profiler::drain_dma_samples" [11, 20]
      ["_24 = copy check_owner", "(move _23, move _24,"] := by
  decide +kernel

-- With a saved identity only the absence of a guarded callback requests a query.
theorem profiler_pull_unchecked_requires_owner {trace}
    (path : Walk cupti_profiler_pull_dma_samples
      (branchTarget cupti_profiler_pull_dma_samples 6 true) trace 10) :
    ∃ b ∈ trace, chipCall "core::option::is_none" "reader.stream_drain_gen; check_owner = is_none" b = true :=
  Flow.precedesBy _ _ _ [7] (by decide +kernel) path

-- Both the initial path and every path from one read to the next pass the
-- same guard. Its true edge must pass the query and the successful result.
theorem profiler_dma_each_read_checks_guard {pc trace} (start : pc = 0 ∨ pc = 24)
    (path : Walk cupti_profiler_drain_dma_samples pc trace 23) :
    ∃ b ∈ trace, chipCall "Switch" "copy check_owner; if move _39 -> bb18 else -> bb23" b = true := by
  rcases start with rfl | rfl
  · exact Flow.precedesBy _ _ _ (List.range 18 ++ [59, 62, 63, 64, 65, 66, 67, 68, 69]) (by decide +kernel) path
  · exact Flow.precedesBy _ _ _ (List.range' 12 6 ++ List.range' 24 46) (by decide +kernel) path

theorem profiler_dma_check_before_read {trace}
    (path : Walk cupti_profiler_drain_dma_samples (branchTarget cupti_profiler_drain_dma_samples 17 true) trace 23) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::checked_peaks" :=
  Flow.precedes _ _ _ [18] (by decide +kernel) path

-- The Err edge has no errno filter. Its payload is the mapper's argument and
-- the mapped value is the function result, including on permission failure.
theorem profiler_dma_ownership_status :
    let f := cupti_profiler_drain_dma_samples
    blockMatches f 18 "rupti_cupti::profiler::checked_peaks" [19, 69]
      ["copy (*cfg).device; _40 = checked_peaks"] ∧
    blockMatches f 19 "Switch" [20, 22] ["@discriminant(_40); switch move _43 -> 1isize: bb20, otherwise: bb22"] ∧
    blockMatches f 20 "rupti::cupti_ops::profiler_pm_status" [21, 69]
      ["rc_44 = copy (_40 as variant Result::Err)._0", "_45 = copy rc_44; _0 = profiler_pm_status(move _45)"] ∧
    blockMatches f 21 "Goto" [27] [] ∧ blockMatches f 22 "Goto" [23] [] ∧
    (f.code[23]?).map Block.next = some [24, 69] := by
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
    (path : Walk cupti_profiler_drain_dma_samples (branchTarget cupti_profiler_drain_dma_samples 19 true) trace 68) :
    ∃ b ∈ trace, b.event = "rupti::cupti_ops::profiler_pm_status" :=
  Flow.precedes _ _ _ [20] (by decide +kernel) path

theorem profiler_dma_rejection_no_read_or_mutation {trace k}
    (path : Walk cupti_profiler_drain_dma_samples (branchTarget cupti_profiler_drain_dma_samples 19 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::drain_round" && !containsOperand "(*" b) = true :=
  regionAll_walk [20, 21, 27, 65, 67, 68, 69] (by decide +kernel) path (by decide +kernel)

theorem profiler_dma_mapped_status_preserved {trace k}
    (path : Walk cupti_profiler_drain_dma_samples 21 trace k) :
    ∀ b ∈ trace, (!containsOperand "_0 =" b) = true :=
  regionAll_walk [21, 27, 65, 67, 68] (by decide +kernel) path (by decide +kernel)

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
    Requires cupti_profiler_pull_dma_samples 12 "Switch" "rupti_cupti::profiler::drain_dma_samples" :=
  requires_of_cut _ _ _ _ (List.range 11 ++ [19, 20]) (by decide +kernel) (by decide +kernel)

theorem profiler_pull_latch_before_return {trace}
    (path : Walk cupti_profiler_pull_dma_samples 10 trace 19) :
    ∃ b ∈ trace, (chipCall "Switch"
      "copy overflow; (*ctrl_31).dma_overflow = copy (*ctrl_31).dma_overflow | move _35" b &&
      containsOperand "copy more; (*ctrl_31).dma_more = move _36" b &&
      containsOperand "copy check_owner; if move _37 -> bb13 else -> bb18" b) = true :=
  Flow.precedesBy _ _ _ [10, 11, 12, 20] (by decide +kernel) path

theorem profiler_pull_pending_dispatch :
    let f := cupti_profiler_pull_dma_samples
    (f.code[10]?).map (containsOperand "_28 = &mut more; _27 = &two-phase-mut (*_28)") = some true ∧
    (f.code[10]?).map (containsOperand "_30 = &mut drained; _29 = &two-phase-mut (*_30); rc = drain_dma_samples") = some true ∧
    (f.code[10]?).map (containsOperand "(move _23, move _24, move _25, move _27, move _29) -> bb11") = some true ∧
    (f.code[13]?).map (chipCall "Switch" "copy drained; if move _38 -> bb17 else -> bb14") = some true ∧
    (f.code[14]?).map (chipCall "Switch" "copy overflow; if move _39 -> bb17 else -> bb15") = some true ∧
    (f.code[15]?).map (chipCall "Switch" "copy (*ctrl_31).stopped; if move _40 -> bb16 else -> bb18") = some true ∧
    (f.code[16]?).map (chipCall "Switch" "copy more; if move _41 -> bb18 else -> bb17") = some true ∧
    (f.code[18]?).map (containsOperand "_0 = copy rc") = some true := by
  decide +kernel

end Flow.RuntimeOrder
