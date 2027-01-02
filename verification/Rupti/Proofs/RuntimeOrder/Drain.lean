import Rupti.Proofs.RuntimeOrder.OperandBytes

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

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
  literal_ops counter_ops_start_attempt_ops
  decide +kernel

theorem counter_stop_drain_never_write_generation :
    counter_ops_stream_stop_slot_ops.code.any (containsOperand "gen_owned =") = false ∧
    counter_ops_stream_drain_slot_ops.code.any (containsOperand "gen_owned =") = false := by
  literal_ops counter_ops_stream_stop_slot_ops
  literal_ops counter_ops_stream_drain_slot_ops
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

theorem profiler_worker_join_before_unpin {trace}
    (path : Walk cupti_profiler_stop_worker 29 trace 38) :
    ∃ b ∈ trace, b.event = "rupti_cupti::ffi::thread_join" := by
  cases path with
  | step atBlock edge ih =>
    have h29 : (cupti_profiler_stop_worker.code[29]?).map Block.event =
        some "rupti_cupti::ffi::thread_join" := by decide +kernel
    rw [atBlock] at h29
    simp only [Option.map] at h29
    injection h29 with hev
    exact ⟨_, by simp, hev⟩


theorem profiler_worker_unpin_guard_part1 :
    let f := cupti_profiler_stop_worker
    blockMatches f 29 "rupti_cupti::ffi::thread_join" [30, 45] ["thread_join"] ∧
    blockMatches f 30 "Switch" [31, 34] ["if move _41"] ∧
    blockMatches f 31 "Goto" [32] ["_0 = const -16i32"] ∧
    blockMatches f 34 "Switch" [40, 35] ["(*ctrl).worker = const 0usize", "if move _44"] ∧
    blockMatches f 35 "core::ptr::mut_ptr::is_null" [36, 45]
      ["_46 = copy (*ctrl).worker_pin", "is_null"] := by
  decide +kernel

theorem profiler_worker_unpin_guard_part2 :
    let f := cupti_profiler_stop_worker
    blockMatches f 36 "Switch" [37, 38] ["if move _45"] ∧
    blockMatches f 38 "rupti_cupti::ffi::dlclose_handle" [39, 45]
      ["_48 = copy (*ctrl).worker_pin; _47 = dlclose_handle(move _48)"] ∧
    blockMatches f 39 "Goto" [40] [] ∧
    blockMatches f 40 "core::ptr::null_mut" [41, 45] ["_49 = null_mut"] ∧
    blockMatches f 41 "Goto" [42] ["(*ctrl).worker_pin = move _49"] := by
  decide +kernel

theorem profiler_join_error_keeps_pin {trace k}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 30 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::ffi::dlclose_handle" && !containsOperand "(*ctrl)" b) = true :=
  regionAll_walk [31, 32, 33, 44] (by decide +kernel) path (by decide +kernel)

theorem profiler_unloading_no_recursive_close {trace k}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 34 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::ffi::dlclose_handle" :=
  excludes_walk (List.range' 40 5 ++ [45]) (by decide +kernel) path (by decide +kernel)

theorem profiler_normal_join_drops_nonnull_pin {trace}
    (path : Walk cupti_profiler_stop_worker 36 trace 39) :
    ∃ b ∈ trace, chipCall "rupti_cupti::ffi::dlclose_handle" "copy (*ctrl).worker_pin" b = true :=
  Flow.precedesBy _ _ _ [36, 37, 38, 40, 41, 42, 43, 44, 45] (by decide +kernel) path


theorem profiler_unloading_flag_forwarded :
    blockMatches cupti_profiler_profiler_cleanup_locked 18 "rupti_cupti::profiler::cleanup_pm_slot_locked"
      [19, 24] [] ∧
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
    blockMatches f 0 "core::slice::is_empty" [1, 7] ["seen = copy (*client).stream.overflow_seen", "_10 = copy (*client).stream.streaming"] ∧
    blockMatches f 1 "rupti::counter_ops::drain_batches_ops" [2, 7] ["can_finish = move _9 & move _11", "_16 = drain_batches_ops"] ∧
    blockMatches f 2 "Switch" [3, 4] ["rc = copy _16._0", "count = copy _16._1", "copy rc; _24 = move _25 != const 0i32"] ∧
    blockMatches f 3 "Goto" [5] ["_23 = copy seen"] ∧
    blockMatches f 4 "Goto" [5] ["_23 = const false"] ∧
    blockMatches f 5 "rupti::counter_ops::finish_drain_ops" [6, 7]
      ["stream.overflow_seen = move _23", "copy rc", "copy count", "copy can_finish"] := by
  decide +kernel

theorem counter_drain_batches_before_retry_bit :
    Requires counter_ops_drain_passes_ops 5 "rupti::counter_ops::finish_drain_ops" "rupti::counter_ops::drain_batches_ops" :=
  requires_of_cut _ _ _ _ [0,1,7] (by decide +kernel) (by decide +kernel)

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

end Flow.RuntimeOrder
