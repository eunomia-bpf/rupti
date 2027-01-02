import Rupti.Proofs.RuntimeOrder.OperandBytes

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

theorem pm_open_peaks_success_guards_part1 :
    let f := counters_rupti_pm_auto_open_peaks_call_once
    blockMatches f 0 "rupti::counters::closing" [1, 18] ["&(*state)"] ∧
    blockMatches f 1 "Switch" [2, 3] ["if move _5"] ∧
    blockMatches f 2 "Goto" [17] ["_0 = const -16i32"] ∧
    blockMatches f 3 "core::option::is_some" [4, 18] ["&(*state); _7 = is_some"] ∧
    blockMatches f 4 "Switch" [5, 6] ["if move _7"] ∧
    blockMatches f 5 "Goto" [17] ["_0 = const -17i32"] ∧
    blockMatches f 17 "Return" [] [] ∧
    blockMatches f 6 "rupti::counters::auto_open_inner" [7, 18] ["rc = auto_open_inner"] := by
  decide +kernel

theorem pm_open_peaks_success_guards_part2 :
    let f := counters_rupti_pm_auto_open_peaks_call_once
    blockMatches f 7 "Switch" [8, 9] ["copy rc; _13 = move _14 != const 0i32"] ∧
    blockMatches f 8 "Goto" [12] ["_0 = copy rc"] ∧
    blockMatches f 9 "core::sync::atomic::load" [10, 18] ["&(*slot).peak_gen", "Ordering::Acquire", "generation = core"] ∧
    blockMatches f 10 "Switch" [11, 13] ["copy generation; _18 = move _19 == const 0u64"] ∧
    blockMatches f 11 "Goto" [12] ["_0 = const -19i32"] := by
  decide +kernel

theorem pm_open_peaks_output :
    let f := counters_rupti_pm_auto_open_peaks_call_once
    blockMatches f 13 "core::sync::atomic::load" [14, 18] ["&(*slot).peak_dram_bps", "Ordering::Acquire", "dram = core"] ∧
    blockMatches f 14 "core::sync::atomic::load" [15, 18] ["&(*slot).peak_lts_sps", "Ordering::Acquire", "lts = core"] ∧
    blockMatches f 15 "core::ptr::mut_ptr::write" [16, 18] ["_27 = copy (*_1._1)", "_29 = copy dram", "_30 = copy lts", "_31 = copy generation; _28 = [move _29, move _30, move _31]", "(move _27, move _28)"] ∧
    blockMatches f 16 "Goto" [17] ["_0 = const 0i32"] := by
  decide +kernel

theorem pm_open_peaks_error_no_write {pc trace k} (err : pc = 1 ∨ pc = 4 ∨ pc = 7 ∨ pc = 10)
    (path : Walk counters_rupti_pm_auto_open_peaks_call_once
      (branchTarget counters_rupti_pm_auto_open_peaks_call_once pc true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true := by
  rcases err with rfl | rfl | rfl | rfl <;>
    exact regionAll_walk [2, 5, 8, 11, 12, 17] (by decide +kernel) path (by decide +kernel)

-- All four wrappers reject zero before the first call. Each inner body
-- passes its nonzero argument and the corresponding operation to access_gen.
theorem pm_auto_close_gen_entry :
    let f := counters_rupti_pm_auto_close_gen
    blockMatches f 0 "Switch" [1, 2]
      ["_4 = copy expected_gen; _3 = move _4 == const 0u64; if move _3"] ∧
    blockMatches f 1 "Goto" [4] ["_0 = const -22i32"] ∧
    blockMatches f 4 "Return" [] [] ∧
    blockMatches f 2 "rupti::counters::auto_close_inner" [3, 5]
      ["_6 = copy expected_gen", "_0 = auto_close_inner(move _5, move _6)"] := by
  decide +kernel

theorem pm_auto_close_gen_guard :
    blockMatches counters_auto_close_inner 0 "rupti::counters::access_gen" [1, 2]
      ["_7 = copy expected_gen", "access_gen<rupti::counters::auto_close_inner::{closure}",
       "](move _6, move _7, move _8)"] ∧
    blockMatches counters_auto_close_inner_call_once 8 "rupti::counter_ops::auto_close_slot_ops" [9, 15] ["&two-phase-mut (*state)", "auto_close_slot_ops"] := by
  decide +kernel

theorem pm_auto_close_checks_owned_stream :
    let f := counter_ops_auto_close_slot_ops
    blockMatches f 1 "Switch" [2, 20] ["@discriminant(_4)"] ∧
    blockMatches f 2 "core::option::as_mut" [3, 22] ["&two-phase-mut (*active_3).owned"] ∧
    blockMatches f 3 "Switch" [4, 18] ["@discriminant(_8)"] ∧
    blockMatches f 4 "rupti::counter_ops::stream_stop_slot_ops" [5, 22] ["closing = const true", "stop = stream_stop_slot_ops", "const true"] ∧
    blockMatches f 5 "Switch" [6, 7] ["copy stop", "!= const 0i32"] ∧
    blockMatches f 6 "Goto" [13] ["_0 = copy stop"] ∧
    blockMatches f 7 "Switch" [8, 17] ["@discriminant((*slot))"] ∧
    blockMatches f 10 "rupti::counter_ops::client_release_ops" [11, 22] ["rc = client_release_ops"] ∧
    blockMatches f 11 "Switch" [12, 14] ["copy rc", "!= const 0i32"] ∧
    blockMatches f 12 "Goto" [13] ["_0 = copy rc"] ∧
    blockMatches f 14 "rupti::counter_ops::close_client_fds" [15, 22] ["close_client_fds"] ∧
    blockMatches f 17 "Goto" [21] ["Option::None", "(*slot) = move"] := by
  decide +kernel

theorem pm_auto_close_streaming_stop_before_release :
    Requires counter_ops_auto_close_slot_ops 10 "rupti::counter_ops::client_release_ops"
      "rupti::counter_ops::stream_stop_slot_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 18, 19, 20, 21, 22] (by decide +kernel) (by decide +kernel)

theorem pm_auto_close_stop_error_preserves_slot {trace k}
    (path : Walk counter_ops_auto_close_slot_ops (branchTarget counter_ops_auto_close_slot_ops 5 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [6, 13, 19, 21] (by decide +kernel) path (by decide +kernel)

theorem pm_auto_close_release_error_preserves_slot {trace k}
    (path : Walk counter_ops_auto_close_slot_ops (branchTarget counter_ops_auto_close_slot_ops 11 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [12, 13, 19, 21] (by decide +kernel) path (by decide +kernel)

theorem pm_stream_start_gen_entry :
    let f := counters_rupti_pm_stream_start_gen
    blockMatches f 0 "Switch" [1, 2]
      ["_6 = copy expected_gen; _5 = move _6 == const 0u64; if move _5"] ∧
    blockMatches f 1 "Goto" [4] ["_0 = const -22i32"] ∧
    blockMatches f 4 "Return" [] [] ∧
    blockMatches f 2 "rupti::counters::stream_start_inner" [3, 5]
      ["_9 = copy expected_gen", "_10 = copy required_mask", "_0 = stream_start_inner(move _7, move _8, move _9, move _10)"] ∧
    blockMatches counters_rupti_pm_stream_start 0 "rupti::counters::stream_start_inner" [1, 2]
      ["_0 = stream_start_inner(move _3, move _4, const 0u64, const 0u32)"] := by
  decide +kernel

theorem pm_stream_start_gen_guard :
    blockMatches counters_stream_start_inner 0 "rupti::counters::access_gen" [1, 2] ["_7 = fn_def_to_fn_ptr(const gpu_sample_clock)", "_6 = Option::Some { _0: move _7 }", "_8 = Result::Err { _0: const 1i32 }", "os = SysCounterOs { now: move _6, cuda: move _8 }", "_9 = copy ordinal", "_10 = copy expected_gen", "_12 = &required_mask", "_13 = &mut os", "_14 = &interval_ns", "_15 = &expected_gen", "_11 = rupti::counters::stream_start_inner::{closure} { _0: move _12, _1: move _13, _2: move _14, _3: move _15 }", "(move _9, move _10, move _11) -> bb1 (unwind: bb2)"] ∧
    blockMatches counters_stream_start_inner_call_once 0 "Switch" [1, 5] ["slot = noretag move tupled_args._0", "state = noretag move tupled_args._1", "_6 = copy (*_1._0)", "_5 = move _6 != const 0u32", "if move _5 -> bb1 else -> bb5"] ∧
    blockMatches counters_stream_start_inner_call_once 1 "rupti::pma::requested_routes" [2, 13] ["_9 = copy (*_1._0)", "_8 = requested_routes(read core::num::{u32}::MAX, move _9) -> bb2 (unwind: bb13)"] ∧
    blockMatches counters_stream_start_inner_call_once 2 "Switch" [3, 4] ["_7 = move _8 == const 0u32", "if move _7 -> bb3 else -> bb4"] ∧
    blockMatches counters_stream_start_inner_call_once 3 "Goto" [12] ["_0 = const -95i32"] ∧
    blockMatches counters_stream_start_inner_call_once 6 "rupti::counter_ops::stream_start_slot_ops" [7, 13] ["_12 = &mut (*_1._1)", "_11 = &two-phase-mut (*_12)", "_13 = &two-phase-mut (*state)", "_14 = copy (*_1._2)", "_15 = copy (*_1._0)", "_17 = copy (*_1._3)", "_16 = move _17 != const 0u64", "(move _11, move _13, move _14, move _15, move _16) -> bb7 (unwind: bb13)"] := by
  dsimp only [blockMatches]
  literal_ops counters_stream_start_inner
  decide +kernel

theorem pm_stream_stop_gen_entry :
    let f := counters_rupti_pm_stream_stop_gen
    blockMatches f 0 "Switch" [1, 2]
      ["_4 = copy expected_gen; _3 = move _4 == const 0u64; if move _3"] ∧
    blockMatches f 1 "Goto" [4] ["_0 = const -22i32"] ∧
    blockMatches f 4 "Return" [] [] ∧
    blockMatches f 2 "rupti::counters::stream_stop_inner" [3, 5]
      ["_6 = copy expected_gen", "_0 = stream_stop_inner(move _5, move _6)"] ∧
    blockMatches counters_rupti_pm_stream_stop 0 "rupti::counters::stream_stop_inner" [1, 2]
      ["_0 = stream_stop_inner(move _2, const 0u64)"] := by
  decide +kernel

theorem pm_stream_stop_gen_guard :
    blockMatches counters_stream_stop_inner 0 "rupti::counters::access_gen" [1, 2]
      ["_7 = copy expected_gen", "_10 = &expected_gen", "_1: move _10",
       "access_gen<rupti::counters::stream_stop_inner::{closure}",
       "](move _6, move _7, move _8)"] ∧
    blockMatches counters_stream_stop_inner_call_once 0 "rupti::counter_ops::stream_stop_slot_ops" [1, 2]
      ["_9 = copy (*_1._1); _8 = move _9 != const 0u64", "(move _5, move _7, move _8)"] := by
  decide +kernel

theorem pm_stream_drain_gen_entry :
    let f := counters_rupti_pm_stream_drain_gen
    blockMatches f 0 "Switch" [1, 2]
      ["_9 = copy expected_gen; _8 = move _9 == const 0u64; if move _8"] ∧
    blockMatches f 1 "Goto" [4] ["_0 = const -22i32"] ∧
    blockMatches f 4 "Return" [] [] ∧
    blockMatches f 2 "rupti::counters::stream_drain_inner" [3, 5]
      ["_11 = copy expected_gen", "_16 = copy lts_peak_out", "_0 = stream_drain_inner<false>(move _10, move _11, move _12, move _13, move _14, move _15, move _16)"] := by
  decide +kernel

theorem pm_stream_drain_gen_guard :
    blockMatches counters_stream_drain_inner 16 "rupti::counters::access_gen" [17, 23]
      ["_29 = copy expected_gen", "_34 = &expected_gen", "_35 = &lts_peak_out", "_3: move _34, _4: move _35", "access_gen<rupti::counters::stream_drain_inner::{closure}",
       "](move _28, move _29, move _30)"] ∧
    blockMatches counters_stream_drain_inner_call_once 5 "rupti::counter_ops::stream_drain_slot_ops" [6, 26]
      ["_23 = copy (*_1._3); _22 = move _23 != const 0u64", "(move _18, move _20, move _21, move _22)"] := by
  dsimp only [blockMatches]
  literal_ops counters_stream_drain_inner
  decide +kernel

theorem pm_drain_gen_validation_part1 :
    let f := counters_stream_drain_inner
    blockMatches f 0 "rupti::common::valid" [1, 23]
      ["copy count_out", "valid<usize>", "move _9, const 1usize"] ∧
    blockMatches f 1 "Switch" [2, 20] ["if move _8"] ∧
    blockMatches f 2 "rupti::common::valid" [3, 23]
      ["copy overflow_out", "valid<i32>", "move _12, const 1usize"] ∧
    blockMatches f 3 "Switch" [4, 19] ["if move _11"] := by
  decide +kernel

theorem pm_drain_gen_validation_part2 :
    let f := counters_stream_drain_inner
    blockMatches f 4 "Switch" [5, 9] ["copy max_out; _14 = move _15 > const 0usize"] ∧
    blockMatches f 5 "rupti::common::valid" [6, 23]
      ["copy out", "_19 = copy max_out", "valid<FullSnapshot>", "move _17, move _19"] ∧
    blockMatches f 6 "Switch" [7, 8] ["if move _16"] ∧
    blockMatches f 10 "core::ptr::mut_ptr::is_null" [11, 23] ["copy lts_peak_out", "is_null<u64>(move _21)"] := by
  decide +kernel

theorem pm_drain_gen_validation_part3 :
    let f := counters_stream_drain_inner
    blockMatches f 11 "Switch" [12, 13] ["if move _20"] ∧
    blockMatches f 13 "rupti::common::valid" [14, 23] ["copy lts_peak_out", "valid<u64>", "move _23, const 1usize"] ∧
    blockMatches f 14 "Switch" [15, 18] ["if move _22"] ∧
    blockMatches f 18 "Goto" [22] ["_0 = const -22i32"] ∧
    blockMatches f 21 "Goto" [22] ["_0 = const -22i32"] := by
  decide +kernel

theorem pm_drain_gen_invalid_no_access {pc trace k} (bad : pc = 1 ∨ pc = 3 ∨ pc = 6 ∨ pc = 14)
    (path : Walk counters_stream_drain_inner (branchTarget counters_stream_drain_inner pc false) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true := by
  rcases bad with rfl | rfl | rfl | rfl <;>
    exact regionAll_walk [8, 18, 19, 20, 21, 22] (by decide +kernel) path (by decide +kernel)

theorem pm_drain_gen_count_before_lock {trace}
    (path : Walk counters_stream_drain_inner 0 trace 16) :
    ∃ b ∈ trace, chipCall "rupti::common::valid" "copy count_out" b = true :=
  Flow.precedesBy _ _ _ [0] (by decide +kernel) path

theorem pm_drain_gen_overflow_before_lock {trace}
    (path : Walk counters_stream_drain_inner 0 trace 16) :
    ∃ b ∈ trace, chipCall "rupti::common::valid" "copy overflow_out" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 20, 21, 22, 23] (by decide +kernel) path

theorem pm_drain_gen_nonempty_before_lock {trace}
    (path : Walk counters_stream_drain_inner (branchTarget counters_stream_drain_inner 4 true) trace 16) :
    ∃ b ∈ trace, chipCall "rupti::common::valid" "copy out" b = true :=
  Flow.precedesBy _ _ _ [5] (by decide +kernel) path

theorem pm_drain_gen_peak_before_lock {trace}
    (path : Walk counters_stream_drain_inner (branchTarget counters_stream_drain_inner 11 false) trace 16) :
    ∃ b ∈ trace, chipCall "rupti::common::valid" "copy lts_peak_out" b = true :=
  Flow.precedesBy _ _ _ [13] (by decide +kernel) path

theorem pm_generation_under_access :
    let f := counters_access_gen
    blockMatches f 0 "rupti::counters::access" [1, 3]
      ["_6 = &expected_gen", "access_gen::{closure} { _0: move _6, _1: move operation }", "_0 = access<rupti::counters::access_gen::{closure}"] := by
  decide +kernel

theorem pm_generation_compare_part1 :
    let f := counters_access_gen_call_once
    blockMatches f 0 "Switch" [1, 5] ["_6 = copy (*_1._0); _5 = move _6 != const 0u64; if move _5"] ∧
    blockMatches f 1 "core::sync::atomic::load" [2, 10]
      ["_9 = &(*slot).peak_gen", "_10 = core::sync::atomic::Ordering::Acquire", "_8 = core::sync::atomic", "(move _9, move _10)"] ∧
    blockMatches f 2 "Switch" [3, 4] ["_11 = copy (*_1._0); _7 = move _8 != move _11; if move _7"] := by
  decide +kernel

theorem pm_generation_compare_part2 :
    let f := counters_access_gen_call_once
    blockMatches f 3 "Drop" [8, 11] ["_0 = const -19i32"] ∧
    blockMatches f 4 "Goto" [6] [] ∧
    blockMatches f 5 "Goto" [6] [] ∧
    blockMatches f 6 "Indirect" [7, 9]
      ["_12 = move _1._1", "_14 = &(*slot)", "_15 = &two-phase-mut (*state)", "call_once(move _12, move _13)"] := by
  decide +kernel

-- The unchecked legacy edge is excluded by the nonzero argument above.
theorem pm_generation_load_before_operation {trace}
    (path : Walk counters_access_gen_call_once (branchTarget counters_access_gen_call_once 0 true) trace 6) :
    ∃ b ∈ trace, chipCall "core::sync::atomic::load" "&(*slot).peak_gen" b = true :=
  Flow.precedesBy _ _ _ [1] (by decide +kernel) path

theorem pm_generation_check_before_operation {trace}
    (path : Walk counters_access_gen_call_once (branchTarget counters_access_gen_call_once 0 true) trace 6) :
    ∃ b ∈ trace, chipCall "Switch" "move _8 != move _11" b = true :=
  Flow.precedesBy _ _ _ [1, 2, 10, 11, 12] (by decide +kernel) path

-- On mismatch only closure destruction and return/unwind remain. No
-- operation, slot field, output pointer or peak setter is reached.
theorem pm_generation_mismatch_no_effects {trace k}
    (path : Walk counters_access_gen_call_once (branchTarget counters_access_gen_call_once 2 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Drop" || b.event == "Return" || b.event == "UnwindResume") &&
      !containsOperand "(*" b && (!containsOperand "_0 =" b || containsOperand "_0 = const -19i32" b)) = true :=
  regionAll_walk [3, 8, 11] (by decide +kernel) path (by decide +kernel)

theorem peaks_open_before_publish :
    Requires counters_auto_open_inner_call_once 2 "rupti::counters::publish_peaks" "rupti::counter_ops::auto_open_slot_ops" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem peaks_width_before_attributes :
    Requires «counters_publish_peaks» 5 "rupti::counters::memory_attributes" "rupti::counters::fb_bus_width" :=
  requires_of_cut _ _ _ _ [0, 1, 17, 18] (by decide +kernel) (by decide +kernel)

theorem peaks_attributes_before_dram :
    Requires «counters_publish_peaks» 6 "rupti::pma::peak_dram_bytes_per_sec" "rupti::counters::memory_attributes" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 16, 17, 18] (by decide +kernel) (by decide +kernel)

theorem peaks_topology_before_slice_store :
    Requires «counters_publish_peaks» 7 "core::sync::atomic::store" "rupti::counters::fb_lts_count" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 16, 17, 18] (by decide +kernel) (by decide +kernel)

theorem peaks_dram_before_store :
    Requires «counters_publish_peaks» 10 "core::sync::atomic::store" "rupti::pma::peak_dram_bytes_per_sec" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 16, 17, 18] (by decide +kernel) (by decide +kernel)

theorem peaks_publish_odd_before_dram :
    Requires «counters_publish_peaks» 10 "core::sync::atomic::store" "core::sync::atomic::fetch_add" :=
  requires_of_site _ _ _ _ 9 ".peak_seq" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_dram_before_lts_reset :
    Requires «counters_publish_peaks» 11 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 10 ".peak_dram_bps" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_fresh_before_publish :
    Requires «counters_publish_peaks» 9 "core::sync::atomic::fetch_add" "rupti::counters::next_peak_gen" :=
  requires_of_site _ _ _ _ 8 "next_peak_gen" [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_odd_before_generation :
    Requires «counters_publish_peaks» 12 "core::sync::atomic::store" "core::sync::atomic::fetch_add" :=
  requires_of_site _ _ _ _ 9 ".peak_seq" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_lts_reset_before_generation :
    Requires «counters_publish_peaks» 12 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 11 ".peak_lts_sps" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_generation_before_pid :
    Requires «counters_publish_peaks» 13 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 12 ".peak_gen" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_generation_before_even :
    Requires «counters_publish_peaks» 14 "core::sync::atomic::fetch_add" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 12 ".peak_gen" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_dram_store_before_pid :
    Requires «counters_publish_peaks» 13 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 10 ".peak_dram_bps" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_lts_reset_before_pid :
    Requires «counters_publish_peaks» 13 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 11 ".peak_lts_sps" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_pid_before_publish_even :
    Requires «counters_publish_peaks» 14 "core::sync::atomic::fetch_add" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 13 ".peak_pid" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_update_odd_before_lts :
    Requires «counters_update_lts_peak» 3 "core::sync::atomic::store" "core::sync::atomic::fetch_add" :=
  requires_of_site _ _ _ _ 2 ".peak_seq" [0, 1, 2, 6, 7, 8] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_lts_before_update_even :
    Requires «counters_update_lts_peak» 4 "core::sync::atomic::fetch_add" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 3 ".peak_lts_sps" [0, 1, 2, 3, 6, 7, 8] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_start_before_reset :
    Requires counters_stream_start_inner_call_once 8 "rupti::counters::update_lts_peak" "rupti::counter_ops::stream_start_slot_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 12, 13] (by decide +kernel) (by decide +kernel)

theorem peaks_drain_before_lts :
    Requires counters_stream_drain_inner_call_once 16 "rupti::pma::peak_lts_sectors_per_sec" "rupti::counter_ops::stream_drain_slot_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 26] (by decide +kernel) (by decide +kernel)

theorem peaks_slices_before_lts :
    Requires counters_stream_drain_inner_call_once 16 "rupti::pma::peak_lts_sectors_per_sec" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ (List.range 16 ++ [24, 25, 26]) (by decide +kernel) (by decide +kernel)

theorem peaks_lts_before_update :
    Requires counters_stream_drain_inner_call_once 17 "rupti::counters::update_lts_peak" "rupti::pma::peak_lts_sectors_per_sec" :=
  requires_of_cut _ _ _ _ (List.range 17 ++ [24, 25, 26]) (by decide +kernel) (by decide +kernel)

theorem peaks_update_before_output :
    Requires counters_stream_drain_inner_call_once 21 "core::ptr::mut_ptr::write" "rupti::counters::update_lts_peak" :=
  requires_of_cut _ _ _ _ (List.range 18 ++ [24, 25, 26]) (by decide +kernel) (by decide +kernel)

theorem peaks_drain_locked_output_part1 :
    let f := counters_stream_drain_inner_call_once
    blockMatches f 6 "Switch" [7, 24] ["rc = copy _17._0", "copy rc; _24 = move _25 == const 0i32"] ∧
    blockMatches f 13 "Goto" [14] ["copy (*client).stream.lts_clk_khz; khz = move _43"] ∧
    blockMatches f 15 "core::sync::atomic::load" [16, 26] ["&(*slot).lts_count"] ∧
    blockMatches f 16 "rupti::pma::peak_lts_sectors_per_sec" [17, 26]
      ["_49 = copy slices", "_50 = copy khz", "lts_sps = peak_lts_sectors_per_sec(move _48, move _49, move _50)"] := by
  decide +kernel

theorem peaks_drain_locked_output_part2 :
    let f := counters_stream_drain_inner_call_once
    blockMatches f 17 "rupti::counters::update_lts_peak" [18, 26] ["_53 = copy lts_sps"] ∧
    blockMatches f 18 "core::ptr::mut_ptr::is_null" [19, 26] ["copy (*_1._4)"] ∧
    blockMatches f 19 "Switch" [20, 21] ["if move _54"] ∧
    blockMatches f 21 "core::ptr::mut_ptr::write" [22, 26]
      ["_57 = copy (*_1._4)", "_58 = copy lts_sps", "(move _57, move _58)"] := by
  decide +kernel

theorem pm_stopped_gap_status_under_lock :
    let f := counters_stream_drain_inner_call_once
    blockMatches counters_rupti_pm_stream_drain_status_gen 2 "rupti::counters::stream_drain_inner" [3, 5]
      ["_11 = copy expected_gen", "_0 = stream_drain_inner<true>(move _10, move _11"] ∧
    blockMatches f 11 "rupti::counter_ops::drain_status" [12, 26]
      ["_37 = copy overflow", "_38 = copy (*client).stream.streaming", "_39 = copy (*client).stream.tail_pending",
       "drain_status(move _37, move _38, move _39, const DETAILED)"] ∧
    blockMatches f 12 "Switch" [13, 14] ["status = move _36"] ∧
    blockMatches f 23 "Goto" [25] ["_60 = copy status", "(*(*_1._6)) = move _60"] := by
  decide +kernel

theorem pm_drain_before_gap_status :
    Requires counters_stream_drain_inner_call_once 11 "rupti::counter_ops::drain_status" "rupti::counter_ops::stream_drain_slot_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 26] (by decide +kernel) (by decide +kernel)

theorem peaks_detach_before_clear :
    Requires «counters_rupti_pm_detach_call_once» 6 "rupti::counters::clear_peaks" "rupti::counter_ops::detach_slot_ops" :=
  requires_of_cut _ _ _ _ [0,1,2,3,10,11] (by decide +kernel) (by decide +kernel)

theorem peaks_close_before_clear :
    Requires counters_auto_close_inner_call_once 11 "rupti::counters::clear_peaks" "rupti::counter_ops::auto_close_slot_ops" :=
  requires_of_cut _ _ _ _ [0,1,2,3,4,5,6,7,8,15] (by decide +kernel) (by decide +kernel)

theorem peaks_clear_odd_before_pid :
    Requires «counters_clear_peaks» 1 "core::sync::atomic::store" "core::sync::atomic::fetch_add" :=
  requires_of_site _ _ _ _ 0 ".peak_seq" [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_clear_odd_before_generation :
    Requires «counters_clear_peaks» 2 "core::sync::atomic::store" "core::sync::atomic::fetch_add" :=
  requires_of_site _ _ _ _ 0 ".peak_seq" [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_unpublish_before_clear_generation :
    Requires «counters_clear_peaks» 2 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 1 ".peak_pid" [0, 1, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_clear_generation_before_dram :
    Requires «counters_clear_peaks» 3 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 2 ".peak_gen" [0, 1, 2, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_clear_generation_before_even :
    Requires «counters_clear_peaks» 5 "core::sync::atomic::fetch_add" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 2 ".peak_gen" [0, 1, 2, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_unpublish_before_clear_dram :
    Requires «counters_clear_peaks» 3 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 1 ".peak_pid" [0, 1, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_unpublish_before_clear_lts :
    Requires «counters_clear_peaks» 4 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 1 ".peak_pid" [0, 1, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_clear_dram_before_lts :
    Requires «counters_clear_peaks» 4 "core::sync::atomic::store" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 3 ".peak_dram_bps" [0, 1, 2, 3, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_lts_before_clear_even :
    Requires «counters_clear_peaks» 5 "core::sync::atomic::fetch_add" "core::sync::atomic::store" :=
  requires_of_site _ _ _ _ 4 ".peak_lts_sps" [0, 1, 2, 3, 4, 7] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_valid_before_slot :
    Requires «counters_rupti_pm_peaks» 2 "core::slice::get" "rupti::common::valid" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem peaks_slot_before_pid :
    Requires «counters_rupti_pm_peaks» 4 "rupti::counters::getpid" "core::slice::get" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 35, 36, 37] (by decide +kernel) (by decide +kernel)

theorem peaks_pid_before_sequence :
    Requires «counters_rupti_pm_peaks» 10 "core::sync::atomic::load" "rupti::counters::getpid" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel)

theorem peaks_attempt_before_sequence :
    Requires «counters_rupti_pm_peaks» 10 "core::sync::atomic::load" "core::iter::range::next" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel)

theorem peaks_sequence_before_pid_check :
    Requires «counters_rupti_pm_peaks» 13 "core::sync::atomic::load" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 10 ".peak_seq" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_check_before_dram :
    Requires «counters_rupti_pm_peaks» 20 "core::sync::atomic::load" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 13 ".peak_pid" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_dram_before_lts :
    Requires «counters_rupti_pm_peaks» 21 "core::sync::atomic::load" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 20 ".peak_dram_bps" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 31, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_sequence_before_generation :
    Requires «counters_rupti_pm_peaks» 22 "core::sync::atomic::load" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 10 ".peak_seq" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_lts_before_generation :
    Requires «counters_rupti_pm_peaks» 22 "core::sync::atomic::load" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 21 ".peak_lts_sps" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 31, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_generation_before_fence :
    Requires «counters_rupti_pm_peaks» 23 "core::sync::atomic::fence" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 22 ".peak_gen" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_generation_before_recheck :
    Requires «counters_rupti_pm_peaks» 24 "core::sync::atomic::load" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 22 ".peak_gen" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_lts_before_fence :
    Requires «counters_rupti_pm_peaks» 23 "core::sync::atomic::fence" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 21 ".peak_lts_sps" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 31, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_fence_before_recheck :
    Requires «counters_rupti_pm_peaks» 24 "core::sync::atomic::load" "core::sync::atomic::fence" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 31, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel)

theorem peaks_recheck_before_write :
    Requires «counters_rupti_pm_peaks» 28 "core::ptr::mut_ptr::write" "core::sync::atomic::load" :=
  requires_of_site _ _ _ _ 24 ".peak_seq" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 33, 34, 35, 36, 37] (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem peaks_resolve_before_query :
    Requires «cupti_profiler_image_peaks» 3 "Indirect" "rupti_cupti::fn_from_ptr" :=
  requires_of_cut _ _ _ _ [0, 1, 16] (by decide +kernel) (by decide +kernel)

theorem peaks_read_before_evaluate :
    Requires «cupti_profiler_op_evaluate» 3 "rupti_cupti::profiler::select_metrics" "rupti_cupti::profiler::read_sample" :=
  requires_of_cut _ _ _ _ [0, 1, 7] (by decide +kernel) (by decide +kernel)

theorem peaks_header_before_sample :
    Requires «cupti_profiler_read_sample» 10 "core::ptr::const_ptr::read_unaligned" "rupti_cupti::profiler::image_info" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem peaks_packet_before_clock :
    Requires counter_ops_drain_span_ops 40 "rupti::counter_ops::lts_clock_khz" "rupti::pma::decode_pma_packet" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 60, 61, 62, 63] (by decide +kernel) (by decide +kernel)

theorem profiler_deinit_prefix_before_unlock :
    Requires cupti_profiler_op_deinitialize 22 "core::sync::atomic::store" "core::iter::traits::iterator::Iterator::take" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 27] (by decide +kernel) (by decide +kernel)

theorem profiler_cleanup_null_checks_before_disable :
    Requires cupti_profiler_cleanup_pm_slot_locked 7 "rupti_cupti::profiler::disable_pm_slot" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 10] (by decide +kernel) (by decide +kernel)

theorem profiler_open_reader_dlopen_before_dlclose :
    Requires cupti_profiler_open_reader 19 "rupti_cupti::ffi::dlclose_handle" "rupti_cupti::ffi::dlopen_local_nodelete" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] (by decide +kernel) (by decide +kernel)

theorem profiler_probe_before_auto_open :
    Requires cupti_profiler_open_reader 40 "rupti_cupti::profiler::try_auto_open" "rupti_cupti::profiler::take_snapshot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 75, 81, 82] (by decide +kernel) (by decide +kernel)

theorem profiler_publish_index_before_seq_store :
    Requires «cupti_profiler_publish_sample» 14 "core::sync::atomic::store" "rupti::pma::index" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 28, 29] (by decide +kernel) (by decide +kernel)

theorem profiler_copy_index_before_copy_out :
    Requires «cupti_profiler_copy_sample» 29 "core::ptr::copy_nonoverlapping" "rupti::pma::index" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 26, 31, 32] (by decide +kernel) (by decide +kernel)

theorem profiler_collect_snapshot_before_deltas :
    Requires «cupti_profiler_collect_sample» 17 "rupti::cupti_ops::profiler_sample_deltas" "rupti_cupti::profiler::take_snapshot" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 21] (by decide +kernel) (by decide +kernel)

theorem profiler_collect_deltas_before_publish :
    Requires «cupti_profiler_collect_sample» 18 "rupti_cupti::profiler::publish_sample" "rupti::cupti_ops::profiler_sample_deltas" :=
  requires_of_cut _ _ _ _ (List.range 18 ++ [20, 21]) (by decide +kernel) (by decide +kernel)

-- The chip limit is computed before the optional wire record is inspected.
theorem profiler_host_availability :
    let f := cupti_profiler_op_host_init
    blockMatches f 12 "rupti::pma::chip_supported_mask" [13, 43]
      ["_26 = copy chip; chip_mask = chip_supported_mask(move _26)"] ∧
    blockMatches f 13 "core::ptr::const_ptr::is_null" [14, 43]
      ["_29 = copy image; _28 =", "is_null<u8>(move _29)"] ∧
    blockMatches f 14 "Switch" [15, 16] ["if move _28"] ∧
    blockMatches f 15 "Goto" [27] ["available = copy chip_mask"] ∧
    blockMatches f 26 "Goto" [27]
      ["_42 = copy plan.mask", "_43 = copy chip_mask; available = move _42 & move _43"] ∧
    blockMatches f 32 "core::sync::atomic::store" [33, 43]
      ["_55 = copy available; (*ctrl).available = move _55", "Ordering::Release"] := by
  decide +kernel

theorem profiler_host_explicit_intersection {trace}
    (path : Walk cupti_profiler_op_host_init
      (branchTarget cupti_profiler_op_host_init 14 false) trace 32) :
    ∃ b ∈ trace, containsOperand "available = move _42 & move _43" b = true :=
  Flow.precedesBy _ _ _ (List.range' 16 11 ++ List.range' 35 9) (by decide +kernel) path

theorem profiler_size_availability :
    let f := cupti_profiler_op_data_size
    blockMatches f 6 "Switch" [7, 8] ["copy rc; _24 = move _25 != const 0i32"] ∧
    blockMatches f 7 "Goto" [20] ["_0 = copy rc"] ∧
    blockMatches f 9 "Switch" [10, 11]
      ["_32 = copy deps", "_34 = copy (*ctrl).available; _33 = ~(move _34)",
       "_31 = move _32 & move _33", "_30 = move _31 != const 0u32"] ∧
    blockMatches f 10 "Goto" [19] ["_0 = const 27i32"] ∧
    blockMatches f 11 "core::cell::get" [12, 27] ["_37 = &(*slot).cfg"] ∧
    blockMatches f 12 "rupti_cupti::profiler::owns_collector" [13, 27]
      ["_39 = &(*cfg).reader; _38 = owns_collector"] := by
  decide +kernel

theorem profiler_size_periodic_guard :
    let f := cupti_profiler_op_data_size
    blockMatches f 13 "Switch" [14, 22] ["if move _38"] ∧
    blockMatches f 14 "Switch" [15, 21] ["_41 = copy deps; _40 = move _41 != const 0u32"] ∧
    blockMatches f 15 "rupti::pma::periodic_mask_feasible" [16, 27]
      ["_43 = copy deps", "_44 = copy (*ctrl).available; _42 = periodic_mask_feasible(move _43, move _44)"] ∧
    blockMatches f 16 "Switch" [17, 18] ["if move _42"] ∧
    blockMatches f 18 "Goto" [19] ["_0 = const 27i32"] ∧
    [17, 21, 22].all (fun pc => blockMatches f pc "Goto" [23] []) = true ∧
    blockMatches f 23 "Goto" [26] ["_45 = copy total_bytes; (*p).counter_data_size = move _45", "_0 = const 0i32"] := by
  decide +kernel

-- Follow the availability, ownership, dependency and routing branches.
theorem profiler_size_dispatch (missing owned nonzero feasible : Bool) :
    let f := cupti_profiler_op_data_size
    let availability := branchTarget f 9 missing
    let owner := if availability == 11 then branchTarget f 13 owned else availability
    let deps := if owner == 14 then branchTarget f 14 nonzero else owner
    let leaf := if deps == 15 then branchTarget f 16 feasible else deps
    (f.code[leaf]?).map Block.next =
      some (if missing || (owned && nonzero && !feasible) then [19] else [23]) := by
  cases missing <;> cases owned <;> cases nonzero <;> cases feasible <;> decide +kernel

theorem profiler_size_failure_preserves_output {pc trace k}
    (failure : pc = 7 ∨ pc = 10 ∨ pc = 18 ∨ pc = 24)
    (path : Walk cupti_profiler_op_data_size pc trace k) :
    ∀ b ∈ trace, (!containsOperand "(*p).counter_data_size" b) = true := by
  rcases failure with rfl | rfl | rfl | rfl <;>
    exact regionAll_walk [7, 10, 18, 19, 20, 24, 25, 26] (by decide +kernel) path (by decide +kernel)

theorem profiler_drain_null_check_before_prev_borrow :
    Requires «cupti_profiler_drain_dma_samples» 10 "core::cell::get" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 64, 65, 66, 67, 68, 69] (by decide +kernel) (by decide +kernel)

theorem profiler_drain_deltas_before_publish :
    Requires «cupti_profiler_drain_dma_samples» 39 "rupti_cupti::profiler::publish_sample" "rupti::cupti_ops::profiler_sample_deltas" :=
  requires_of_cut _ _ _ _ (List.range 39 ++ List.range' 41 29) (by decide +kernel) (by decide +kernel)

theorem profiler_worker_quit_no_collect {trace k}
    (path : Walk «cupti_profiler_sample_worker»
      (branchTarget «cupti_profiler_sample_worker» 18 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::collect_sample" :=
  excludes_walk [19, 22, 23, 42, 51] (by decide +kernel) path (by decide +kernel)

theorem profiler_worker_fork_check_before_collect :
    Requires «cupti_profiler_sample_worker» 32 "rupti_cupti::profiler::collect_sample" "rupti_cupti::ffi::in_fork_child" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 40, 41, 42, 51] (by decide +kernel) (by decide +kernel)

-- The baseline replacement follows the time and warp checks and precedes
-- even the equal-time test. Its entire suffix is free of delta and ring calls.
theorem profiler_collect_reprime :
    let f := cupti_profiler_collect_sample
    blockMatches f 7 "Switch" [8, 9] ["copy current.time", "copy (*prev).time", "_22 = move _23 < move _24"] ∧
    blockMatches f 9 "Switch" [10, 12] ["copy current.peak_warps", "copy (*prev).peak_warps", "_25 = move _26 != move _27"] ∧
    blockMatches f 12 "Switch" [13, 14] ["copy reprime; if move _28"] ∧
    blockMatches f 13 "Goto" [16] ["_29 = copy current; (*prev) = move _29", "_0 = const 0i32"] ∧
    blockMatches f 16 "Goto" [20] [] ∧ blockMatches f 20 "Return" [] [] := by
  decide +kernel

theorem profiler_collect_reprime_no_interval {trace k}
    (path : Walk cupti_profiler_collect_sample (branchTarget cupti_profiler_collect_sample 12 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti::cupti_ops::profiler_sample_deltas" &&
      b.event != "rupti_cupti::profiler::publish_sample") = true :=
  regionAll_walk [13, 16, 20] (by decide +kernel) path (by decide +kernel)

theorem profiler_worker_busy_check_before_error :
    Requires cupti_profiler_sample_worker 38 "core::sync::atomic::store" "Switch" :=
  requires_of_site _ _ _ _ 34 "copy rc_45; _52 = move _53 == const 13i32; if move _52"
    (List.range 35 ++ List.range' 40 3 ++ List.range' 48 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profiler_worker_snapshot_status :
    let f := cupti_profiler_sample_worker
    blockMatches f 30 "Goto" [34] ["rc_45 = const 27i32"] ∧
    blockMatches f 31 "core::sync::atomic::load" [32, 51]
      ["_50 = &(*slot).reprime", "Ordering::SeqCst", "_49 = core::sync::atomic", "(move _50, move _51)"] ∧
    blockMatches f 32 "rupti_cupti::profiler::collect_sample" [33, 51]
      ["rc_45 = collect_sample", "(move _48, move _49)"] ∧
    blockMatches f 33 "Goto" [34] [] ∧
    blockMatches f 34 "Switch" [35, 37] ["copy rc_45; _52 = move _53 == const 13i32; if move _52"] ∧
    blockMatches f 37 "Switch" [38, 43] ["copy rc_45; _57 = move _58 != const 0i32; if move _57"] := by
  decide +kernel

theorem profiler_worker_error_exits :
    let f := cupti_profiler_sample_worker
    blockMatches f (branchTarget f 37 true) "core::sync::atomic::store" [39, 51]
      ["_60 = &(*slot).error", "_61 = copy rc_45", "Ordering::SeqCst", "(move _60, move _61, move _62)"] ∧
    blockMatches f 39 "Goto" [40] [] ∧ blockMatches f 40 "core::ptr::null_mut" [41, 51] [] ∧
    blockMatches f 41 "Goto" [42] [] ∧ blockMatches f 42 "Return" [] [] := by
  decide +kernel

-- Both nonfatal paths store only the baseline flag and resume the polling loop.
theorem profiler_worker_busy_retries_part1 :
    let f := cupti_profiler_sample_worker
    blockMatches f (branchTarget f 34 true) "core::sync::atomic::store" [36, 51]
      ["_55 = &(*slot).reprime", "Ordering::SeqCst", "(move _55, const true, move _56)"] ∧
    blockMatches f 36 "Goto" [45] [] ∧
    blockMatches f (branchTarget f 37 false) "core::sync::atomic::store" [44, 51]
      ["_64 = &(*slot).reprime", "Ordering::SeqCst", "(move _64, const false, move _65)"] ∧
    blockMatches f 44 "Goto" [45] [] := by
  decide +kernel

theorem profiler_worker_busy_retries_part2 :
    let f := cupti_profiler_sample_worker
    blockMatches f 45 "rupti_cupti::ffi::clock_ns" [46, 51] ["_67 = copy deadline", "_68 = clock_ns"] ∧
    blockMatches f 46 "rupti::cupti_ops::profiler_deadline_catchup" [47, 51]
      ["_69 = copy interval", "_66 = profiler_deadline_catchup(move _67, move _68, move _69)"] ∧
    blockMatches f 47 "Goto" [4] ["deadline = move _66"] ∧
    blockMatches f 4 "core::sync::atomic::load" [5, 51] ["&(*slot).quit"] := by
  decide +kernel

theorem profiler_worker_busy_before_next_poll {trace}
    (path : Walk cupti_profiler_sample_worker (branchTarget cupti_profiler_sample_worker 34 true) trace 4) :
    ∃ b ∈ trace, b.event = "rupti::cupti_ops::profiler_deadline_catchup" :=
  Flow.precedes _ _ _ [35, 36, 45, 46, 51] (by decide +kernel) path

theorem profiler_worker_sleep_before_catchup :
    Requires cupti_profiler_sample_worker 46 "rupti::cupti_ops::profiler_deadline_catchup" "rupti_cupti::ffi::sleep_abs" :=
  requires_of_cut _ _ _ _ (List.range 17 ++ [40, 41, 42, 51]) (by decide +kernel) (by decide +kernel)

theorem profiler_stop_worker_quit_before_join :
    Requires cupti_profiler_stop_worker 30 "rupti_cupti::ffi::thread_join" "core::sync::atomic::store" :=
  requires_of_cut _ _ _ _ (List.range 30 ++ [33, 34, 43, 44, 45, 46]) (by decide +kernel) (by decide +kernel)

theorem profiler_cleanup_null_checks_before_retry :
    Requires cupti_profiler_cleanup_pm_slot_locked 5 "rupti_cupti::profiler::retry_pending_close" "core::ptr::mut_ptr::is_null" :=
  requires_of_cut _ _ _ _ [0, 1, 10] (by decide +kernel) (by decide +kernel)

theorem profiler_cleanup_slot_dispatch_part1 :
    let f := cupti_profiler_cleanup_pm_slot_locked
    blockMatches f 0 "core::sync::atomic::load" [1, 10] ["&(*p).object", "Ordering::Acquire"] ∧
    blockMatches f 1 "core::ptr::mut_ptr::is_null" [2, 10] ["_3 = core::ptr::mut_ptr"] ∧
    blockMatches f 2 "Switch" [3, 7] ["if move _3"] := by
  decide +kernel

theorem profiler_cleanup_slot_dispatch_part2 :
    let f := cupti_profiler_cleanup_pm_slot_locked
    blockMatches f 3 "core::cell::get" [4, 10] ["&(*p).cfg"] ∧
    blockMatches f 4 "core::cell::get" [5, 10] ["&(*p).ctrl"] ∧
    blockMatches f 5 "rupti_cupti::profiler::retry_pending_close" [6, 10]
      ["_0 = retry_pending_close"] ∧
    blockMatches f 7 "rupti_cupti::profiler::disable_pm_slot" [8, 10] ["_8 = copy unloading", "_0 = disable_pm_slot", "(move _7, move _8)"] := by
  decide +kernel

-- A busy slot takes the short edge straight back to its iterator. A claimed
-- slot remains held across the entire bounded cleanup, including sleeps.
theorem profiler_shutdown_claim_slots_part1 :
    let f := cupti_profiler_profiler_shutdown
    blockMatches f 4 "core::array::into_iter" [5, 32] ["&PROFILERS"] ∧
    blockMatches f 5 "Goto" [6] ["iter_9 = move _6"] ∧
    blockMatches f 6 "core::slice::iter::next" [7, 32] ["&mut iter_9", "_10 = impl_Iterator"] ∧
    blockMatches f 7 "Switch" [8, 24, 31] ["@discriminant(_10)", "1isize: bb24"] ∧
    blockMatches f 24 "core::sync::atomic::swap" [25, 32]
      ["p = copy (_10 as variant Option::Some)", "_16 = &(*p).busy", "_17 = core::sync::atomic::Ordering::AcqRel",
       "_15 = core::sync::atomic", "(move _16, const true, move _17)"] := by
  decide +kernel

theorem profiler_shutdown_claim_slots_part2 :
    let f := cupti_profiler_profiler_shutdown
    blockMatches f 25 "Switch" [26, 27] ["if move _15"] ∧
    blockMatches f 26 "Goto" [30] [] ∧
    blockMatches f 27 "rupti_cupti::profiler::shutdown_pm_slot_locked" [28, 32]
      ["_19 = &(*p)", "shutdown_pm_slot_locked", "(move _19)"] ∧
    blockMatches f 28 "core::sync::atomic::store" [29, 32]
      ["_21 = &(*p).busy", "Ordering::Release", "(move _21, const false, move _22)"] ∧
    blockMatches f 29 "Goto" [30] [] ∧
    blockMatches f 30 "Goto" [6] [] := by
  decide +kernel

theorem profiler_shutdown_claim_hosts_part1 :
    let f := cupti_profiler_profiler_shutdown
    blockMatches f 8 "core::array::into_iter" [9, 32] ["&HOSTS"] ∧
    blockMatches f 9 "Goto" [10] ["iter_26 = move _23"] ∧
    blockMatches f 10 "core::slice::iter::next" [11, 32] ["&mut iter_26", "_27 = impl_Iterator"] ∧
    blockMatches f 11 "Switch" [12, 15, 23] ["@discriminant(_27)", "1isize: bb15"] ∧
    blockMatches f 15 "core::sync::atomic::swap" [16, 32]
      ["h = copy (_27 as variant Option::Some)", "_33 = &(*h).busy", "_34 = core::sync::atomic::Ordering::AcqRel",
       "_32 = core::sync::atomic", "(move _33, const true, move _34)"] ∧
    blockMatches f 16 "Switch" [17, 18] ["if move _32"] := by
  decide +kernel

theorem profiler_shutdown_claim_hosts_part2 :
    let f := cupti_profiler_profiler_shutdown
    blockMatches f 17 "Goto" [22] [] ∧
    blockMatches f 18 "core::ptr::null_mut" [19, 32] ["_36 = &(*h).object", "_37 = null_mut"] ∧
    blockMatches f 19 "core::sync::atomic::store" [20, 32]
      ["Ordering::Release", "(move _36, move _37, move _38)"] ∧
    blockMatches f 20 "core::sync::atomic::store" [21, 32]
      ["_40 = &(*h).busy", "Ordering::Release", "(move _40, const false, move _41)"] ∧
    blockMatches f 21 "Goto" [22] [] ∧
    blockMatches f 22 "Goto" [10] [] := by
  decide +kernel

theorem profiler_shutdown_claim_before_cleanup :
    Requires cupti_profiler_profiler_shutdown 27 "rupti_cupti::profiler::shutdown_pm_slot_locked"
      "core::sync::atomic::swap" :=
  requires_of_site _ _ _ _ 24 "&(*p).busy"
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 32]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profiler_shutdown_claim_before_host_clear :
    Requires cupti_profiler_profiler_shutdown 19 "core::sync::atomic::store" "core::sync::atomic::swap" :=
  requires_of_site _ _ _ _ 15 "&(*h).busy"
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem profiler_shutdown_unlock_before_next {trace}
    (path : Walk cupti_profiler_profiler_shutdown 27 trace 6) :
    ∃ b ∈ trace, chipCall "core::sync::atomic::store" "&(*p).busy" b = true :=
  Flow.precedesBy _ _ _ [27, 28, 32] (by decide +kernel) path

theorem profiler_shutdown_host_unlock_before_next {trace}
    (path : Walk cupti_profiler_profiler_shutdown 18 trace 10) :
    ∃ b ∈ trace, chipCall "core::sync::atomic::store" "&(*h).busy" b = true :=
  Flow.precedesBy _ _ _ [18, 19, 20, 32] (by decide +kernel) path

theorem profiler_shutdown_clear_initialized :
    blockMatches cupti_profiler_profiler_shutdown 2 "core::sync::atomic::store" [3, 32]
      ["_4 = &PROFILER_INITIALIZED", "_3 = &(*_4)", "Ordering::SeqCst", "(move _3, const false, move _5)"] ∧
    blockMatches cupti_profiler_profiler_shutdown 3 "Goto" [14] [] ∧
    blockMatches cupti_profiler_profiler_shutdown 12 "core::sync::atomic::store" [13, 32]
      ["_44 = &PROFILER_INITIALIZED", "_43 = &(*_44)", "Ordering::SeqCst", "(move _43, const false, move _45)"] ∧
    blockMatches cupti_profiler_profiler_shutdown 13 "Goto" [14] [] ∧
    blockMatches cupti_profiler_profiler_shutdown 14 "Return" [] [] := by
  decide +kernel

theorem profiler_shutdown_clear_before_return {trace}
    (path : Walk cupti_profiler_profiler_shutdown 0 trace 14) :
    ∃ b ∈ trace, (b.event == "core::sync::atomic::store" &&
      containsOperand "&PROFILER_INITIALIZED" b) = true :=
  Flow.precedesBy _ (fun b => b.event == "core::sync::atomic::store" &&
    containsOperand "&PROFILER_INITIALIZED" b)
    14 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
    (by decide +kernel) path

theorem profiler_shutdown_retry_guards_part1 :
    let f := cupti_profiler_shutdown_pm_slot_locked
    blockMatches cupti_profiler_SHUTDOWN_RETRIES 0 "Return" [] ["_0 = const 8usize"] ∧
    blockMatches f 0 "Goto" [1] ["attempt = const 0usize", "status = const 0i32"] ∧
    blockMatches f 1 "Switch" [2, 14] ["copy attempt; _4 = move _5 < read SHUTDOWN_RETRIES; if move _4"] ∧
    blockMatches f 2 "rupti_cupti::profiler::cleanup_pm_slot_locked" [3, 28]
      ["_7 = &(*p); _6 = cleanup_pm_slot_locked", "(move _7, const true)"] ∧
    blockMatches f 3 "Switch" [4, 5] ["status = move _6", "copy status; _8 = move _9 != const 13i32; if move _8"] := by
  decide +kernel

theorem profiler_shutdown_retry_guards_part2 :
    let f := cupti_profiler_shutdown_pm_slot_locked
    blockMatches f 4 "Goto" [15] [] ∧
    blockMatches f 5 "Switch" [6, 12] ["attempt = copy attempt wrap.+ const 1usize",
      "copy attempt; _10 = move _11 < read SHUTDOWN_RETRIES; if move _10"] ∧
    blockMatches f 12 "Goto" [13] [] ∧
    blockMatches f 13 "Goto" [1] [] ∧
    blockMatches f 14 "Goto" [15] [] := by
  decide +kernel

theorem profiler_shutdown_sleep_between_attempts_part1 :
    let f := cupti_profiler_shutdown_pm_slot_locked
    blockMatches cupti_profiler_SHUTDOWN_RETRY_NS 0 "Return" [] ["_0 = const 1000000u64"] ∧
    blockMatches f 6 "rupti_cupti::ffi::clock_ns" [7, 28] ["_13 = clock_ns(read rupti_cupti::profiler::CLOCK_MONOTONIC)"] ∧
    blockMatches f 7 "core::num::saturating_add" [8, 28] ["saturating_add(move _13, read SHUTDOWN_RETRY_NS)"] := by
  decide +kernel

theorem profiler_shutdown_sleep_between_attempts_part2 :
    let f := cupti_profiler_shutdown_pm_slot_locked
    blockMatches f 8 "Assert" [9, 28] ["_17 = copy until"] ∧
    blockMatches f 9 "Assert" [10, 28] ["move _17 ub./ const 1000000000u64", "_21 = copy until"] ∧
    blockMatches f 10 "rupti_cupti::ffi::sleep_abs" [11, 28]
      ["move _21 ub.% const 1000000000u64", "wake = Timespec", "&wake",
       "read rupti_cupti::profiler::CLOCK_MONOTONIC, read TIMER_ABSTIME, move _24"] ∧
    blockMatches f 11 "Goto" [13] [] := by
  decide +kernel

theorem profiler_shutdown_retry_advances {trace}
    (path : Walk cupti_profiler_shutdown_pm_slot_locked 3 trace 2) :
    ∃ b ∈ trace, containsOperand "attempt = copy attempt wrap.+ const 1usize" b = true :=
  Flow.precedesBy _ _ _ ([3, 4, 5] ++ List.range' 15 16) (by decide +kernel) path

theorem profiler_shutdown_retry_rechecks_bound {trace}
    (path : Walk cupti_profiler_shutdown_pm_slot_locked 5 trace 2) :
    ∃ b ∈ trace, chipCall "Switch" "_4 = move _5 < read SHUTDOWN_RETRIES" b = true :=
  Flow.precedesBy _ _ _ ([1] ++ List.range' 5 9 ++ [28]) (by decide +kernel) path

theorem profiler_shutdown_nonbusy_or_exhausted {pc trace k}
    (exitEdge : pc = branchTarget cupti_profiler_shutdown_pm_slot_locked 3 true ∨
                pc = branchTarget cupti_profiler_shutdown_pm_slot_locked 1 false)
    (path : Walk cupti_profiler_shutdown_pm_slot_locked pc trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::cleanup_pm_slot_locked" &&
      b.event != "rupti_cupti::ffi::sleep_abs") = true := by
  rcases exitEdge with rfl | rfl <;>
    exact regionAll_walk ([4] ++ List.range' 14 17) (by decide +kernel) path (by decide +kernel)

-- Refine the two loop branches above with their tested values. An unrestricted
-- Walk alone allows arbitrary choices at the loop head, even after exhaustion.
private def shutdownCalls (attempt : Nat) : List Int → Nat
  | [] => 0
  | status :: rest =>
    if branchTarget cupti_profiler_shutdown_pm_slot_locked 1 (decide (attempt < 8)) = 2 then
      if branchTarget cupti_profiler_shutdown_pm_slot_locked 3 (status != 13) = 5 then
        1 + shutdownCalls (attempt + 1) rest
      else 1
    else 0

theorem profiler_shutdown_calls_bound (results : List Int) (attempt : Nat) :
    shutdownCalls attempt results ≤ 8 - attempt := by
  induction results generalizing attempt with
  | nil => exact Nat.zero_le _
  | cons status rest ih =>
    rw [shutdownCalls]
    by_cases h : attempt < 8
    · have enter : branchTarget cupti_profiler_shutdown_pm_slot_locked 1 true = 2 := by decide +kernel
      rw [decide_eq_true h, ite_eq_left enter]
      have remaining := ih (attempt + 1)
      split <;> omega
    · have stop : branchTarget cupti_profiler_shutdown_pm_slot_locked 1 false ≠ 2 := by decide +kernel
      rw [decide_eq_false h, ite_eq_right stop]
      exact Nat.zero_le _

theorem profiler_shutdown_error_release_guard :
    let f := cupti_profiler_shutdown_pm_slot_locked
    blockMatches f 15 "Switch" [16, 29] ["copy status; _26 = move _27 != const 0i32; if move _26"] ∧
    blockMatches f 16 "core::cell::get" [17, 28] ["_30 = &(*p).ctrl", "_29 = core::cell"] ∧
    blockMatches f 17 "Switch" [18, 19] ["ctrl = &(*_29)", "copy (*ctrl).running; if move _31"] ∧
    blockMatches f 18 "Switch" [19, 23] ["copy (*ctrl).dma_stream; if move _32"] ∧
    blockMatches f 19 "rupti_cupti::profiler::release_ring" [20, 28] ["&(*p)", "(move _34)"] ∧
    blockMatches f 29 "Goto" [30] [] := by
  decide +kernel

theorem profiler_shutdown_live_polling_keeps_ring {trace k}
    (path : Walk cupti_profiler_shutdown_pm_slot_locked
      (branchTarget cupti_profiler_shutdown_pm_slot_locked 18 false) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::release_ring" &&
      b.event != "rupti_cupti::profiler::empty" && !containsOperand ".cfg" b &&
      !containsOperand ".reader" b && !containsOperand "RunConfig" b) = true :=
  regionAll_walk (List.range' 23 8) (by decide +kernel) path (by decide +kernel)

theorem profiler_shutdown_error_reset_part1 :
    let f := cupti_profiler_shutdown_pm_slot_locked
    blockMatches f 20 "rupti_cupti::profiler::empty" [21, 28]
      ["_35 = rupti_cupti::profiler::{Reader}::empty()"] ∧
    blockMatches f 21 "core::cell::get" [22, 28] ["_37 = &(*p).cfg", "_36 = core::cell"] ∧
    blockMatches f 22 "Goto" [23] ["(*_36).reader = move _35"] ∧
    blockMatches f 23 "rupti_cupti::profiler::new" [24, 28] ["_38 = rupti_cupti::profiler::{CtrlState}::new()"] := by
  decide +kernel

theorem profiler_shutdown_error_reset_part2 :
    let f := cupti_profiler_shutdown_pm_slot_locked
    blockMatches f 24 "core::cell::get" [25, 28] ["_40 = &(*p).ctrl", "_39 = core::cell"] ∧
    blockMatches f 25 "core::ptr::null_mut" [26, 28]
      ["(*_39) = move _38", "_42 = &(*p).object", "_43 = null_mut"] ∧
    blockMatches f 26 "core::sync::atomic::store" [27, 28]
      ["Ordering::Release", "(move _42, move _43, move _44)"] ∧
    blockMatches f 27 "Goto" [30] [] ∧
    blockMatches f 30 "Return" [] [] := by
  decide +kernel

theorem profiler_shutdown_error_clears_object {trace}
    (path : Walk cupti_profiler_shutdown_pm_slot_locked
      (branchTarget cupti_profiler_shutdown_pm_slot_locked 15 true) trace 30) :
    ∃ b ∈ trace, chipCall "core::sync::atomic::store" "(move _42, move _43, move _44)" b = true :=
  Flow.precedesBy _ _ _ (List.range' 16 11 ++ [28]) (by decide +kernel) path

theorem profiler_cleanup_pc_sampling_first :
    (cupti_profiler_profiler_cleanup.code[0]?).map Block.event =
      some "rupti_cupti::ffi::in_fork_child" ∧
    (cupti_profiler_profiler_cleanup.code[3]?).map Block.event =
      some "rupti_cupti::pc_sampling::pc_sampling_cleanup" := by
  decide +kernel

theorem profiler_cleanup_pc_sampling_before_slots :
    Requires cupti_profiler_profiler_cleanup 4 "core::array::into_iter"
      "rupti_cupti::pc_sampling::pc_sampling_cleanup" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 14, 38] (by decide +kernel) (by decide +kernel)

theorem profiler_cleanup_claim_before_slot :
    Requires cupti_profiler_profiler_cleanup 30 "rupti_cupti::profiler::cleanup_pm_slot_locked"
      "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 37, 38]
    (by decide +kernel) (by decide +kernel)

theorem profiler_cleanup_claim_profiler_part1 :
    let f := cupti_profiler_profiler_cleanup
    blockMatches f 4 "core::array::into_iter" [5, 38] ["&PROFILERS"] ∧
    blockMatches f 6 "core::slice::iter::next" [7, 38] ["&mut iter_6", "_7 = impl_Iterator"] ∧
    blockMatches f 7 "Switch" [8, 27, 37] ["@discriminant(_7)", "1isize: bb27"] ∧
    blockMatches f 27 "core::sync::atomic::swap" [28, 38]
      ["p = copy (_7 as variant Option::Some)", "_14 = &(*p).busy", "Ordering::AcqRel",
       "_15 = core::sync::atomic", "(move _14, const true, move _15)"] ∧
    blockMatches f 28 "Switch" [29, 30] ["if move _13"] := by
  decide +kernel

theorem profiler_cleanup_claim_profiler_part2 :
    let f := cupti_profiler_profiler_cleanup
    blockMatches f 29 "Goto" [33] ["status_12 = const 12i32"] ∧
    blockMatches f 30 "rupti_cupti::profiler::cleanup_pm_slot_locked" [31, 38]
      ["_17 = &(*p); status_16 = cleanup_pm_slot_locked", "(move _17, const false)"] ∧
    blockMatches f 31 "core::sync::atomic::store" [32, 38]
      ["_19 = &(*p).busy", "Ordering::Release", "(move _19, const false, move _20)"] ∧
    blockMatches f 32 "Goto" [33] ["status_12 = copy status_16"] := by
  decide +kernel

theorem profiler_cleanup_claim_host_part1 :
    let f := cupti_profiler_profiler_cleanup
    blockMatches f 8 "core::array::into_iter" [9, 38] ["&HOSTS"] ∧
    blockMatches f 10 "core::slice::iter::next" [11, 38] ["&mut iter_27", "_28 = impl_Iterator"] ∧
    blockMatches f 11 "Switch" [12, 15, 26] ["@discriminant(_28)", "1isize: bb15"] ∧
    blockMatches f 15 "core::sync::atomic::swap" [16, 38]
      ["h = copy (_28 as variant Option::Some)", "_34 = &(*h).busy", "Ordering::AcqRel",
       "_33 = core::sync::atomic", "(move _34, const true, move _35)"] ∧
    blockMatches f 16 "Switch" [17, 21] ["if move _33"] := by
  decide +kernel

theorem profiler_cleanup_claim_host_part2 :
    let f := cupti_profiler_profiler_cleanup
    blockMatches f 17 "Switch" [18, 19] ["_37 = copy rc; _36 = move _37 == const 0i32"] ∧
    blockMatches f 18 "Goto" [20] ["rc = const 12i32"] ∧
    blockMatches f 19 "Goto" [20] [] ∧
    blockMatches f 20 "Goto" [25] [] ∧
    blockMatches f 21 "core::ptr::null_mut" [22, 38] ["_39 = &(*h).object", "_40 = null_mut"] ∧
    blockMatches f 22 "core::sync::atomic::store" [23, 38]
      ["Ordering::Release", "(move _39, move _40, move _41)"] ∧
    blockMatches f 23 "core::sync::atomic::store" [24, 38]
      ["_43 = &(*h).busy", "Ordering::Release", "(move _43, const false, move _44)"] ∧
    blockMatches f 24 "Goto" [25] [] := by
  decide +kernel

-- Busy branches only record status and advance the iterator. Neither
-- dereferences the claimed slot nor calls a cleanup or unlock operation.
theorem profiler_cleanup_busy_skips_slot :
    let f := cupti_profiler_profiler_cleanup
    [29, 17, 18, 19, 20, 25].all (fun pc =>
      (f.code[pc]?).any fun b =>
        (b.event == "Goto" || b.event == "Switch") && !containsOperand "(*" b = true) := by
  decide +kernel

theorem profiler_cleanup_releases_before_next {trace}
    (path : Walk cupti_profiler_profiler_cleanup 30 trace 6) :
    ∃ b ∈ trace, chipCall "core::sync::atomic::store" "&(*p).busy" b = true :=
  Flow.precedesBy _ _ _ [30, 31, 38] (by decide +kernel) path

theorem profiler_cleanup_releases_host_before_next {trace}
    (path : Walk cupti_profiler_profiler_cleanup 21 trace 10) :
    ∃ b ∈ trace, chipCall "core::sync::atomic::store" "&(*h).busy" b = true :=
  Flow.precedesBy _ _ _ [21, 22, 23, 38] (by decide +kernel) path

theorem profiler_cleanup_first_error_part1 :
    let f := cupti_profiler_profiler_cleanup
    blockMatches f 33 "Switch" [34, 35] ["_22 = copy rc; _21 = move _22 == const 0i32"] ∧
    blockMatches f 34 "Goto" [36] ["_23 = copy status_12; rc = move _23"] ∧
    blockMatches f 35 "Goto" [36] [] ∧
    blockMatches f 36 "Goto" [6] [] ∧
    blockMatches f 17 "Switch" [18, 19] ["_37 = copy rc; _36 = move _37 == const 0i32"] := by
  decide +kernel

theorem profiler_cleanup_first_error_part2 :
    let f := cupti_profiler_profiler_cleanup
    blockMatches f 18 "Goto" [20] ["rc = const 12i32"] ∧
    blockMatches f 19 "Goto" [20] [] ∧
    blockMatches f 20 "Goto" [25] [] ∧
    blockMatches f 25 "Goto" [10] [] ∧
    blockMatches f 12 "rupti_cupti::profiler::finish_cleanup" [13, 38]
      ["_45 = copy rc; _0 = finish_cleanup(move _45)"] := by
  decide +kernel

theorem profiler_cleanup_preserves_first_error :
    (cupti_profiler_profiler_cleanup.code[19]?).map (containsOperand "rc =") = some false ∧
    (cupti_profiler_profiler_cleanup.code[35]?).map (containsOperand "rc =") = some false :=
  by decide +kernel

theorem profiler_cleanup_continues_after_error {trace}
    (path : Walk cupti_profiler_profiler_cleanup (branchTarget cupti_profiler_profiler_cleanup 33 true) trace 12) :
    ∃ b ∈ trace, b.event = "core::slice::iter::next" :=
  Flow.precedes _ _ _ [34, 36, 6] (by decide +kernel) path

theorem profiler_cleanup_initialized_only_cleared_on_success :
    let f := cupti_profiler_finish_cleanup
    blockMatches f 0 "Switch" [1, 4] ["copy rc; _2 = move _3 == const 0i32"] ∧
    blockMatches f 1 "core::sync::atomic::store" [2, 3]
      ["&PROFILER_INITIALIZED", "Ordering::SeqCst", "move _5, const false, move _7"] ∧
    blockMatches f 4 "Goto" [5] [] ∧ blockMatches f 5 "Return" [] ["_0 = copy rc"] := by
  decide +kernel

theorem profiler_cleanup_failure_no_store {trace k}
    (path : Walk cupti_profiler_finish_cleanup (branchTarget cupti_profiler_finish_cleanup 0 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "core::sync::atomic::store" :=
  excludes_walk [4, 5] (by decide +kernel) path (by decide +kernel)

theorem profiler_deinitialize_locked_dispatch_part1 :
    let f := cupti_profiler_op_deinitialize
    blockMatches f 0 "core::slice::iter" [1, 27] ["n = const 0usize", "_9 = &HOSTS", "_8 = &(*_9)", "_7 = unsize_cast<&'387 [ProfilerSlot], 256usize>(move _8)", "_6 = iter<'391, ProfilerSlot>[{built_in impl Sized for ProfilerSlot}](move _7) -> bb1 (unwind: bb27)"] ∧
    blockMatches f 1 "core::slice::iter" [2, 27] ["_13 = &PROFILERS", "_12 = &(*_13)", "_11 = unsize_cast<&'393 [ProfilerSlot], 16usize>(move _12)", "_10 = iter<'396, ProfilerSlot>[{built_in impl Sized for ProfilerSlot}](move _11) -> bb2 (unwind: bb27)"] ∧
    blockMatches f 2 "core::iter::traits::iterator::Iterator::chain" [3, 27] ["(move _6, move _10) -> bb3 (unwind: bb27)"] ∧
    blockMatches f 7 "core::sync::atomic::swap" [8, 27] ["slot_19 = copy (_15 as variant Option::Some)._0", "_21 = &(*slot_19).busy", "_22 = core::sync::atomic::Ordering::AcqRel {  }", "_20 = core::sync::atomic::{Atomic<bool>[{built_in impl Sized for bool}, impl_Ato"] ∧
    blockMatches f 8 "Switch" [9, 25] ["if move _20 -> bb9 else -> bb25"] ∧
    blockMatches f 25 "Goto" [5] ["n = copy n wrap.+ const 1usize"] := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem profiler_deinitialize_locked_dispatch_part2 :
    let f := cupti_profiler_op_deinitialize
    blockMatches f 10 "Switch" [11, 12] ["_25 = copy n", "_26 = read PM_MAX_HOSTS wrap.+ read PM_MAX_GPUS", "_24 = move _25 == move _26", "if move _24 -> bb11 else -> bb12"] ∧
    blockMatches f 11 "rupti_cupti::profiler::profiler_cleanup_locked" [13, 27] ["rc = profiler_cleanup_locked() -> bb13 (unwind: bb27)"] ∧
    blockMatches f 12 "Goto" [13] ["rc = const 12i32"] ∧
    blockMatches f 13 "core::slice::iter" [14, 27] ["_33 = &HOSTS", "_32 = &(*_33)", "_31 = unsize_cast<&'875 [ProfilerSlot], 256usize>(move _32)", "_30 = iter<'878, ProfilerSlot>[{built_in impl Sized for ProfilerSlot}](move _31) -> bb14 (unwind: bb27)"] ∧
    blockMatches f 14 "core::slice::iter" [15, 27] ["_37 = &PROFILERS", "_36 = &(*_37)", "_35 = unsize_cast<&'880 [ProfilerSlot], 16usize>(move _36)", "_34 = iter<'883, ProfilerSlot>[{built_in impl Sized for ProfilerSlot}](move _35) -> bb15 (unwind: bb27)"] ∧
    blockMatches f 15 "core::iter::traits::iterator::Iterator::chain" [16, 27] ["(move _30, move _34) -> bb16 (unwind: bb27)"] ∧
    blockMatches f 16 "core::iter::traits::iterator::Iterator::take" [17, 27] ["_38 = copy n", "(move _29, move _38) -> bb17 (unwind: bb27)"] ∧
    blockMatches f 22 "core::sync::atomic::store" [23, 27] ["slot_44 = copy (_40 as variant Option::Some)._0", "_46 = &(*slot_44).busy", "_47 = core::sync::atomic::Ordering::Release {  }", "_45 = core::sync::atomic::{Atomic<bool>[{built_in impl Sized for bool}, impl_Ato"] := by
  dsimp only [blockMatches]
  literal_ops cupti_profiler_op_deinitialize
  decide +kernel

theorem profiler_deinitialize_no_reclaim :
    let f := cupti_profiler_profiler_cleanup_locked
    f.code.all (fun b => b.event != "core::sync::atomic::swap") = true ∧
    blockMatches f 18 "rupti_cupti::profiler::cleanup_pm_slot_locked" [19, 24] ["&(*p)"] ∧
    blockMatches f 19 "Switch" [20, 21] ["_15 = copy rc; _14 = move _15 == const 0i32"] ∧
    blockMatches f 20 "Goto" [22] ["_16 = copy status; rc = move _16"] ∧
    blockMatches f 21 "Goto" [22] [] ∧
    blockMatches f 14 "core::ptr::null_mut" [15, 24] ["&(*h).object"] ∧
    blockMatches f 15 "core::sync::atomic::store" [16, 24] ["Ordering::Release"] ∧
    blockMatches f 11 "rupti_cupti::profiler::finish_cleanup" [12, 24]
      ["_30 = copy rc; _0 = finish_cleanup(move _30)"] := by
  decide +kernel

theorem api_finalize_cleanup_status :
    let f := cupti_api_rs_cupti_finalize
    blockMatches f 17 "rupti_cupti::profiler::profiler_cleanup" [18, 70]
      ["rc = profiler_cleanup() -> bb18"] ∧
    blockMatches f 18 "Switch" [19, 24]
      ["_21 = copy rc; _20 = move _21 != const 0i32; if move _20 -> bb19 else -> bb24"] ∧
    blockMatches f 19 "rupti::ring::gate_operand" [20, 70]
      ["&USERS", "_25 = gate_operand(read REOPEN)"] ∧
    blockMatches f 20 "core::sync::atomic::fetch_and" [21, 70]
      ["Ordering::AcqRel", "move _23, move _25, move _26"] ∧
    blockMatches f 21 "rupti_cupti::state::inside_store" [22, 70]
      ["Ordering::Release", "inside_store(const false, move _28)"] ∧
    blockMatches f 22 "rupti_cupti::state::set_last_error" [23, 70]
      ["_29 = copy rc; _0 = set_last_error(move _29)"] := by
  decide +kernel

theorem api_finalize_failure_preserves_status {trace k}
    (path : Walk cupti_api_rs_cupti_finalize (branchTarget cupti_api_rs_cupti_finalize 18 true) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::api::reset_finalize_state" &&
      (!containsOperand "_0 =" b || containsOperand "_0 = set_last_error(move _29)" b)) = true :=
  regionAll_walk [19, 20, 21, 22, 23, 67, 68, 69, 70, 71, 74, 75] (by decide +kernel) path (by decide +kernel)

-- Successful reservation requires the free-to-busy exchange followed by
-- a second null check. Losing that check releases the same slot.
theorem host_reservation :
    let f := cupti_profiler_reserve_host
    blockMatches f 1 "Switch" [2,20] ["< read PM_MAX_HOSTS"] ∧
    blockMatches f 2 "core::slice::get" [3,19] ["&HOSTS", "256usize"] ∧
    blockMatches f 7 "core::sync::atomic::swap" [8,19] ["&(*slot).busy", "Ordering::AcqRel", "const true"] ∧
    blockMatches f 8 "Switch" [9,10] ["if move _15"] ∧
    blockMatches f 10 "core::sync::atomic::load" [11,19] ["&(*slot).object", "Ordering::Acquire"] ∧
    blockMatches f 11 "core::ptr::mut_ptr::is_null" [12,19] ["move _19"] ∧
    blockMatches f 12 "Switch" [13,14] ["if move _18"] ∧
    blockMatches f 13 "Goto" [21] ["&raw const (*slot)", "Result::Ok"] ∧
    blockMatches f 14 "core::sync::atomic::store" [15,19] ["&(*slot).busy", "Ordering::Release", "const false"] := by
  decide +kernel

theorem host_claim_before_success :
    Requires cupti_profiler_reserve_host 13 "Goto" "core::sync::atomic::swap" :=
  requires_of_cut _ _ _ _ [0,1,2,3,4,5,6,7,16,17,18,19,20,21] (by decide +kernel) (by decide +kernel)

theorem host_release :
    blockMatches cupti_profiler_op_host_release 0 "core::ptr::null_mut" [1,3] ["&(*slot).object"] ∧
    blockMatches cupti_profiler_op_host_release 1 "core::sync::atomic::store" [2,3] ["Ordering::Release", "move _4, move _5"] ∧
    blockMatches cupti_profiler_run_entry 28 "Indirect" [29,40] ["slot = copy (claimed as variant Result::Ok)._0"] ∧
    blockMatches cupti_profiler_run_entry 29 "core::ptr::const_ptr::is_null" [30,40] ["copy slot"] ∧
    blockMatches cupti_profiler_run_entry 30 "Switch" [31,32] ["if move _48"] ∧
    blockMatches cupti_profiler_run_entry 32 "core::sync::atomic::store" [33,40] ["&(*slot).busy", "Ordering::Release", "const false"] := by
  decide +kernel

end Flow.RuntimeOrder
