import Rupti.Proofs.RuntimeOrder.Common

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

theorem counter_start_records_retained_before_status_part2 :
    let f := counter_ops_start_attempt_ops
    blockMatches f 48 "Goto" [49] ["(*client).stream.backlog_dirty = const true"] ∧
    blockMatches f 49 "Switch" [50, 53] ["_102 = copy rc", "_101 = move _102 == const 0i32", "if move _101 -> bb50 else -> bb53"] ∧
    blockMatches f 50 "Switch" [51, 52] ["(*client).stream.trigger_dirty = const false", "(*client).stream.backlog_dirty = const false", "(*client).stream.overflow_pending = const false", "(*client).stream.overflow_remnant = const false", "(*client).stream.has_pending = const false", "_103 = copy start_ts", "(*client).stream.min_ts = move _103", "_104 = copy required_mask", "(*client).stream.required = move _104", "(*client).stream.lts_clk_khz = const 0u32", "(*client).stream.prev_ts = const 0u64", "(*client).stream.cur_ts = const 0u64", "(*client).stream.cur_words = [const 0u32", "20usize]", "(*client).stream.cur_sm0_parts = const 0u32", "_105 = copy gen_checked", "if move _105 -> bb51 else -> bb52"] ∧
    blockMatches f 51 "Goto" [52] ["(*client).stream.gen_owned = const true"] ∧
    blockMatches f 52 "Goto" [54] ["(*client).stream.streaming = const true", "(*client).stream.tail_pending = const true", "(*client).stream.overflow_seen = const false"] ∧
    blockMatches f 53 "Goto" [54] [] := by
  decide +kernel

theorem counter_start_returns_setup_status :
    blockMatches counter_ops_start_attempt_ops 54 "Goto" [60] ["_0 = copy rc"] := by
  decide +kernel

theorem counter_mux_strict :
    let f := counter_ops_write_mux
    blockMatches f 0 "rupti::rm_proto::empty" [1, 5] ["copy op._0", "copy op._1", "copy op._2"] ∧
    blockMatches f 1 "rupti::counter_ops::push_write_ops" [2, 5] ["copy mask"] ∧
    blockMatches f 2 "rupti::counter_ops::profile_for" [3, 5] ["copy off"] ∧
    blockMatches f 3 "rupti::counter_ops::exec_stream_batch_ops" [4, 5] ["exec_stream_batch_ops"] := by
  decide +kernel

theorem counter_mux_first_read :
    let f := counter_ops_program_mux
    blockMatches f 0 "Assert" [1, 16] ["_9 = copy i", "_8 = cast<usize>(move _9)", "_10 = copy _8 < const 202usize", "assert assert(move _10 == true) (bounds_check) -> bb1 (unwind: bb16)"] ∧
    blockMatches f 1 "Switch" [2, 3] ["_7 = copy (*journal).pending[copy _8]", "if move _7 -> bb2 else -> bb3"] ∧
    blockMatches f 2 "Goto" [13] [] ∧
    blockMatches f 3 "rupti::rm_proto::empty" [4, 16] ["batch = rupti::rm_proto::{Batch}::empty(const 0u32) -> bb4 (unwind: bb16)"] ∧
    blockMatches f 4 "Assert" [5, 16] ["batch.count = const 1u32", "_12 = const 0usize", "_13 = copy _12 < const 124usize", "assert assert(move _13 == true) (bounds_check) -> bb5 (unwind: bb16)"] ∧
    blockMatches f 5 "Assert" [6, 16] ["batch.ops[copy _12].op = const 0u8", "_14 = copy op._0", "_15 = const 0usize", "_16 = copy _15 < const 124usize", "assert assert(move _16 == true) (bounds_check) -> bb6 (unwind: bb16)"] ∧
    blockMatches f 6 "Assert" [7, 16] ["batch.ops[copy _15].offset = move _14", "_17 = const 0usize", "_18 = copy _17 < const 124usize", "assert assert(move _18 == true) (bounds_check) -> bb7 (unwind: bb16)"] ∧
    blockMatches f 7 "rupti::counter_ops::exec_stream_batch_ops" [8, 16] ["batch.ops[copy _17].mask = read core::num::{u32}::MAX", "_22 = &two-phase-mut (*os)", "_23 = copy profiler", "_25 = &mut batch", "_24 = &two-phase-mut (*_25)", "_42 = read rupti::counter_ops::program_mux::{promoted_const}<'17, '18, O>[TraitClause0, TraitClause1]", "_27 = &(*_42)", "_26 = &(*_27)", "_21 = exec_stream_batch_ops<'29, '30, '31, O>[TraitClause0, TraitClause1](move _22, move _23, move _24, move _26) -> bb8 (unwind: bb16)"] := by
  decide +kernel

theorem counter_mux_save_before_write :
    let f := counter_ops_program_mux
    blockMatches f 8 "Switch" [9, 10] ["rc = copy _21._0", "ioctl = copy _21._1", "_29 = copy rc", "_28 = move _29 != const 0i32", "if move _28 -> bb9 else -> bb10"] ∧
    blockMatches f 9 "Goto" [15] ["_30 = copy rc", "_31 = copy ioctl", "_0 = (move _30, move _31, const false)"] ∧
    blockMatches f 11 "Assert" [12, 16] ["_32 = copy batch.ops[copy _33].value", "_36 = copy i", "_35 = cast<usize>(move _36)", "_37 = copy _35 < const 202usize", "assert assert(move _37 == true) (bounds_check) -> bb12 (unwind: bb16)"] ∧
    blockMatches f 12 "Goto" [13] ["(*journal).saved[copy _35] = move _32"] ∧
    blockMatches f 2 "Goto" [13] [] ∧
    blockMatches f 13 "rupti::counter_ops::write_mux" [14, 16] ["_38 = &two-phase-mut (*os)", "_39 = copy profiler", "_40 = copy v", "_41 = copy op", "_0 = write_mux<'16, O>[TraitClause0, TraitClause1](move _38, move _39, move _40, move _41) -> bb14 (unwind: bb16)"] := by
  decide +kernel

theorem counter_mux_failed_read_no_write {trace k}
    (path : Walk counter_ops_program_mux (branchTarget counter_ops_program_mux 8 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "(*" b) = true :=
  regionAll_walk [9, 15] (by decide +kernel) path (by decide +kernel)

theorem counter_mux_route :
    let f := counter_ops_program_stream_muxes_ops
    blockMatches f 0 "rupti::pma::stream_routes" [1, 31] ["_10 = copy v", "_11 = copy (*journal).available", "_9 = stream_routes(move _10, move _11) -> bb1 (unwind: bb31)"] ∧
    blockMatches f 1 "rupti::pma::requested_routes" [2, 31] ["_12 = copy (*journal).required", "routes = requested_routes(move _9, move _12) -> bb2 (unwind: bb31)"] ∧
    blockMatches f 3 "Switch" [4, 29] ["_15 = copy i", "_14 = move _15 < const 202u32", "if move _14 -> bb4 else -> bb29"] ∧
    blockMatches f 4 "rupti::counter_ops::mux_slots" [5, 31] ["_17 = copy v", "_18 = copy i", "_19 = copy (*journal).required", "slots = mux_slots(move _17, move _18, move _19) -> bb5 (unwind: bb31)"] ∧
    blockMatches f 5 "Switch" [6, 24] ["_22 = copy routes", "_23 = copy slots", "_21 = move _22 & move _23", "_20 = move _21 != const 0u32", "if move _20 -> bb6 else -> bb24"] ∧
    blockMatches f 6 "rupti::counter_ops::mux_op" [7, 31] ["_25 = copy v", "_26 = copy topo", "_27 = copy i", "_28 = copy (*journal).required", "_24 = mux_op<'40>(move _25, move _26, move _27, move _28) -> bb7 (unwind: bb31)"] ∧
    blockMatches f 8 "rupti::counter_ops::program_mux" [9, 31] ["op = copy (_24 as variant Option::Some)._0", "_35 = &two-phase-mut (*os)", "_36 = copy profiler", "_37 = copy v", "_38 = copy op", "_39 = &two-phase-mut (*journal)", "_40 = copy i", "_34 = program_mux<'47, '48, O>[TraitClause0, TraitClause1](move _35, move _36, move _37, move _38, move _39, move _40) -> bb9 (unwind: bb31)"] ∧
    blockMatches f 20 "Switch" [21, 22] ["_60 = copy i", "_59 = move _60 >= const 10u32", "if move _59 -> bb21 else -> bb22"] := by
  decide +kernel

theorem counter_mux_journal :
    let f := counter_ops_program_stream_muxes_ops
    blockMatches f 9 "Switch" [10, 11] ["rc = copy _34._0", "ioctl = copy _34._1", "uncertain = copy _34._2", "_42 = copy rc", "_41 = move _42 == const 0i32", "if move _41 -> bb10 else -> bb11"] ∧
    blockMatches f 10 "Goto" [12] [] ∧
    blockMatches f 11 "Switch" [12, 15] ["_43 = copy uncertain", "if move _43 -> bb12 else -> bb15"] ∧
    blockMatches f 12 "Assert" [13, 31] ["_45 = copy i", "_44 = cast<usize>(move _45)", "_46 = copy _44 < const 202usize", "assert assert(move _46 == true) (bounds_check) -> bb13 (unwind: bb31)"] ∧
    blockMatches f 13 "core::num::saturating_add" [14, 31] ["(*journal).pending[copy _44] = const true", "_48 = copy (*journal).dirty", "_47 = core::num::{u32}::saturating_add(move _48, const 1u32) -> bb14 (unwind: bb31)"] ∧
    blockMatches f 14 "Goto" [15] ["(*journal).dirty = move _47"] ∧
    blockMatches f 15 "Switch" [16, 18] ["_50 = copy rc", "_49 = move _50 != const 0i32", "if move _49 -> bb16 else -> bb18"] ∧
    blockMatches f 16 "rupti::counter_ops::record_stream_error" [17, 31] ["_52 = copy slots", "_51 = ~(move _52)", "routes = copy routes & move _51", "_54 = &two-phase-mut (*slot_errors)", "_55 = copy slots", "_56 = copy rc", "_57 = copy ioctl", "_58 = &two-phase-mut (*seq)", "_53 = record_stream_error<'55, '56>(move _54, move _55, move _56, move _57, move _58) -> bb17 (unwind: bb31)"] := by
  decide +kernel

theorem counter_mux_reverse :
    let f := counter_ops_clear_muxes_ops
    blockMatches f 0 "Goto" [1] ["i = const 202u32", "first = const 0i32"] ∧
    blockMatches f 1 "Switch" [2, 28] ["_10 = copy i", "_9 = move _10 > const 0u32", "if move _9 -> bb2 else -> bb28"] ∧
    blockMatches f 2 "core::intrinsics::sub_with_overflow" [3, 27] ["_11 = sub_with_overflow<u32>[{built_in impl Sized for u32}, impl_Copy_for_u32](copy i, const 1u32) -> bb3 (unwind: bb27)"] ∧
    blockMatches f 4 "Assert" [5, 26] ["i = move _11._0", "_14 = copy i", "_13 = cast<usize>(move _14)", "_15 = copy _13 < const 202usize", "assert assert(move _15 == true) (bounds_check) -> bb5 (unwind: bb26)"] ∧
    blockMatches f 5 "Switch" [6, 24] ["_12 = copy (*journal).pending[copy _13]", "if move _12 -> bb6 else -> bb24"] ∧
    blockMatches f 6 "rupti::counter_ops::mux_slots" [7, 26] ["_18 = copy keep", "_20 = copy v", "_21 = copy i", "_22 = copy (*journal).required", "_19 = mux_slots(move _20, move _21, move _22) -> bb7 (unwind: bb26)"] ∧
    blockMatches f 7 "Switch" [8, 23] ["_17 = move _18 & move _19", "_16 = move _17 == const 0u32", "if move _16 -> bb8 else -> bb23"] ∧
    blockMatches f 8 "rupti::counter_ops::mux_op" [9, 26] ["_25 = copy v", "_26 = copy topo", "_27 = copy i", "_28 = copy (*journal).required", "_24 = mux_op<'33>(move _25, move _26, move _27, move _28) -> bb9 (unwind: bb26)"] ∧
    blockMatches f 11 "rupti::counter_ops::write_mux" [12, 26] ["_39 = copy (*journal).saved[copy _40]", "_43 = copy mask", "_38 = move _39 & move _43", "_44 = copy mask", "_36 = (move _37, move _38, move _44)", "_32 = write_mux<'37, O>[TraitClause0, TraitClause1](move _33, move _34, move _35, move _36) -> bb12 (unwind: bb26)"] ∧
    blockMatches f 14 "Switch" [15, 18] ["_46 = copy rc", "_45 = move _46 == const 0i32", "if move _45 -> bb15 else -> bb18"] ∧
    blockMatches f 15 "Assert" [16, 26] ["_48 = copy i", "_47 = cast<usize>(move _48)", "_49 = copy _47 < const 202usize", "assert assert(move _49 == true) (bounds_check) -> bb16 (unwind: bb26)"] ∧
    blockMatches f 16 "core::num::saturating_sub" [17, 26] ["(*journal).pending[copy _47] = const false", "_51 = copy (*journal).dirty", "_50 = core::num::{u32}::saturating_sub(move _51, const 1u32) -> bb17 (unwind: bb26)"] ∧
    blockMatches f 17 "Goto" [22] ["(*journal).dirty = move _50"] ∧
    blockMatches f 18 "Switch" [19, 20] ["_53 = copy first", "_52 = move _53 == const 0i32", "if move _52 -> bb19 else -> bb20"] ∧
    blockMatches f 19 "Goto" [21] ["_54 = copy rc", "first = move _54"] := by
  decide +kernel

theorem counter_periodic_muxes_before_units :
    Requires counter_ops_prepare_periodic_setup_ops 39 "rupti::counter_ops::program_stream_units_ops"
      "rupti::counter_ops::program_stream_muxes_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 65, 66, 68, 69, 70, 71, 72, 73] (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1800000 in
theorem counter_unit_mux_guard_part1 :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 38 "rupti::counter_ops::program_stream_muxes_ops" [39, 73] ["slot_errors = [move _73", "13usize]", "seq = const 0u32", "_75 = copy required_mask", "(*journal).required = move _75", "_77 = &two-phase-mut (*os)", "_78 = copy profiler", "_79 = copy v", "_80 = copy topo", "_82 = &mut slot_errors", "_81 = &two-phase-mut (*_82)", "_84 = &mut seq", "_83 = &two-phase-mut (*_84)", "_85 = &two-phase-mut (*journal)", "(move _77, move _78, move _79, move _80, move _81, move _83, move _85) -> bb39 (unwind: bb73)"] ∧
    blockMatches f 39 "rupti::counter_ops::program_stream_units_ops" [40, 73] ["_89 = &two-phase-mut (*os)", "_90 = copy profiler", "_91 = copy v", "_92 = copy gpcs", "_93 = copy max_tpc", "_94 = &(*masks)", "_95 = copy mux_units", "_96 = copy required_mask", "_97 = &two-phase-mut (*armed)", "_99 = &mut slot_errors", "_98 = &two-phase-mut (*_99)", "_101 = &mut seq", "_100 = &two-phase-mut (*_101)", "(move _89, move _90, move _91, move _92, move _93, move _94, move _95, move _96, move _97, move _98, move _100) -> bb40 (unwind: bb73)"] := by
  decide +kernel

theorem counter_unit_mux_guard_part2 :
    let f := counter_ops_program_rank_ops
    blockMatches f 2 "Assert" [3, 60] ["_19 = copy mux_units", "_21 = copy slot", "_22 = copy _21 < const 32u32", "assert assert(move _22 == true) (overflow) -> bb3 (unwind: bb60)"] ∧
    blockMatches f 3 "Switch" [4, 8] ["_20 = const 1u32 wrap.<< move _21", "_18 = move _19 & move _20", "_17 = move _18 == const 0u32", "if move _17 -> bb4 else -> bb8"] ∧
    blockMatches f 4 "core::intrinsics::add_with_overflow" [5, 7] ["_23 = add_with_overflow<u32>[{built_in impl Sized for u32}, impl_Copy_for_u32](copy slot, const 1u32) -> bb5 (unwind: bb7)"] ∧
    blockMatches f 5 "Assert" [6, 60] ["assert assert(move _23._1 == false) (overflow) -> bb6 (unwind: bb60)"] ∧
    blockMatches f 6 "Goto" [1] ["slot = move _23._0"] := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem counter_rank_iteration :
    let f := counter_ops_program_stream_units_ops
    blockMatches f 0 "Goto" [1] ["count = const 0usize", "rank = const 0u32", "complete = copy mux_units"] ∧
    blockMatches f 1 "Switch" [2, 30] ["_16 = copy rank", "_15 = move _16 < const 192u32", "if move _15 -> bb2 else -> bb30"] ∧
    blockMatches f 2 "Switch" [3, 4] ["_19 = copy rank", "_18 = move _19 == const 0u32", "if move _18 -> bb3 else -> bb4"] ∧
    blockMatches f 3 "Goto" [5] ["selected = copy mux_units"] ∧
    blockMatches f 4 "Goto" [5] ["_20 = copy mux_units", "selected = move _20 & const 15u32"] ∧
    blockMatches f 5 "Switch" [6, 14] ["_22 = copy rank", "_21 = move _22 > const 0u32", "if move _21 -> bb6 else -> bb14"] ∧
    blockMatches f 6 "Switch" [7, 8] ["_24 = copy selected", "_23 = move _24 == const 0u32", "if move _23 -> bb7 else -> bb8"] ∧
    blockMatches f 8 "rupti::pma::pmm_stream_tpc_slot" [9, 29] ["_28 = copy gpcs", "_29 = copy max_tpc", "_30 = &(*masks)", "_31 = copy rank", "_27 = pmm_stream_tpc_slot<'21>(move _28, move _29, move _30, move _31) -> bb9 (unwind: bb29)"] ∧
    blockMatches f 9 "core::option::is_none" [10, 29] ["_26 = &_27", "_25 = is_none<'25, (u32, u32, u32)>[{built_in impl Sized for (u32, u32, u32)}](move _26) -> bb10 (unwind: bb29)"] ∧
    blockMatches f 10 "Switch" [11, 13] ["if move _25 -> bb11 else -> bb13"] ∧
    blockMatches f 15 "Switch" [16, 17] ["_34 = copy required", "_33 = move _34 == const 0u32", "if move _33 -> bb16 else -> bb17"] ∧
    blockMatches f 16 "Goto" [18] ["target = Option::None {  }"] ∧
    blockMatches f 17 "Goto" [18] ["_35 = copy rank", "target = Option::Some { _0: move _35 }"] ∧
    blockMatches f 18 "rupti::counter_ops::program_rank_ops" [19, 29] ["_39 = &two-phase-mut (*os)", "_40 = copy profiler", "_41 = copy v", "_42 = copy gpcs", "_43 = copy max_tpc", "_44 = &(*masks)", "_45 = copy selected", "_46 = &two-phase-mut (*armed)", "_47 = &two-phase-mut (*slot_errors)", "_48 = &two-phase-mut (*seq)", "_49 = copy target", "_50 = copy count", "(move _39, move _40, move _41, move _42, move _43, move _44, move _45, move _46, move _47, move _48, move _49, move _50) -> bb19 (unwind: bb29)"] ∧
    blockMatches f 19 "Switch" [20, 21] ["next = copy _38._0", "confirmed = copy _38._1", "_51 = copy next", "count = move _51", "_53 = copy confirmed", "_55 = copy selected", "_54 = ~(move _55)", "_52 = move _53 | move _54", "complete = copy complete & move _52", "_57 = copy required", "_56 = move _57 == const 0u32", "if move _56 -> bb20 else -> bb21"] ∧
    blockMatches f 21 "Switch" [22, 25] ["_59 = copy confirmed", "_60 = copy selected", "_58 = move _59 != move _60", "if move _58 -> bb22 else -> bb25"] ∧
    blockMatches f 25 "core::intrinsics::add_with_overflow" [26, 28] ["_61 = add_with_overflow<u32>[{built_in impl Sized for u32}, impl_Copy_for_u32](copy rank, const 1u32) -> bb26 (unwind: bb28)"] ∧
    blockMatches f 27 "Goto" [1] ["rank = move _61._0"] := by
  decide +kernel

theorem counter_stop_strict_batch_part1 :
    let f := counter_ops_disarm_periodic_ops
    blockMatches f 0 "rupti::rm_proto::empty" [1, 16] [] ∧
    blockMatches f 1 "Goto" [2] ["i = const 0u32"] ∧
    blockMatches f 2 "Switch" [3, 11] ["_9 = copy i", "_8 = move _9 < const 2u32", "if move _8 -> bb3 else -> bb11"] ∧
    blockMatches f 3 "rupti::pma::pm_periodic_stop_write" [4, 16] ["_11 = copy v", "_12 = copy i", "_10 = pm_periodic_stop_write(move _11, move _12) -> bb4 (unwind: bb16)"] ∧
    blockMatches f 4 "Switch" [5, 7] ["_13 = @discriminant(_10)", "switch move _13 -> 1isize: bb5, otherwise: bb7"] ∧
    blockMatches f 5 "rupti::counter_ops::push_write_ops" [6, 16] ["offset = copy (_10 as variant Option::Some)._0._0", "value = copy (_10 as variant Option::Some)._0._1", "mask = copy (_10 as variant Option::Some)._0._2", "_19 = &mut batch", "_18 = &two-phase-mut (*_19)", "_20 = copy offset", "_21 = copy value", "_22 = copy mask", "_17 = push_write_ops<'20>(move _18, move _20, move _21, move _22) -> bb6 (unwind: bb16)"] := by
  decide +kernel

theorem counter_stop_strict_batch_part2 :
    let f := counter_ops_disarm_periodic_ops
    blockMatches f 7 "core::intrinsics::add_with_overflow" [8, 10] ["_23 = add_with_overflow<u32>[{built_in impl Sized for u32}, impl_Copy_for_u32](copy i, const 1u32) -> bb8 (unwind: bb10)"] ∧
    blockMatches f 9 "Goto" [2] ["i = move _23._0"] ∧
    blockMatches f 11 "Switch" [12, 13] ["_25 = copy batch.count", "_24 = move _25 == const 0u32", "if move _24 -> bb12 else -> bb13"] ∧
    blockMatches f 12 "Goto" [15] ["_0 = const -95i32"] ∧
    blockMatches f 13 "rupti::counter_ops::disarm_batches" [14, 16] ["_26 = &two-phase-mut (*os)", "_27 = copy profiler", "_28 = &(*armed)", "_29 = copy count", "_30 = move batch", "_0 = disarm_batches<'15, '16, O>[TraitClause0, TraitClause1](move _26, move _27, move _28, move _29, move _30) -> bb14 (unwind: bb16)"] := by
  decide +kernel

theorem counter_stop_disarm_before_exec :
    Requires counter_ops_disarm_batches 4 "rupti::counter_ops::exec_batch_ops" "rupti::counter_ops::append_disarm_writes" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11] (by decide +kernel) (by decide +kernel)

theorem counter_physical_tpc_and_variant :
    let f := counter_ops_program_rank_ops
    blockMatches f 10 "core::option::unwrap_or" [11, 60] ["group = copy (_27 as variant Option::Some)._0", "_32 = copy gpcs", "_33 = copy max_tpc", "_34 = &(*masks)", "_36 = copy rank", "_37 = copy group", "_35 = unwrap_or<u32>[{built_in impl Sized for u32}, {built_in impl Destruct for u32}](move _36, move _37) -> bb11 (unwind: bb60)"] ∧
    blockMatches f 11 "rupti::pma::pmm_stream_tpc_slot" [12, 60] ["_31 = pmm_stream_tpc_slot<'26>(move _32, move _33, move _34, move _35) -> bb12 (unwind: bb60)"] ∧
    blockMatches f 13 "Switch" [14, 15] ["g = copy (_31 as variant Option::Some)._0._0", "physical = copy (_31 as variant Option::Some)._0._1", "local = copy (_31 as variant Option::Some)._0._2", "_42 = copy g", "gpc = move _42", "_44 = @discriminant(v)", "switch move _44 -> 6isize: bb14, 8isize: bb14, 9isize: bb14, 10isize: bb14, otherwise: bb15"] ∧
    blockMatches f 14 "Goto" [16] ["_43 = copy physical"] ∧
    blockMatches f 15 "Goto" [16] ["_43 = copy local"] ∧
    blockMatches f 16 "Goto" [18] ["tpc = move _43"] ∧
    blockMatches f 20 "rupti::pma::pmm_stream_unit" [21, 60] ["_47 = copy v", "_48 = copy gpc", "_49 = copy tpc", "_50 = copy slot", "_46 = pmm_stream_unit(move _47, move _48, move _49, move _50) -> bb21 (unwind: bb60)"] ∧
    blockMatches f 25 "rupti::pma::pmm_metric_program_write_for" [26, 60] ["_60 = copy v", "_61 = copy base", "_62 = copy profile", "_63 = copy tag", "_64 = copy step", "_59 = pmm_metric_program_write_for(move _60, move _61, move _62, move _63, move _64) -> bb26 (unwind: bb60)"] := by
  decide +kernel

theorem counter_unit_strict_batch :
    let f := counter_ops_program_rank_ops
    blockMatches f 22 "rupti::rm_proto::empty" [23, 60] ["base = copy (_46 as variant Option::Some)._0._0", "profile = copy (_46 as variant Option::Some)._0._1", "tag = copy (_46 as variant Option::Some)._0._2", "batch = rupti::rm_proto::{Batch}::empty(const 0u32) -> bb23 (unwind: bb60)"] ∧
    blockMatches f 32 "rupti::counter_ops::exec_stream_batch_ops" [33, 60] ["_79 = &two-phase-mut (*os)", "_80 = copy profiler", "_82 = &mut batch", "_81 = &two-phase-mut (*_82)", "_114 = read rupti::counter_ops::program_rank_ops::{promoted_const}<'27, '28, '29, '30, '31, O>[TraitClause0, TraitClause1]", "_84 = &(*_114)", "_83 = &(*_84)", "_78 = exec_stream_batch_ops<'42, '43, '44, O>[TraitClause0, TraitClause1](move _79, move _80, move _81, move _83) -> bb33 (unwind: bb60)"] ∧
    blockMatches f 33 "Switch" [34, 45] ["rc = copy _78._0", "ioctl = copy _78._1", "maybe_committed = copy _78._2", "_86 = copy rc", "_85 = move _86 != const 0i32", "if move _85 -> bb34 else -> bb45"] ∧
    blockMatches f 35 "rupti::counter_ops::record_stream_error" [36, 60] ["_89 = const 1u32 wrap.<< move _90", "_92 = copy rc", "_93 = copy ioctl", "_94 = &two-phase-mut (*seq)", "_87 = record_stream_error<'55, '56>(move _88, move _89, move _92, move _93, move _94) -> bb36 (unwind: bb60)"] ∧
    blockMatches f 45 "Switch" [46, 52] ["_103 = copy armed_count", "_102 = move _103 < read MAX_ARMED", "if move _102 -> bb46 else -> bb52"] ∧
    blockMatches f 46 "Assert" [47, 60] ["_104 = copy base", "_105 = copy armed_count", "_106 = copy _105 < const 387usize", "assert assert(move _106 == true) (bounds_check) -> bb47 (unwind: bb60)"] ∧
    blockMatches f 47 "core::intrinsics::add_with_overflow" [48, 51] ["(*armed)[copy _105] = move _104", "_107 = add_with_overflow<usize>[{built_in impl Sized for usize}, impl_Copy_for_usize](copy armed_count, const 1usize) -> bb48 (unwind: bb51)"] ∧
    blockMatches f 49 "Assert" [50, 60] ["armed_count = move _107._0", "_109 = copy slot", "_110 = copy _109 < const 32u32", "assert assert(move _110 == true) (overflow) -> bb50 (unwind: bb60)"] ∧
    blockMatches f 50 "Goto" [53] ["_108 = const 1u32 wrap.<< move _109", "armed_units = copy armed_units | move _108"] ∧
    blockMatches f 61 "Return" [] ["_112 = copy armed_count", "_113 = copy armed_units", "_0 = (move _112, move _113)", "return"] := by
  decide +kernel

theorem counter_unit_uncertain_cleanup_only_part1 :
    let f := counter_ops_program_rank_ops
    blockMatches f 36 "Switch" [37, 44] ["_95 = copy maybe_committed", "if move _95 -> bb37 else -> bb44"] ∧
    blockMatches f 37 "Switch" [38, 43] ["_97 = copy armed_count", "_96 = move _97 < read MAX_ARMED", "if move _96 -> bb38 else -> bb43"] ∧
    blockMatches f 38 "Assert" [39, 60] ["_98 = copy base", "_99 = copy armed_count", "_100 = copy _99 < const 387usize", "assert assert(move _100 == true) (bounds_check) -> bb39 (unwind: bb60)"] ∧
    blockMatches f 39 "core::intrinsics::add_with_overflow" [40, 42] ["(*armed)[copy _99] = move _98", "_101 = add_with_overflow<usize>[{built_in impl Sized for usize}, impl_Copy_for_usize](copy armed_count, const 1usize) -> bb40 (unwind: bb42)"] := by
  decide +kernel

theorem counter_unit_uncertain_cleanup_only_part2 :
    let f := counter_ops_program_rank_ops
    blockMatches f 40 "Assert" [41, 60] ["assert assert(move _101._1 == false) (overflow) -> bb41 (unwind: bb60)"] ∧
    blockMatches f 41 "Goto" [44] ["armed_count = move _101._0"] ∧
    blockMatches f 43 "Goto" [44] [] ∧
    blockMatches f 44 "Goto" [54] [] := by
  decide +kernel

theorem counter_unit_exec_before_uncertain_record :
    Requires counter_ops_program_rank_ops 39 "core::intrinsics::add_with_overflow" "rupti::counter_ops::exec_stream_batch_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 55, 56, 57, 58, 59, 60, 61] (by decide +kernel) (by decide +kernel)

theorem counter_unit_exec_before_record :
    Requires counter_ops_program_rank_ops 47 "core::intrinsics::add_with_overflow" "rupti::counter_ops::exec_stream_batch_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 55, 56, 57, 58, 59, 60, 61] (by decide +kernel) (by decide +kernel)

theorem counter_rm_default_page_size :
    let f := counters_rm_alloc_mem
    blockMatches f 2 "Assert" [3, 22] ["_15 = copy attr2"] ∧
    blockMatches f 3 "Assert" [4, 22] ["_14 = move _15 wrap.<< const 32i32", "_18 = const 3usize"] ∧
    blockMatches f 4 "Assert" [5, 22] ["mem[copy _18] = const 704643072u64 | move _14"] := by
  decide +kernel

theorem counter_rm_alloc_mem_pre545_part1 :
    let f := counters_rm_alloc_mem
    blockMatches f 7 "rupti::profiler::alloc_prefix" [8, 22] ["legacy = copy mem", "&mut mem", "rc = alloc_prefix", "[u64; 16usize]", "const 62u32", "const 128u32"] ∧
    blockMatches f 8 "Switch" [9, 12] ["copy rc", "!= const 64i32"] ∧
    blockMatches f 9 "Switch" [10, 11] ["copy rc", "!= const 58i32"] ∧
    blockMatches f 10 "Goto" [20] [] := by
  decide +kernel

theorem counter_rm_alloc_mem_pre545_part2 :
    let f := counters_rm_alloc_mem
    blockMatches f 11 "Goto" [13] [] ∧
    blockMatches f 12 "Goto" [13] [] ∧
    blockMatches f 13 "rupti::counters::legacy_memory_abi" [14, 22] ["_40 = legacy_memory_abi"] ∧
    blockMatches f 14 "Switch" [15, 20] ["if move _40"] ∧
    blockMatches f 15 "rupti::profiler::alloc_prefix" [16, 22] ["&mut legacy", "[u64; 16usize]", "const 62u32", "const 120u32"] ∧
    blockMatches f 16 "Switch" [17, 18] ["== const 0i32"] ∧
    blockMatches f 17 "Goto" [19] ["_0 = const 0i32"] ∧
    blockMatches f 18 "Goto" [19] ["_0 = copy rc"] ∧
    blockMatches f 20 "Goto" [21] ["_0 = copy rc"] := by
  decide +kernel

theorem counter_rm_prefix_requires_old_branch :
    Requires counters_rm_alloc_mem 15 "rupti::profiler::alloc_prefix" "rupti::counters::legacy_memory_abi" :=
  requires_of_cut _ _ _ _ (List.range 14 ++ [20, 21, 22]) (by decide +kernel) (by decide +kernel)

theorem counter_rm_running_driver :
    let f := rm_driver_prefix
    blockMatches f 0 "core::ffi::c_str::as_ptr" [1, 10] ["prefix = [const 0u8; 4usize]"] ∧
    blockMatches f 1 "rupti::rm::syscall" [2, 10] ["driver_prefix::OPENAT", "const 524288usize"] ∧
    blockMatches f 2 "Switch" [3, 8] [">= const 0isize"] ∧
    blockMatches f 5 "rupti::rm::syscall" [6, 10] ["read READ, move _11, move _13, move _17"] ∧
    blockMatches f 6 "rupti::rm::close" [7, 10] ["copy fd"] := by
  decide +kernel

theorem counter_rm_legacy_branch :
    let f := counters_legacy_memory_abi
    blockMatches f 0 "rupti::rm::driver_prefix" [1, 16] ["driver_prefix"] ∧
    blockMatches f 1 "core::num::is_ascii_digit" [2, 16] ["&a"] ∧
    blockMatches f 3 "core::num::is_ascii_digit" [4, 16] ["&b"] ∧
    blockMatches f 5 "core::num::is_ascii_digit" [6, 16] ["&c"] ∧
    blockMatches f 7 "Switch" [8, 10] ["copy dot", "== const 46u8"] ∧
    blockMatches f 8 "core::array::lt" [9, 16] ["[const 53u8, const 52u8, const 53u8]"] ∧
    blockMatches f 14 "Goto" [15] ["_0 = const false"] := by
  decide +kernel

theorem counter_rm_alloc_prefix_bound :
    let f := profiler_alloc_prefix
    blockMatches f 0 "core::mem::size_of" [1, 6] ["copy len", "size_of<T>"] ∧
    blockMatches f 1 "Switch" [2, 3] ["move _6 > move _8"] ∧
    blockMatches f 2 "Goto" [5] ["_0 = const -22i32"] ∧
    blockMatches f 3 "rupti::profiler::io" [4, 6] ["copy len"] := by
  decide +kernel

theorem counter_rm_alloc_storage (wire : Nat) (h : wire = 128 ∨ wire = 120) :
    wire ≤ 16 * 8 ∧ 128 ≤ 16 * 8 := by omega

theorem counter_start_supported_first :
    let f := counter_ops_stream_start_slot_ops
    blockMatches f 4 "Switch" [7, 5] ["copy (*client_13).closing"] ∧
    blockMatches f 7 "Goto" [18] ["_0 = const -16i32"] ∧
    blockMatches f 9 "rupti::pma::topology_counter_mask" [10, 36] ["copy required", "mux.available", "topology_counter_mask"] ∧
    blockMatches f 10 "Switch" [11, 12] ["!= const 0u32"] ∧
    blockMatches f 11 "Goto" [18] ["_0 = const -95i32"] ∧
    blockMatches f 13 "Switch" [14, 20] ["mux.dirty"] ∧
    blockMatches f 15 "rupti::counter_ops::stream_stop_slot_ops" [16, 36] ["stream_stop_slot_ops"] := by
  decide +kernel

theorem counter_periodic_chip_guards :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 0 "rupti::pma::pmm_supported_counter_mask" [1, 73] ["copy v", "supported = pmm_supported_counter_mask"] ∧
    blockMatches f 3 "rupti::pma::stream_topology_valid" [4, 73] ["copy gpcs", "copy max_tpc"] ∧
    blockMatches f 4 "Switch" [5, 69] [] ∧
    blockMatches f 56 "rupti::counter_ops::clear_muxes_ops" [57, 73] ["copy routed"] ∧
    blockMatches f 57 "Switch" [58, 67] ["copy clear", "!= const 0i32"] ∧
    blockMatches f 58 "rupti::counter_ops::disarm_stream_units_ops" [59, 73] ["copy armed_count"] := by
  decide +kernel

theorem counter_periodic_trigger_guard :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 1 "Switch" [2, 3] ["_13 = copy required_mask", "_15 = copy supported", "_14 = ~(move _15)", "_12 = move _13 & move _14", "_11 = move _12 != const 0u32", "if move _11 -> bb2 else -> bb3"] ∧
    blockMatches f 2 "Goto" [71] ["_0 = (const -95i32, const 0usize, const 0u32)"] ∧
    blockMatches f 39 "rupti::counter_ops::program_stream_units_ops" [40, 73] ["_89 = &two-phase-mut (*os)", "_90 = copy profiler", "_91 = copy v", "_92 = copy gpcs", "_93 = copy max_tpc", "_94 = &(*masks)", "_95 = copy mux_units", "_96 = copy required_mask", "_97 = &two-phase-mut (*armed)", "_99 = &mut slot_errors", "_98 = &two-phase-mut (*_99)", "_101 = &mut seq", "_100 = &two-phase-mut (*_101)", "(move _89, move _90, move _91, move _92, move _93, move _94, move _95, move _96, move _97, move _98, move _100) -> bb40 (unwind: bb73)"] ∧
    blockMatches f 40 "Switch" [41, 47] ["armed_count = copy _88._0", "armed_units = copy _88._1", "_103 = copy armed_units", "_102 = move _103 == const 0u32", "if move _102 -> bb41 else -> bb47"] := by
  decide +kernel

theorem counter_periodic_no_units_rollback :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 41 "rupti::pma::pmm_programming_error" [42, 73] ["_105 = copy required_mask", "_107 = &slot_errors", "_106 = &(*_107)", "fail_rc_104 = pmm_programming_error<'133>(move _105, const 0u32, move _106, const -5i32) -> bb42 (unwind: bb73)"] ∧
    blockMatches f 42 "rupti::counter_ops::disarm_stream_units_ops" [43, 73] ["_109 = &two-phase-mut (*os)", "_110 = copy profiler", "_111 = &(*armed)", "_112 = copy armed_count", "drc_108 = disarm_stream_units_ops<'140, '141, O>[TraitClause0, TraitClause1](move _109, move _110, move _111, move _112) -> bb43 (unwind: bb73)"] := by
  decide +kernel

theorem counter_periodic_no_units_retention :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 43 "Switch" [44, 45] ["_113 = copy fail_rc_104", "_116 = copy drc_108", "_115 = move _116 == const 0i32", "if move _115 -> bb44 else -> bb45"] ∧
    blockMatches f 44 "Goto" [46] ["_114 = const 0usize"] ∧
    blockMatches f 45 "Goto" [46] ["_114 = copy armed_count"] ∧
    blockMatches f 46 "Goto" [64] ["_0 = (move _113, move _114, const 0u32)"] := by
  decide +kernel

theorem counter_periodic_unknown_no_writes {trace k}
    (path : Walk counter_ops_prepare_periodic_setup_ops
      (branchTarget counter_ops_prepare_periodic_setup_ops 1 true) trace k) :
    ∀ b ∈ trace, (b.event == "Goto" || b.event == "Return") = true :=
  regionAll_walk [2, 71, 72] (by decide +kernel) path (by decide +kernel)

theorem counter_periodic_no_units_no_trigger {trace k}
    (path : Walk counter_ops_prepare_periodic_setup_ops
      (branchTarget counter_ops_prepare_periodic_setup_ops 40 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::exec_batch_ops" :=
  excludes_walk [41, 42, 43, 44, 45, 46, 64, 65, 66, 70, 71, 72, 73] (by decide +kernel) path (by decide +kernel)

theorem counter_periodic_no_units_disarm_before_return {trace}
    (path : Walk counter_ops_prepare_periodic_setup_ops (branchTarget counter_ops_prepare_periodic_setup_ops 40 true) trace 72) :
    ∃ b ∈ trace, b.event = "rupti::counter_ops::disarm_stream_units_ops" :=
  Flow.precedes _ _ _ [41, 42, 73] (by decide +kernel) path

theorem counter_periodic_routed :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 47 "rupti::pma::routed_units" [48, 73] ["copy armed_units", "copy mux_units", "routed = routed_units"] := by
  decide +kernel

theorem counter_periodic_required_guard_part1 :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 48 "rupti::pma::pmm_armed_counter_mask" [49, 73] ["_122 = copy required_mask", "_126 = copy routed", "_125 = pmm_armed_counter_mask(move _126) -> bb49 (unwind: bb73)"] ∧
    blockMatches f 49 "Switch" [50, 56] ["_127 = copy supported", "_124 = move _125 & move _127", "_123 = ~(move _124)", "_121 = move _122 & move _123", "_120 = move _121 != const 0u32", "if move _120 -> bb50 else -> bb56"] ∧
    blockMatches f 50 "rupti::pma::pmm_programming_error" [51, 73] ["_129 = copy required_mask", "_130 = copy routed", "_132 = &slot_errors", "_131 = &(*_132)", "fail_rc_128 = pmm_programming_error<'144>(move _129, move _130, move _131, const -95i32) -> bb51 (unwind: bb73)"] ∧
    blockMatches f 51 "rupti::counter_ops::disarm_stream_units_ops" [52, 73] ["_134 = &two-phase-mut (*os)", "_135 = copy profiler", "_136 = &(*armed)", "_137 = copy armed_count", "drc_133 = disarm_stream_units_ops<'182, '183, O>[TraitClause0, TraitClause1](move _134, move _135, move _136, move _137) -> bb52 (unwind: bb73)"] ∧
    blockMatches f 52 "Switch" [53, 54] ["_138 = copy fail_rc_128", "_141 = copy drc_133", "_140 = move _141 == const 0i32", "if move _140 -> bb53 else -> bb54"] := by
  decide +kernel

theorem counter_periodic_required_guard_part2 :
    let f := counter_ops_prepare_periodic_setup_ops
    blockMatches f 53 "Goto" [55] ["_139 = const 0usize"] ∧
    blockMatches f 54 "Goto" [55] ["_139 = copy armed_count"] ∧
    blockMatches f 55 "Goto" [63] ["_0 = (move _138, move _139, const 0u32)"] ∧
    blockMatches f 67 "Goto" [72] ["_160 = copy armed_count", "_161 = copy idx", "_0 = (const 0i32, move _160, move _161)"] := by
  decide +kernel

theorem counter_periodic_missing_disarms_before_return {trace}
    (path : Walk counter_ops_prepare_periodic_setup_ops
      (branchTarget counter_ops_prepare_periodic_setup_ops 49 true) trace 72) :
    ∃ b ∈ trace, b.event = "rupti::counter_ops::disarm_stream_units_ops" :=
  Flow.precedes _ _ _ [50, 51, 73] (by decide +kernel) path

theorem counter_periodic_missing_no_trigger {trace k}
    (path : Walk counter_ops_prepare_periodic_setup_ops
      (branchTarget counter_ops_prepare_periodic_setup_ops 49 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::counter_ops::exec_batch_ops" :=
  excludes_walk [50, 51, 52, 53, 54, 55, 63, 64, 65, 66, 70, 71, 72, 73] (by decide +kernel) path (by decide +kernel)

theorem counter_periodic_units_before_prepared_return :
    Requires counter_ops_prepare_periodic_setup_ops 67 "Goto"
      "rupti::counter_ops::program_stream_units_ops" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 65, 66, 68, 69, 70, 71, 72, 73] (by decide +kernel) (by decide +kernel)

theorem counter_periodic_mask_before_prepared_return :
    Requires counter_ops_prepare_periodic_setup_ops 67 "Goto"
      "rupti::pma::pmm_armed_counter_mask" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 64, 65, 66, 68, 69, 70, 71, 72, 73] (by decide +kernel) (by decide +kernel)

theorem counter_batch_reply_count_guard_part1 :
    let f := counter_ops_exec_batch_ops
    blockMatches f 0 "Switch" [1, 2] ["submitted = copy (*batch).count"] ∧
    blockMatches f 2 "Trait::pm_exec" [3, 29] ["&two-phase-mut (*batch)"] ∧
    blockMatches f 3 "Switch" [4, 6] ["returned = copy (*batch).count", "(*batch).count = const 0u32"] ∧
    blockMatches f 6 "Goto" [7] ["_21 = copy returned", "_22 = copy submitted; ok = move _21 == move _22"] := by
  decide +kernel

theorem counter_batch_reply_count_guard_part2 :
    let g := counter_ops_exec_stream_batch_ops
    blockMatches g 0 "Switch" [1, 2] ["submitted = copy (*batch).count"] ∧
    blockMatches g 2 "Trait::pm_exec" [3, 31] ["&two-phase-mut (*batch)"] ∧
    blockMatches g 3 "Switch" [4, 6] ["returned = copy (*batch).count", "(*batch).count = const 0u32"] ∧
    blockMatches g 6 "Goto" [7] ["_21 = copy returned", "_22 = copy submitted; ok = move _21 == move _22"] := by
  decide +kernel

theorem counter_batch_uncertain_results_part1 :
    let f := counter_ops_exec_stream_batch_ops
    blockMatches f 4 "Goto" [5] ["copy rc; _0 = (move _16, const true, const true)"] ∧
    blockMatches f 20 "Switch" [21, 22] ["copy returned", "copy submitted", "_34 = move _35 != move _36"] ∧
    blockMatches f 21 "Goto" [24] [] ∧
    blockMatches f 22 "Switch" [23, 25] ["copy lim; _37 = move _38 > const 124usize"] := by
  decide +kernel

theorem counter_batch_uncertain_results_part2 :
    let f := counter_ops_exec_stream_batch_ops
    blockMatches f 23 "Goto" [24] [] ∧
    blockMatches f 24 "Goto" [29] ["_0 = (const -95i32, const false, const true)"] ∧
    blockMatches f 25 "Switch" [26, 27] ["copy ok; if move _39"] ∧
    blockMatches f 26 "Goto" [28] ["_0 = (const 0i32, const false, const false)"] ∧
    blockMatches f 27 "Goto" [28] ["_0 = (const -95i32, const false, const false)"] := by
  decide +kernel

theorem counter_discard_cursor_protocol :
    let f := counter_ops_discard_stream_backlog_ops
    blockMatches f 5 "Trait::pm_update" [6, 41]
      ["cur.update = const 1u8", "cur.wait = const 1u8", "cur.request = const 1u8", "&mut cur"] ∧
    blockMatches f 6 "Switch" [7, 8] ["copy urc; _17 = move _18 != const 0i32"] ∧
    blockMatches f 8 "Switch" [9, 14]
      ["copy cur.available", "~(const 31u64); avail = move _20 & move _21", "copy avail; _22 = move _23 > const 0u64"] ∧
    blockMatches f 9 "rupti::rm_proto::empty" [10, 41] ["(*client).stream.backlog_dirty = const true"] ∧
    blockMatches f 10 "Trait::pm_update" [11, 41] ["copy avail; ack.consumed = move _26", "&mut ack"] ∧
    blockMatches f 11 "Switch" [12, 13] ["copy arc; _32 = move _33 != const 0i32"] := by
  decide +kernel

theorem counter_discard_dirty_before_ack {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops 0 trace 10) :
    ∃ b ∈ trace, containsOperand "(*client).stream.backlog_dirty = const true" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43] (by decide +kernel) path

theorem counter_discard_overflow_guard :
    let f := counter_ops_discard_stream_backlog_ops
    blockMatches f 14 "Switch" [15, 16] ["copy cur.overflow; _34 = move _35 != const 0u8"] ∧
    blockMatches f 15 "Goto" [17] ["(*client).stream.backlog_dirty = const true"] ∧
    blockMatches f 17 "Goto" [18] [] ∧
    blockMatches f 18 "rupti::rm_proto::empty" [19, 41] ["storage_live(check)"] := by
  decide +kernel

theorem counter_discard_overflow_dirty_before_recheck {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops
      (branchTarget counter_ops_discard_stream_backlog_ops 14 true) trace 19) :
    ∃ b ∈ trace, containsOperand "(*client).stream.backlog_dirty = const true" b = true :=
  Flow.precedesBy _ _ _ [15] (by decide +kernel) path

theorem counter_discard_confirmation :
    let f := counter_ops_discard_stream_backlog_ops
    blockMatches f 19 "Trait::pm_update" [20, 41]
      ["check.update = const 1u8", "check.wait = const 1u8", "check.request = const 1u8", "&mut check"] ∧
    blockMatches f 20 "Switch" [21, 22] ["copy crc; _43 = move _44 != const 0i32"] ∧
    blockMatches f 22 "Switch" [23, 24] ["copy check.overflow; _45 = move _46 != const 0u8"] ∧
    blockMatches f 24 "Switch" [25, 26] ["copy check.available; _47 = move _48 != const 0u64"] ∧
    blockMatches f 26 "Switch" [27, 28]
      ["copy check.put; _50 = move _51 & const 31u64", "_49 = move _50 != const 0u64"] := by
  decide +kernel

theorem counter_discard_rejects_dirty :
    let f := counter_ops_discard_stream_backlog_ops
    blockMatches f 23 "Goto" [31] ["(*client).stream.backlog_dirty = const true; _0 = const -11i32"] ∧
    blockMatches f 25 "Goto" [30] [] ∧
    blockMatches f 27 "Goto" [30] [] ∧
    blockMatches f 30 "Goto" [31] ["_0 = const -11i32"] := by
  decide +kernel

theorem counter_discard_check_overflow_dirty_before_return {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops
      (branchTarget counter_ops_discard_stream_backlog_ops 22 true) trace 43) :
    ∃ b ∈ trace, containsOperand "(*client).stream.backlog_dirty = const true" b = true :=
  Flow.precedesBy _ _ _ [23] (by decide +kernel) path

theorem counter_discard_exact_cursor :
    let f := counter_ops_discard_stream_backlog_ops
    blockMatches f 35 "core::num::checked_rem" [36, 41]
      ["copy check.put", "copy size", "_56 = checked_rem(move _57, move _58)"] ∧
    blockMatches f 36 "core::option::unwrap_or" [37, 41] ["next_get = unwrap_or", "move _56, const 0u64"] ∧
    blockMatches f 37 "Switch" [38, 39]
      ["_60 = copy next_get", "_61 = copy (*client).stream.get", "_59 = move _60 != move _61"] ∧
    blockMatches f 38 "Goto" [40]
      ["stream.backlog_dirty = const true", "_62 = copy next_get", "stream.get = move _62"] ∧
    blockMatches f 39 "Goto" [40] [] ∧
    blockMatches f 40 "Goto" [43] ["_0 = const 0i32"] := by
  decide +kernel

theorem counter_discard_positive_ack_before_recheck {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops (branchTarget counter_ops_discard_stream_backlog_ops 8 true) trace 19) :
    ∃ b ∈ trace, b.event = "Trait::pm_update" :=
  Flow.precedes _ _ _ [9, 10, 41] (by decide +kernel) path

theorem counter_discard_recheck_before_reconcile {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops 0 trace 37) :
    ∃ b ∈ trace, chipCall "Trait::pm_update" "&mut check" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 32, 33, 34, 41, 42, 43] (by decide +kernel) path

theorem counter_discard_empty_before_reconcile {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops 0 trace 37) :
    ∃ b ∈ trace, chipCall "Switch" "copy check.available" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 31, 32, 33, 34, 41, 42, 43] (by decide +kernel) path

theorem counter_discard_no_overflow_before_reconcile {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops 0 trace 37) :
    ∃ b ∈ trace, chipCall "Switch" "copy check.overflow" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 31, 32, 33, 34, 41, 42, 43] (by decide +kernel) path

theorem counter_discard_aligned_before_reconcile {trace}
    (path : Walk counter_ops_discard_stream_backlog_ops 0 trace 37) :
    ∃ b ∈ trace, chipCall "Switch" "copy check.put" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 41, 42, 43] (by decide +kernel) path

theorem counter_start_generation_guard :
    let f := counter_ops_start_attempt_ops
    blockMatches f 3 "Switch" [4, 57] ["@discriminant(_11)"] ∧
    blockMatches f 4 "Switch" [5, 7] ["copy (*client).stream.gen_owned; if move _14"] ∧
    blockMatches f 5 "Switch" [7, 6] ["copy gen_checked; if move _15"] ∧
    blockMatches f 6 "Goto" [56] ["_0 = const -16i32"] ∧
    blockMatches f 7 "Switch" [8, 55] [] ∧
    blockMatches f 60 "Return" [] [] := by
  decide +kernel

end Flow.RuntimeOrder
