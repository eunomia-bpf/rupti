import Rupti.Proofs.RuntimeOrder.OperandBytes

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

private def peakSlots : UInt32 :=
  let bit (i : UInt32) := (1 : UInt32) <<< i
  bit 2 ||| bit 3 ||| bit 9 ||| bit 10

theorem profiler_peak_slots :
    (cupti_profiler_PM_LTS_SLOT_MASK.code[1]?).map
      (containsOperand "_0 = const 1u32 wrap.<< const 2i32") = some true ∧
    (cupti_profiler_PM_PEAK_SLOT_MASK.code[1]?).map
      (containsOperand "_3 = const 1u32 wrap.<< const 3i32; _2 = read PM_LTS_SLOT_MASK | move _3") = some true ∧
    (cupti_profiler_PM_PEAK_SLOT_MASK.code[2]?).map
      (containsOperand "_6 = const 1u32 wrap.<< const 9i32; _1 = move _2 | move _6") = some true ∧
    (cupti_profiler_PM_PEAK_SLOT_MASK.code[3]?).map
      (containsOperand "_9 = const 1u32 wrap.<< const 10i32; _0 = move _1 | move _9") = some true ∧
    peakSlots = 1548 ∧ (1 &&& peakSlots) = 0 := by
  decide +kernel

-- Follow the extracted short-circuit branches to the pending write or return.
private def pendingTarget (checkOwner drained overflow stopped more : Bool) : Nat :=
  let f := cupti_profiler_pull_dma_samples
  let guard := branchTarget f 12 checkOwner
  let batch := if guard == 13 then branchTarget f guard drained else guard
  let loss := if batch == 14 then branchTarget f batch overflow else batch
  let tail := if loss == 15 then branchTarget f loss stopped else loss
  if tail == 16 then branchTarget f tail more else tail

theorem profiler_peak_refresh_dispatch :
    ∀ checkOwner drained overflow stopped more : Bool,
      pendingTarget checkOwner drained overflow stopped more =
        if checkOwner && (drained || overflow || (stopped && !more)) then 17 else 18 := by
  decide +kernel

theorem profiler_overflow_only_pending (stopped more : Bool) :
    pendingTarget true false true stopped more = 17 := by
  rw [profiler_peak_refresh_dispatch]
  rfl

theorem profiler_pull_pending_write {trace}
    (path : Walk cupti_profiler_pull_dma_samples 17 trace 19) :
    ∃ b ∈ trace, containsOperand "(*ctrl_31).peak_pending = const true; goto bb18" b = true :=
  Flow.precedesBy _ _ _ [17] (by decide +kernel) path

theorem profiler_pull_no_new_peak {pc trace k} (gate : pc = 5 ∨ pc = 18)
    (path : Walk cupti_profiler_pull_dma_samples pc trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::drain_dma_samples" && !containsOperand "peak_pending" b) = true := by
  rcases gate with rfl | rfl <;>
    exact regionAll_walk [5, 18, 19] (by decide +kernel) path (by decide +kernel)

theorem profiler_decode_peak_guards :
    let f := cupti_profiler_op_decode
    blockMatches f 21 "Switch" [22, 32]
      ["_74 = copy ctrl_consumed; _70 = move _71 > move _74",
       "_75 = copy ctrl_overflow; buffered = move _70 | move _75",
       "_77 = copy dma_stream", "_79 = copy peak_pending", "_80 = copy buffered",
       "_78 = move _79 | move _80", "skipped_drain = move _77 & move _78", "copy dma_stream; if move _81"] ∧
    blockMatches f 22 "Switch" [32, 23] ["copy skipped_drain; if move _82"] ∧
    blockMatches f 23 "rupti_cupti::profiler::pull_dma_samples" [24, 81] ["pull_rc = pull_dma_samples"] ∧
    blockMatches f 24 "Switch" [25, 30] ["copy pull_rc; _85 = move _86 != const 0i32; if move _85"] ∧
    blockMatches f 29 "Goto" [38] ["_0 = copy pull_rc"] ∧
    blockMatches f 34 "Switch" [35, 40] ["copy (*ctrl_94).peak_pending; if move _102"] := by
  dsimp only [blockMatches]
  literal_ops cupti_profiler_op_decode
  decide +kernel

-- After a stopped short read the next pull skips hardware and leaves a clear bit clear.
-- Every suffix from that edge skips both the provider and its retry status.
theorem profiler_decode_confirmed_no_peaks {trace k}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 34 false) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::refresh_lts_peak" &&
      b.event != "rupti::cupti_ops::profiler_pm_status") = true :=
  regionAll_walk (List.range' 40 42) (by decide +kernel) path (by decide +kernel)

theorem profiler_pending_decode_peaks_before_consume {pc trace}
    (site : pc = 41 ∨ pc = 48 ∨ pc = 62 ∨ pc = 64 ∨ pc = 69)
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 34 true) trace pc) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::refresh_lts_peak" := by
  rcases site with rfl | rfl | rfl | rfl | rfl <;>
    exact Flow.precedes _ _ _ [35] (by decide +kernel) path

theorem profiler_decode_peak_status :
    let f := cupti_profiler_op_decode
    (f.code[35]?).map (chipCall "rupti_cupti::profiler::refresh_lts_peak"
      "(*ctrl_94); storage_live(_105); _105 = copy (*cfg).device; rc = refresh_lts_peak") = some true ∧
    (f.code[35]?).map Block.next = some [36, 81] ∧
    (f.code[36]?).map (chipCall "Switch" "copy rc; _106 = move _107 != const 0i32; if move _106 -> bb37 else -> bb39") = some true ∧
    (f.code[37]?).map (containsOperand "_0 = copy rc") = some true ∧
    (f.code[41]?).map (chipCall "rupti::pma::catch_up"
      "copy (*ctrl_94).dma_overflow; _112 = SampleRing { read: move _113, overflow: move _114 }") = some true ∧
    (f.code[42]?).map (containsOperand "(*ctrl_94).dma_overflow = const false") = some true ∧
    (f.code[42]?).map (containsOperand "copy next.read; (*ctrl_94).consumed = move _117") = some true := by
  decide +kernel

theorem profiler_decode_append_guard :
    let f := cupti_profiler_op_decode
    (f.code[42]?).map (containsOperand "start_count = copy header.count") = some true ∧
    (f.code[55]?).map (chipCall "Switch"
      "_139 = copy header.count; storage_live(_140); _140 = copy start_count; _138 = move _139 > move _140; if move _138") = some true ∧
    branchTarget f 55 true = 56 ∧
    (f.code[56]?).map (containsOperand "copy (*ctrl_94).session; header.session = move _141") = some true ∧
    (f.code[56]?).map (containsOperand "copy (*ctrl_94).peak_dram_bps; header.peak_dram_bps = move _142") = some true ∧
    (f.code[56]?).map (chipCall "Switch" "copy start_count; _144 = move _145 == const 0u32") = some true ∧
    branchTarget f 56 true = 57 ∧ branchTarget f 56 false = 58 ∧
    (f.code[57]?).map (containsOperand "copy (*ctrl_94).peak_lts_sps") = some true ∧
    (f.code[58]?).map (chipCall "core::cmp::impls::max" "copy header.peak_lts_sps") = some true := by
  decide +kernel

theorem profiler_decode_no_append_no_merge {trace k}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 55 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "core::cmp::impls::max" :=
  excludes_walk (List.range' 61 21) (by decide +kernel) path (by decide +kernel)

-- Decode never collects a polling snapshot, even after a busy Stop.
theorem profiler_decode_no_collect {trace k}
    (path : Walk «cupti_profiler_op_decode» 0 trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::collect_sample" :=
  excludes_walk (List.range cupti_profiler_op_decode.code.length) (by decide +kernel) path (by decide +kernel)

theorem profiler_time_trigger_no_clock_query {trace k}
    (path : Walk «cupti_profiler_op_configure_pm»
      (branchTarget «cupti_profiler_op_configure_pm» 23 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::metadata::sysclk_khz" :=
  excludes_walk (List.range' 33 20) (by decide +kernel) path (by decide +kernel)

theorem profiler_missing_clock_no_conversion {trace k}
    (path : Walk «cupti_profiler_op_configure_pm»
      (branchTarget «cupti_profiler_op_configure_pm» 26 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti::pma::sysclk_cycles_to_ns" :=
  excludes_walk [31, 32, 45, 50, 51] (by decide +kernel) path (by decide +kernel)

theorem profiler_configure_valid_before_read :
    Requires «cupti_profiler_op_configure_pm» 22 "core::ptr::const_ptr::read_unaligned" "rupti_cupti::common::valid" :=
  requires_of_cut _ _ _ _ (List.range 20 ++ [49, 50, 51, 52]) (by decide +kernel) (by decide +kernel)

theorem profiler_configure_clock_before_conversion :
    Requires «cupti_profiler_op_configure_pm» 27 "rupti::pma::sysclk_cycles_to_ns" "rupti_cupti::metadata::sysclk_khz" :=
  requires_of_cut _ _ _ _ (List.range 26 ++ List.range' 33 20) (by decide +kernel) (by decide +kernel)

theorem profiler_configure_read_before_check :
    Requires «cupti_profiler_op_configure_pm» 34 "rupti::cupti_ops::profiler_configure_check" "core::ptr::const_ptr::read_unaligned" :=
  requires_of_cut _ _ _ _ (List.range 23 ++ List.range' 48 5) (by decide +kernel) (by decide +kernel)

theorem profiler_configure_check_before_cfg_borrow :
    Requires «cupti_profiler_op_configure_pm» 37 "core::cell::get" "rupti::cupti_ops::profiler_configure_check" :=
  requires_of_cut _ _ _ _ (List.range 35 ++ List.range' 45 8) (by decide +kernel) (by decide +kernel)

theorem owned_config_checks_all_routes :
    let f := cupti_profiler_op_configure_pm
    blockMatches f 38 "rupti_cupti::profiler::owns_collector" [39, 52] ["&(*cfg).reader"] ∧
    blockMatches f 39 "Switch" [40, 46] ["if move _73"] ∧
    blockMatches f 40 "rupti_cupti::profiler::feasible" [41, 52] ["copy plan", "copy (*ctrl).available"] ∧
    blockMatches cupti_profiler_feasible 1 "rupti::pma::periodic_mask_feasible" [2, 3]
      ["copy self.mask", "copy available"] ∧
    blockMatches f 41 "Switch" [42, 43] ["if move _75"] ∧
    blockMatches f 43 "Goto" [44] ["_0 = const 27i32"] := by
  decide +kernel

theorem profiler_start_valid_plan_before_cfg_borrow :
    Requires «cupti_profiler_op_start_pm» 7 "core::cell::get" "rupti::cupti_ops::profiler_valid_plan" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 66, 67, 68, 69, 70] (by decide +kernel) (by decide +kernel)

theorem profiler_start_valid_plan_before_prev_borrow :
    Requires «cupti_profiler_op_start_pm» 8 "core::cell::get" "rupti::cupti_ops::profiler_valid_plan" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 66, 67, 68, 69, 70] (by decide +kernel) (by decide +kernel)

theorem profiler_start_valid_plan_before_snapshot :
    Requires «cupti_profiler_op_start_pm» 22 "rupti_cupti::profiler::take_snapshot" "rupti::cupti_ops::profiler_valid_plan" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 66, 67, 68, 69, 70] (by decide +kernel) (by decide +kernel)

theorem profiler_start_ownership_before_snapshot :
    Requires «cupti_profiler_op_start_pm» 22 "rupti_cupti::profiler::take_snapshot" "rupti_cupti::profiler::owns_collector" :=
  requires_of_cut _ _ _ _ (List.range 10 ++ List.range' 65 6) (by decide +kernel) (by decide +kernel)

theorem profiler_start_mmap_before_continuous :
    Requires «cupti_profiler_op_start_pm» 58 "rupti_cupti::profiler::start_continuous_backend" "rupti_cupti::ffi::mmap_anon" :=
  requires_of_cut _ _ _ _ (List.range 37 ++ [41] ++ List.range' 65 6) (by decide +kernel) (by decide +kernel)

theorem profiler_start_ownership_before_peaks :
    Requires cupti_profiler_op_start_pm 11 "rupti_cupti::profiler::checked_peaks" "rupti_cupti::profiler::owns_collector" :=
  requires_of_cut _ _ _ _ (List.range 10 ++ List.range' 65 6) (by decide +kernel) (by decide +kernel)

-- Only the owned branch requires a peak query before allocation and startup.
theorem profiler_owned_start_peaks_before_setup {pc trace}
    (site : pc = 36 ∨ pc = 58 ∨ pc = 62)
    (path : Walk cupti_profiler_op_start_pm (branchTarget cupti_profiler_op_start_pm 10 true) trace pc) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::checked_peaks" := by
  rcases site with rfl | rfl | rfl <;>
    exact Flow.precedes _ _ _ [11] (by decide +kernel) path

theorem profiler_start_backend_before_running :
    Requires «cupti_profiler_op_start_pm» 62 "core::cell::get" "rupti_cupti::profiler::start_continuous_backend" :=
  requires_of_cut _ _ _ _ (List.range 59 ++ List.range' 65 6) (by decide +kernel) (by decide +kernel)

theorem profiler_start_backend_before_release_on_failure :
    Requires «cupti_profiler_op_start_pm» 60 "rupti_cupti::profiler::release_ring" "rupti_cupti::profiler::start_continuous_backend" :=
  requires_of_cut _ _ _ _ (List.range 59 ++ List.range' 65 6) (by decide +kernel) (by decide +kernel)

theorem profiler_start_no_reader_close {trace k}
    (path : Walk «cupti_profiler_op_start_pm» 0 trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::close_reader" :=
  excludes_walk (List.range 71) (by decide +kernel) path (by decide +kernel)

theorem profiler_continuous_ownership_before_start :
    Requires cupti_profiler_start_continuous_backend 20 "rupti_cupti::profiler::start_stream" "rupti_cupti::profiler::owns_collector" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 45] (by decide +kernel) (by decide +kernel)

theorem profiler_continuous_ownership_before_status :
    Requires cupti_profiler_start_continuous_backend 10 "rupti::cupti_ops::profiler_backend_status" "rupti_cupti::profiler::owns_collector" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 45] (by decide +kernel) (by decide +kernel)

theorem profiler_continuous_status_before_worker :
    Requires cupti_profiler_start_continuous_backend 36 "rupti_cupti::ffi::thread_create" "rupti::cupti_ops::profiler_backend_status" :=
  requires_of_cut _ _ _ _ (List.range 11 ++ [45]) (by decide +kernel) (by decide +kernel)

theorem profiler_continuous_batch_before_start :
    Requires cupti_profiler_start_continuous_backend 20 "rupti_cupti::profiler::start_stream" "rupti_cupti::ffi::mmap_anon" :=
  requires_of_cut _ _ _ _ (List.range 16 ++ List.range' 30 16) (by decide +kernel) (by decide +kernel)

theorem profiler_continuous_free_before_status :
    Requires cupti_profiler_start_continuous_backend 24 "rupti::cupti_ops::profiler_pm_status" "rupti_cupti::ffi::munmap_anon" :=
  requires_of_cut _ _ _ _ (List.range 24 ++ List.range' 26 20) (by decide +kernel) (by decide +kernel)

theorem profiler_ring_allocation_guard :
    let f := cupti_profiler_op_start_pm
    blockMatches f 38 "core::ptr::mut_ptr::is_null" [39, 70] ["copy ring; _59 = core"] ∧
    blockMatches f 39 "Switch" [40, 42] ["if move _59"] ∧
    blockMatches f 40 "Goto" [41] ["_0 = const 8i32"] := by
  decide +kernel

theorem profiler_dma_allocation_guard :
    let f := cupti_profiler_start_continuous_backend
    blockMatches f 14 "core::mem::size_of" [15, 45] ["size_of<FullSnapshot>"] ∧
    blockMatches f 15 "rupti_cupti::ffi::mmap_anon" [16, 45]
      ["bytes = read DMA_DRAIN_BATCH wrap.* move _34", "copy bytes; _36 = mmap_anon(move _37)"] ∧
    blockMatches f 16 "core::ptr::mut_ptr::cast" [17, 45] ["batch = core", "(move _36)"] ∧
    blockMatches f 17 "core::ptr::mut_ptr::is_null" [18, 45] ["copy batch; _38 = core"] ∧
    blockMatches f 18 "Switch" [19, 20] ["if move _38"] ∧
    blockMatches f 19 "Goto" [29] ["_0 = const 8i32"] := by
  decide +kernel

theorem profiler_dma_oom_no_hardware {trace k}
    (path : Walk cupti_profiler_start_continuous_backend
      (branchTarget cupti_profiler_start_continuous_backend 18 true) trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") &&
      (!containsOperand "_0 =" b || containsOperand "_0 = const 8i32" b)) = true :=
  regionAll_walk [19, 29, 41, 44] (by decide +kernel) path (by decide +kernel)

theorem profiler_dma_failed_start_frees_batch {trace}
    (path : Walk cupti_profiler_start_continuous_backend
      (branchTarget cupti_profiler_start_continuous_backend 21 true) trace 44) :
    ∃ b ∈ trace, b.event = "rupti_cupti::ffi::munmap_anon" :=
  Flow.precedes _ _ _ [22, 23, 45] (by decide +kernel) path

theorem profiler_dma_start_errno_part1 :
    let f := cupti_profiler_start_continuous_backend
    blockMatches f 21 "Switch" [22, 26] ["copy rc; _47 = move _48 != const 0i32"] ∧
    blockMatches f 22 "core::ptr::mut_ptr::cast" [23, 45] ["_51 = copy batch; _50 = core", "(move _51)"] ∧
    blockMatches f 23 "rupti_cupti::ffi::munmap_anon" [24, 45] ["_52 = copy bytes", "munmap_anon(move _50, move _52)"] ∧
    blockMatches f 24 "rupti::cupti_ops::profiler_pm_status" [25, 45] ["_53 = copy rc; _0 = profiler_pm_status(move _53)"] := by
  decide +kernel

theorem profiler_dma_start_errno_part2 :
    let h := cupti_ops_profiler_pm_status
    blockMatches h 11 "Switch" [12, 13] ["copy rc; _12 = move _13 == const -16i32"] ∧
    blockMatches h 12 "Goto" [15] [] ∧
    blockMatches h 13 "Switch" [14, 16] ["copy rc; _14 = move _15 == const -11i32"] ∧
    blockMatches h 14 "Goto" [15] [] ∧
    blockMatches h 15 "Goto" [17] ["_0 = const 13i32"] := by
  decide +kernel

theorem profiler_dma_start_errno_part3 :
    let g := cupti_profiler_op_start_pm
    blockMatches g 58 "rupti_cupti::profiler::start_continuous_backend" [59, 70] ["start_rc = start_continuous_backend"] ∧
    blockMatches g 59 "Switch" [60, 62] ["copy start_rc; _99 = move _100 != const 0i32"] ∧
    blockMatches g 60 "rupti_cupti::profiler::release_ring" [61, 70] [] ∧
    blockMatches g 61 "Goto" [68] ["_0 = copy start_rc"] := by
  decide +kernel

theorem profiler_dma_failed_start_no_stop_or_overwrite {trace k}
    (path : Walk cupti_profiler_start_continuous_backend 25 trace k) :
    ∀ b ∈ trace, ((b.event == "Goto" || b.event == "Return") && !containsOperand "_0 =" b) = true :=
  regionAll_walk [25, 28, 29, 41, 44] (by decide +kernel) path (by decide +kernel)

theorem profiler_stop_worker_before_drain :
    Requires «cupti_profiler_op_stop_pm» 11 "rupti_cupti::profiler::pull_dma_samples" "rupti_cupti::profiler::stop_worker" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 39, 40, 41, 42] (by decide +kernel) (by decide +kernel)

theorem profiler_stop_worker_before_collect :
    Requires «cupti_profiler_op_stop_pm» 26 "rupti_cupti::profiler::collect_sample" "rupti_cupti::profiler::stop_worker" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 39, 40, 41, 42] (by decide +kernel) (by decide +kernel)

theorem profiler_stop_ownership_before_decision :
    Requires «cupti_profiler_op_stop_pm» 21 "rupti::cupti_ops::profiler_stop_snapshot" "rupti_cupti::profiler::owns_collector" :=
  requires_of_cut _ _ _ _ (List.range 20 ++ [34, 35, 36, 37, 38, 39, 40, 41, 42]) (by decide +kernel) (by decide +kernel)

theorem profiler_stop_decision_before_collect :
    Requires «cupti_profiler_op_stop_pm» 26 "rupti_cupti::profiler::collect_sample" "rupti::cupti_ops::profiler_stop_snapshot" :=
  requires_of_cut _ _ _ _ (List.range 22 ++ [34, 35, 36, 37, 38, 39, 40, 41, 42]) (by decide +kernel) (by decide +kernel)

theorem profiler_stop_worker_before_peaks :
    Requires «cupti_profiler_op_stop_pm» 36 "rupti_cupti::profiler::refresh_lts_peak" "rupti_cupti::profiler::stop_worker" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 39, 40, 41, 42] (by decide +kernel) (by decide +kernel)

theorem profiler_refresh_peaks_before_lts_max :
    Requires cupti_profiler_refresh_lts_peak 7 "core::cmp::impls::max" "rupti_cupti::profiler::image_peaks" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem profiler_disable_stop_before_release :
    Requires cupti_profiler_disable_pm_slot 49 "rupti_cupti::profiler::release_ring" "rupti_cupti::profiler::stop_worker" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem profiler_disable_release_before_clear :
    Requires cupti_profiler_disable_pm_slot 53 "core::sync::atomic::store" "rupti_cupti::profiler::release_ring" :=
  requires_of_cut _ _ _ _ (List.range 50 ++ [55, 56]) (by decide +kernel) (by decide +kernel)

theorem profiler_disable_check_before_close :
    Requires cupti_profiler_disable_pm_slot 27 "rupti_cupti::profiler::close_reader" "rupti_cupti::profiler::cleanup_status" :=
  requires_of_cut _ _ _ _ (List.range 23 ++ [47, 55, 56]) (by decide +kernel) (by decide +kernel)

theorem profiler_release_local_mappings :
    let f := cupti_profiler_release_ring
    (f.code[8]?).map (chipCall "rupti_cupti::ffi::munmap_anon" "munmap_anon(move _18, move _20) -> bb9") = some true ∧
    (f.code[9]?).map (chipCall "core::ptr::null_mut" "_21 = null_mut<SampleCell>") = some true ∧
    (f.code[10]?).map (containsOperand "(*cfg).ring = move _21") = some true ∧
    (f.code[16]?).map (chipCall "rupti_cupti::ffi::munmap_anon" "munmap_anon(move _25, move _27) -> bb17") = some true ∧
    (f.code[17]?).map (chipCall "core::ptr::null_mut" "_29 = null_mut<FullSnapshot>") = some true ∧
    (f.code[18]?).map (containsOperand "(*ctrl).dma_batch = move _29") = some true := by
  decide +kernel

theorem profiler_release_keeps_identity :
    cupti_profiler_release_ring.code.all (fun b =>
      !containsOperand "peaks_ok" b && !containsOperand "peak_gen" b &&
      !containsOperand "peak_dram_bps" b) = true := by
  literal_ops cupti_profiler_release_ring
  decide +kernel

theorem profiler_disable_reset_before_release_object :
    Requires cupti_profiler_disable_pm_slot 53 "core::sync::atomic::store" "rupti_cupti::profiler::new" :=
  requires_of_cut _ _ _ _ (List.range 51 ++ [55, 56]) (by decide +kernel) (by decide +kernel)

theorem profiler_decode_info_before_pull :
    Requires «cupti_profiler_op_decode» 23 "rupti_cupti::profiler::pull_dma_samples" "rupti_cupti::profiler::image_info" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 81] (by decide +kernel) (by decide +kernel)

-- Block 21 combines unread intervals and overflow before the DMA gate.
-- Only a DMA stream with clear peaks and an empty buffer pulls.
theorem profiler_decode_dma_dispatch (dma pending unread overflow : Bool) :
    let f := cupti_profiler_op_decode
    let buffered := unread || overflow
    let skipped := dma && (pending || buffered)
    let gate := branchTarget f 21 dma
    (if gate == 22 then branchTarget f gate skipped else gate) =
      (if dma && !pending && !unread && !overflow then 23 else 32) := by
  cases dma <;> cases pending <;> cases unread <;> cases overflow <;> decide +kernel

theorem profiler_decode_polling_no_drain {trace k}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 21 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::pull_dma_samples" :=
  excludes_walk (List.range' 32 50) (by decide +kernel) path (by decide +kernel)

theorem profiler_decode_pending_no_drain {trace k}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 22 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::pull_dma_samples" :=
  excludes_walk (List.range' 32 50) (by decide +kernel) path (by decide +kernel)

theorem profiler_decode_pull_before_peaks_or_catchup {pc trace}
    (site : pc = 35 ∨ pc = 41)
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 22 false) trace pc) :
    ∃ b ∈ trace, b.event = "rupti_cupti::profiler::pull_dma_samples" := by
  rcases site with rfl | rfl <;>
    exact Flow.precedes _ _ _ [23] (by decide +kernel) path

theorem profiler_dma_drain_budget :
    let f := cupti_profiler_drain_dma_samples
    (cupti_profiler_DMA_DRAIN_ROUNDS.code[0]?).map (containsOperand "_0 = const 16usize") = some true ∧
    (cupti_ops_DMA_DRAIN_BATCH.code[0]?).map (containsOperand "_0 = const 256usize") = some true ∧
    (f.code[0]?).map (containsOperand "(*more_out) = const false; (*drained_out) = const false") = some true ∧
    (f.code[8]?).map (chipCall "Switch" "copy (*ctrl).stopped; if move _21 -> bb9 else -> bb10") = some true ∧
    (f.code[9]?).map (chipCall "Switch" "copy (*ctrl).dma_more; if move _22 -> bb10 else -> bb64") = some true ∧
    (f.code[11]?).map (containsOperand "(*more_out) = const true; storage_live(round); round = const 0usize") = some true ∧
    (f.code[12]?).map (chipCall "Switch" "copy round; _28 = move _29 < read DMA_DRAIN_ROUNDS; if move _28 -> bb13 else -> bb62") = some true ∧
    blockMatches f 47 "Switch" [48, 60] ["copy count; storage_live(_101); _101 = copy limit; _99 = move _100 < move _101"] ∧
    blockMatches f 60 "Goto" [61] [] ∧
    blockMatches f 61 "Goto" [12] ["(*ctrl).dma_ov_empty = const false", "round = copy round wrap.+ const 1usize"] := by
  decide +kernel

-- The exit from the capped publication loop tests status before count.
theorem terminal_gap_after_publication :
    let f := cupti_profiler_drain_dma_samples
    branchTarget f 33 false = 45 ∧
    blockMatches f 45 "Switch" [46, 47]
      ["_98 = copy ov; _97 = move _98 == read TERMINAL_GAP; if move _97"] ∧
    blockMatches f 46 "Goto" [58]
      ["(*ctrl).dma_terminal = const true; (*ctrl).dma_ov_empty = const false; (*more_out) = const false"] ∧
    blockMatches f 58 "Goto" [59] [] ∧ blockMatches f 59 "Goto" [63] [] ∧
    blockMatches f 63 "Goto" [68] ["_0 = const 0i32"] ∧ blockMatches f 68 "Return" [] [] := by
  decide +kernel

theorem terminal_gap_no_next_round {trace k}
    (path : Walk cupti_profiler_drain_dma_samples
      (branchTarget cupti_profiler_drain_dma_samples 45 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::drain_round" :=
  excludes_walk [46, 58, 59, 63, 68] (by decide +kernel) path (by decide +kernel)

theorem profiler_dma_short_read_dispatch :
    let f := cupti_profiler_drain_dma_samples
    blockMatches f 48 "Switch" [49, 53]
      ["_103 = copy ov", "_104 = copy (*ctrl).stopped", "_105 = copy count",
       "_102 = (move _103, move _104, move _105)", "switch copy _102._0 -> 0i32: bb49"] ∧
    blockMatches f 49 "Switch" [50, 52] ["if copy _102._1"] ∧
    blockMatches f 50 "Switch" [51, 52] ["_106 = const 1usize <= copy _102._2; if move _106"] ∧
    blockMatches f 51 "Goto" [61] [] ∧
    blockMatches f 52 "Goto" [57] ["(*ctrl).dma_ov_empty = const false; (*more_out) = const false"] := by
  decide +kernel

theorem profiler_dma_stopped_overflow_termination :
    let f := cupti_profiler_drain_dma_samples
    blockMatches f 53 "Switch" [54, 56] ["if copy _102._1"] ∧
    blockMatches f 54 "Switch" [55, 56] ["switch copy _102._2 -> 0usize: bb55"] ∧
    blockMatches f 55 "Goto" [57]
      ["_107 = copy (*ctrl).dma_ov_empty; (*ctrl).dma_ov_empty = ~(move _107)",
       "_108 = copy (*ctrl).dma_ov_empty; (*more_out) = move _108"] ∧
    blockMatches f 56 "Goto" [57] ["(*ctrl).dma_ov_empty = const false"] := by
  decide +kernel

-- Follow the extracted branches for stopped reads. The two outputs are the
-- retry bit and more_out, in that order. The leaf assignments are checked above.
private def stoppedRead (short overflow empty seen : Bool) (terminal : Bool := false) : Bool × Bool :=
  let f := cupti_profiler_drain_dma_samples
  let status := branchTarget f 45 terminal
  let next := if status == 47 then branchTarget f status short else status
  let kind := if next == 48 then branchTarget f next (!overflow) else next
  let stopped := if kind == 49 || kind == 53 then branchTarget f kind true else kind
  let leaf := if stopped == 50 then branchTarget f stopped (!empty)
              else if stopped == 54 then branchTarget f stopped empty else stopped
  if leaf == 46 || leaf == 52 then (false, false)
  else if leaf == 55 then (!seen, !seen)
  else (false, true)

-- At i = capped the exit edge is the same even when capped is zero or limit.
def terminalBatchExit (count limit : Nat) : Nat :=
  let f := cupti_profiler_drain_dma_samples
  let capped := min count limit
  branchTarget f (branchTarget f 33 (decide (capped < capped))) true

theorem terminal_gap_all_counts (count limit : Nat) (seen : Bool) :
    (stoppedRead (decide (count < limit)) true (decide (count = 0)) seen true = (false, false)) ∧
    blockMatches cupti_profiler_drain_dma_samples (terminalBatchExit count limit) "Goto" [58]
      ["(*ctrl).dma_terminal = const true; (*ctrl).dma_ov_empty = const false; (*more_out) = const false"] := by
  refine ⟨rfl, ?_⟩
  simp only [terminalBatchExit, decide_eq_false (Nat.lt_irrefl _)]
  exact terminal_gap_after_publication.2.2.1

theorem terminal_gap_commit :
    let f := cupti_profiler_pull_dma_samples
    blockMatches counter_ops_TERMINAL_GAP 0 "Return" [] ["_0 = const 2i32"] ∧
    blockMatches f 12 "Switch" [13, 18] ["copy overflow", "(*ctrl_31).dma_overflow =",
      "_36 = copy more", "(*ctrl_31).dma_more = move _36"] ∧
    blockMatches f 2 "Switch" [5, 3] ["_12 = copy (*ctrl_4).dma_terminal; if move _12"] ∧
    blockMatches f 5 "Goto" [19] ["_0 = const 0i32"] ∧
    blockMatches cupti_profiler_drain_dma_samples 7 "Switch" [64, 8]
      ["_20 = copy (*ctrl).dma_terminal; if move _20"] ∧
    blockMatches cupti_profiler_drain_dma_samples 64 "Goto" [65] ["_0 = const 0i32"] := by
  decide +kernel

-- Both guards test terminal before stopped and dma_more. Follow the actual
-- short-circuit edges even for inconsistent values left by a failed Stop.
def dmaGuardTarget (f : Body) (pc : Nat) (terminal stopped more : Bool) : Nat :=
  let first := branchTarget f pc terminal
  let second := if first == pc + 1 then branchTarget f first stopped else first
  if second == pc + 2 then branchTarget f second more else second

theorem terminal_gap_session_isolation (stopped more : Bool) :
    (∀ {trace k}, Walk cupti_profiler_pull_dma_samples
      (dmaGuardTarget cupti_profiler_pull_dma_samples 2 true stopped more) trace k →
      ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::drain_dma_samples") ∧
    (∀ {trace k}, Walk cupti_profiler_drain_dma_samples
      (dmaGuardTarget cupti_profiler_drain_dma_samples 7 true stopped more) trace k →
      ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::drain_round") := by
  constructor
  · intro trace k path
    change Walk _ 5 trace k at path
    exact excludes_walk [5, 19] (by decide +kernel) path (by decide +kernel)
  · intro trace k path
    change Walk _ 64 trace k at path
    exact excludes_walk [64, 65, 67, 68] (by decide +kernel) path (by decide +kernel)

theorem terminal_gap_no_provider_stop {trace k}
    (path : Walk cupti_profiler_stop_worker (branchTarget cupti_profiler_stop_worker 4 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::stop_stream" :=
  excludes_walk [22, 36, 37, 38] (by decide +kernel) path (by decide +kernel)

theorem terminal_gap_initialization :
    blockMatches cupti_profiler_new 2 "Return" [] ["dma_terminal: const false"] ∧
    blockMatches cupti_profiler_op_start_pm 63 "rupti_cupti::profiler::next_session_id" [64, 70]
      ["(*ctrl_103).dma_terminal = const false"] := by
  decide +kernel

-- No direct assignment in either operation or its DMA helpers resets
-- the flag, including on early returns and release of the finished ring.
private def keepsTerminal (f : Body) : Bool :=
  f.code.all fun b => !containsOperand ".dma_terminal =" b ||
    containsOperand "(*ctrl).dma_terminal = const true" b

-- Keep each full-body scan in a separate kernel check.
private theorem stop_worker_keeps_terminal : keepsTerminal cupti_profiler_stop_worker := by
  unfold keepsTerminal
  literal_ops cupti_profiler_stop_worker
  decide +kernel

private theorem op_stop_pm_keeps_terminal : keepsTerminal cupti_profiler_op_stop_pm := by
  unfold keepsTerminal
  literal_ops cupti_profiler_op_stop_pm
  decide +kernel

private theorem op_decode_keeps_terminal : keepsTerminal cupti_profiler_op_decode := by
  unfold keepsTerminal
  literal_ops cupti_profiler_op_decode
  decide +kernel

private theorem pull_dma_samples_keeps_terminal : keepsTerminal cupti_profiler_pull_dma_samples := by
  unfold keepsTerminal
  literal_ops cupti_profiler_pull_dma_samples
  decide +kernel

private theorem drain_dma_samples_keeps_terminal : keepsTerminal cupti_profiler_drain_dma_samples := by
  unfold keepsTerminal
  literal_ops cupti_profiler_drain_dma_samples
  decide +kernel

private theorem release_ring_keeps_terminal : keepsTerminal cupti_profiler_release_ring := by
  unfold keepsTerminal
  literal_ops cupti_profiler_release_ring
  decide +kernel

theorem terminal_gap_preserved :
    keepsTerminal cupti_profiler_stop_worker ∧ keepsTerminal cupti_profiler_op_stop_pm ∧
    keepsTerminal cupti_profiler_op_decode ∧ keepsTerminal cupti_profiler_pull_dma_samples ∧
    keepsTerminal cupti_profiler_drain_dma_samples ∧ keepsTerminal cupti_profiler_release_ring :=
  ⟨stop_worker_keeps_terminal, op_stop_pm_keeps_terminal, op_decode_keeps_terminal,
    pull_dma_samples_keeps_terminal, drain_dma_samples_keeps_terminal, release_ring_keeps_terminal⟩

theorem profiler_dma_stopped_exhaustion (short overflow empty seen : Bool)
    (positiveLimit : empty = true → short = true) :
    (stoppedRead short overflow empty seen).2 = false ↔
      empty = true ∧ (overflow = false ∨ seen = true) := by
  cases short <;> cases overflow <;> cases empty <;> cases seen <;>
    first | exact False.elim (Bool.false_ne_true (positiveLimit rfl)) | decide +kernel

-- The collector reports overflow only on an empty successful read.
-- Compare the selected collector assignment with the consumer's retry bit.
private def collectorRetry (failed overflow seen : Bool) : Bool :=
  if overflow then branchTarget counter_ops_drain_overflow_ops 20 seen == 23
  else if branchTarget counter_ops_drain_passes_ops 2 failed == 3 then seen else false

theorem profiler_dma_stopped_retry_lockstep (failed overflow short empty seen : Bool)
    (loss : overflow = true → failed = false ∧ empty = true)
    (positiveLimit : empty = true → short = true) :
    collectorRetry failed overflow seen =
      (if failed then seen else (stoppedRead short overflow empty seen).1) := by
  cases overflow
  · cases failed <;> cases short <;> cases empty <;> cases seen <;> decide +kernel
  · obtain ⟨rfl, rfl⟩ := loss rfl
    have full := positiveLimit rfl
    subst short
    cases seen <;> decide +kernel

theorem profiler_dma_stopped_short_continues {trace}
    (path : Walk cupti_profiler_drain_dma_samples
      (branchTarget cupti_profiler_drain_dma_samples 50 true) trace 12) :
    ∃ b ∈ trace, containsOperand "(*ctrl).dma_ov_empty = const false; round = copy round wrap.+ const 1usize" b = true :=
  Flow.precedesBy _ _ _ [51, 61] (by decide +kernel) path

theorem profiler_dma_stopped_short_preserves_more :
    [51, 61].all (fun pc => cupti_profiler_drain_dma_samples.code[pc]?.any
      (fun b => !containsOperand "(*more_out)" b)) = true := by
  decide +kernel

theorem profiler_dma_short_overflow_preserves_tail :
    stoppedRead true true true false = (true, true) := by decide +kernel

theorem profiler_dma_second_empty_overflow_finishes :
    stoppedRead true true true true = (false, false) := by decide +kernel

theorem profiler_dma_overflow_exits_round {trace k}
    (path : Walk cupti_profiler_drain_dma_samples
      (branchTarget cupti_profiler_drain_dma_samples 48 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::drain_round" :=
  excludes_walk [53, 54, 55, 56, 57, 58, 59, 63, 68] (by decide +kernel) path (by decide +kernel)

theorem profiler_dma_stopped_empty_no_read {trace k}
    (path : Walk cupti_profiler_drain_dma_samples (branchTarget cupti_profiler_drain_dma_samples 9 false) trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::drain_round" && !containsOperand "(*drained_out)" b && !containsOperand "(*more_out)" b) = true :=
  regionAll_walk [64, 65, 67, 68] (by decide +kernel) path (by decide +kernel)

theorem profiler_dma_cursor_before_limit :
    Requires cupti_profiler_drain_dma_samples 14 "rupti::cupti_ops::profiler_dma_limit" "core::sync::atomic::load" :=
  requires_of_cut _ _ _ _ (List.range 14 ++ List.range' 62 8) (by decide +kernel) (by decide +kernel)

theorem profiler_dma_limit_before_read :
    Requires cupti_profiler_drain_dma_samples 23 "rupti_cupti::profiler::drain_round" "rupti::cupti_ops::profiler_dma_limit" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 62, 63, 64, 65, 66, 67, 68, 69] (by decide +kernel) (by decide +kernel)

-- Each new round samples the cursor again, including after a full batch.
theorem profiler_dma_read_bound :
    let f := cupti_profiler_drain_dma_samples
    (f.code[13]?).map (chipCall "core::sync::atomic::load"
      "_31 = copy (*cfg).capacity; storage_live(_32); storage_live(_33); _33 = &(*slot).published; storage_live(_34); _34 = core::sync::atomic::Ordering::SeqCst") = some true ∧
    (f.code[14]?).map (chipCall "rupti::cupti_ops::profiler_dma_limit"
      "_35 = copy (*ctrl).consumed; storage_live(_36); _36 = copy (*ctrl).dma_primed; limit = profiler_dma_limit(move _31, move _32, move _35, move _36)") = some true ∧
    (f.code[15]?).map (chipCall "Switch" "copy limit; _37 = move _38 == const 0usize; if move _37 -> bb16 else -> bb17") = some true ∧
    (f.code[23]?).map (containsOperand "_54 = copy limit") = some true ∧
    (f.code[23]?).map (chipCall "rupti_cupti::profiler::drain_round"
      "(move _51, move _52, move _53, move _54, move _55, move _57) -> bb24") = some true := by
  dsimp only
  literal_ops cupti_profiler_drain_dma_samples
  decide +kernel

-- Neither a zero limit nor budget exhaustion signals a short read.
theorem profiler_dma_deferred_tail {pc trace k} (gate : pc = 16 ∨ pc = 62)
    (path : Walk cupti_profiler_drain_dma_samples pc trace k) :
    ∀ b ∈ trace, (b.event != "rupti_cupti::profiler::drain_round" && !containsOperand "(*more_out)" b) = true := by
  rcases gate with rfl | rfl <;>
    exact regionAll_walk [16, 59, 62, 63, 68] (by decide +kernel) path (by decide +kernel)

-- At most one publication per capped snapshot. Priming consumes one without publishing.
theorem profiler_dma_publish_bound :
    let f := cupti_profiler_drain_dma_samples
    (f.code[28]?).map (chipCall "Switch" "copy ov; _64 = move _65 != const 0i32; if move _64 -> bb29") = some true ∧
    (f.code[29]?).map (containsOperand "(*overflow_out) = const true; (*ctrl).dma_primed = const false") = some true ∧
    (f.code[31]?).map (chipCall "core::cmp::impls::min"
      "copy count; storage_live(_68); _68 = copy limit; capped = impl_Ord_for_usize::min(move _67, move _68)") = some true ∧
    (f.code[32]?).map (containsOperand "i = const 0usize") = some true ∧
    (f.code[33]?).map (chipCall "Switch" "copy i; storage_live(_72); _72 = copy capped; _70 = move _71 < move _72; if move _70 -> bb34 else -> bb45") = some true ∧
    (f.code[36]?).map (chipCall "Switch" "copy (*ctrl).dma_primed; if move _77 -> bb37 else -> bb43") = some true ∧
    (f.code[43]?).map (containsOperand "(*ctrl).dma_primed = const true; goto bb44") = some true ∧
    (f.code[44]?).map (containsOperand "i = copy i wrap.+ const 1usize") = some true ∧
    (f.code[44]?).map Block.next = some [33] := by
  decide +kernel

theorem profiler_dma_publish_advances {trace}
    (path : Walk cupti_profiler_drain_dma_samples 40 trace 39) :
    ∃ b ∈ trace, containsOperand "i = copy i wrap.+ const 1usize" b = true :=
  Flow.precedesBy _ _ _ [40, 42, 44] (by decide +kernel) path

-- Read the assignments selected by the actual short-circuit edges.
private def completionMore (dma dmaMore stopped skipped : Bool) : Option Bool :=
  let f := cupti_profiler_decode_completion
  let gate := branchTarget f 0 dma
  let first := if gate == 1 then branchTarget f gate dmaMore else gate
  let leaf := if first == 3 then branchTarget f first stopped else first
  match (f.code[leaf]?).map Block.operations with
  | some "more_hw = const true; goto bb7;" => some true
  | some "more_hw = const false; goto bb6;" => some false
  | some "storage_dead(_9); storage_dead(_8); more_hw = const false; goto bb9;" => some false
  | some "more_hw = copy skipped_drain; goto bb6;" => some skipped
  | _ => none

theorem profiler_decode_more_hw (dma terminal dmaMore stopped skipped : Bool) :
    completionMore (dma && !terminal) dmaMore stopped skipped =
      some (dma && !terminal && (dmaMore || (!stopped && skipped))) := by
  cases dma <;> cases terminal <;> cases dmaMore <;> cases stopped <;> cases skipped <;> decide +kernel

theorem profiler_decode_release_guards :
    let f := cupti_profiler_decode_completion
    blockMatches f 0 "Switch" [1, 8] ["_8 = copy (*ctrl).dma_stream",
      "_10 = copy (*ctrl).dma_terminal; _9 = ~(move _10)", "_7 = move _8 & move _9; if move _7"] ∧
    (f.code[7]?).map Block.next = some [9] ∧
    (f.code[1]?).map (chipCall "Switch" "copy (*ctrl).dma_more; if move _11 -> bb2 else -> bb3") = some true ∧
    (f.code[3]?).map (chipCall "Switch" "copy (*ctrl).stopped; if move _12 -> bb4 else -> bb5") = some true ∧
    (f.code[6]?).map Block.next = some [7] ∧
    (f.code[9]?).map (chipCall "Switch" "copy (*ctrl).stopped; if move _14 -> bb10 else -> bb12") = some true ∧
    (f.code[10]?).map (chipCall "Switch" "copy more_hw; if move _15 -> bb12 else -> bb11") = some true ∧
    (f.code[11]?).map (containsOperand "copy (*ctrl).consumed; storage_live(_17); _17 = copy end; done = move _16 == move _17") = some true ∧
    (f.code[12]?).map (containsOperand "done = const false; goto bb13") = some true := by
  decide +kernel

theorem profiler_decode_pending_reason :
    let f := cupti_profiler_decode_completion
    (f.code[13]?).map (chipCall "Switch"
      "copy count; storage_live(_21); _21 = copy capacity; _19 = move _20 < move _21; if move _19 -> bb14 else -> bb16") = some true ∧
    (f.code[14]?).map (chipCall "Switch" "copy more_hw; if move _22 -> bb15 else -> bb17") = some true ∧
    (f.code[15]?).map (containsOperand "stop_reason = const 0u32; goto bb19") = some true ∧
    (f.code[16]?).map Block.next = some [17] ∧
    (f.code[17]?).map (chipCall "rupti::cupti_ops::profiler_decode_stop_reason"
      "copy count; storage_live(_24); _24 = copy capacity; stop_reason = profiler_decode_stop_reason(move _23, move _24)") = some true ∧
    (f.code[19]?).map (chipCall "Return"
      "copy done; storage_live(_26); _26 = copy stop_reason; _0 = (move _25, move _26)") = some true := by
  decide +kernel

-- Only the stopped, drained case tests cursor equality. A full image always
-- takes the ordinary reason branch, even when the hardware tail is unknown.
theorem profiler_decode_outcomes (dma terminal dmaMore stopped skipped : Bool) :
    let f := cupti_profiler_decode_completion
    let more := dma && !terminal && (dmaMore || (!stopped && skipped))
    let check := branchTarget f 9 stopped
    (if check == 10 then branchTarget f check more else check) =
      (if stopped && !(dma && !terminal && dmaMore) then 11 else 12) ∧
    branchTarget f 13 true = 14 ∧
    branchTarget f 14 more = (if more then 15 else 17) ∧
    branchTarget f 13 false = 16 := by
  cases dma <;> cases terminal <;> cases dmaMore <;> cases stopped <;> cases skipped <;> decide +kernel

-- With space left, count < capacity also selects the unequal arm in the helper.
theorem profiler_polling_end_of_records (dmaMore stopped skipped : Bool)
    {count capacity : Nat} (space : count < capacity) :
    let f := cupti_profiler_decode_completion
    let g := cupti_ops_profiler_decode_stop_reason
    completionMore false dmaMore stopped skipped = some false ∧
    branchTarget f 13 (decide (count < capacity)) = 14 ∧
    (f.code[branchTarget f 14 false]?).map Block.event = some "rupti::cupti_ops::profiler_decode_stop_reason" ∧
    (g.code[branchTarget g 0 (decide (count = capacity))]?).map (containsOperand "_0 = const 2u32") = some true := by
  simp only [decide_eq_true space, decide_eq_false (Nat.ne_of_lt space)]
  cases dmaMore <;> cases stopped <;> cases skipped <;> decide +kernel

-- Successful final retry, with the reader at end. Space yields END_OF_RECORDS,
-- equality yields COUNTER_DATA_FULL, and either reason permits immediate release.
theorem profiler_decode_final_retry :
    let f := cupti_profiler_decode_completion
    let g := cupti_ops_profiler_decode_stop_reason
    let d := cupti_profiler_op_decode
    completionMore true false true true = some false ∧
    branchTarget f 9 true = 10 ∧ branchTarget f 10 false = 11 ∧
    branchTarget f 14 false = 17 ∧
    (g.code[0]?).map (chipCall "Switch" "copy count; storage_live(_5); _5 = copy capacity; _3 = move _4 == move _5") = some true ∧
    (g.code[branchTarget g 0 false]?).map (containsOperand "_0 = const 2u32") = some true ∧
    (g.code[branchTarget g 0 true]?).map (containsOperand "_0 = const 1u32") = some true ∧
    (d.code[branchTarget d 68 true]?).map Block.event = some "rupti_cupti::profiler::release_ring" := by
  decide +kernel

theorem profiler_decode_completion_dispatch :
    let f := cupti_profiler_op_decode
    (f.code[62]?).map (chipCall "rupti_cupti::profiler::decode_completion"
      "_152 = copy skipped_drain; storage_live(_153); _153 = copy end") = some true ∧
    (f.code[62]?).map (containsOperand "(move _151, move _152, move _153, move _154, move _156) -> bb63") = some true ∧
    (f.code[63]?).map (containsOperand "done = copy _150._0; storage_live(stop_reason); stop_reason = copy _150._1") = some true ∧
    (f.code[67]?).map (chipCall "core::ptr::mut_ptr::write"
      "(*params).decode_stop_reason; storage_live(_167); _167 = copy stop_reason") = some true ∧
    (f.code[68]?).map (chipCall "Switch" "copy done; if move _168 -> bb69 else -> bb71") = some true ∧
    (f.code[69]?).map Block.event = some "rupti_cupti::profiler::release_ring" := by
  decide +kernel

theorem profiler_decode_not_done_keeps_ring {trace k}
    (path : Walk cupti_profiler_op_decode (branchTarget cupti_profiler_op_decode 68 false) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::release_ring" :=
  excludes_walk [71, 72, 80, 81] (by decide +kernel) path (by decide +kernel)

theorem profiler_decode_completion_before_reason :
    Requires cupti_profiler_op_decode 67 "core::ptr::mut_ptr::write" "rupti_cupti::profiler::decode_completion" :=
  requires_of_cut _ _ _ _ (List.range 63 ++ List.range' 73 9) (by decide +kernel) (by decide +kernel)

theorem profiler_refresh_max_before_commit :
    Requires cupti_profiler_refresh_lts_peak 8 "Goto" "core::cmp::impls::max" :=
  requires_of_cut _ _ _ _ (List.range 8 ++ List.range' 9 5) (by decide +kernel) (by decide +kernel)

theorem profiler_decode_catchup_before_lts_max :
    Requires «cupti_profiler_op_decode» 58 "core::cmp::impls::max" "rupti::pma::catch_up" :=
  requires_of_cut _ _ _ _ (List.range 42 ++ List.range' 73 9) (by decide +kernel) (by decide +kernel)

theorem profiler_decode_catchup_before_copy :
    Requires «cupti_profiler_op_decode» 48 "rupti_cupti::profiler::copy_sample" "rupti::pma::catch_up" :=
  requires_of_cut _ _ _ _ (List.range 42 ++ List.range' 73 9) (by decide +kernel) (by decide +kernel)

theorem profiler_decode_offset_before_copy :
    Requires «cupti_profiler_op_decode» 48 "rupti_cupti::profiler::copy_sample" "rupti::cupti_ops::profiler_sample_offset" :=
  requires_of_cut _ _ _ _ (List.range 46 ++ List.range' 53 29) (by decide +kernel) (by decide +kernel)

theorem profiler_decode_catchup_before_write_hdr :
    Requires «cupti_profiler_op_decode» 64 "core::ptr::mut_ptr::write_unaligned" "rupti::pma::catch_up" :=
  requires_of_cut _ _ _ _ (List.range 42 ++ List.range' 73 9) (by decide +kernel) (by decide +kernel)

theorem profiler_decode_write_hdr_before_release :
    Requires «cupti_profiler_op_decode» 69 "rupti_cupti::profiler::release_ring" "core::ptr::mut_ptr::write_unaligned" :=
  requires_of_cut _ _ _ _ (List.range 65 ++ List.range' 73 9) (by decide +kernel) (by decide +kernel)

theorem fb_subdevice_before_control :
    Requires «counters_fb_info» 1 "rupti::counters::fb_query" "rupti::counters::rm_from_ids" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

end Flow.RuntimeOrder
