import Rupti.Proofs.RuntimeOrder.Common

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

-- Bind the three-way CUDA error dispatch to its actual discriminants.
theorem chip_pci_error_dispatch :
    (cupti_metadata_query_chip.code[6]?).map (fun b =>
      (b.next, chipCall "Switch" "101i32: bb7, 3i32: bb8, 4i32: bb8, otherwise: bb25" b)) =
      some ([7, 8, 25], true) := by decide +kernel

theorem chip_invalid_device_no_probe {trace k}
    (path : Walk cupti_metadata_query_chip 7 trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::metadata::probe_nvidiactl_chip" :=
  excludes_walk [7, 28, 29, 30] (by decide +kernel) path (by decide +kernel)

theorem chip_unsupported_pci_no_probe {trace k}
    (path : Walk cupti_metadata_query_chip 25 trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::metadata::probe_nvidiactl_chip" :=
  excludes_walk [25, 26, 27, 28, 29, 30, 33] (by decide +kernel) path (by decide +kernel)

-- With CUDA PCI identity, either a missing chip or unverified RM PCI
-- requires the compute capability fallback before any normal return.
theorem chip_unverified_rm_requires_cc {trace} (pc : Nat) (h : pc = 14 ∨ pc = 15)
    (path : Walk cupti_metadata_query_chip (branchTarget cupti_metadata_query_chip pc false) trace 30) :
    ∃ b ∈ trace, b.event = "core::option::map" := by
  rcases h with rfl | rfl <;> exact Flow.precedes _ _ _ [18, 19] (by decide +kernel) path

theorem chip_cc_dispatch :
    (cupti_metadata_query_chip.code[15]?).map
      (chipCall "Switch" "copy pci_matched") = some true ∧
    (cupti_metadata_query_chip_call_once.code[0]?).map Block.event =
      some "rupti_cupti::metadata::cuda_chip" ∧
    (cupti_metadata_query_chip.code[20]?).map
      (chipCall "Switch" "1isize: bb21, otherwise: bb23") = some true ∧
    (cupti_metadata_query_chip.code[21]?).map
      (chipCall "Switch" "0isize: bb22, otherwise: bb23") = some true := by decide +kernel

-- Missing or failed CUDA lookup discards the physical guess. No later
-- block can overwrite the zero or enable caching.
theorem chip_cc_failure_returns_zero {trace} (pc : Nat) (h : pc = 20 ∨ pc = 21)
    (path : Walk cupti_metadata_query_chip (branchTarget cupti_metadata_query_chip pc false) trace 30) :
    (∃ b ∈ trace, chipCall "Goto" "_0 = (const 0u32, const false)" b = true) ∧
    ∀ b ∈ trace, containsOperand "_0 =" b = true →
      chipCall "Goto" "_0 = (const 0u32, const false)" b = true := by
  have start : branchTarget cupti_metadata_query_chip pc false = 23 := by
    rcases h with rfl | rfl <;> decide +kernel
  rw [start] at path
  refine ⟨Flow.precedesBy _ _ _ [23] (by decide +kernel) path, ?_⟩
  have valid := regionAll_walk (test := fun b =>
      !containsOperand "_0 =" b ||
      chipCall "Goto" "_0 = (const 0u32, const false)" b)
    [23, 24, 30] (by decide +kernel) path (by decide +kernel)
  intro b hb hw
  simpa only [hw, Bool.not_true, Bool.false_or] using valid b hb

theorem chip_probe_logical_index :
    (cupti_metadata_query_chip.code[10]?).map
      (chipCall "rupti_cupti::metadata::probe_nvidiactl_chip" "copy index") = some true := by decide +kernel

theorem chip_card_dispatch :
    (counter_ops_resolve_card_ops.code[0]?).map
      (chipCall "Switch" "copy pci._0") = some true ∧
    (counter_ops_resolve_card_ops.code[4]?).map
      (chipCall "rupti::counter_ops::card_matches" "copy pci._3") = some true ∧
    (counter_ops_resolve_card_ops.code[8]?).map
      (chipCall "Goto" "matched_idx = move") = some true ∧
    (counter_ops_resolve_card_ops.code[15]?).map
      (chipCall "Switch" "!= const 1usize; if move _23 -> bb16") = some true ∧
    (counter_ops_resolve_card_ops.code[19]?).map
      (chipCall "Goto" "_0 = (const -19i32, const -1i32") = some true ∧
    (counter_ops_resolve_card_ops.code[20]?).map
      (chipCall "Assert" "copy matched_idx") = some true ∧
    (counter_ops_resolve_card_ops.code[21]?).map
      (chipCall "rupti::counter_ops::open_card" "&(*cards)[copy _32]") = some true ∧
    (counter_ops_resolve_card_ops.code[27]?).map
      (chipCall "Switch" "copy (*card).valid") = some true ∧
    (counter_ops_resolve_card_ops.code[28]?).map
      (chipCall "rupti::counter_ops::minor_present" "copy (*card).minor_number") = some true ∧
    (counter_ops_resolve_card_ops.code[29]?).map
      (chipCall "Switch" "< const 0i32") = some true ∧
    (counter_ops_resolve_card_ops.code[30]?).map
      (chipCall "Goto" "copy probe") = some true ∧
    (counter_ops_resolve_card_ops.code[30]?).map
      (chipCall "Goto" "_0 = (move _49, const -1i32") = some true ∧
    (counter_ops_resolve_card_ops.code[31]?).map
      (chipCall "Switch" "== const 1i32") = some true ∧
    (counter_ops_resolve_card_ops.code[46]?).map
      (chipCall "Switch" "> const 1usize; if move _60 -> bb47") = some true ∧
    (counter_ops_resolve_card_ops.code[47]?).map
      (chipCall "Trait::cuda_pci_bus_order" "_62 = TraitClause1::cuda_pci_bus_order") = some true ∧
    (counter_ops_resolve_card_ops.code[48]?).map
      (chipCall "Switch" "if move _62 -> bb49 else -> bb54") = some true ∧
    (counter_ops_resolve_card_ops.code[49]?).map
      (chipCall "rupti::counter_ops::sort_cards_by_pci" "&mut present") = some true ∧
    (counter_ops_resolve_card_ops.code[50]?).map
      (chipCall "rupti::counter_ops::unique_pci_keys" "&present") = some true ∧
    (counter_ops_resolve_card_ops.code[51]?).map
      (chipCall "Switch" "if move _70 -> bb52 else -> bb53") = some true ∧
    (counter_ops_resolve_card_ops.code[53]?).map
      (chipCall "Goto" "_0 = (const -19i32, const -1i32") = some true ∧
    (counter_ops_resolve_card_ops.code[54]?).map
      (chipCall "Goto" "_0 = (const -19i32, const -1i32") = some true ∧
    (counter_ops_resolve_card_ops.code[57]?).map
      (chipCall "rupti::counter_ops::visible_target" "copy count") = some true ∧
    (counter_ops_resolve_card_ops.code[58]?).map
      (chipCall "Switch" "!= const 0i32") = some true ∧
    (counter_ops_resolve_card_ops.code[60]?).map
      (chipCall "Assert" "copy target") = some true ∧
    (counter_ops_resolve_card_ops.code[61]?).map
      (chipCall "Switch" "copy present[copy _87]") = some true ∧
    (counter_ops_resolve_card_ops.code[65]?).map
      (chipCall "Assert" "copy selected") = some true ∧
    (counter_ops_resolve_card_ops.code[66]?).map
      (chipCall "rupti::counter_ops::open_card" "&(*cards)[copy _96]") = some true := by decide +kernel

theorem duplicate_pci_key_rejected {trace}
    (path : Walk counter_ops_unique_pci_keys (branchTarget counter_ops_unique_pci_keys 15 true) trace 27) :
    ∃ b ∈ trace, chipCall "Goto" "_0 = const false" b = true :=
  Flow.precedesBy _ _ _ [16, 17] (by decide +kernel) path

theorem pci_key_comparison :
    (counter_ops_unique_pci_keys.code[12]?).map
      (chipCall "rupti::counter_ops::pci_key" "_23 = pci_key") = some true ∧
    (counter_ops_unique_pci_keys.code[14]?).map
      (chipCall "rupti::counter_ops::pci_key" "_28 = pci_key") = some true ∧
    (counter_ops_unique_pci_keys.code[15]?).map
      (chipCall "Switch" "move _23 == move _28; if move _22 -> bb16") = some true := by decide +kernel

theorem legacy_pci_dispatch :
    (counter_ops_resolve_gpu_by_pci_ops.code[3]?).map
      (chipCall "Switch" "copy (*ids)") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[4]?).map
      (chipCall "Trait::rm_gpu_pci_info" "copy id") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[5]?).map
      (chipCall "Switch" "!= const 0i32; if move _25 -> bb6") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[6]?).map
      (chipCall "Goto" "copy rc_17") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[6]?).map
      (chipCall "Goto" "_0 = (move _27, const -1i32") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[12]?).map
      (chipCall "Goto" "matched_id = move") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[23]?).map
      (chipCall "Switch" "!= const 1usize; if move _41 -> bb24") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[24]?).map
      (chipCall "Goto" "_0 = (const -19i32, const -1i32") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[25]?).map
      (chipCall "Trait::rm_gpu_info" "copy matched_id") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[26]?).map
      (chipCall "Switch" "!= const 0i32") = some true ∧
    (counter_ops_resolve_gpu_by_pci_ops.code[29]?).map
      (chipCall "Goto" "copy info; _0 = (const 0i32, const -1i32, move _54)") = some true := by decide +kernel

theorem legacy_identity_dispatch :
    (counter_ops_resolve_gpu_ops.code[12]?).map
      (chipCall "Switch" "copy has_pci; if move _48 -> bb13 else -> bb18") = some true ∧
    (counter_ops_resolve_gpu_ops.code[18]?).map
      (chipCall "Goto" "_0 = (const -19i32, const -1i32") = some true ∧
    (counter_ops_resolve_gpu_ops.code[17]?).map
      (chipCall "Goto" "copy prc") = some true := by decide +kernel

theorem card_sort_compares_pci_keys :
    (counter_ops_sort_cards_by_pci.code[15]?).map
      (chipCall "rupti::counter_ops::pci_key" "&(*cards)") = some true ∧
    (counter_ops_sort_cards_by_pci.code[17]?).map
      (chipCall "rupti::counter_ops::pci_key" "&(*cards)") = some true ∧
    (counter_ops_sort_cards_by_pci.code[18]?).map
      (chipCall "Switch" "<=") = some true := by decide +kernel

theorem visible_target_dispatch :
    (counter_ops_visible_target.code[0]?).map
      (chipCall "Switch" "== const 0usize") = some true ∧
    (counter_ops_visible_target.code[2]?).map
      (chipCall "Trait::cuda_visible_ordinal" "copy count") = some true ∧
    (counter_ops_visible_target.code[3]?).map
      (chipCall "Switch" "< const 0i32") = some true ∧
    (counter_ops_visible_target.code[4]?).map
      (chipCall "Goto" "copy rc") = some true ∧
    (counter_ops_visible_target.code[5]?).map
      (chipCall "Switch" "== const 0i32") = some true ∧
    (counter_ops_visible_target.code[6]?).map
      (chipCall "Goto" "target = copy mapped") = some true ∧
    (counter_ops_visible_target.code[7]?).map
      (chipCall "Goto" "target = copy ordinal") = some true ∧
    (counter_ops_visible_target.code[8]?).map
      (chipCall "Switch" "copy count") = some true := by decide +kernel

theorem chip_env_before_mask :
    Requires «cupti_metadata_cuda_visible_ordinal» 1 "rupti_cupti::gpu::visible_ordinal" "rupti_cupti::ffi::getenv_raw" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_env_before_order :
    Requires «cupti_metadata_cuda_pci_bus_order» 1 "rupti_cupti::gpu::pci_bus_order" "rupti_cupti::ffi::getenv_raw" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_mask_slice_before_parse :
    Requires «cupti_gpu_visible_ordinal» 12 "rupti::cupti_ops::parse_cuda_visible_ordinal" "core::slice::raw::from_raw_parts" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 19, 20, 21] (by decide +kernel) (by decide +kernel)

theorem chip_mask_bounds :
    (cupti_gpu_visible_ordinal.code[2]?).map
      (chipCall "Goto" "_0 = (const 1i32") = some true ∧
    (cupti_gpu_visible_ordinal.code[3]?).map
      (chipCall "core::iter::traits::collect::into_iter" "start: const 0usize, end: const 256usize") = some true ∧
    (cupti_gpu_visible_ordinal.code[6]?).map
      (chipCall "Switch" "0isize: bb7") = some true ∧
    (cupti_gpu_visible_ordinal.code[7]?).map
      (chipCall "Goto" "_0 = (const -19i32") = some true ∧
    (cupti_gpu_visible_ordinal.code[12]?).map
      (chipCall "rupti::cupti_ops::parse_cuda_visible_ordinal" "copy count") = some true ∧
    (cupti_gpu_visible_ordinal.code[14]?).map
      (chipCall "Goto" "_0 = (const -19i32") = some true := by decide +kernel

theorem chip_mask_nul_before_slice {trace}
    (path : Walk cupti_gpu_visible_ordinal 0 trace 11) :
    ∃ b ∈ trace, chipCall "Switch" "== const 0i8; if move _15 -> bb10" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 20, 21] (by decide +kernel) path

theorem chip_exact_pci_order :
    (cupti_gpu_pci_bus_order.code[3]?).map
      (chipCall "core::slice::iter" "const 80u8, const 67u8, const 73u8, const 95u8, const 66u8, const 85u8, const 83u8, const 95u8, const 73u8, const 68u8, const 0u8") = some true ∧
    (cupti_gpu_pci_bus_order.code[9]?).map
      (chipCall "Goto" "_0 = const true") = some true ∧
    (cupti_gpu_pci_bus_order.code[12]?).map
      (chipCall "Switch" "!= move _23") = some true ∧
    (cupti_gpu_pci_bus_order.code[13]?).map
      (chipCall "Goto" "_0 = const false") = some true := by decide +kernel

theorem chip_minor_probe :
    (cupti_metadata_nvidia_minor_exists.code[0]?).map
      (chipCall "rupti_cupti::gpu::minor_exists" "&(*path)") = some true := by decide +kernel

theorem chip_stat_before_identity :
    Requires «cupti_gpu_minor_exists_call_mut» 6 "rupti::counter_ops::is_nvidia_minor_dev" "rupti_cupti::gpu::fstatat" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11] (by decide +kernel) (by decide +kernel)

theorem chip_stat_before_errno :
    Requires «cupti_gpu_minor_exists_call_mut» 8 "rupti_cupti::common::__errno_location" "rupti_cupti::gpu::fstatat" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11] (by decide +kernel) (by decide +kernel)

theorem chip_stat_flags :
    (cupti_gpu_minor_exists_call_mut.code[3]?).map
      (chipCall "rupti_cupti::gpu::fstatat" "fstatat(const -100i32, move _5, move _9, const 0i32)") = some true ∧
    (cupti_gpu_minor_exists_call_mut.code[4]?).map
      (chipCall "Switch" "== const 0i32") = some true ∧
    (cupti_gpu_minor_exists_call_mut.code[9]?).map
      (chipCall "Goto" "Result::Err") = some true := by decide +kernel

theorem chip_stat_retry :
    (cupti_gpu_probe_minor.code[0]?).map
      (chipCall "core::iter::traits::collect::into_iter" "start: const 0i32, end: const 64i32") = some true ∧
    (cupti_gpu_probe_minor.code[4]?).map
      (chipCall "Drop" "_0 = const -4i32") = some true ∧
    (cupti_gpu_probe_minor.code[9]?).map
      (chipCall "Switch" "2i32: bb10, 4i32: bb11, otherwise: bb12") = some true ∧
    (cupti_gpu_probe_minor.code[10]?).map
      (chipCall "Goto" "_0 = const 0i32") = some true ∧
    (cupti_gpu_probe_minor.code[11]?).map
      (chipCall "Goto" "goto bb2") = some true ∧
    (cupti_gpu_probe_minor.code[12]?).map
      (chipCall "Switch" "> const 0i32") = some true ∧
    (cupti_gpu_probe_minor.code[13]?).map
      (chipCall "Goto" "_0 = wrap.-") = some true ∧
    (cupti_gpu_probe_minor.code[14]?).map
      (chipCall "Goto" "_0 = const -5i32") = some true := by decide +kernel

theorem chip_open_before_minor_check :
    Requires «cupti_metadata_open_nvidia_minor» 1 "rupti_cupti::gpu::open_nvidia_minor" "rupti_cupti::metadata::open_node" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_fstat_before_fields :
    Requires «cupti_gpu_fd_stat» 5 "Goto" "rupti_cupti::gpu::fstat" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 9] (by decide +kernel) (by decide +kernel)

theorem chip_fd_stat_before_identity :
    Requires «cupti_gpu_open_nvidia_minor_call_mut» 3 "rupti::counter_ops::is_nvidia_minor_dev" "Trait::call" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem chip_identity_before_stat_success :
    Requires cupti_gpu_minor_exists_call_mut 7 "Goto" "rupti::counter_ops::is_nvidia_minor_dev" ∧
    Requires cupti_gpu_open_nvidia_minor_call_mut 4 "Goto" "rupti::counter_ops::is_nvidia_minor_dev" :=
  ⟨requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11] (by decide +kernel) (by decide +kernel),
   requires_of_cut _ _ _ _ [0, 1, 2, 3, 5, 6, 7, 8, 9] (by decide +kernel) (by decide +kernel)⟩

theorem chip_minor_identity :
    (cupti_gpu_minor_exists.code[4]?).map
      (chipCall "rupti_cupti::gpu::probe_minor" "&expected_minor") = some true ∧
    (cupti_gpu_minor_exists_call_mut.code[7]?).map
      (chipCall "Goto" "Result::Ok { _0: move _13 }") = some true ∧
    (cupti_gpu_minor_exists_call_mut.code[6]?).map
      (chipCall "rupti::counter_ops::is_nvidia_minor_dev" "copy (*st).st_rdev") = some true ∧
    (cupti_metadata_open_nvidia_minor.code[1]?).map
      (chipCall "rupti_cupti::gpu::open_nvidia_minor" "const fd_stat") = some true ∧
    (cupti_gpu_fd_stat.code[5]?).map
      (chipCall "Goto" "copy (*st_8).st_rdev") = some true ∧
    (cupti_gpu_open_nvidia_minor.code[2]?).map
      (chipCall "rupti_cupti::gpu::probe_minor" "&minor") = some true ∧
    (cupti_gpu_open_nvidia_minor_call_mut.code[3]?).map
      (chipCall "rupti::counter_ops::is_nvidia_minor_dev" "copy rdev") = some true ∧
    (cupti_gpu_open_nvidia_minor_call_mut.code[4]?).map
      (chipCall "Goto" "Result::Ok { _0: move _15 }") = some true ∧
    (cupti_gpu_open_nvidia_minor.code[3]?).map
      (chipCall "Switch" "== const 1i32") = some true ∧
    (cupti_gpu_open_nvidia_minor.code[8]?).map
      (chipCall "Goto" "_0 = const -19i32") = some true := by decide +kernel

theorem chip_invalid_minor_closed {trace}
    (path : Walk cupti_gpu_open_nvidia_minor (branchTarget cupti_gpu_open_nvidia_minor 3 false) trace 11) :
    ∃ b ∈ trace, b.event = "Trait::close_fd" :=
  Flow.precedes _ _ _ [6] (by decide +kernel) path

theorem chip_cloexec :
    (cupti_gpu_F_DUPFD_CLOEXEC.code[0]?).map
      (chipCall "Return" "const 1030i32") = some true := by decide +kernel

theorem counter_env_before_mask :
    Requires «counters_cuda_visible_ordinal» 2 "rupti::gpu::visible_ordinal" "rupti::rm::getenv" :=
  requires_of_cut _ _ _ _ [0, 1, 4] (by decide +kernel) (by decide +kernel)

theorem counter_env_before_order :
    Requires «counters_cuda_pci_bus_order» 2 "rupti::gpu::pci_bus_order" "rupti::rm::getenv" :=
  requires_of_cut _ _ _ _ [0, 1, 4] (by decide +kernel) (by decide +kernel)

theorem counter_mask_slice_before_parse :
    Requires «gpu_visible_ordinal» 12 "rupti::cupti_ops::parse_cuda_visible_ordinal" "core::slice::raw::from_raw_parts" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 19, 20, 21] (by decide +kernel) (by decide +kernel)

theorem counter_mask_bounds :
    (gpu_visible_ordinal.code[2]?).map
      (chipCall "Goto" "_0 = (const 1i32") = some true ∧
    (gpu_visible_ordinal.code[3]?).map
      (chipCall "core::iter::traits::collect::into_iter" "start: const 0usize, end: const 256usize") = some true ∧
    (gpu_visible_ordinal.code[6]?).map
      (chipCall "Switch" "0isize: bb7") = some true ∧
    (gpu_visible_ordinal.code[7]?).map
      (chipCall "Goto" "_0 = (const -19i32") = some true ∧
    (gpu_visible_ordinal.code[12]?).map
      (chipCall "rupti::cupti_ops::parse_cuda_visible_ordinal" "copy count") = some true ∧
    (gpu_visible_ordinal.code[14]?).map
      (chipCall "Goto" "_0 = (const -19i32") = some true := by decide +kernel

theorem counter_mask_nul_before_slice {trace}
    (path : Walk gpu_visible_ordinal 0 trace 11) :
    ∃ b ∈ trace, chipCall "Switch" "== const 0i8; if move _15 -> bb10" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 17, 20, 21] (by decide +kernel) path

theorem counter_exact_pci_order :
    (gpu_pci_bus_order.code[3]?).map
      (chipCall "core::slice::iter" "const 80u8, const 67u8, const 73u8, const 95u8, const 66u8, const 85u8, const 83u8, const 95u8, const 73u8, const 68u8, const 0u8") = some true ∧
    (gpu_pci_bus_order.code[9]?).map
      (chipCall "Goto" "_0 = const true") = some true ∧
    (gpu_pci_bus_order.code[12]?).map
      (chipCall "Switch" "!= move _23") = some true ∧
    (gpu_pci_bus_order.code[13]?).map
      (chipCall "Goto" "_0 = const false") = some true := by decide +kernel

theorem counter_minor_probe :
    (counters_nvidia_minor_exists.code[0]?).map
      (chipCall "rupti::gpu::minor_exists" "&(*path)") = some true := by decide +kernel

theorem counter_stat_before_identity :
    Requires «gpu_minor_exists_call_mut» 6 "rupti::counter_ops::is_nvidia_minor_dev" "rupti::gpu::fstatat" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11] (by decide +kernel) (by decide +kernel)

theorem counter_stat_before_errno :
    Requires «gpu_minor_exists_call_mut» 8 "rupti::common::__errno_location" "rupti::gpu::fstatat" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 11] (by decide +kernel) (by decide +kernel)

theorem counter_stat_flags :
    (gpu_minor_exists_call_mut.code[3]?).map
      (chipCall "rupti::gpu::fstatat" "fstatat(const -100i32, move _5, move _9, const 0i32)") = some true ∧
    (gpu_minor_exists_call_mut.code[4]?).map
      (chipCall "Switch" "== const 0i32") = some true ∧
    (gpu_minor_exists_call_mut.code[9]?).map
      (chipCall "Goto" "Result::Err") = some true := by decide +kernel

theorem counter_stat_retry :
    (gpu_probe_minor.code[0]?).map
      (chipCall "core::iter::traits::collect::into_iter" "start: const 0i32, end: const 64i32") = some true ∧
    (gpu_probe_minor.code[4]?).map
      (chipCall "Drop" "_0 = const -4i32") = some true ∧
    (gpu_probe_minor.code[9]?).map
      (chipCall "Switch" "2i32: bb10, 4i32: bb11, otherwise: bb12") = some true ∧
    (gpu_probe_minor.code[10]?).map
      (chipCall "Goto" "_0 = const 0i32") = some true ∧
    (gpu_probe_minor.code[11]?).map
      (chipCall "Goto" "goto bb2") = some true ∧
    (gpu_probe_minor.code[12]?).map
      (chipCall "Switch" "> const 0i32") = some true ∧
    (gpu_probe_minor.code[14]?).map
      (chipCall "Goto" "_0 = wrap.-") = some true ∧
    (gpu_probe_minor.code[15]?).map
      (chipCall "Goto" "_0 = const -5i32") = some true := by decide +kernel

theorem counter_open_before_minor_check :
    Requires «counters_open_nvidia_minor» 1 "rupti::gpu::open_nvidia_minor" "rupti::counters::raw_open_node" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem counter_fstat_before_fields :
    Requires «gpu_fd_stat» 5 "Goto" "rupti::gpu::fstat" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 9] (by decide +kernel) (by decide +kernel)

theorem counter_fd_stat_before_identity :
    Requires «gpu_open_nvidia_minor_call_mut» 3 "rupti::counter_ops::is_nvidia_minor_dev" "Trait::call" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)

theorem counter_identity_before_stat_success :
    Requires gpu_minor_exists_call_mut 7 "Goto" "rupti::counter_ops::is_nvidia_minor_dev" ∧
    Requires gpu_open_nvidia_minor_call_mut 4 "Goto" "rupti::counter_ops::is_nvidia_minor_dev" :=
  ⟨requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11] (by decide +kernel) (by decide +kernel),
   requires_of_cut _ _ _ _ [0, 1, 2, 3, 5, 6, 7, 8, 9] (by decide +kernel) (by decide +kernel)⟩

theorem counter_minor_identity :
    (gpu_minor_exists.code[4]?).map
      (chipCall "rupti::gpu::probe_minor" "&expected_minor") = some true ∧
    (gpu_minor_exists_call_mut.code[7]?).map
      (chipCall "Goto" "Result::Ok { _0: move _13 }") = some true ∧
    (gpu_minor_exists_call_mut.code[6]?).map
      (chipCall "rupti::counter_ops::is_nvidia_minor_dev" "copy (*st).st_rdev") = some true ∧
    (counters_open_nvidia_minor.code[1]?).map
      (chipCall "rupti::gpu::open_nvidia_minor" "const fd_stat") = some true ∧
    (gpu_fd_stat.code[5]?).map
      (chipCall "Goto" "copy (*st_8).st_rdev") = some true ∧
    (gpu_open_nvidia_minor.code[2]?).map
      (chipCall "rupti::gpu::probe_minor" "&minor") = some true ∧
    (gpu_open_nvidia_minor_call_mut.code[3]?).map
      (chipCall "rupti::counter_ops::is_nvidia_minor_dev" "copy rdev") = some true ∧
    (gpu_open_nvidia_minor_call_mut.code[4]?).map
      (chipCall "Goto" "Result::Ok { _0: move _15 }") = some true ∧
    (gpu_open_nvidia_minor.code[3]?).map
      (chipCall "Switch" "== const 1i32") = some true ∧
    (gpu_open_nvidia_minor.code[8]?).map
      (chipCall "Goto" "_0 = const -19i32") = some true := by decide +kernel

theorem counter_invalid_minor_closed {trace}
    (path : Walk gpu_open_nvidia_minor (branchTarget gpu_open_nvidia_minor 3 false) trace 11) :
    ∃ b ∈ trace, b.event = "Trait::close_fd" :=
  Flow.precedes _ _ _ [6] (by decide +kernel) path

theorem counter_cloexec :
    (gpu_F_DUPFD_CLOEXEC.code[0]?).map
      (chipCall "Return" "const 1030i32") = some true := by decide +kernel

theorem counter_fcntl_number :
    (counters_raw_open_node_FCNTL.code[0]?).map
      (chipCall "Return" "const 72usize") = some true := by decide +kernel

theorem counter_low_range :
    (counters_raw_open_node_PromotedConst.code[0]?).map
      (chipCall "Return" "start: const 0i32, end: const 3i32") = some true := by decide +kernel

theorem counter_low_fd_operands :
    (counters_raw_open_node.code[1]?).map
      (chipCall "rupti::rm::syscall" "syscall(read rupti::counters::raw_open_node::OPENAT, move _4, move _5, move _8)") = some true ∧
    (counters_raw_open_node.code[2]?).map
      (chipCall "core::ops::range::contains" "&fd") = some true ∧
    (counters_raw_open_node.code[4]?).map
      (chipCall "rupti::rm::syscall" "copy fd") = some true ∧
    (counters_raw_open_node.code[4]?).map
      (chipCall "rupti::rm::syscall" "read F_DUPFD_CLOEXEC") = some true ∧
    (counters_raw_open_node.code[4]?).map
      (chipCall "rupti::rm::syscall" "syscall(read FCNTL, move _14, move _16, const 3usize)") = some true ∧
    (counters_raw_open_node.code[5]?).map
      (chipCall "rupti::rm::close" "copy fd") = some true ∧
    (counters_raw_open_node.code[6]?).map
      (chipCall "Goto" "copy dup") = some true := by decide +kernel

theorem chip_low_fd_operands :
    (cupti_metadata_open_node.code[2]?).map
      (chipCall "Switch" "< const 0i32") = some true ∧
    (cupti_metadata_open_node.code[8]?).map
      (chipCall "Switch" "< const 3i32") = some true ∧
    (cupti_metadata_open_node.code[9]?).map
      (chipCall "rupti_cupti::metadata::fcntl" "copy fd; dup = fcntl(move _18, read F_DUPFD_CLOEXEC, const 3i32)") = some true ∧
    (cupti_metadata_open_node.code[11]?).map
      (chipCall "rupti_cupti::metadata::close" "copy fd") = some true ∧
    (cupti_metadata_open_node.code[12]?).map
      (chipCall "Switch" "copy dup") = some true ∧
    (cupti_metadata_open_node.code[13]?).map
      (chipCall "Switch" "> const 0i32") = some true ∧
    (cupti_metadata_open_node.code[15]?).map
      (chipCall "Goto" "const -5i32") = some true ∧
    (cupti_metadata_open_node.code[18]?).map
      (chipCall "Goto" "_0 = copy dup") = some true ∧
    (cupti_metadata_open_nvidiactl.code[5]?).map
      (chipCall "Switch" "& const 61440u32") = some true ∧
    (cupti_metadata_open_nvidiactl.code[5]?).map
      (chipCall "Switch" "== const 8192u32") = some true ∧
    (cupti_metadata_open_nvidiactl.code[12]?).map
      (chipCall "rupti_cupti::metadata::close_fd" "copy fd") = some true := by decide +kernel

theorem counter_dup_before_close {trace}
    (path : Walk counters_raw_open_node 0 trace 5) :
    ∃ b ∈ trace, chipCall "rupti::rm::syscall" "dup = syscall(read FCNTL" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 2, 3, 4, 7, 8, 9] (by decide +kernel) path

-- Every normal return from either CC fallback sets the cache flag to false.
theorem chip_cc_never_authoritative {trace} (pc : Nat) (h : pc = 19 ∨ pc = 25)
    (path : Walk cupti_metadata_query_chip pc trace 30) :
    ∃ b ∈ trace, chipCall "Goto" ", const false)" b = true := by
  rcases h with rfl | rfl
  · exact Flow.precedesBy _ _ _ [19, 20, 21, 22, 23, 33] (by decide +kernel) path
  · exact Flow.precedesBy _ _ _ [25, 26, 27, 33] (by decide +kernel) path

theorem chip_legacy_pci_reply :
    Requires cupti_metadata_rm_gpu_pci_info 2 "Return" "rupti_cupti::metadata::rm_control" ∧
    (cupti_metadata_rm_gpu_pci_info.code[2]?).map
      (containsOperand "_0 = (move _11, move _12, move _13, move _14)") = some true :=
  ⟨requires_of_cut _ _ _ _ [0, 1, 3] (by decide +kernel) (by decide +kernel), by decide +kernel⟩

theorem chip_subdevice_fd_ownership :
    (counter_ops_client_subdevice_ops.code[0]?).map
      (chipCall "Switch" "copy (*client).gpu; _4 = move _5 >= const 0i32") = some true ∧
    (counter_ops_client_subdevice_ops.code[1]?).map
      (chipCall "Goto" "_0 = (const -16i32, move _6, const false)") = some true ∧
    (counter_ops_client_subdevice_ops.code[7]?).map
      (chipCall "Switch" "copy drc; _26 = move _27 != const 0i32; if move _26 -> bb8") = some true ∧
    (counter_ops_client_subdevice_ops.code[8]?).map
      (chipCall "Switch" "copy gpu_fd; _28 = move _29 >= const 0i32") = some true ∧
    (counter_ops_client_subdevice_ops.code[9]?).map
      (chipCall "Trait::close_fd" "_32 = copy gpu_fd; _30 = TraitClause1::close_fd<'17>(move _31, move _32)") = some true ∧
    (counter_ops_client_subdevice_ops.code[15]?).map
      (chipCall "Switch" "copy src; _41 = move _42 != const 0i32; if move _41 -> bb16 else -> bb24") = some true ∧
    (counter_ops_client_subdevice_ops.code[16]?).map
      (chipCall "Trait::rm_free" "parent: move _46, object: read DEVICE") = some true ∧
    (counter_ops_client_subdevice_ops.code[17]?).map
      (chipCall "Switch" "copy gpu_fd; _47 = move _48 >= const 0i32") = some true ∧
    (counter_ops_client_subdevice_ops.code[18]?).map
      (chipCall "Trait::close_fd" "_51 = copy gpu_fd; _49 = TraitClause1::close_fd<'23>(move _50, move _51)") = some true ∧
    (counter_ops_client_subdevice_ops.code[24]?).map
      (chipCall "Goto" "_54 = copy gpu_fd; (*client).gpu = move _54") = some true := by decide +kernel

theorem chip_subdevice_match_flag :
    (counter_ops_client_subdevice_ops.code[3]?).map
      (chipCall "Switch" "pci_matched = copy _11._3") = some true ∧
    (counter_ops_client_subdevice_ops.code[24]?).map
      (chipCall "Goto" "_58 = copy pci_matched; _0 = (const 0i32, move _56, move _58)") = some true := by decide +kernel

theorem chip_probe_match_flag :
    (cupti_metadata_probe_nvidiactl_chip.code[3]?).map
      (chipCall "Switch" "pci_matched = copy _10._2") = some true ∧
    (cupti_metadata_probe_nvidiactl_chip.code[18]?).map
      (chipCall "Goto" "_44 = copy pci_matched; _0 = (move _43, move _44)") = some true ∧
    (cupti_metadata_probe_nvidiactl_chip.code[19]?).map
      (chipCall "Goto" "_0 = (const 0u32, const false)") = some true := by decide +kernel

theorem chip_cache_match_flag :
    (cupti_metadata_rs_cupti_device_get_chip_name.code[23]?).map
      (chipCall "rupti::cupti_ops::chip_name_index" "_48 = copy _49._1") = some true ∧
    (cupti_metadata_rs_cupti_device_get_chip_name.code[23]?).map
      (chipCall "rupti::cupti_ops::chip_name_index" "_53 = copy _48; authoritative = move _53") = some true ∧
    (cupti_metadata_rs_cupti_device_get_chip_name.code[29]?).map
      (chipCall "Switch" "copy authoritative; if move _58 -> bb30") = some true ∧
    (cupti_metadata_rs_cupti_device_get_chip_name.code[30]?).map
      (chipCall "core::sync::atomic::store" "copy id") = some true := by decide +kernel

theorem chip_authority_dispatch :
    (cupti_metadata_query_chip.code[11]?).map
      (containsOperand "pci_matched = copy _18._1") = some true ∧
    (cupti_metadata_query_chip.code[13]?).map
      (chipCall "Goto" "copy chip; _0 = (move _27, const false)") = some true ∧
    (cupti_metadata_query_chip.code[14]?).map
      (chipCall "Switch" "!= const 0u32; if move _28 -> bb15") = some true ∧
    (cupti_metadata_query_chip.code[branchTarget cupti_metadata_query_chip 15 true]?).map
      (chipCall "Goto" "copy pci_matched; _0 = (move _31, move _32)") = some true ∧
    (cupti_metadata_query_chip.code[22]?).map
      (chipCall "Goto" "copy id; _0 = (move _40, const false)") = some true ∧
    (cupti_metadata_query_chip.code[27]?).map
      (chipCall "Goto" "_0 = (move _12, const false)") = some true := by decide +kernel

-- Both driver call sites feed their status into the extracted classifier.
theorem counter_cuda_invalid_device_dispatch :
    (counter_ops_cuda_pci_status.code[0]?).map
      (chipCall "Switch" "0i32: bb1, 3i32: bb2, 4i32: bb2, 100i32: bb3, 101i32: bb3, otherwise: bb4") =
        some true ∧
    (counter_ops_cuda_pci_status.code[2]?).map (chipCall "Goto" "_0 = const 1i32") = some true ∧
    (counter_ops_cuda_pci_status.code[3]?).map (chipCall "Goto" "_0 = const -19i32") = some true ∧
    (counter_ops_cuda_pci_status.code[4]?).map (chipCall "Goto" "_0 = const -5i32") = some true :=
  by decide +kernel

theorem counter_cuda_device_status :
    (counters_cuda_device.code[9]?).map
      (chipCall "rupti::counter_ops::cuda_pci_status" "rc = cuda_pci_status(move _24)") = some true ∧
    (counters_cuda_device.code[10]?).map (chipCall "Switch" "copy rc; _30 = move _31 != const 0i32") =
      some true ∧
    (counters_cuda_device.code[branchTarget counters_cuda_device 10 true]?).map
      (chipCall "Goto" "copy rc; _0 = Result::Err { _0: move _32 }") = some true :=
  by decide +kernel

theorem counter_cuda_attribute_status :
    (counters_cuda_pci.code[16]?).map
      (chipCall "rupti::counter_ops::cuda_pci_status" "rc = cuda_pci_status(move _25)") = some true ∧
    (counters_cuda_pci.code[17]?).map (chipCall "Switch" "copy rc; _30 = move _31 != const 0i32") =
      some true ∧
    (counters_cuda_pci.code[branchTarget counters_cuda_pci 17 true]?).map
      (chipCall "Drop" "copy rc; _0 = (move _32, const 0u32, const 0u16, const 0u16)") = some true :=
  by decide +kernel

theorem counter_cuda_conversion_error (pc : Nat) (h : pc = 9 ∨ pc = 10 ∨ pc = 11) :
    (counters_cuda_pci.code[branchTarget counters_cuda_pci pc false]?).map
      (chipCall "Goto" "_0 = (const -5i32, const 0u32, const 0u16, const 0u16)") = some true := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

theorem counter_card_errno_checked :
    (counters_rm_card_info.code[12]?).map
      (chipCall "core::convert::num::ptr_try_from_impls::try_from" "impl_TryFrom_isize_for_i32") =
        some true ∧
    (counters_rm_card_info.code[14]?).map Block.event = some "core::option::filter" ∧
    (counters_rm_card_info_call_once.code[0]?).map (chipCall "Return" "< const 0i32") = some true ∧
    (counters_rm_card_info.code[15]?).map (chipCall "core::option::unwrap_or" "const -5i32") =
      some true := by decide +kernel

theorem chip_card_operands :
    (counter_ops_open_card.code[0]?).map
      (chipCall "rupti::counter_ops::open_gpu_minor_ops" "copy (*card).minor_number") = some true ∧
    (counter_ops_open_card.code[3]?).map
      (chipCall "Trait::rm_gpu_info" "copy (*card).gpu_id") = some true ∧
    (counter_ops_open_card.code[5]?).map
      (chipCall "Trait::close_fd" "copy fd") = some true := by decide +kernel

theorem chip_client_always_released {trace}
    (path : Walk «cupti_metadata_probe_nvidiactl_chip»
      (branchTarget «cupti_metadata_probe_nvidiactl_chip» 1 true) trace 20) :
    ∃ b ∈ trace, chipCall "rupti_cupti::metadata::rm_free" "copy root" b = true :=
  Flow.precedesBy _ _ _ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 21] (by decide +kernel) path

theorem chip_free_ioctl {trace} (path : Walk cupti_metadata_rm_free 0 trace 4) :
    ∃ b ∈ trace, chipCall "rupti_cupti::metadata::ioctl" "read RM_FREE" b = true :=
  Flow.precedesBy _ _ _ [0, 1, 5] (by decide +kernel) path

theorem chip_control_closed_after_free {trace}
    (path : Walk «cupti_metadata_probe_nvidiactl_chip» 12 trace 20) :
    ∃ b ∈ trace, chipCall "rupti_cupti::metadata::close_fd" "copy root.fd" b = true :=
  Flow.precedesBy _ _ _ [12, 13, 14, 15, 16, 17, 21] (by decide +kernel) path

theorem chip_owned_gpu_closed_before_control {trace}
    (path : Walk «cupti_metadata_probe_nvidiactl_chip»
      (branchTarget «cupti_metadata_probe_nvidiactl_chip» 13 true) trace 17) :
    ∃ b ∈ trace, chipCall "rupti_cupti::metadata::close_fd" "copy client.gpu" b = true :=
  Flow.precedesBy _ _ _ [14] (by decide +kernel) path

theorem profiler_owned_start_no_snapshot {trace k}
    (path : Walk «cupti_profiler_op_start_pm»
      (branchTarget «cupti_profiler_op_start_pm» 10 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::profiler::take_snapshot" :=
  excludes_walk (List.range' 11 11 ++ [30] ++ List.range' 34 37) (by decide +kernel) path (by decide +kernel)

theorem profiler_failed_backend_no_worker {trace k}
    (path : Walk «cupti_profiler_start_continuous_backend»
      (branchTarget «cupti_profiler_start_continuous_backend» 11 true) trace k) :
    ∀ b ∈ trace, b.event ≠ "rupti_cupti::ffi::thread_create" :=
  excludes_walk [12, 41, 44] (by decide +kernel) path (by decide +kernel)

end Flow.RuntimeOrder
