
import Rupti.Proofs.RuntimeOrder.Common

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

theorem precedes_by_pred (f : Body) (required : Block → Bool) (forbidden start : Nat) (region : List Nat)
    (hcut : cutBy f required forbidden region start = true) {trace}
    (path : Walk f start trace forbidden) : ∃ a ∈ trace, required a = true :=
  Flow.precedesBy f required forbidden region hcut path


-- CUPTI PC sampling: backend load precedes slot claim, every claimed exit
-- releases `slot.busy` (clearing `slot.ctx` on enable errors), the table
-- lock is released on every `claim_new` exit, and the OpenRM PC stream
-- entry points validate / check ownership before touching state.
theorem pc_enable_load_backend_before_claim_new :
    Requires «cupti_pc_sampling_rs_pc_enable» 11 "rupti_cupti::pc_sampling::claim_new" "rupti_cupti::pc_sampling::load_backend" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 61, 62, 63, 64, 65, 66, 67, 68] (by decide +kernel) (by decide +kernel)
theorem pc_enable_begin_before_claim_new :
    Requires «cupti_pc_sampling_rs_pc_enable» 11 "rupti_cupti::pc_sampling::claim_new" "rupti_cupti::ffi::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 65, 66, 67, 68] (by decide +kernel) (by decide +kernel)
theorem pc_claim_new_lock_before_scan :
    Requires «cupti_pc_sampling_claim_new» 5 "core::slice::iter::next" "rupti_cupti::pc_sampling::acquire_table_lock" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)
theorem pc_disable_begin_before_claim :
    Requires «cupti_pc_sampling_rs_pc_disable» 9 "rupti_cupti::pc_sampling::claim_existing" "rupti_cupti::ffi::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)
theorem pc_disable_saved_errno_before_claim :
    Requires «cupti_pc_sampling_rs_pc_disable» 9 "rupti_cupti::pc_sampling::claim_existing" "rupti_cupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 22, 23, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel)
theorem pc_set_config_begin_before_claim :
    Requires «cupti_pc_sampling_rs_pc_set_config» 15 "rupti_cupti::pc_sampling::claim_existing" "rupti_cupti::ffi::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 39, 40, 41, 42, 43, 44, 45, 46] (by decide +kernel) (by decide +kernel)
theorem pc_start_begin_before_claim :
    Requires «cupti_pc_sampling_rs_pc_start» 9 "rupti_cupti::pc_sampling::claim_existing" "rupti_cupti::ffi::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 41, 42, 43, 44] (by decide +kernel) (by decide +kernel)
theorem pc_stop_begin_before_claim :
    Requires «cupti_pc_sampling_rs_pc_stop» 9 "rupti_cupti::pc_sampling::claim_existing" "rupti_cupti::ffi::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 37, 38, 39, 40] (by decide +kernel) (by decide +kernel)
theorem pc_get_config_begin_before_claim :
    Requires «cupti_pc_sampling_rs_pc_get_config» 15 "rupti_cupti::pc_sampling::claim_existing" "rupti_cupti::ffi::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 47, 48, 49, 50, 51, 52, 53, 54] (by decide +kernel) (by decide +kernel)
theorem pc_get_config_claimed_releases_busy {trace} (path : Walk «cupti_pc_sampling_rs_pc_get_config» 17 trace 39) :
    ∃ b ∈ trace, ((b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b) || b.next == [39, 43]) = true :=
  precedes_by_pred _ (fun b => (b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b) || b.next == [39, 43]) _ 17 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 43, 44, 54] (by decide +kernel) path
theorem pc_get_data_begin_before_claim :
    Requires «cupti_pc_sampling_rs_pc_get_data» 27 "rupti_cupti::pc_sampling::claim_existing" "rupti_cupti::ffi::begin" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 58, 59, 60, 61, 62, 63, 64, 65, 66] (by decide +kernel) (by decide +kernel)
theorem pc_get_cubin_crc_saved_errno_before_callback :
    Requires «cupti_pc_sampling_rs_get_cubin_crc» 19 "Indirect" "rupti_cupti::common::new" :=
  requires_of_cut _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] (by decide +kernel) (by decide +kernel)
theorem pc_stream_open_access_pc_first :
    Requires «pc_stream_ffi_rupti_pc_stream_open» 1 "Return" "rupti::pc_stream_ffi::access_pc" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)
theorem pc_stream_start_access_pc_first :
    Requires «pc_stream_ffi_rupti_pc_stream_start» 1 "Return" "rupti::pc_stream_ffi::access_pc" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)
theorem pc_stream_stop_access_pc_first :
    Requires «pc_stream_ffi_rupti_pc_stream_stop» 1 "Return" "rupti::pc_stream_ffi::access_pc" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)
theorem pc_stream_close_access_pc_first :
    Requires «pc_stream_ffi_rupti_pc_stream_close» 1 "Return" "rupti::pc_stream_ffi::access_pc" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)
theorem pc_stream_open_owner_before_alloc :
    Requires «pc_stream_ffi_rupti_pc_stream_open_call_once» 8 "rupti::pc_stream_ffi::alloc_partials" "rupti::pc_stream_ffi::owner_matches" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)
theorem pc_stream_open_owner_before_with_cuda :
    Requires «pc_stream_ffi_rupti_pc_stream_open_call_once» 17 "rupti::counters::with_cuda" "rupti::pc_stream_ffi::owner_matches" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)
theorem pc_stream_start_owner_before_ops :
    Requires «pc_stream_ffi_rupti_pc_stream_start_call_once» 5 "rupti::pc_stream::pc_stream_start_ops" "rupti::pc_stream_ffi::owner_matches" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)
theorem pc_stream_drain_owner_before_ops :
    Requires «pc_stream_ffi_rupti_pc_stream_drain_call_once» 11 "rupti::pc_stream::pc_stream_drain_ops" "rupti::pc_stream_ffi::owner_matches" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)
theorem pc_stream_stop_owner_before_ops :
    Requires «pc_stream_ffi_rupti_pc_stream_stop_call_once» 4 "rupti::pc_stream::pc_stream_stop_ops" "rupti::pc_stream_ffi::owner_matches" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)
theorem pc_stream_close_owner_before_ops :
    Requires «pc_stream_ffi_rupti_pc_stream_close_call_once» 4 "rupti::pc_stream::pc_stream_close_ops" "rupti::pc_stream_ffi::owner_matches" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)
theorem pc_stream_close_owner_before_free :
    Requires «pc_stream_ffi_rupti_pc_stream_close_call_once» 5 "rupti::pc_stream_ffi::free_partials" "rupti::pc_stream_ffi::owner_matches" :=
  requires_of_cut _ _ _ _ [0] (by decide +kernel) (by decide +kernel)
theorem pc_enable_claimed_releases_busy {trace} (path : Walk «cupti_pc_sampling_rs_pc_enable» 13 trace 51) :
    ∃ b ∈ trace, b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b :=
  precedes_by_pred _ (fun b => b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b) _ 13 [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 61, 62, 68] (by decide +kernel) path
theorem pc_enable_error_clears_ctx {trace} (path : Walk «cupti_pc_sampling_rs_pc_enable» 44 trace 46) :
    ∃ b ∈ trace, b.event == "core::sync::atomic::store" :=
  precedes_by_pred _ (fun b => b.event == "core::sync::atomic::store") _ 44 [44, 45, 61, 62, 68] (by decide +kernel) path

theorem pc_enable_error_ctx_prepare :
    blockMatches «cupti_pc_sampling_rs_pc_enable» 44 "core::ptr::null_mut" [45, 61] ["(*slot).ctx"] := by
  decide +kernel
theorem pc_claim_new_releases_table_lock {trace} (path : Walk «cupti_pc_sampling_claim_new» 3 trace 42) :
    ∃ b ∈ trace, ((b.event == "Drop" || b.event == "core::mem::drop") && containsOperand "TableLockGuard" b) :=
  precedes_by_pred _ (fun b => (b.event == "Drop" || b.event == "core::mem::drop") && containsOperand "TableLockGuard" b) _ 3 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 43] (by decide +kernel) path
theorem pc_disable_claimed_releases_busy {trace} (path : Walk «cupti_pc_sampling_rs_pc_disable» 11 trace 15) :
    ∃ b ∈ trace, b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b :=
  precedes_by_pred _ (fun b => b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b) _ 11 [11, 12, 20, 21, 27] (by decide +kernel) path
theorem pc_set_config_claimed_releases_busy {trace} (path : Walk «cupti_pc_sampling_rs_pc_set_config» 17 trace 30) :
    ∃ b ∈ trace, b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b :=
  precedes_by_pred _ (fun b => b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b) _ 17 [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 35, 36, 46] (by decide +kernel) path
theorem pc_start_claimed_releases_busy {trace} (path : Walk «cupti_pc_sampling_rs_pc_start» 11 trace 32) :
    ∃ b ∈ trace, b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b :=
  precedes_by_pred _ (fun b => b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b) _ 11 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 37, 38, 44] (by decide +kernel) path
theorem pc_stop_claimed_releases_busy {trace} (path : Walk «cupti_pc_sampling_rs_pc_stop» 11 trace 28) :
    ∃ b ∈ trace, b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b :=
  precedes_by_pred _ (fun b => b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b) _ 11 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 33, 34, 40] (by decide +kernel) path
theorem pc_get_data_claimed_releases_busy {trace} (path : Walk «cupti_pc_sampling_rs_pc_get_data» 29 trace 50) :
    ∃ b ∈ trace, b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b :=
  precedes_by_pred _ (fun b => b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b) _ 29 [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 54, 55, 66] (by decide +kernel) path
theorem pc_cleanup_teardown_releases_busy {trace} (path : Walk «cupti_pc_sampling_pc_sampling_cleanup» 19 trace 21) :
    ∃ b ∈ trace, b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b :=
  precedes_by_pred _ (fun b => b.event == "core::sync::atomic::store" && containsOperand "(*slot).busy" b && containsOperand "const false" b) _ 19 [19, 20, 26] (by decide +kernel) path
theorem pc_get_cubin_crc_callback_before_errno_restore {trace} (path : Walk «cupti_pc_sampling_rs_get_cubin_crc» 19 trace 21) :
    ∃ b ∈ trace, b.event == "Drop" && containsOperand "_saved" b :=
  precedes_by_pred _ (fun b => b.event == "Drop" && containsOperand "_saved" b) _ 19 [19, 20, 22] (by decide +kernel) path
theorem pc_stream_drain_valid_before_access {trace} (path : Walk «pc_stream_ffi_rupti_pc_stream_drain» 0 trace 12) :
    ∃ b ∈ trace, (b.event == "rupti::common::valid" || b.next == [12]) = true :=
  precedes_by_pred _ (fun b => b.event == "rupti::common::valid" || b.next == [12]) _ 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19] (by decide +kernel) path
theorem pc_enable_claim_new_block :
    blockMatches «cupti_pc_sampling_rs_pc_enable» 11 "rupti_cupti::pc_sampling::claim_new" [12, 61] ["claim_new(move _22)", "_21 = claim"] := by
  decide +kernel
theorem pc_enable_busy_release_block :
    blockMatches «cupti_pc_sampling_rs_pc_enable» 48 "core::sync::atomic::store" [49, 61] ["&(*slot).busy", "const false"] := by
  decide +kernel
theorem pc_claim_new_publish_block :
    blockMatches «cupti_pc_sampling_claim_new» 14 "core::sync::atomic::store" [15, 38] ["&(*slot_27).ctx"] := by
  decide +kernel
theorem pc_claim_new_drop_guard_block :
    blockMatches «cupti_pc_sampling_claim_new» 15 "core::mem::drop" [16, 18] ["core::mem::drop<TableLockGuard>"] := by
  decide +kernel
theorem pc_claim_new_busy_release_block :
    blockMatches «cupti_pc_sampling_claim_new» 20 "core::sync::atomic::store" [21, 38] ["&(*slot_27).busy", "const false"] := by
  decide +kernel
theorem pc_disable_busy_release_block :
    blockMatches «cupti_pc_sampling_rs_pc_disable» 12 "core::sync::atomic::store" [13, 20] ["&(*slot).busy", "const false"] := by
  decide +kernel
theorem pc_set_config_busy_release_block :
    blockMatches «cupti_pc_sampling_rs_pc_set_config» 27 "core::sync::atomic::store" [28, 35] ["&(*slot).busy", "const false"] := by
  decide +kernel
theorem pc_start_busy_release_block :
    blockMatches «cupti_pc_sampling_rs_pc_start» 29 "core::sync::atomic::store" [30, 37] ["&(*slot).busy", "const false"] := by
  decide +kernel
theorem pc_stop_busy_release_block :
    blockMatches «cupti_pc_sampling_rs_pc_stop» 25 "core::sync::atomic::store" [26, 33] ["&(*slot).busy", "const false"] := by
  decide +kernel
theorem pc_get_data_busy_release_block :
    blockMatches «cupti_pc_sampling_rs_pc_get_data» 46 "core::sync::atomic::store" [47, 54] ["&(*slot).busy", "const false"] := by
  decide +kernel
theorem pc_cleanup_swap_block :
    blockMatches «cupti_pc_sampling_pc_sampling_cleanup» 12 "core::sync::atomic::swap" [13, 26] ["&(*slot).busy", "const true"] := by
  decide +kernel
theorem pc_cleanup_busy_release_block :
    blockMatches «cupti_pc_sampling_pc_sampling_cleanup» 20 "core::sync::atomic::store" [21, 26] ["&(*slot).busy", "const false"] := by
  decide +kernel
theorem pc_get_cubin_crc_fallback_block :
    blockMatches «cupti_pc_sampling_rs_get_cubin_crc» 26 "rupti::pc::pc_cubin_crc" [27, 38] ["pc_cubin_crc<'19>"] := by
  decide +kernel
theorem pc_stream_open_access_block :
    blockMatches «pc_stream_ffi_rupti_pc_stream_open» 0 "rupti::pc_stream_ffi::access_pc" [1, 2] ["access_pc"] := by
  decide +kernel
theorem pc_stream_drain_access_block :
    blockMatches «pc_stream_ffi_rupti_pc_stream_drain» 12 "rupti::pc_stream_ffi::access_pc" [13, 19] ["access_pc"] := by
  decide +kernel
end Flow.RuntimeOrder
