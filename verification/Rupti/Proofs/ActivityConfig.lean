import Rupti.Extraction

open Aeneas Aeneas.Std RustM WP rupti
namespace ActivityConfig

-- Both graph launch ABIs pass the stream immediately after the executable.
theorem graph_launch_slots :
    activity.etbl_stream_arg_slot 6#u32 514#u32 = ok 1#i32 ∧
    activity.etbl_stream_arg_slot 6#u32 515#u32 = ok 1#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 311#u32 = ok 1#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 312#u32 = ok 1#i32 := by
  repeat' constructor

-- Query, synchronize and wait use the first argument. Event recording
-- uses the second. Event-only and context/device calls have no stream.
theorem sync_stream_slots :
    activity.etbl_stream_arg_slot 6#u32 125#u32 = ok 0#i32 ∧
    activity.etbl_stream_arg_slot 6#u32 126#u32 = ok 0#i32 ∧
    activity.etbl_stream_arg_slot 6#u32 295#u32 = ok 0#i32 ∧
    activity.etbl_stream_arg_slot 6#u32 436#u32 = ok 0#i32 ∧
    activity.etbl_stream_arg_slot 6#u32 439#u32 = ok 0#i32 ∧
    activity.etbl_stream_arg_slot 6#u32 440#u32 = ok 0#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 131#u32 = ok 0#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 132#u32 = ok 0#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 147#u32 = ok 0#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 239#u32 = ok 0#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 240#u32 = ok 0#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 247#u32 = ok 0#i32 ∧
    activity.etbl_stream_arg_slot 6#u32 119#u32 = ok 1#i32 ∧
    activity.etbl_stream_arg_slot 6#u32 441#u32 = ok 1#i32 ∧
    activity.etbl_stream_arg_slot 6#u32 587#u32 = ok 1#i32 ∧
    activity.etbl_stream_arg_slot 6#u32 588#u32 = ok 1#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 135#u32 = ok 1#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 242#u32 = ok 1#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 370#u32 = ok 1#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 371#u32 = ok 1#i32 ∧
    activity.etbl_stream_arg_slot 6#u32 17#u32 = ok (-1)#i32 ∧
    activity.etbl_stream_arg_slot 6#u32 120#u32 = ok (-1)#i32 ∧
    activity.etbl_stream_arg_slot 6#u32 121#u32 = ok (-1)#i32 ∧
    activity.etbl_stream_arg_slot 6#u32 800#u32 = ok (-1)#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 126#u32 = ok (-1)#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 137#u32 = ok (-1)#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 138#u32 = ok (-1)#i32 ∧
    activity.etbl_stream_arg_slot 7#u32 165#u32 = ok (-1)#i32 := by
  repeat' constructor

theorem scope (c s rc rs : U32) :
    activity.flush_matches c s rc rs ⦃ b => b = true ↔
      (c = 0#u32 ∨ c = rc) ∧ (s = 0#u32 ∨ s = rs) ⦄ := by
  unfold activity.flush_matches
  step*

@[step] theorem latency (q s : U64) :
    activity.kernel_latency q s ⦃ r => r.1 = q ∧ r.1.val ≤ r.2.val ∧
      r.2.val = if q = 0#u64 then 0 else max q.val s.val ⦄ := by
  unfold activity.kernel_latency
  step* <;> scalar_tac

theorem launch (coop policy : U32) :
    activity.launch_flags coop policy ⦃ f =>
      f.val = (if coop = 0#u32 then 0 else 1) + (if policy.val ≤ 2 then policy.val * 256 else 0) ⦄ := by
  unfold activity.launch_flags
  by_cases h : policy.val ≤ 2
  · have he : policy = 0#u32 ∨ policy = 1#u32 ∨ policy = 2#u32 := by scalar_tac
    rcases he with rfl | rfl | rfl <;> split <;> step*
  · simp only [ite_eq_right h, ite_eq_right (show ¬policy ≤ 2#u32 by scalar_tac)]
    split <;> simp

set_option maxHeartbeats 3000000 in
theorem fields (w : Array U64 28#usize) (q s : U64) (flags : U32) :
    activity.kernel_fields w q s flags ⦃ r =>
      r.val[15]? = some q ∧ (r.val[16]'(by simp)).val =
        (if q = 0#u64 then 0 else max q.val s.val) ∧
      r.val[27]? = w.val[27]? ∧ r.val[18]? = some 0#u64 ∧ r.val[2]? = w.val[2]? ∧ r.val[3]? = w.val[3]? ∧
      r.val[17]? = some ((w.val[17]'(by simp)) ||| UScalar.cast .U64 (flags &&& 1#u32)) ∧
      (r.val[23]'(by simp)).val =
        (w.val[23]'(by simp)).val ||| ((flags.val >>> 8) <<< 32) ⦄ := by
  unfold activity.kernel_fields
  step*
  simp_all [global_simps, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  constructor
  · apply UScalar.eq_of_val_eq
    simp [global_simps, i3_post]
  · rw [Nat.mod_eq_of_lt (show flags.val / 256 * 4294967296 < U64.size by scalar_tac)]

theorem priority (present : Bool) (bits : U32) (stream : I32) :
    activity.launch_priority present bits stream ⦃ p =>
      p = if present then UScalar.hcast .I32 bits else stream ⦄ := by
  unfold activity.launch_priority
  split <;> simp

theorem priority_negative (stream : I32) :
    activity.launch_priority true 4294967293#u32 stream = ok (-3)#i32 := by
  rfl

end ActivityConfig
