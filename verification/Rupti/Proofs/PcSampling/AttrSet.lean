import Rupti.Proofs.PcSampling.Ops
open Aeneas Aeneas.Std RustM WP rupti CoreModels PcSamplingProof
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PcSamplingProof
open pc

def setRef (attr : U32) (val : U64) (ptr : Bool) : I32 :=
  match attr with
  | 1#uscalar => if 5 ≤ val.val ∧ val.val ≤ 31 then 0#i32 else 1#i32
  | 2#uscalar => if val.val > 0 ∧ ptr then 0#i32 else 1#i32
  | 3#uscalar => if 4096 ≤ val.val ∧ val.val ≤ 1073741824 then 0#i32 else 1#i32
  | 4#uscalar => if 4096 ≤ val.val ∧ val.val ≤ 1073741824 then 0#i32 else 1#i32
  | 5#uscalar => if val.val = 1 ∨ val.val = 2 then 0#i32 else 1#i32
  | 6#uscalar => if val.val ≤ 1 then 0#i32 else 1#i32
  | 7#uscalar => if val.val = 1 then 0#i32 else 1#i32
  | 8#uscalar => if ptr then 0#i32 else 1#i32
  | 9#uscalar => if val.val ≤ 60000 then 0#i32 else 1#i32
  | _ => 1#i32

theorem set_one_reduced0 (val : U64) :
    (if val ≤ UScalar.cast UScalarTy.U64 core.num.U32.MAX then
      (do let b ← pc_sampling_period_valid (UScalar.cast UScalarTy.U32 val)
          if b = true then ok 0#i32 else ok 1#i32)
      else ok 1#i32) ⦃ r =>
        (r = 0#i32 ↔ 5 ≤ val.val ∧ val.val ≤ 31) ∧ (r = 0#i32 ∨ r = 1#i32) ⦄ := by
  simpa only [lift, bind_ok] using set_one_branch val

theorem set_two_reduced0 (val : U64) (ptr : Bool) :
    (if val > 0#u64 then if ptr = true then ok 0#i32 else ok 1#i32 else ok 1#i32) ⦃ r =>
      (r = 0#i32 ↔ val.val > 0 ∧ ptr = true) ∧ (r = 0#i32 ∨ r = 1#i32) ⦄ :=
  set_two_branch val ptr

theorem set_range_reduced0 (val : U64) :
    (if val ≥ 4096#u64 then if val ≤ 1073741824#u64 then ok 0#i32 else ok 1#i32 else ok 1#i32)
      ⦃ r => r = (if 4096 ≤ val.val ∧ val.val ≤ 1073741824 then 0#i32 else 1#i32) ⦄ := by
  simpa only [lift, bind_ok] using set_range_branch0 val

theorem set_mode_branch0 (val : U64) :
    (if val = UScalar.cast UScalarTy.U64 1#u32 then ok 0#i32
      else if val = UScalar.cast UScalarTy.U64 2#u32 then ok 0#i32 else ok 1#i32) ⦃ r =>
      r = (if val.val = 1 ∨ val.val = 2 then 0#i32 else 1#i32) ⦄ := by
  have e1 : (UScalar.cast .U64 (1#u32 : U32)).val = 1 := by
    rw [UScalar.cast_val_eq, show UScalarTy.U64.numBits = 64 from rfl]
    exact Nat.mod_eq_of_lt (by decide)
  have e2 : (UScalar.cast .U64 (2#u32 : U32)).val = 2 := by
    rw [UScalar.cast_val_eq, show UScalarTy.U64.numBits = 64 from rfl]
    exact Nat.mod_eq_of_lt (by decide)
  by_cases h : val.val = 1 ∨ val.val = 2
  · rcases h with h1 | h2
    · have hv : val = UScalar.cast .U64 ((1#u32 : U32)) := by
        apply UScalar.eq_of_val_eq (ty := .U64); rw [e1]; exact h1
      have hh : val.val = 1 ∨ val.val = 2 := Or.inl h1
      simp only [hv, ite_true, hh, ↓reduceIte]
      exact (spec_ok (0#i32)).mpr rfl
    · have hv : val = UScalar.cast .U64 ((2#u32 : U32)) := by
        apply UScalar.eq_of_val_eq (ty := .U64); rw [e2]; exact h2
      have hv1 : val ≠ UScalar.cast .U64 ((1#u32 : U32)) := by
        intro he; have := congrArg (fun x : U64 => x.val) he; rw [e1] at this; omega
      have hh : val.val = 1 ∨ val.val = 2 := Or.inr h2
      simp only [hv1, ite_false, hv, ite_true, hh, ↓reduceIte]
      exact (spec_ok (0#i32)).mpr rfl
  · have h1 : val ≠ UScalar.cast .U64 ((1#u32 : U32)) := by
      intro he; have := congrArg (fun x : U64 => x.val) he; rw [e1] at this
      exact h (Or.inl this)
    have h2 : val ≠ UScalar.cast .U64 ((2#u32 : U32)) := by
      intro he; have := congrArg (fun x : U64 => x.val) he; rw [e2] at this
      exact h (Or.inr this)
    simp only [h1, ite_false, h2, h, ↓reduceIte]
    exact (spec_ok (1#i32)).mpr rfl

theorem set_u64_le_branch (val hi : U64) :
    (if val ≤ hi then ok 0#i32 else ok 1#i32) ⦃ r =>
      r = (if val.val ≤ hi.val then 0#i32 else 1#i32) ⦄ := by
  by_cases h : val.val ≤ hi.val
  · have hle : val ≤ hi := (UScalar.le_equiv _ _).mpr h
    simp only [hle, ite_true, h]
    exact (spec_ok (0#i32)).mpr rfl
  · have hle : ¬ (val ≤ hi) := fun hh => h ((UScalar.le_equiv _ _).mp hh)
    simp only [hle, ite_false, h]
    exact (spec_ok (1#i32)).mpr rfl

theorem set_one_eq_branch (val : U64) :
    (if val = UScalar.cast UScalarTy.U64 1#u32 then ok 0#i32 else ok 1#i32) ⦃ r =>
      r = (if val.val = 1 then 0#i32 else 1#i32) ⦄ := by
  have e1 : (UScalar.cast .U64 (1#u32 : U32)).val = 1 := by
    rw [UScalar.cast_val_eq, show UScalarTy.U64.numBits = 64 from rfl]
    exact Nat.mod_eq_of_lt (by decide)
  have hc : val = UScalar.cast .U64 (1#u32 : U32) ↔ val.val = 1 := by
    constructor
    · intro he; rw [he]; exact e1
    · intro hv; apply UScalar.eq_of_val_eq (ty := .U64); rw [e1]; exact hv
  by_cases h : val.val = 1
  · have hv : val = UScalar.cast .U64 (1#u32 : U32) := hc.mpr h
    simp only [hv, ite_true, h]
    exact (spec_ok (0#i32)).mpr rfl
  · have hv : ¬ (val = UScalar.cast .U64 (1#u32 : U32)) := fun he => h (hc.mp he)
    simp only [hv, ite_false, h]
    exact (spec_ok (1#i32)).mpr rfl

theorem set_ptr_branch (ptr : Bool) :
    (if ptr = true then ok 0#i32 else ok 1#i32) ⦃ r =>
      r = (if ptr then 0#i32 else 1#i32) ⦄ := by
  cases ptr <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    exact (spec_ok _).mpr rfl

end PcSamplingProof

namespace PcSamplingProof
open pc

theorem attr_set_spec (attr : U32) (val : U64) (ptr : Bool) :
    pc_validate_attr_set attr val ptr ⦃ r => r = setRef attr val ptr ⦄ := by
  unfold pc_validate_attr_set
  split
  case h_1 =>
    simp only [lift, bind_ok]
    have h := set_one_reduced0 val
    refine spec_mono h ?_
    intro r hr
    have hv : setRef (1#32#uscalar : U32) val ptr = if 5 ≤ val.val ∧ val.val ≤ 31 then 0#i32 else 1#i32 := rfl
    rw [hv]
    by_cases hc : 5 ≤ val.val ∧ val.val ≤ 31
    · simp only [hc, ite_true]; exact hr.1.mpr hc
    · have hr0 : r ≠ 0#i32 := fun h0 => hc (hr.1.mp h0)
      have hr1 : r = 1#i32 := by rcases hr.2 with h0 | h1; exact absurd h0 hr0; exact h1
      simp only [hc, ite_false]; exact hr1
  case h_2 =>
    refine spec_mono (set_two_reduced0 val ptr) ?_
    intro r hr
    have hv : setRef (2#32#uscalar : U32) val ptr = if val.val > 0 ∧ ptr = true then 0#i32 else 1#i32 := rfl
    rw [hv]
    by_cases hc : val.val > 0 ∧ ptr = true
    · simp only [hc, ite_true]; exact hr.1.mpr hc
    · have hr0 : r ≠ 0#i32 := fun h0 => hc (hr.1.mp h0)
      have hr1 : r = 1#i32 := by rcases hr.2 with h0 | h1; exact absurd h0 hr0; exact h1
      simp only [hc, ite_false]; exact hr1
  case h_3 =>
    simp only [PC_SCRATCH_MIN, PC_SCRATCH_MAX_exact, bind_ok]
    have h := set_range_branch0 val
    simp only [bind_ok] at h
    refine spec_mono h ?_
    intro r hr
    have hv : setRef (3#32#uscalar : U32) val ptr = if 4096 ≤ val.val ∧ val.val ≤ 1073741824 then 0#i32 else 1#i32 := rfl
    rw [hv]; exact hr
  case h_4 =>
    simp only [PC_HW_BUF_MIN, PC_SCRATCH_MIN, PC_SCRATCH_MAX_exact, bind_ok]
    have h := set_range_branch0 val
    simp only [bind_ok] at h
    refine spec_mono h ?_
    intro r hr
    have hv : setRef (4#32#uscalar : U32) val ptr = if 4096 ≤ val.val ∧ val.val ≤ 1073741824 then 0#i32 else 1#i32 := rfl
    rw [hv]; exact hr
  case h_5 =>
    simp only [PC_MODE_CONTINUOUS, PC_MODE_SERIALIZED, lift, bind_ok]
    have h := set_mode_branch0 val
    refine spec_mono h ?_
    intro r hr
    have hv : setRef (5#32#uscalar : U32) val ptr = if val.val = 1 ∨ val.val = 2 then 0#i32 else 1#i32 := rfl
    rw [hv]; exact hr
  case h_6 =>
    have h := set_u64_le_branch val 1#u64
    refine spec_mono h ?_
    intro r hr
    have hv : setRef (6#32#uscalar : U32) val ptr = if val.val ≤ 1 then 0#i32 else 1#i32 := rfl
    rw [hv]; simpa using hr
  case h_7 =>
    simp only [PC_OUTPUT_PARSED, lift, bind_ok]
    have h := set_one_eq_branch val
    refine spec_mono h ?_
    intro r hr
    have hv : setRef (7#32#uscalar : U32) val ptr = if val.val = 1 then 0#i32 else 1#i32 := rfl
    rw [hv]; exact hr
  case h_8 =>
    have h := set_ptr_branch ptr
    refine spec_mono h ?_
    intro r hr
    cases ptr <;> simpa [setRef] using hr
  case h_9 =>
    simp only [PC_SLEEP_MAX]
    have h := set_u64_le_branch val 60000#u64
    refine spec_mono h ?_
    intro r hr
    have hv : setRef (9#32#uscalar : U32) val ptr = if val.val ≤ 60000 then 0#i32 else 1#i32 := rfl
    rw [hv]; simpa using hr
  case h_10 =>
    simp only [spec_ok]
    rename_i attr' h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [setRef]

end PcSamplingProof
