import Rupti.Proofs.PcSampling.Core
open Aeneas Aeneas.Std RustM WP rupti CoreModels
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PcSamplingProof
open pc

private lemma cast_max_u64 : UScalar.cast .U64 core.num.U32.MAX = 4294967295#u64 := by
  apply UScalar.eq_of_val_eq (ty := .U64)
  rw [UScalar.cast_val_eq]
  have h : (core.num.U32.MAX).val = 4294967295 := by simp [core.num.U32.MAX, U32.rMax]
  rw [h]; exact Nat.mod_eq_of_lt (by decide)
private lemma cast_u64_u32 (x : U64) (h : x.val ≤ 4294967295) :
    (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq, show UScalarTy.U32.numBits = 32 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

theorem set_one_branch (val : U64) :
    (do
      let i ← lift (UScalar.cast UScalarTy.U64 core.num.U32.MAX)
      if val ≤ i then do
        let b ← pc_sampling_period_valid (UScalar.cast UScalarTy.U32 val)
        if b = true then ok 0#i32 else ok 1#i32
      else ok 1#i32) ⦃ r =>
        (r = 0#i32 ↔ 5 ≤ val.val ∧ val.val ≤ 31) ∧ (r = 0#i32 ∨ r = 1#i32) ⦄ := by
  simp only [lift, bind_ok]
  rw [cast_max_u64]
  by_cases hin : val.val ≤ 4294967295
  · have hle : val ≤ 4294967295#u64 := (UScalar.le_equiv _ _).mpr (by
      have e : (4294967295#u64 : U64).val = 4294967295 := rfl; omega)
    rw [if_pos hle]
    have hv : (UScalar.cast .U32 val).val = val.val := cast_u64_u32 val hin
    by_cases hc : 5 ≤ val.val ∧ val.val ≤ 31
    · rw [period_eq _ (by rw [hv]; exact hc)]
      simp only [bind_ok, ite_true]
      exact (spec_ok (0#i32)).mpr ⟨Iff.intro (fun _ => hc) (fun _ => rfl), Or.inl rfl⟩
    · rw [period_ne _ (by rw [hv]; exact hc)]
      simp only [bind_ok, ite_false, Bool.false_eq_true]
      exact (spec_ok (1#i32)).mpr
        ⟨Iff.intro (fun h0 => absurd h0 (by decide)) (fun hh => absurd hh hc), Or.inr rfl⟩
  · have hgt : ¬ (val ≤ 4294967295#u64) := fun hh => hin ((UScalar.le_equiv _ _).mp hh)
    rw [if_neg hgt]
    exact (spec_ok (1#i32)).mpr
      ⟨Iff.intro (fun h0 => absurd h0 (by decide)) (fun hh => absurd hin (by omega)), Or.inr rfl⟩

theorem set_two_branch (val : U64) (ptr : Bool) :
    (if val > 0#u64 then if ptr = true then ok 0#i32 else ok 1#i32 else ok 1#i32) ⦃ r =>
      (r = 0#i32 ↔ val.val > 0 ∧ ptr = true) ∧ (r = 0#i32 ∨ r = 1#i32) ⦄ := by
  have e0 : (0#u64 : U64).val = 0 := rfl
  by_cases h : val.val > 0
  · have hgt : val > 0#u64 := (UScalar.lt_equiv _ _).mpr (by omega)
    rw [if_pos hgt]
    cases ptr
    · change ok 1#i32 ⦃ r => (r = 0#i32 ↔ val.val > 0 ∧ false = true) ∧ (r = 0#i32 ∨ r = 1#i32) ⦄
      exact (spec_ok (1#i32)).mpr
        ⟨Iff.intro (fun h0 => absurd h0 (by decide)) (fun hh => absurd hh.2 (by decide)), Or.inr rfl⟩
    · change ok 0#i32 ⦃ r => (r = 0#i32 ↔ val.val > 0 ∧ true = true) ∧ (r = 0#i32 ∨ r = 1#i32) ⦄
      exact (spec_ok (0#i32)).mpr
        ⟨Iff.intro (fun _ => ⟨h, rfl⟩) (fun _ => rfl), Or.inl rfl⟩
  · have hng : ¬ (val > 0#u64) := fun hh => h (by
      have := (UScalar.lt_equiv _ _).mp hh; omega)
    rw [if_neg hng]
    exact (spec_ok (1#i32)).mpr
      ⟨Iff.intro (fun h0 => absurd h0 (by decide)) (fun hh => absurd hh.1 h), Or.inr rfl⟩

theorem set_range_branch (val lo hi : U64) (hvlo : lo.val = 4096) :
    (if val ≥ lo then (do let _ ← ok hi; if val ≤ hi then ok 0#i32 else ok 1#i32) else ok 1#i32) ⦃ r =>
      (r = 0#i32 ↔ 4096 ≤ val.val ∧ val.val ≤ hi.val) ∧ (r = 0#i32 ∨ r = 1#i32) ⦄ := by
  simp only [bind_ok]
  have h1 : (lo ≤ val) ↔ 4096 ≤ val.val := by rw [UScalar.le_equiv, hvlo]
  have h2 : (val ≤ hi) ↔ val.val ≤ hi.val := UScalar.le_equiv _ _
  by_cases hc : 4096 ≤ val.val
  · have hle : val ≥ lo := h1.mpr hc
    simp only [hle, ite_true]
    by_cases hc2 : val.val ≤ hi.val
    · have h2' : val ≤ hi := h2.mpr hc2
      simp only [h2', ite_true]
      exact (spec_ok (0#i32)).mpr ⟨Iff.intro (fun _ => ⟨hc, hc2⟩) (fun _ => rfl), Or.inl rfl⟩
    · have h2' : ¬ (val ≤ hi) := fun hh => hc2 (h2.mp hh)
      simp only [h2', ite_false]
      exact (spec_ok (1#i32)).mpr
        ⟨Iff.intro (fun h0 => absurd h0 (by decide)) (fun hh => absurd hh.2 hc2), Or.inr rfl⟩
  · have hle : ¬ (val ≥ lo) := fun hh => hc (h1.mp hh)
    simp only [hle, ite_false]
    exact (spec_ok (1#i32)).mpr
      ⟨Iff.intro (fun h0 => absurd h0 (by decide)) (fun hh => absurd hh.1 hc), Or.inr rfl⟩

end PcSamplingProof

namespace PcSamplingProof
open pc

theorem set_range_branch0 (val : U64) :
    (if val ≥ 4096#u64 then (do let _ ← ok 1073741824#u64; if val ≤ 1073741824#u64 then ok 0#i32 else ok 1#i32) else ok 1#i32)
      ⦃ r => r = (if 4096 ≤ val.val ∧ val.val ≤ 1073741824 then 0#i32 else 1#i32) ⦄ := by
  apply spec_mono (set_range_branch val 4096#u64 1073741824#u64 rfl)
  intro r hr
  by_cases hc : 4096 ≤ val.val ∧ val.val ≤ 1073741824
  · have h0 : r = 0#i32 := hr.1.mpr hc
    simp [h0, hc]
  · have hr0 : r ≠ 0#i32 := fun h0 => hc (hr.1.mp h0)
    have h1 : r = 1#i32 := by rcases hr.2 with h0 | h1; exact absurd h0 hr0; exact h1
    simp [h1, hc]

theorem set_hw_buf_branch0 (val : U64) :
    (if val ≥ 4096#u64 then (do let _ ← ok 536870912#u64; if val ≤ 536870912#u64 then ok 0#i32 else ok 1#i32) else ok 1#i32)
      ⦃ r => r = (if 4096 ≤ val.val ∧ val.val ≤ 536870912 then 0#i32 else 1#i32) ⦄ := by
  apply spec_mono (set_range_branch val 4096#u64 536870912#u64 rfl)
  intro r hr
  by_cases hc : 4096 ≤ val.val ∧ val.val ≤ 536870912
  · have h0 : r = 0#i32 := hr.1.mpr hc
    simp [h0, hc]
  · have hr0 : r ≠ 0#i32 := fun h0 => hc (hr.1.mp h0)
    have h1 : r = 1#i32 := by rcases hr.2 with h0 | h1; exact absurd h0 hr0; exact h1
    simp [h1, hc]

end PcSamplingProof
