import Rupti.Proofs.PcSampling.Core
open Aeneas Aeneas.Std RustM WP rupti CoreModels
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open pc
private theorem sat_usize (x y : Usize) : (UScalar.saturating_sub x y).val = max (x.val - y.val) 0 := by
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  have hx : x.val < 2 ^ System.Platform.numBits := x.hBounds
  have hx' : x.bv.toNat = x.val := rfl
  have hy' : y.bv.toNat = y.val := rfl
  have h : max 0 (x.val - y.val) < 2 ^ UScalarTy.Usize.numBits := by
    have : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
    rw [this]; simp [Nat.max_def]; omega
  rw [hx', hy', Nat.mod_eq_of_lt h]
  exact Nat.max_comm .. |>.symm

private theorem usub (a b : Usize) (h : b.val ≤ a.val) :
    (a - b) ⦃ r => r.val = a.val - b.val ⦄ := by
  step*
private theorem usub0 (a : Usize) : (a - a) ⦃ r => r.val = 0 ⦄ := by
  have h := @usub a a (le_refl _)
  simp at h
  exact h

theorem drain_plan_spec (t c cap : Usize) :
    pc_drain_plan t c cap ⦃ r =>
      r.1.val ≤ cap.val ∧
      r.1.val + r.2.val = max (t.val - c.val) 0 ∧
      r.1.val ≤ max (t.val - c.val) 0 ∧
      r.2.val = max (t.val - c.val) 0 - r.1.val ⦄ := by
  unfold pc_drain_plan
  have hs : CoreModels.core.num.Usize.saturating_sub t c = ok (UScalar.saturating_sub t c) := by
    simp [CoreModels.core.num.Usize.saturating_sub, rust_primitives.arithmetic.saturating_sub_usize, UScalar.saturating_sub]
  rw [hs]
  simp only [bind_ok]
  have hav : (UScalar.saturating_sub t c).val = max (t.val - c.val) 0 := sat_usize t c
  by_cases hlt : (UScalar.saturating_sub t c).val < cap.val
  · have hlt' : UScalar.saturating_sub t c < cap := (UScalar.lt_equiv _ _).mpr hlt
    simp only [hlt', ite_true]
    have hz := usub0 (UScalar.saturating_sub t c)
    simp only [bind_ok]
    apply spec_bind hz
    intro r hr
    exact (spec_ok (UScalar.saturating_sub t c, r)).mpr (by
      dsimp only
      rw [hr, hav]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
  · have hge : cap.val ≤ (UScalar.saturating_sub t c).val := by rw [hav]; omega
    have hlt' : ¬ ((UScalar.saturating_sub t c) < cap) := fun hh => hlt ((UScalar.lt_equiv _ _).mp hh)
    simp only [hlt', ite_false]
    have hsub := usub (UScalar.saturating_sub t c) cap hge
    simp only [bind_ok]
    apply spec_bind hsub
    intro r hr
    exact (spec_ok (cap, r)).mpr (by
      dsimp only
      have hge2 : cap.val ≤ max (t.val - c.val) 0 := by rw [← hav]; exact hge
      have hr2 : r.val = max (t.val - c.val) 0 - cap.val := by rw [hr, hav]
      refine ⟨le_refl _, ?_, ?_, hr2⟩
      · omega
      · omega)

namespace PcSamplingProof
open pc

def actPeriod (size period period2 : U32) : Option U32 :=
  if size.val < 12 then none
  else if period2.val ≠ 0 then
    if 5 ≤ period2.val ∧ period2.val ≤ 31 then some period2 else none
  else match period with
    | 1#uscalar => some 5#u32
    | 2#uscalar => some 8#u32
    | 3#uscalar => some 12#u32
    | 4#uscalar => some 16#u32
    | 5#uscalar => some 20#u32
    | _ => none

theorem activity_period_spec (size period period2 : U32) :
    pc_activity_period_exp size period period2 ⦃ r => r = actPeriod size period period2 ⦄ := by
  unfold pc_activity_period_exp actPeriod
  by_cases h1 : size.val < 12
  · have h1' : size < 12#u32 := (UScalar.lt_equiv _ _).mpr (by
      have : (12#u32 : U32).val = 12 := rfl; omega)
    simp only [h1, h1', ite_true]
    simp only [spec_ok, h1, h1', ite_true]
  · have h1' : ¬ (size < 12#u32) := fun hh => h1 (by
      have := (UScalar.lt_equiv _ _).mp hh; have : (12#u32 : U32).val = 12 := rfl; omega)
    simp only [h1, h1', ite_false]
    by_cases h2 : period2.val ≠ 0
    · have h2' : (period2 != 0#u32) = true := bne_iff_ne.mpr (fun he => h2 (by rw [he]; rfl))
      simp only [h2, h2', ite_true]
      by_cases h3 : 5 ≤ period2.val ∧ period2.val ≤ 31
      · rw [period_eq _ h3]
        simp only [bind_ok, h2, h2', h3, and_self, ite_true, spec_ok]
        simp [h2, h3]
      · rw [period_ne _ h3]
        simp only [bind_ok, h2, h2', h3, Bool.false_eq_true, ite_true, ite_false, spec_ok]
        simp [h2, h3]
    · have hp2 : period2 = 0#u32 := by
        apply UScalar.eq_of_val_eq
        have : period2.val = 0 := by omega
        simp [this, show (0#u32 : U32).val = 0 from rfl]
      subst hp2
      have h2' : ((0#u32 : U32) != 0#u32) = false := by decide
      have h2v : ¬ ((0#u32 : U32).val ≠ 0) := by decide
      simp only [h2v, h2', Bool.false_eq_true, ite_false]
      split <;> (simp only [spec_ok]; try rfl) <;> try (split <;> (simp only [spec_ok]; try rfl; try (exfalso; simp_all)))

end PcSamplingProof
