import Rupti.Proofs.PcSampling.PcProofs
open Aeneas Aeneas.Std RustM WP rupti CoreModels PcSamplingProof
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PcSamplingProof
open pc pc_stream

theorem slice_set_getElem?_len (arr : Slice pc.Partial) (i : Usize) (x : pc.Partial) :
    (arr.set i x).val.length = arr.val.length := by
  simp [Slice.set, Slice.setAtNat, Slice.val_from]

def resetLoopSpec (partials : Slice pc.Partial) (i0 : Usize) (s : Slice pc.Partial × Usize) : Prop :=
  s.2.val ≤ partials.val.length ∧ s.2.val ≥ i0.val ∧
  s.1.val.length = partials.val.length ∧
  (∀ j, j < i0.val → s.1.val[j]? = partials.val[j]?) ∧
  (∀ j, i0.val ≤ j → j < s.2.val → s.1.val[j]? = some ({ bits := 0#u64, used := 0#u8 } : pc.Partial)) ∧
  (∀ j, s.2.val ≤ j → j < partials.val.length →
    s.1.val[j]? = partials.val[j]?)

theorem reset_loop_spec (partials : Slice pc.Partial) (i0 : Usize)
    (hi : i0.val ≤ partials.val.length) :
    pc_stream.reset_partials_loop partials i0 ⦃ r =>
      r.val.length = partials.val.length ∧
      (∀ j, j < i0.val → r.val[j]? = partials.val[j]?) ∧
      (∀ j, i0.val ≤ j → j < partials.val.length →
        r.val[j]? = some ({ bits := 0#u64, used := 0#u8 } : pc.Partial)) ⦄ := by
  unfold pc_stream.reset_partials_loop
  apply loop.spec_decr_nat (fun s => partials.val.length - s.2.val)
    (resetLoopSpec partials i0)
  · rintro ⟨arr, i⟩ hspec
    unfold resetLoopSpec at hspec
    obtain ⟨hbound, hge0, hlen, hpre, hdone, hrest⟩ := hspec
    dsimp only at hbound hge0 hlen hpre hdone hrest
    unfold pc_stream.reset_partials_loop.body
    have hlen' : (core.slice.Slice.len arr) = ok arr.len := rfl
    by_cases hlt : i.val < partials.val.length
    · have hlt' : i < arr.len := (UScalar.lt_equiv _ _).mpr (by
        show i.val < arr.val.length; rw [hlen]; exact hlt)
      simp only [hlen', bind_ok, hlt', ite_true]
      step as ⟨arr1, hlt_s, hs⟩
      step as ⟨i2, hi2⟩
      have harr1 : arr1.val = arr.val.set i.val ({ bits := 0#u64, used := 0#u8 } : pc.Partial) := by
        rw [hs]; simp [Slice.set, Slice.setAtNat, Slice.val_from]
      refine ⟨?_, by omega⟩
      unfold resetLoopSpec
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · show i2.val ≤ partials.val.length
        rw [hi2]; omega
      · show i2.val ≥ i0.val
        rw [hi2]; omega
      · show arr1.val.length = partials.val.length
        rw [harr1]
        simp only [List.length_set]
        exact hlen
      · show ∀ j, j < i0.val → arr1.val[j]? = partials.val[j]?
        intro j hj
        rw [harr1]
        have hji : j ≠ i.val := by omega
        rw [List.getElem?_set_ne (by omega)]
        exact hpre j hj
      · show ∀ j, i0.val ≤ j → j < i2.val → arr1.val[j]? = some ({ bits := 0#u64, used := 0#u8 } : pc.Partial)
        intro j hj1 hj2
        rw [hi2] at hj2
        rw [harr1]
        by_cases hjeq : j = i.val
        · subst hjeq
          have hjlt : i.val < arr.val.length := by rw [hlen]; exact hlt
          rw [List.getElem?_set_self hjlt]
        · have hge' : j < arr.val.length := by rw [hlen]; omega
          rw [List.getElem?_set_ne (by omega)]
          exact hdone j hj1 (by omega)
      · show ∀ j, i2.val ≤ j → j < partials.val.length → arr1.val[j]? = partials.val[j]?
        intro j hj1 hj2
        rw [hi2] at hj1
        rw [harr1]
        have hge' : j < arr.val.length := by rw [hlen]; omega
        rw [List.getElem?_set_ne (by omega)]
        exact hrest j (by omega) hj2
    · have hge : i.val = partials.val.length := by omega
      have hlt' : ¬ (i < arr.len) := fun hh => hlt (by
        have h2 : i.val < arr.val.length := (UScalar.lt_equiv _ _).mp hh
        rw [hlen] at h2; exact h2)
      simp only [hlen', bind_ok, hlt', ite_false, spec_ok]
      refine ⟨hlen, ?_, ?_⟩
      · intro j hj; exact hpre j hj
      · intro j hj1 hj2
        exact hdone j hj1 (by have := hge; omega)
  · unfold resetLoopSpec
    dsimp only
    refine ⟨hi, le_refl _, rfl, ?_, ?_, ?_⟩
    · intro j hj; rfl
    · intro j h1 h2; omega
    · intro j h1 h2; rfl

end PcSamplingProof
