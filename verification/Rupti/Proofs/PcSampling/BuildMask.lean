import Rupti.Proofs.PcSampling.Mask
open Aeneas Aeneas.Std RustM WP rupti CoreModels
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PcSamplingProof
open pc

theorem slice_is_empty_eq (indices : Slice U32) :
    CoreModels.core.slice.Slice.is_empty indices = ok (decide (indices.val.length = 0)) := by
  have eq : indices.len = 0#usize ↔ indices.val.length = 0 := by
    constructor
    · intro h; simpa using congrArg UScalar.val h
    · intro h; apply UScalar.eq_of_val_eq; simp [h]
  simp [CoreModels.core.slice.Slice.is_empty, CoreModels.core.slice.Slice.len,
    rust_primitives.slice.slice_length, eq]

theorem build_mask_spec (indices : Slice U32) :
    pc_build_stall_mask indices ⦃ r =>
      (r = core.option.Option.None ↔ indices.val = [] ∨
        ∃ x ∈ indices.val, ¬ (1 ≤ x.val ∧ x.val ≤ 12)) ∧
      (∀ m, r = core.option.Option.Some m → m.val = foldStall indices.val 0 ∧
        m.val < 2 ^ 13) ⦄ := by
  unfold pc_build_stall_mask
  rw [slice_is_empty_eq]
  by_cases h : indices.val.length = 0
  · have hd : decide (indices.val.length = 0) = true := decide_eq_true h
    simp only [hd, ite_true, bind_ok]
    rw [spec_ok]
    constructor
    · constructor
      · intro _; left; exact List.eq_nil_of_length_eq_zero h
      · intro _; rfl
    · intro m hm; cases hm
  · have hd : decide (indices.val.length = 0) = false := decide_eq_false h
    have hne : indices.val ≠ [] := fun he => h (by rw [he]; rfl)
    have hloop := build_loop_spec indices 0#u32 0#usize (by simp) (by decide)
    obtain ⟨r, hr, hp⟩ := spec_imp_exists hloop
    have hdrop : List.drop (0#usize : Usize).val indices.val = indices.val := by
      show List.drop 0 indices.val = indices.val
      simp
    simp only [hd, Bool.false_eq_true, ite_false, bind_ok]
    rw [hr, spec_ok]
    have hp' := hp
    rw [hdrop] at hp'
    refine ⟨?_, ?_⟩
    · constructor
      · intro hnone
        rcases hp'.1.mp hnone with ⟨x, hx, hbad⟩
        exact Or.inr ⟨x, hx, hbad⟩
      · intro hsome
        rcases hsome with hnil | ⟨x, hx, hbad⟩
        · exact absurd hnil hne
        · exact hp'.1.mpr ⟨x, hx, hbad⟩
    · intro m hm
      have h0 : (0#u32 : U32).val = 0 := rfl
      rw [h0] at hp'
      exact hp'.2 m hm

end PcSamplingProof
