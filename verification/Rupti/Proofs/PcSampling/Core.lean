import Rupti.Extraction
open Aeneas Aeneas.Std RustM WP rupti CoreModels
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PcSamplingProof
open pc

/-! ### Constants -/

theorem PC_SCRATCH_DEFAULT_exact : PC_SCRATCH_DEFAULT = ok 1048576#u64 := by
  unfold PC_SCRATCH_DEFAULT; rfl
theorem PC_SCRATCH_MAX_exact : PC_SCRATCH_MAX = ok 1073741824#u64 := by
  unfold PC_SCRATCH_MAX; rfl
theorem PC_HW_BUF_DEFAULT_exact : PC_HW_BUF_DEFAULT = ok 33554432#u64 := by
  unfold PC_HW_BUF_DEFAULT; rfl
theorem PC_HW_BUF_GB100_DEFAULT_exact : PC_HW_BUF_GB100_DEFAULT = ok 67108864#u64 := by
  unfold PC_HW_BUF_GB100_DEFAULT; rfl
theorem PC_HW_BUF_MAX_exact : PC_HW_BUF_MAX = ok 536870912#u64 := by
  unfold PC_HW_BUF_MAX; rfl
theorem PC_STALL_ALL_MASK_exact : PC_STALL_ALL_MASK = ok 4095#u32 := by
  have h : (1#u32 <<< (12#usize : Usize)) = ok 4096#u32 := rfl
  simp only [PC_STALL_ALL_MASK, PC_STALL_REASON_COUNT, h, bind_ok]
  rfl

/-! ### Period / stall reason / stall bit -/

@[step] theorem period_valid_spec (period : U32) :
    pc_sampling_period_valid period ⦃ r => r = true ↔ 5 ≤ period.val ∧ period.val ≤ 31 ⦄ := by
  unfold pc_sampling_period_valid PC_PERIOD_MIN PC_PERIOD_MAX
  step*

theorem period_eq (p : U32) (h : 5 ≤ p.val ∧ p.val ≤ 31) :
    pc_sampling_period_valid p = ok true := by
  obtain ⟨r, hr, hp⟩ := spec_imp_exists (period_valid_spec p)
  rw [hr]; simp [hp.mpr h]

theorem period_ne (p : U32) (h : ¬ (5 ≤ p.val ∧ p.val ≤ 31)) :
    pc_sampling_period_valid p = ok false := by
  obtain ⟨r, hr, hp⟩ := spec_imp_exists (period_valid_spec p)
  rw [hr]
  have : r ≠ true := fun hc => h (hp.mp hc)
  cases r <;> simp_all

@[step] theorem stall_reason_valid_spec (index : U32) :
    pc_stall_reason_valid index ⦃ r => r = true ↔ 1 ≤ index.val ∧ index.val ≤ 12 ⦄ := by
  unfold pc_stall_reason_valid PC_STALL_REASON_COUNT
  step*

theorem stall_reason_valid_eq (index : U32) (h : 1 ≤ index.val ∧ index.val ≤ 12) :
    pc_stall_reason_valid index = ok true := by
  obtain ⟨r, he, hp⟩ := spec_imp_exists (stall_reason_valid_spec index)
  rw [he]; simp [hp.mpr h]

theorem stall_reason_valid_ne (index : U32) (h : ¬ (1 ≤ index.val ∧ index.val ≤ 12)) :
    pc_stall_reason_valid index = ok false := by
  obtain ⟨r, he, hp⟩ := spec_imp_exists (stall_reason_valid_spec index)
  rw [he]
  have hr : r ≠ true := fun hc => h (hp.mp hc)
  cases r <;> simp_all

theorem pow_mod_eq (i : U32) (hi : i.val < 32) :
    (1 <<< i.val) % U32.size = 2 ^ i.val := by
  rw [U32.size_eq, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]
  exact Nat.pow_lt_pow_right (by decide) hi

theorem stall_mask_bit_spec1 (index : U32) (h : 1 ≤ index.val ∧ index.val ≤ 12) :
    pc_stall_mask_bit index ⦃ r => r.val = 2 ^ (index.val - 1) ∧ r.val ≤ 2048 ⦄ := by
  unfold pc_stall_mask_bit
  rw [stall_reason_valid_eq index h]
  simp only [bind_ok, ite_true]
  step*
  refine ⟨?_, ?_⟩
  · rw [r_post, pow_mod_eq i (by scalar_tac), i_post]
  · rw [r_post, pow_mod_eq i (by scalar_tac), i_post]
    have hle : 2 ^ (index.val - 1) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem stall_mask_bit_spec0 (index : U32) (h : ¬ (1 ≤ index.val ∧ index.val ≤ 12)) :
    pc_stall_mask_bit index ⦃ r => r.val = 0 ∧ r.val ≤ 2048 ⦄ := by
  unfold pc_stall_mask_bit
  rw [stall_reason_valid_ne index h]
  simp only [bind_ok, Bool.false_eq_true, ite_false]
  exact (spec_ok (0#u32)).mpr ⟨rfl, by decide⟩

@[step] theorem stall_mask_bit_spec (index : U32) :
    pc_stall_mask_bit index ⦃ r =>
      (1 ≤ index.val ∧ index.val ≤ 12 → r.val = 2 ^ (index.val - 1)) ∧
      (¬ (1 ≤ index.val ∧ index.val ≤ 12) → r.val = 0) ∧ r.val ≤ 2048 ⦄ := by
  by_cases h : 1 ≤ index.val ∧ index.val ≤ 12
  · apply spec_mono (stall_mask_bit_spec1 index h)
    intro r hr; exact ⟨fun _ => hr.1, fun hh => absurd h hh, hr.2⟩
  · apply spec_mono (stall_mask_bit_spec0 index h)
    intro r hr; exact ⟨fun hh => absurd hh h, fun _ => hr.1, hr.2⟩

theorem stall_mask_bit_zero (index : U32) :
    pc_stall_mask_bit index ⦃ r => (r.val = 0 ↔ ¬ (1 ≤ index.val ∧ index.val ≤ 12)) ∧ r.val ≤ 2048 ⦄ := by
  apply spec_mono (stall_mask_bit_spec index)
  intro r hr
  refine ⟨?_, hr.2.2⟩
  constructor
  · intro hz
    by_cases h : 1 ≤ index.val ∧ index.val ≤ 12
    · have hp : 0 < 2 ^ (index.val - 1) := Nat.pow_pos (by decide)
      have := hr.1 h; rw [hz] at this; omega
    · exact h
  · intro h; exact hr.2.1 h

end PcSamplingProof
