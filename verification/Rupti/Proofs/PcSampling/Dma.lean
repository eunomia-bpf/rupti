import Rupti.Proofs.PcSampling.Core
import Rupti.Extraction
open Aeneas Aeneas.Std RustM WP rupti CoreModels
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
namespace PcSamplingProof
open pc
theorem dma_align_spec (page : U64) (hp : page.val ≠ 0) :
    (if page ≥ 4096#u64 then do
        let i ← 1#u64 <<< 20#i32
        if page ≤ i then ok page else ok 4096#u64
      else ok 4096#u64) ⦃ a =>
      4096 ≤ a.val ∧ a.val ≤ 1048576 ∧ a.val ≠ 0 ⦄ := by
  split
  · step as ⟨i, hi⟩
    have hi104 : i.val = 1048576 := by
      have hsz : U64.size = 2 ^ 64 := by simp [U64.size_eq]
      rw [hsz] at hi
      rw [hi]; decide
    split
    · refine (spec_ok page).mpr ⟨?_, ?_, hp⟩
      · have h := ‹page ≥ 4096#u64›; have h2 : (4096#u64 : U64).val ≤ page.val := h; have hv : (4096#u64 : U64).val = 4096 := rfl; omega
      · have h := ‹page ≤ i›; have h2 : page.val ≤ i.val := h; omega
    · refine (spec_ok 4096#u64).mpr ⟨by decide, by decide, by decide⟩
  · refine (spec_ok 4096#u64).mpr ⟨by decide, by decide, by decide⟩
theorem dma_raw_spec (requested : U64) (gb100 : Bool) (align : U64)
    (hal : 4096 ≤ align.val ∧ align.val ≤ 1048576 ∧ align.val ≠ 0) :
    (if requested = 0#u64 then (if gb100 then pc.PC_HW_BUF_GB100_DEFAULT else pc.PC_HW_BUF_DEFAULT)
     else
       if requested < align then ok align
       else do
         let i ← pc.PC_HW_BUF_MAX
         if requested > i then ok i else ok requested) ⦃ raw =>
      raw.val ≥ align.val ∧ raw.val ≤ 536870912 ∧ raw.val % align.val = 0 ∨
      raw.val ≥ align.val ∧ raw.val ≤ 536870912 ⦄ := by
  split
  · cases gb100
    · rw [PC_HW_BUF_DEFAULT_exact]
      split
      · exact (by simp at ‹false = true›)
      · exact (spec_ok (33554432#u64 : U64)).mpr (by right; refine ⟨?_, ?_⟩ <;> have hv : (33554432#u64 : U64).val = 33554432 := rfl <;> omega)
    · rw [PC_HW_BUF_GB100_DEFAULT_exact]
      split
      · exact (spec_ok (67108864#u64 : U64)).mpr (by right; refine ⟨?_, ?_⟩ <;> have hv : (67108864#u64 : U64).val = 67108864 := rfl <;> omega)
      · exact (by simp at ‹¬true = true›)
  · split
    · refine (spec_ok align).mpr (Or.inl ⟨le_refl _, by omega, by simp⟩)
    · rw [PC_HW_BUF_MAX_exact]
      rw [bind_ok]
      split
      · refine (spec_ok 536870912#u64).mpr (Or.inr ⟨by
          have h := ‹requested > 536870912#u64›; have h2 : (536870912#u64 : U64).val < requested.val := h; have hv : (536870912#u64 : U64).val = 536870912 := rfl; omega, by decide⟩)
      · refine (spec_ok requested).mpr (Or.inr ⟨by
          have h := ‹¬requested < align›; have h2 : ¬ requested.val < align.val := h; omega, by
          have h := ‹¬requested > 536870912#u64›; have h2 : ¬ (536870912#u64 : U64).val < requested.val := h; have hv : (536870912#u64 : U64).val = 536870912 := rfl; omega⟩)

theorem dma_final_spec (pr : U64) :
    (do
      let i ← pr % 32#u64
      let aligned ← pr - i
      if aligned < pc.PC_HW_BUF_MIN then ok pc.PC_HW_BUF_MIN
      else do
        let i1 ← pc.PC_HW_BUF_MAX
        if aligned > i1 then ok i1 else ok aligned) ⦃ r =>
      r.val % 32 = 0 ∧ 4096 ≤ r.val ∧ r.val ≤ 536870912 ⦄ := by
  step as ⟨i, hi⟩
  have hi32 : i.val ≤ pr.val := by rw [hi]; exact Nat.mod_le _ _
  step as ⟨aligned, hal⟩ <;> first | exact hi32 | skip
  split
  · rw [show pc.PC_HW_BUF_MIN = 4096#u64 from by simp [pc.PC_HW_BUF_MIN]]
    refine (spec_ok 4096#u64).mpr ⟨by decide, by decide, by decide⟩
  · rw [PC_HW_BUF_MAX_exact]
    rw [bind_ok]
    split
    · refine (spec_ok 536870912#u64).mpr ⟨by decide, by decide, by decide⟩
    · refine (spec_ok aligned).mpr ⟨by rw [hal, hi]; omega, ?_, ?_⟩
      · have h := ‹¬aligned < pc.PC_HW_BUF_MIN›; simp [pc.PC_HW_BUF_MIN] at h; omega
      · have h := ‹¬aligned > 536870912#u64›; have h2 : ¬ (536870912#u64 : U64).val < aligned.val := h; have hv : (536870912#u64 : U64).val = 536870912 := rfl; omega


theorem dma_round_nonzero_spec (raw align rem : U64)
    (hal : 4096 ≤ align.val ∧ align.val ≤ 1048576 ∧ align.val ≠ 0)
    (hrem : rem.val = raw.val % align.val) (hrem0 : ¬rem = 0#u64)
    (hraw : raw.val ≥ align.val ∧ raw.val ≤ 536870912 ∧ raw.val % align.val = 0 ∨
      raw.val ≥ align.val ∧ raw.val ≤ 536870912) :
    (do
      let i ← align - rem
      let i1 ← pc.PC_HW_BUF_MAX
      let i2 ← i1 - i
      if raw > i2 then do
        let i3 ← i1 % align
        i1 - i3
      else raw + i) ⦃ pr => pr.val ≥ align.val ∧ pr.val ≤ 536870912 ∧ pr.val % align.val = 0 ⦄ := by
  have hi_le : rem.val ≤ align.val := by rw [hrem]; exact le_of_lt (Nat.mod_lt _ (by omega))
  have hrem_lt : rem.val < align.val := by rw [hrem]; exact Nat.mod_lt _ (by omega)
  step as ⟨i, hi⟩ <;> first | exact hi_le | skip
  rw [PC_HW_BUF_MAX_exact]
  rw [bind_ok]
  have hi2_le : i.val ≤ 536870912 := by rw [hi]; omega
  step as ⟨i2, hi2⟩ <;> first | exact hi2_le | skip
  split
  · step as ⟨i3, hi3⟩ <;> first | exact hal.2.2 | skip
    have hpr_le : i3.val ≤ 536870912 := by rw [hi3]; exact Nat.mod_le _ _
    step as ⟨pr, hpr⟩ <;> first | exact hpr_le | skip
    refine ⟨?_, ?_, ?_⟩
    · rw [hpr, hi3]
      have hlt : 0 < align.val := by omega
      have hdiv := Nat.div_add_mod 536870912 align.val
      have hmod := Nat.mod_lt 536870912 hlt
      have hge : 536870912 ≥ 536870912 % align.val := Nat.mod_le _ _
      have h2 : 536870912 - 536870912 % align.val = align.val * (536870912 / align.val) := by omega
      rw [h2]; have h3 : 536870912 / align.val ≥ 1 := Nat.div_pos (by omega) (by omega); omega
    · rw [hpr, hi3]; have h1 : 536870912 % align.val ≤ 536870912 := Nat.mod_le _ _; omega
    · rw [hpr, hi3]
      have hlt : 0 < align.val := by omega
      have hdiv := Nat.div_add_mod 536870912 align.val
      have hmod := Nat.mod_lt 536870912 hlt
      have hge : 536870912 ≥ 536870912 % align.val := Nat.mod_le _ _
      have h2 : 536870912 - 536870912 % align.val = align.val * (536870912 / align.val) := by omega
      rw [h2]; simp
  · have hpr_le : raw.val + i.val ≤ 536870912 := by
      have hv : (536870912#u64 : U64).val = 536870912 := rfl
      have h := ‹¬raw > i2›; have h2 : ¬ i2.val < raw.val := h
      rw [hi2] at h2
      omega
    step as ⟨pr, hpr⟩ <;> first | exact hpr_le | skip
    have hrem_eq : raw.val % align.val = rem.val := hrem.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hpr, hi]; omega
    · rw [hpr, hi]; omega
    · rw [hpr, hi]
      have hmod_eq : (raw.val + (align.val - rem.val)) % align.val = 0 := by
        have hsub : raw.val + (align.val - rem.val) = (raw.val - rem.val) + align.val := by omega
        rw [hsub, Nat.add_mod_right]
        have h7 : (raw.val - rem.val) % align.val = 0 := by
          have h8 : raw.val = (raw.val - rem.val) + rem.val := by omega
          have h9 : raw.val % align.val = ((raw.val - rem.val) + rem.val) % align.val := by conv_lhs => rw [h8]
          rw [h9] at hrem_eq
          have h10 : ((raw.val - rem.val) + rem.val) % align.val = ((raw.val - rem.val) % align.val + rem.val % align.val) % align.val := Nat.add_mod _ _ _
          rw [h10] at hrem_eq
          have h11 : rem.val % align.val = rem.val := Nat.mod_eq_of_lt hrem_lt
          rw [h11] at hrem_eq
          have h12 : (raw.val - rem.val) % align.val < align.val := Nat.mod_lt _ (by omega)
          by_cases hc : (raw.val - rem.val) % align.val + rem.val < align.val
          · rw [Nat.mod_eq_of_lt hc] at hrem_eq; omega
          · push Not at hc
            have hsub2 : ((raw.val - rem.val) % align.val + rem.val) % align.val = ((raw.val - rem.val) % align.val + rem.val - align.val) % align.val := Nat.mod_eq_sub_mod (by omega)
            have hmod2 : ((raw.val - rem.val) % align.val + rem.val - align.val) % align.val = (raw.val - rem.val) % align.val + rem.val - align.val := Nat.mod_eq_of_lt (by omega)
            rw [hsub2, hmod2] at hrem_eq
            omega
        exact h7
      exact hmod_eq

theorem dma_buffer_bytes_spec (requested page : U64) (gb100 : Bool) :
    pc_dma_buffer_bytes requested page gb100 ⦃ r =>
      r.val % 32 = 0 ∧ 4096 ≤ r.val ∧ r.val ≤ 536870912 ⦄ := by
  unfold pc_dma_buffer_bytes
  split
  · refine (spec_ok pc.PC_HW_BUF_MIN).mpr ?_
    rw [show pc.PC_HW_BUF_MIN = 4096#u64 from by simp [pc.PC_HW_BUF_MIN]]
    exact ⟨by decide, by decide, by decide⟩
  · have hp0 : page.val ≠ 0 := by
      have h := ‹¬page = 0#u64›
      intro hc; apply h
      exact UScalar.eq_of_val_eq (by rw [hc]; rfl)
    refine spec_bind (dma_align_spec page hp0) ?_
    · intro align hal
      refine spec_bind (dma_raw_spec requested gb100 align hal) ?_
      · intro raw hraw
        refine spec_bind (Pₘ := fun (rem : U64) => rem.val = raw.val % align.val) ?_ ?_
        · step as ⟨rem, hrem⟩ <;> first | exact hal.2.2 | skip
          exact hrem
        · intro rem hrem
          refine spec_bind (Pₘ := fun (pr : U64) => pr.val ≥ align.val ∧ pr.val ≤ 536870912 ∧ pr.val % align.val = 0) ?_ ?_
          · split
            · exact (spec_ok raw).mpr (by
                rcases hraw with h | h
                · exact ⟨h.1, h.2.1, h.2.2⟩
                · have hr : raw.val % align.val = 0 := by
                    have h0 : rem.val = 0 := by
                      have hthis := ‹rem = 0#u64›; rw [hthis]; rfl
                    omega
                  exact ⟨h.1, h.2, hr⟩)
            · exact dma_round_nonzero_spec raw align rem hal hrem ‹¬rem = 0#u64› hraw
          · intro pr _hpr
            exact dma_final_spec pr

end PcSamplingProof
