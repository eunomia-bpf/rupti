import RuptiCore.Extraction

open Aeneas Aeneas.Std RustM WP rupti_core
set_option maxHeartbeats 1000000
namespace StatsProof
open stats
variable {N : Usize}

@[step] theorem credit_safe (s : Stats N) (b : U64) (inv : s.live.val ≤ s.high.val) :
    s.credit b ⦃ r => r.2.live.val ≤ r.2.high.val ∧
      r.2.live.val = s.live.val + (if r.1 then b.val else 0) ∧
      r.2.allocations = s.allocations ⦄ := by
  unfold Stats.credit
  step* <;> simp_all [global_simps, U64.rMax] <;> scalar_tac

@[step] theorem release_safe (p l : U64) (a : Allocation) :
    release p l a ⦃ r => r.2.1.val ≤ l.val ∧
      (r.1 = true → p ≠ 0#u64 ∧ a.ptr = p ∧ r.2.2.ptr = 0#u64 ∧
      l.val = r.2.1.val + a.bytes.val) ⦄ := by
  unfold release
  step*
  simp_all
  scalar_tac

theorem bucket_bound (ns : U64) : bucket ns ⦃ i => i.val < 65 ⦄ := by
  have h : (core.num.U64.leading_zeros ns).val ≤ 64 := by
    change (BitVec.ofNat 32 (Aeneas.Std.BitVec.leadingZeros ns.bv)).toNat ≤ 64
    simp only [BitVec.toNat_ofNat, Aeneas.Std.BitVec.leadingZeros]
    split <;> omega
  unfold bucket CoreModels.core.num.U64.leading_zeros CoreModels.rust_primitives.arithmetic.leading_zeros_u64
  step*

@[step] theorem search (s : Stats N) (p : U64) :
    s.locate p ⦃ i => i.val ≤ N.val ⦄ := by
  unfold Stats.locate Stats.locate_loop
  apply loop.spec_decr_nat (fun i => N.val - i.val) (fun i => i.val ≤ N.val)
  · intro i hi
    unfold Stats.locate_loop.body
    step*
  · scalar_tac

theorem alloc_safe (s : Stats N) (p b : U64) (inv : s.live.val ≤ s.high.val) :
    s.alloc p b ⦃ r => r.2.live.val ≤ r.2.high.val ⦄ := by
  unfold Stats.alloc CoreModels.core.num.U64.saturating_add CoreModels.rust_primitives.arithmetic.saturating_add_u64
  step*

theorem free_safe (s : Stats N) (p : U64) (inv : s.live.val ≤ s.high.val) :
    s.free p ⦃ r => r.2.live.val ≤ r.2.high.val ∧ r.2.live.val ≤ s.live.val ⦄ := by
  unfold Stats.free
  step*

def missing (s : Stats N) (p : U64) :=
  ∀ j (hj : j < s.allocations.val.length), s.allocations.val[j].ptr ≠ p

def unique (s : Stats N) (p : U64) :=
  ∀ i j (hi : i < s.allocations.val.length) (hj : j < s.allocations.val.length),
    s.allocations.val[i].ptr = p → s.allocations.val[j].ptr = p → i = j

theorem unknown (s : Stats N) (p : U64) (h : missing s p) :
    s.free p ⦃ r => r.1 = false ⦄ := by
  unfold Stats.free
  step*
  unfold missing at h
  grind

theorem removes (s : Stats N) (p : U64) (h : unique s p) :
    s.free p ⦃ r => r.1 = true → missing r.2 p ⦄ := by
  unfold Stats.free
  step*
  unfold unique at h
  unfold missing
  simp only [a1_post, Aeneas.Std.Array.set_val_eq]
  intro success j hj
  rw [List.getElem_set]
  split <;> grind

theorem double_free (s : Stats N) (p : U64) (h : unique s p) :
    (do let (a,t) ← s.free p; let (b,_) ← t.free p; ok (a,b))
      ⦃ r => r.1 = true → r.2 = false ⦄ := by
  apply spec_bind (removes s p h)
  rintro ⟨a,t⟩ post
  cases a
  · have total : t.free p ⦃ _ => True ⦄ := by
      unfold Stats.free
      step*
    apply spec_bind total
    rintro ⟨_,_⟩ _
    simp
  · apply spec_bind (unknown t p (post rfl))
    rintro ⟨b,_⟩ hb
    simp_all

def skipped (s : Stats N) (p : U64) (i : Usize) :=
  ∀ j (hj : j < s.allocations.val.length), j < i.val → s.allocations.val[j].ptr ≠ p

theorem search_prefix (s : Stats N) (p : U64) :
    s.locate p ⦃ i => skipped s p i ⦄ := by
  unfold Stats.locate Stats.locate_loop
  apply loop.spec_decr_nat (fun i => N.val - i.val) (skipped s p)
  · intro i hi
    unfold Stats.locate_loop.body
    step*
    unfold skipped at *
    grind
  · simp [skipped]

theorem duplicate (s : Stats N) (p b : U64) (present : ¬missing s p) :
    s.alloc p b ⦃ r => r = (false,s) ⦄ := by
  unfold Stats.alloc
  split
  · simp
  apply spec_bind (search_prefix s p)
  intro i skipped_i
  split
  · simp
  exfalso
  apply present
  intro j hj
  apply skipped_i j hj
  simp at hj
  scalar_tac

theorem unique_after_alloc (s : Stats N) (p b : U64) (inv : s.live.val ≤ s.high.val) :
    s.alloc p b ⦃ r => r.1 = true → unique r.2 p ⦄ := by
  unfold Stats.alloc CoreModels.core.num.U64.saturating_add
    CoreModels.rust_primitives.arithmetic.saturating_add_u64
  split
  · simp
  apply spec_bind (search_prefix s p)
  intro idx skip
  split
  · simp
  have absent : missing s p := by
    intro j hj
    apply skip j hj
    simp at hj
    scalar_tac
  step*
  unfold unique
  unfold missing at absent
  simp_all only [Aeneas.Std.Array.set_val_eq]
  intro _ i j hi hj
  rw [List.getElem_set, List.getElem_set]
  split_ifs <;> grind

end StatsProof
