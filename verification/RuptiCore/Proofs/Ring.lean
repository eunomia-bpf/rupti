import RuptiCore.Extraction

open Aeneas Aeneas.Std RustM WP rupti_core
set_option maxHeartbeats 1000000
namespace RingProof

theorem offer_safe (h t n : U64) (ht : t.val ≤ h.val) (bound : h.val - t.val ≤ n.val) :
    ring.offer h t n ⦃ r => t.val ≤ r.1.val ∧ r.1.val - t.val ≤ n.val ∧
      r.1.val + r.2.toNat = h.val + 1 ⦄ := by
  unfold ring.offer
  step* <;> simp_all [global_simps, U64.rMax] <;> scalar_tac

theorem take_safe (h t n : U64) (ht : t.val ≤ h.val) (bound : h.val - t.val ≤ n.val) :
    ring.take h t n ⦃ r => t.val ≤ r.1.val ∧ r.1.val ≤ h.val ∧ h.val - r.1.val ≤ n.val ∧
      (r.1 = t ∨ (r.1.val = t.val + 1 ∧ r.2.val = t.val + n.val)) ⦄ := by
  unfold ring.take
  step* <;> simp_all [global_simps, U64.rMax] <;> scalar_tac

theorem index_safe (p n : U64) (hn : 0 < n.val) :
    ring.index p n ⦃ i => i.val < n.val ⦄ := by
  unfold ring.index
  step*
  simp_all
  exact lt_of_le_of_lt Nat.and_le_right (by omega)

inductive Action | push | pop | conflict

def run (n : U64) : List Action → U64 → U64 → Nat → Nat → RustM (U64 × U64 × Nat × Nat)
  | [], h,t,p,d => ok (h,t,p,d)
  | .push :: xs,h,t,p,d => do
    let (next, lost) ← ring.offer h t n
    run n xs next t (p+1) (d+lost.toNat)
  | .conflict :: xs,h,t,p,d => run n xs h t (p+1) (d+1)
  | .pop :: xs,h,t,p,d => do
    let (next, _) ← ring.take h t n
    run n xs h next p d

def valid (n h t : U64) (p d : Nat) :=
  t.val ≤ h.val ∧ h.val - t.val ≤ n.val ∧ p = t.val + (h.val - t.val) + d

theorem conservation (n : U64) (xs : List Action) (h t : U64) (p d : Nat)
    (v : valid n h t p d) :
    run n xs h t p d ⦃ r => valid n r.1 r.2.1 r.2.2.1 r.2.2.2 ⦄ := by
  induction xs generalizing h t p d with
  | nil => exact (spec_ok _).mpr v
  | cons action xs ih =>
    obtain ⟨le,cap,bal⟩ := v
    cases action <;> simp only [run]
    · apply spec_bind (offer_safe h t n le cap)
      rintro ⟨next,lost⟩ post
      apply ih
      simp only [valid] at *
      omega
    · apply spec_bind (take_safe h t n le cap)
      rintro ⟨next,seq⟩ post
      apply ih
      simp only [valid] at *
      omega
    · apply ih
      unfold valid
      omega

end RingProof
