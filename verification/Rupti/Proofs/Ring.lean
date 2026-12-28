import Rupti.Extraction

open Aeneas Aeneas.Std RustM WP rupti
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

theorem decode_sequence_spec (raw : U64) :
    ring.decode_sequence raw ⦃ stamp =>
      stamp = if raw = 0#u64 then CoreModels.core.num.U64.MAX else raw ⦄ := by
  unfold ring.decode_sequence
  split <;> simp_all

/-- Neither a publication nor a recycling operation can store the BSS sentinel. -/
theorem claim_stamp_positive (push : Bool) (h t n seq : U64) :
    ring.claim push h t n seq ⦃ r => ∀ next stamp, r = .Some (next, stamp) → 0 < stamp.val ⦄ := by
  cases push <;> simp only [ring.claim, Bool.false_eq_true, ite_false, ite_true]
  · have ht : ring.take h t n ⦃ r => r.1 = t ∨ 0 < r.2.val ⦄ := by
      unfold ring.take
      step* <;> simp_all [global_simps, U64.rMax] <;> scalar_tac
    apply spec_bind ht
    rintro ⟨next, free⟩ hs
    dsimp only at hs
    rcases hs with rfl | hp
    · simp
    · by_cases eq : next.val = t.val <;> by_cases hit : seq = next <;> simp [eq, hit, hp]
  · have ho : ring.offer h t n ⦃ r => r.2 = true ∨ 0 < r.1.val ⦄ := by
      unfold ring.offer
      step* <;> simp_all [global_simps, U64.rMax] <;> scalar_tac
    apply spec_bind ho
    rintro ⟨next, lost⟩ hs
    dsimp only at hs
    cases lost
    · have hp : 0 < next.val := hs.resolve_left Bool.false_ne_true
      simp only [ring.writable]
      split_ifs <;> simp [hp]; split <;> simp [hp]
    · simp

end RingProof
