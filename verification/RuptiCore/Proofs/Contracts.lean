import RuptiCore.Proofs.Boundary
import RuptiCore.Proofs.Dispatch
import RuptiCore.Proofs.Sampling

open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 2000000
namespace ContractProof

theorem clock (c : clock.Clock) (t : U64) :
    c.convert t ⦃ r => c.last.val ≤ r.2.last.val ∧
      (r.1 = .None ↔ c.dg.val = 0 ∨ t.val < c.gpu.val ∨ ClockProof.affine c t ≥ 2^64) ∧
      ∀ v, r.1 = .Some v → v = r.2.last ∧ v.val = max c.last.val (ClockProof.affine c t) ⦄ := by
  unfold rupti_core.clock.Clock.convert
  step* <;> simp_all [global_simps,U64.rMax] <;> scalar_tac

theorem cursor (c : activity.Cursor) (k p : U32) :
    (do let n ← activity.size k p
        let (rc,t) ← c.consume k p
        ok (n,rc,t)) ⦃ r =>
          (r.2.1.val = 0 → ¬c.skip ∧ c.pos.val + r.1.val ≤ c.len.val) ∧
          (r.2.1.val < 0 → c.skip ∧ ¬r.2.2.skip ∧ c.pos.val < r.2.2.pos.val ∧ r.2.2.pos.val ≤ c.len.val) ⦄ := by
  obtain ⟨n,hn,_⟩ := spec_imp_exists (ActivityProof.sizes k p)
  simp [activity.Cursor.consume,activity.cursor,hn]
  apply spec_bind (ActivityProof.fits _ _ _)
  intro e he
  cases hs : c.skip <;> split <;> simp_all [global_simps] <;> scalar_tac

theorem headers (p l n : Usize) :
    (do let e ← activity.advance p l n
        let b ← activity.readable p l
        let w ← activity.append p l 0#usize 1#usize n
        let full ← activity.append p l 1#usize 1#usize n
        ok (e,b,w,full)) ⦃ r => r.1 = r.2.2.1 ∧ r.2.2.2.val = 0 ∧
          (r.1.val ≠ 0 → r.2.1) ⦄ := by
  have ha : activity.advance p l n ⦃ e => e.val ≠ 0 → p.val % 8 = 0 ∧ p.val+4 ≤ l.val ⦄ := by
    unfold activity.advance
    step*
  obtain ⟨e,he,prop⟩ := spec_imp_exists ha
  have hb : activity.readable p l ⦃ b => e.val ≠ 0 → b ⦄ := by
    unfold activity.readable
    step*
  obtain ⟨b,hb,h⟩ := spec_imp_exists hb
  simp [activity.append,he,hb,global_simps]; exact h

theorem ready (s : Slice U32) (d : U32) :
    graph.ready s d ⦃ r => ∀ i, r = .Some i →
      ∃ h : i.val < s.val.length, i.val < 32 ∧ (s.val[i.val]'h &&& (~~~d)) = 0#u32 ⦄ := by
  have scan : graph.ready_loop s d 0#usize ⦃ i =>
      ∀ h : i.val < s.val.length, i.val < 32 → (s.val[i.val]'h &&& (~~~d)) = 0#u32 ⦄ := by
    unfold graph.ready_loop
    apply loop.spec_decr_nat (fun i => s.val.length - i.val) (fun _ => True)
    · intro i _
      unfold graph.ready_loop.body CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
      step*
    · trivial
  unfold graph.ready CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  apply spec_bind scan
  intro i hi
  step*

theorem report_iff (w : Slice (Array U64 2#usize)) (g p e : U32) (c : U64) :
    report.consume w g p e c ⦃ r => (r = .None ↔ ¬ DmaProof.accepts w g p e) ∧
      (r ≠ .None ↔ DmaProof.accepts w g p e) ⦄ := by
  apply spec_mono (DmaProof.consume_exact w g p e c)
  intro r h
  exact ⟨h.1,h.2.1⟩

theorem report (w : Slice (Array U64 2#usize)) (g p e : U32) (c : U64) :
    report.consume w g p e c ⦃ r => ∀ i id t, r = .Some (i,id,t) →
      i ≠ g ∧ id = c ∧ i.val < w.val.length ∧ ∃ v, w.val[g.val]? = some v ∧
        (v.val[0]'(by simp)).val % 2^32 = e.val ∧ v.val[1]? = some t ⦄ := by
  unfold rupti_core.report.consume CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  step*
  simp_all [global_simps]
  grind [DmaProof.distance]

theorem push (w : Array U32 5#usize) :
    rupti_core.report.pushbuffer w ⦃ r => ∀ a p, r = .Some (a,p) → a.val < 2^40 ∧ a.val % 4 = 0 ⦄ := by
  unfold rupti_core.report.pushbuffer rupti_core.report.release16
  step*
  simp_all
  constructor
  · apply lt_of_le_of_lt Nat.or_le_add
    have h : (w.val[1]'(by simp)).val &&& 255 ≤ 255 := Nat.and_le_right
    have k : (w.val[2]'(by simp)).val &&& 4294967292 ≤ 4294967292 := Nat.and_le_right
    simp only [Nat.shiftLeft_eq]
    scalar_tac
  · rw [show (4:Nat) = 2^2 by rfl,Nat.or_mod_two_pow,Nat.and_mod_two_pow]
    simp [Nat.shiftLeft_eq]
    rw [Nat.mod_mod_of_dvd _ (show 4 ∣ U64.size by rw [show U64.size = 18446744073709551616 by scalar_tac]; decide)]
    omega

theorem release (w : Array U32 32#usize) (b : Bool) (i : U8) :
    rupti_core.report.qmd w b i ⦃ r => ∀ a p, r = .Some (a,p) → i.val < 2 ∧ a.val < 2^57 ⦄ := by
  unfold rupti_core.report.qmd
  step*
  split <;> step* <;> simp_all
  all_goals
    apply lt_of_le_of_lt Nat.or_le_add
    simp only [Nat.shiftLeft_eq]
    apply lt_of_le_of_lt (Nat.add_le_add (Nat.mod_le ..) (Nat.le_refl _))
    apply lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ Nat.and_le_right) (Nat.le_refl _))
    scalar_tac
end ContractProof

namespace ContractProof
abbrev Counters := Array U32 4#usize

def difference (old next out : Counters) (limit : Nat) : Prop :=
  ∀ j, j < limit → ∀ a b : U32, old.val[j]? = some a → next.val[j]? = some b →
    out.val[j]? = some (U32.wrapping_sub b a)

theorem counters (w : Slice U32) (p o z : Counters) :
    pma.deltas_loop w p o 0#usize z z true ⦃ r => r.2.2 → difference p r.1 r.2.1 4 ⦄ := by
  unfold pma.deltas_loop
  apply loop.spec_decr_nat (fun r => 4 - r.1.val)
    (fun r => r.1.val ≤ 4 ∧ (r.2.2.2 → difference p r.2.1 r.2.2.1 r.1.val))
  · rintro ⟨i,n,v,b⟩ h
    unfold pma.deltas_loop.body CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
      CoreModels.core.num.U32.wrapping_sub rust_primitives.arithmetic.wrapping_sub_u32
    step*
    split <;> step*
    split <;> step*
    simp_all [difference,List.getElem?_set]; grind
  · simp [difference]

theorem deltas (w : Slice U32) (p o : Counters) :
    pma.deltas w p o ⦃ r => (r.1 = .None → r.2 = p) ∧
      ∀ v, r.1 = .Some v → difference p r.2 v 4 ⦄ := by
  unfold pma.deltas
  apply spec_bind (StorageProof.triple (core.array.U32.repeat_spec _ _))
  intro z _
  apply spec_bind (counters _ _ _ _)
  rintro ⟨n,d,b⟩ h
  cases b <;> simp_all
end ContractProof
