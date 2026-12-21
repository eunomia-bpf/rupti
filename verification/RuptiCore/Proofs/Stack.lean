import RuptiCore.Proofs.Dispatch
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 2000000
namespace StackProof
open correlation

def top (s : Stack) (k : Usize) (v : U64) : Prop :=
  ∃ i : U8, s.heads.val[k.val]? = some i ∧ i.val ≠ 0 ∧ s.ids.val[i.val]? = some v

theorem push (s : Stack) (k : Usize) (id : U64) :
    s.push k id ⦃ r => (r.1.val ≠ 0 → r.2 = s) ∧
      (r.1.val = 0 → 0 < k.val ∧ k.val < 6 ∧ top r.2 k id ∧
        ∀ j, j ≠ k.val → r.2.heads.val[j]? = s.heads.val[j]?) ⦄ := by
  unfold Stack.push
  step*
  split_ifs <;> step* <;> simp_all [global_simps,top,List.getElem?_set] <;> grind

theorem pop (s : Stack) (k : Usize) :
    s.pop k ⦃ r => (r.1.1.val ≠ 0 → r.2 = s) ∧ (r.1.1.val = 0 →
      0 < k.val ∧ k.val < 6 ∧ top s k r.1.2 ∧
      r.2.heads.val[k.val]? = s.links.val[r.2.free.val]? ∧
      ∀ j, j ≠ k.val → r.2.heads.val[j]? = s.heads.val[j]?) ⦄ := by
  unfold Stack.pop
  step*; simp_all [global_simps,top]

theorem invalid (s : Stack) (k : Usize) (v : U64) (h : ¬(0 < k.val ∧ k.val < 6)) :
    s.push k v ⦃ r => r = (1#i32,s) ⦄ := by
  have hv : correlation.valid k = ok false := by
    obtain ⟨b,e,p⟩ := spec_imp_exists (ActivityProof.domain k)
    cases b with
    | false => exact e
    | true => exact False.elim (h (p.mp rfl))
  simp [Stack.push,hv]

theorem fresh (s : Stack) (k : Usize) (v : U64) (h : 0 < k.val ∧ k.val < 6)
    (room : s.used.val < 64) (free : s.free = 0#u8) :
    s.push k v ⦃ r => r.1.val = 0 ∧ r.2.used.val = s.used.val+1 ∧ r.2.free.val = 0 ∧
      r.2.heads.val[k.val]? = some r.2.used ∧
      r.2.links.val[r.2.used.val]? = s.heads.val[k.val]? ∧ r.2.ids.val[r.2.used.val]? = some v ⦄ := by
  unfold Stack.push correlation.allocate
  simp [free,global_simps,room]
  step*; simp_all [global_simps,List.getElem?_set]

/-- A run of consecutive pushes can consume precisely the unused prefix.
The return codes distinguish the accepted prefix from every refused push. -/
def fill (k : Usize) : List U64 → Stack → RustM (List I32 × Stack)
  | [], s => ok ([],s)
  | v::vs, s => do
    let (rc,t) ← s.push k v
    let (rs,u) ← fill k vs t
    ok (rc::rs,u)

theorem capacity (s : Stack) (k : Usize) (xs : List U64) (valid : 0 < k.val ∧ k.val < 6)
    (free : s.free.val = 0) (bound : s.used.val ≤ 64) :
    fill k xs s ⦃ r => r.2.used.val = min 64 (s.used.val + xs.length) ∧ r.2.free.val = 0 ∧
      r.1.map (fun x => x.val) = List.replicate (min (64-s.used.val) xs.length) 0 ++
        List.replicate (xs.length - (64-s.used.val)) 12 ⦄ := by
  induction xs generalizing s with
  | nil => simp [fill, Nat.min_eq_right bound, free]
  | cons v vs ih =>
    have hf : s.free = 0#u8 := by scalar_tac
    simp only [fill]
    by_cases room : s.used.val < 64
    · apply spec_bind (fresh s k v valid room hf)
      rintro ⟨rc,t⟩ ⟨a,b,c,_⟩
      dsimp at a b c
      apply spec_bind (ih t c (by omega))
      rintro ⟨rs,u⟩ ⟨d,e,f⟩
      dsimp at d e f
      simp only [List.length_cons]
      rw [show min (64-s.used.val) (vs.length+1) = min (64-(s.used.val+1)) vs.length + 1 by omega,
        show vs.length+1-(64-s.used.val) = vs.length-(64-(s.used.val+1)) by omega, List.replicate_succ]
      simp [a,b,d,e,f]; omega
    · have full : s.used = 64#u8 := by scalar_tac
      apply spec_bind (ActivityProof.overflow s k v full hf valid)
      rintro ⟨rc,t⟩ ⟨rfl,rfl⟩
      apply spec_bind (ih _ free bound)
      rintro ⟨rs,u⟩ ⟨a,b,c⟩
      dsimp at a b c
      dsimp at full
      simp [a,b,c,full,List.replicate_succ]

theorem reuse (s : Stack) (k : Usize) (v : U64) (h : 0 < k.val ∧ k.val < 6)
    (slot : 0 < s.free.val ∧ s.free.val ≤ s.used.val) (bound : s.used.val ≤ 64) :
    s.push k v ⦃ r => r.1.val = 0 ∧ r.2.used = s.used ∧ r.2.heads.val[k.val]? = some s.free ∧
      r.2.ids.val[s.free.val]? = some v ∧
      ∀ i, i ≠ s.free.val → r.2.ids.val[i]? = s.ids.val[i]? ∧ r.2.links.val[i]? = s.links.val[i]? ⦄ := by
  have nz : s.free ≠ 0#u8 := by scalar_tac
  have le : s.free ≤ s.used := by scalar_tac
  unfold Stack.push correlation.allocate
  simp [nz,le]
  step*; simp_all [global_simps,List.getElem?_set]; grind

end StackProof
