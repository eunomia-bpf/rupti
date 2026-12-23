import RuptiCore.Extraction
open Aeneas Aeneas.Std RustM WP rupti_core
namespace GraphBoundary

theorem share (i o : Usize) (e : U64) :
    graph.boundary i o e ⦃ r => r = if i.val = 1 ∧ o.val = 1 then e else 0#u64 ⦄ := by
  unfold graph.boundary
  step*

theorem release (s e : U64) :
    graph.owned_start s e ⦃ r => (s = e → r.val = 0) ∧ (s ≠ e → r = s) ⦄ := by
  unfold graph.owned_start
  step*

theorem noDoubleDestroy (e : U64) :
    (do let start ← graph.boundary 1#usize 1#usize e
        graph.owned_start start e) = ok 0#u64 := by
  simp [graph.boundary, graph.owned_start]

theorem completion (sinks : Usize) (e : U64) :
    graph.terminal sinks e ⦃ r => r = if sinks.val = 1 then e else 0#u64 ⦄ := by
  unfold graph.terminal
  step*

theorem graphs (n : Usize) :
    graph.capacity n ⦃ r => 0 < r.val ∧ r.val ≤ 256 ∧
      (0 < n.val → n.val ≤ 256 → r = n) ⦄ := by
  unfold graph.capacity
  step*

theorem lanes (n : Usize) :
    timeline.lane_limit n ⦃ r => 0 < r.val ∧ r.val ≤ 64 ∧
      (0 < n.val → n.val ≤ 64 → r = n) ⦄ := by
  unfold timeline.lane_limit
  step*

theorem architecture (a : U32) :
    pma.register_family a ⦃ r =>
      (r = .Some false ↔ a.val = 368 ∨ a.val = 384 ∨ a.val = 400) ∧
      (r = .Some true ↔ a.val = 416 ∨ a.val = 432) ⦄ := by
  unfold pma.register_family
  split <;> simp_all [global_simps,
    show (368#32#uscalar : U32).val = 368 by rfl,
    show (384#32#uscalar : U32).val = 384 by rfl,
    show (400#32#uscalar : U32).val = 400 by rfl,
    show (416#32#uscalar : U32).val = 416 by rfl,
    show (432#32#uscalar : U32).val = 432 by rfl]
end GraphBoundary

namespace Shadow
set_option maxHeartbeats 3000000

theorem bounds (i o : Usize) (p n : U64) :
    graph.shadow i o p n ⦃ r => ∀ a b m block, r = .Some (a,b,m,block) →
      a.val < b.val ∧ a.val < m.val ∧ b.val < m.val ∧ n.val < m.val ∧ m.val ≤ 64 ∧
      (i.val = 1 → o.val = 1 → p.val ≠ 0 → a = p ∧ block = false) ⦄ := by
  unfold graph.shadow
  step*
  simp_all [global_simps]
  scalar_tac

def chain : Nat → U64 → U64 → Nat → RustM (U64 × Nat)
  | 0, _, n, k => ok (n,k)
  | count+1, p, n, k => do
    let result ← graph.shadow (if p = 0#u64 then 0#usize else 1#usize)
      1#usize p n
    match result with
    | .None => ok (0#u64,k)
    | .Some (_,b,m,block) => chain count b m (if block then k+1 else k)

@[step] theorem linear (p n : U64) (hp : p.val < n.val) (hn : n.val < 64) :
    graph.shadow (if p = 0#u64 then 0#usize else 1#usize) 1#usize p n
    ⦃ r => ∃ m, r = .Some (p,n,m,false) ∧ m.val = n.val + 1 ⦄ := by
  unfold graph.shadow
  split_ifs <;> step*
  simp_all [global_simps]

theorem countChain (len : Nat) (p n : U64) (hp : p.val < n.val)
    (hn : n.val + len ≤ 64) :
    chain len p n 0 ⦃ r => r.1.val = n.val + len ∧ r.2 = 0 ⦄ := by
  induction len generalizing p n with
  | zero => simp [chain]
  | succ len ih =>
    rw [chain]
    apply spec_bind (linear p n hp (by omega))
    rintro _ ⟨m,rfl,hm⟩
    simp only [Bool.false_eq_true,ite_false]
    have h := ih n m (by omega) (by omega)
    rw [show n.val + (len + 1) = m.val + len by omega]
    exact h

theorem eight : chain 8 0#u64 1#u64 0 ⦃ r => r.1.val = 9 ∧ r.2 = 0 ⦄ := by
  exact countChain 8 0#u64 1#u64 (by decide) (by decide)

def valid (q : graph.StampRing) : Prop :=
  q.head.val < 64 ∧ q.pending.val ≤ 64 ∧
    q.drained.val + q.pending.val + q.lost.val = q.submitted.val

theorem empty : valid ⟨0#u64,0#u64,0#u64,0#u64,0#u64⟩ := by unfold valid; decide

theorem conservation (q : graph.StampRing) (submit : Bool) (h : valid q) :
    graph.transition q submit ⦃ r => valid r ⦄ := by
  have sat (x y : U64) : (UScalar.saturating_add x y).val = min (2^64-1) (x.val+y.val) := by
    simp only [UScalar.saturating_add, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
    change (BitVec.ofNat 64 (min 18446744073709551615 (x.val+y.val))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  unfold valid at *
  unfold graph.transition CoreModels.core.num.U64.saturating_add
    CoreModels.rust_primitives.arithmetic.saturating_add_u64
  step*
  simp_all [global_simps,U64.rMax]
  scalar_tac

@[step] theorem offsetSafe (raw : U64) (offset : I64) :
    graph.host_stamp raw offset ⦃ t => t.val ≤ U64.max ⦄ := by
  unfold graph.host_stamp CoreModels.core.num.I64.unsigned_abs
    CoreModels.core.num.U64.saturating_add CoreModels.core.num.U64.saturating_sub
    CoreModels.rust_primitives.arithmetic.saturating_add_u64
    CoreModels.rust_primitives.arithmetic.saturating_sub_u64
  step*
  scalar_tac

theorem monotone (raw : Array U64 64#usize) (a b : Usize) (offset : I64) :
    graph.decode_slot raw a b offset ⦃ r => ∀ x y, r = .Some (x,y) → x.val ≤ y.val ⦄ := by
  unfold graph.decode_slot
  step*
end Shadow

namespace GraphScale
set_option maxHeartbeats 3000000

theorem eligible (n budget : Usize) :
    graph.scale.per_node n budget ⦃ b => b = true ↔
      0 < n.val ∧ n.val ≤ budget.val ∧ n.val ≤ 4096 ⦄ := by
  unfold graph.scale.per_node graph.MAX_GRAPH_NODES
  step*

theorem bracket (i n u b : Usize) :
    graph.scale.bracket i n u b ⦃ r =>
      (r ≠ .None ↔ i.val < n.val ∧ n.val ≤ 4096 ∧ u.val < b.val ∧ u.val < n.val) ∧
      ∀ x y z, r = .Some (x,y,z) → x.val = 3*i.val ∧ y.val = x.val+1 ∧
        z.val = x.val+2 ∧ z.val < 3*n.val ∧ z.val < 12288 ⦄ := by
  unfold graph.scale.bracket graph.MAX_GRAPH_NODES
  step*; simp_all [global_simps]; scalar_tac

theorem disjoint (i j n u v b : Usize) (lt : i < j) :
    (do let a ← graph.scale.bracket i n u b
        let c ← graph.scale.bracket j n v b
        ok (a,c)) ⦃ r => ∀ x y z p q t,
          r = (.Some (x,y,z), .Some (p,q,t)) → z < p ⦄ := by
  apply spec_bind (bracket i n u b)
  intro a ha
  apply spec_bind (bracket j n v b)
  intro c hc
  simp only [spec_ok]
  rintro x y z p q t h
  cases h
  obtain ⟨_,_,_,_⟩ := ha.2 x y z rfl
  obtain ⟨_,_,_,_⟩ := hc.2 p q t rfl
  scalar_tac

theorem forward (i j n : Usize) (l r : Bool) :
    graph.bridge i j n l r ⦃ v => ∀ a b, v = .Some (a,b) →
      i.val < j.val ∧ j.val < n.val ∧ 3*i.val+1 ≤ a.val ∧ a.val < b.val ∧
      b.val ≤ 3*j.val+1 ∧ 3*j.val+1 < 3*n.val ∧ n.val ≤ 4096 ⦄ := by
  unfold graph.bridge
  cases l <;> cases r <;> step* <;> simp_all [global_simps] <;> scalar_tac

theorem ready (s : Slice U32) :
    graph.ready_words s ⦃ r => ∀ i, r = .Some i →
      ∃ h : i.val < s.val.length, s.val.length ≤ 4096 ∧ s.val[i.val]'h = 0#u32 ⦄ := by
  have scan : graph.ready_words_loop s 0#usize ⦃ i =>
      ∀ h : i.val < s.val.length, s.val[i.val]'h = 0#u32 ⦄ := by
    unfold graph.ready_words_loop
    apply loop.spec_decr_nat (fun i => s.val.length - i.val) (fun _ => True)
    · intro i _
      unfold graph.ready_words_loop.body CoreModels.core.slice.Slice.len
        CoreModels.rust_primitives.slice.slice_length
      step*
    · trivial
  unfold graph.ready_words graph.MAX_GRAPH_NODES CoreModels.core.slice.Slice.len
    CoreModels.rust_primitives.slice.slice_length
  simp only [bind_ok]
  split
  · simp
  · apply spec_bind scan
    intro i hi
    step*

end GraphScale
