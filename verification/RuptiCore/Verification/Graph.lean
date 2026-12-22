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
