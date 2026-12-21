import RuptiCore.Proofs.Storage
import RuptiCore.Proofs.Activity
import RuptiCore.Proofs.Event
import RuptiCore.Proofs.Protocol
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 800000
namespace DispatchProof

theorem init (n : Usize) :
    event.Pool.new n ⦃ p => p.tick.val = 0 ∧ p.dropped.val = 0 ∧ p.slots = Array.repeat n event.Event.EMPTY ⦄ := by
  unfold event.Pool.new
  step*

theorem empty : correlation.Stack.empty ⦃ s => s.used.val = 0 ∧ s.free.val = 0 ∧
    s.heads = Array.repeat 6#usize 0#u8 ⦄ := by
  unfold correlation.Stack.empty
  step*

theorem peek (s : correlation.Stack) (k : Usize) :
    s.peek k ⦃ r => ∀ id, r = .Some id → 0 < k.val ∧ k.val < 6 ∧
      ∃ i : U8, s.heads.val[k.val]? = some i ∧ s.ids.val[i.val]? = some id ⦄ := by
  unfold correlation.Stack.peek
  step*; simp_all [global_simps]

theorem stage (w : activity.Work) (b : Bool) :
    (do let s ← timeline.Slot.empty; s.stage w b) ⦃ r => r.work = .Some w ∧ r.chained = b ⦄ := by
  simp [timeline.Slot.empty, timeline.Slot.stage]

theorem flush (q : timeline.Fifo) :
    q.scan true ⦃ r => r.1 = q.len ∧ r.2.chain = false ⦄ := by
  simp [timeline.Fifo.scan]

theorem chain (q : timeline.Fifo) (u : U64) (a b : activity.Work)
    (link : q.chain = true) (space : q.len.val < 16383) (live : q.len ≠ 0#usize)
    (kernel : a.kind = 10#u32) (same : b.kind = a.kind)
    (plain : a.graph = 0#u32) (prev : b.graph = 0#u32) (stream : b.stream = a.stream)
    (seq : UScalar.wrapping_add b.id 1#u32 = a.id) :
    q.prepare u a (.Some b) ⦃ r => r.1 = .Some (decide (q.stream = u)) ∧ r.2.chain = false ⦄ := by
  unfold timeline.Fifo.prepare CoreModels.core.num.U32.wrapping_add rust_primitives.arithmetic.wrapping_add_u32
  by_cases h : q.stream = u <;> simp [global_simps, Nat.not_le.mpr space,link,h,live,kernel,same,plain,prev,stream]; split <;> simp_all

theorem route (x o p i : U64) :
    (do let b ← graph.owned p o i x
        let path ← graph.route x o p i true false
        ok (b,path)) ⦃ r => (r.2.val = 1 ↔ r.1) ∧ (r.2.val = 0 ↔ x.val = 0) ⦄ := by
  unfold graph.route graph.owned
  by_cases he : i = x <;> split_ifs <;> simp_all [global_simps]

@[step] theorem find (nodes : Array U64 32#usize) (n : Usize) (k : U64) :
    graph.find nodes n k ⦃ r => ∀ i, r = .Some i → i.val < 32 ∧ i.val < n.val ∧ nodes.val[i.val]? = some k ⦄ := by
  unfold graph.find graph.find_loop
  apply loop.spec_decr_nat (fun i => 32 - i.val) (fun _ => True)
  · intro i _
    unfold graph.find_loop.body
    step*; simp_all [global_simps]
  · trivial

theorem connect (nodes : Array U64 32#usize) (n : Usize) (edges : Array U32 32#usize) (a b : U64) :
    graph.connect nodes n edges a b ⦃ r => ¬r.1 → r.2 = edges ⦄ := by
  unfold graph.connect
  step*

theorem rank (plan : Array U64 96#usize) (k : U64) :
    graph.rank plan k ⦃ r => ∀ i, r = .Some i → i.val < 32 ∧ plan.val[3*i.val+1]? = some k ⦄ := by
  unfold graph.rank graph.rank_loop
  apply loop.spec_decr_nat (fun i => 32 - i.val) (fun _ => True)
  · intro i _
    unfold graph.rank_loop.body
    step*; simp_all [global_simps]
  · trivial

theorem tpc (x : U32) :
    pc.decode_tpc_id x ⦃ r => r.1.val = x.val >>> 5 ∧ r.2.1.val = x.val >>> 1 &&& 15 ∧
      r.2.2.val = x.val &&& 1 ⦄ := by
  unfold pc.decode_tpc_id
  step*

theorem gpfifo (lo hi : U32) :
    report.gpfifo lo hi ⦃ r => r.2.val = hi.val >>> 10 &&& 2097151 ⦄ := by
  unfold report.gpfifo
  step*

theorem global (b : Bool) (i n : U32) (bad : n.val = 0 ∨ n.val > 63) :
    pma.global_write b i n ⦃ r => r = .None ⦄ := by
  unfold pma.global_write
  rcases bad with h|h
  · have hz : n = 0#u32 := by scalar_tac
    simp [hz]
  · split <;> simp [global_simps,h]

theorem sm (b : Bool) (g t s i : U32) :
    pma.sm_write b g t s i ⦃ r => ∀ p, r = .Some p →
      g.val < 63 ∧ t.val < 16 ∧ s.val < 2 ∧ p.1.val ≤ 296 ⦄ := by
  unfold pma.sm_write
  split
  · simp
  split
  · simp
  split
  · simp
  split <;> cases b <;> simp [global_simps] <;> step*

end DispatchProof
