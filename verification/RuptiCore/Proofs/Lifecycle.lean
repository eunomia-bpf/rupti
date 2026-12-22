import RuptiCore.Proofs.Contracts
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 2000000
namespace LifecycleProof

theorem prepare (q : timeline.Fifo) (u : U64) (w : activity.Work) (last : core.option.Option activity.Work) :
    q.prepare u w last ⦃ r =>
      r.2.head = q.head ∧ r.2.tail = q.tail ∧ r.2.len = q.len ∧ r.2.chain = false ∧
      (r.1 = .None ↔ q.len.val ≥ 16383) ∧
      (r.1 = .Some true → q.chain ∧ q.stream = u ∧ q.len.val ≠ 0 ∧
        (w.kind.val = 1 ∨ w.kind.val = 2 ∨ w.kind.val = 3 ∨ w.kind.val = 10) ∧
        ∃ prev, last = .Some prev ∧ prev.stream = w.stream ∧
          (prev.kind.val = 1 ∨ prev.kind.val = 2 ∨ prev.kind.val = 3 ∨ prev.kind.val = 10)) ⦄ := by
  rcases q with ⟨head,tail,len,queue,chain⟩
  cases chain <;> cases last <;> simp only [timeline.Fifo.prepare]
  all_goals repeat' (first
    | (solve | simp_all [global_simps,
        show (1#32#uscalar : U32).val = 1 by rfl,
        show (2#32#uscalar : U32).val = 2 by rfl,
        show (3#32#uscalar : U32).val = 3 by rfl,
        show (10#32#uscalar : U32).val = 10 by rfl,
        show (16383#usize).val = 16383 by rfl])
    | split)
  all_goals grind

theorem owner (s : graph.Replay) (pid : U64) (h : s.owner.val = 0) (p : pid.val ≠ 0) (idle : s.pending.val = 0) (free : s.exec.val = 0) :
    s.claim pid ⦃ r => r.1 ∧ r.2.owner = pid ⦄ := by
  unfold graph.Replay.claim
  step*

theorem release (s : graph.Replay) (ok : Bool) (owner : s.owner.val ≠ 0) :
    (do let t ← s.destroy ok; t.release ok) ⦃ r => (r.owner.val = 0 ↔ ok) ∧
      (¬ok → r = s) ⦄ := by
  cases ok <;> simp [graph.Replay.destroy,graph.Replay.release,owner]
  unfold graph.Replay.discard CoreModels.core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
  by_cases h : s.pending = 0#u64 <;> simp [h]

theorem harvest (s : graph.Replay) (h : s.pending.val ≠ 0) :
    s.complete 0#i32 ⦃ r => r.1.val = 1 ∧ r.2.pending.val = 0 ⦄ := by
  unfold graph.Replay.complete
  step*

theorem start (e : event.Event) (u : U64) (h : e.state = .Free) (a : e.start.val ≠ 0)
    (b : e.end.val ≠ 0) (room : e.generation.val < 72057594037927935) :
    e.acquire u ⦃ r => r.1 ∧ r.2.state = .Recording ∧ r.2.stream = u ⦄ := by
  unfold event.Event.acquire
  simp [h]
  step*

theorem recordOnce (s : event.Event) (h : s.state = .Recording) :
    (do let (b,t) ← s.finish true
        let (c,u) ← t.finish true
        let (d,v) ← u.harvest true false
        let (e,r) ← v.harvest true false
        ok (b,c,d,e,r)) ⦃ r => r.1 ∧ ¬r.2.1 ∧ r.2.2.1 ∧ ¬r.2.2.2.1 ∧ r.2.2.2.2.state = .Free ⦄ := by
  simp [event.Event.finish,event.Event.harvest,h]

theorem reject (head tail n : U64) (full : n.val ≤ head.val - tail.val) :
    ring.offer head tail n ⦃ r => r = (head,true) ⦄ := by
  unfold ring.offer
  step*; simp [U64.rMax]; scalar_tac

theorem empty (p n : U64) : ring.take p p n ⦃ r => r = (p,0#u64) ⦄ := by
  unfold ring.take
  step*

theorem nodes (i n u b : Usize) :
    graph.bracket i n u b ⦃ r => r ≠ .None → n.val ≤ 32 ⦄ := by
  unfold graph.bracket
  step*

theorem failedAck (h : fecs.Header) (n : U32) (nv : U32) (v : fecs.Record)
    (valid : h.get.val < n.val ∧ h.put.val < n.val ∧ h.get ≠ h.put) :
    (do let a ← fecs.acknowledge h n
        let rc ← rm_proto.status (-9)#i64 nv
        let ready ← fecs.publish rc v
        ok (a,rc,ready)) ⦃ r => r.2 = ((-9)#i32,false) ∧
          ∃ i, r.1 = .Some (i,h.dropped,h.var_dropped) ∧ i.val < n.val ⦄ := by
  have e : rm_proto.status (-9)#i64 nv = ok (-9)#i32 := by rfl
  simp [e,fecs.publish,fecs.acknowledge]
  apply spec_bind (DmaProof.next _ _ _)
  intro a ha
  cases a <;> simp_all [global_simps]; scalar_tac

theorem queue (r : ring.Record) (pos n : U64) (size : 2 ≤ n.val)
    (space : pos.val + n.val < 2^64) :
    (do let (head,d) ← ring.offer pos pos n
        let w ← ring.Record.pack r
        let (tail,seq) ← ring.take head pos n
        let out ← ring.Record.unpack w
        let canWrite ← ring.writable seq seq n
        ok (d,head,tail,canWrite,out)) ⦃ x => ¬x.1 ∧ x.2.1 = x.2.2.1 ∧ x.2.2.2 = (true,r) ⦄ := by
  obtain ⟨⟨head,d⟩,h,_⟩ := spec_imp_exists (RingProof.offer_safe pos pos n (by omega) (by omega))
  obtain ⟨⟨tail,seq⟩,t,_⟩ := spec_imp_exists (RingProof.take_safe head pos n (by
    have a := RingProof.offer_safe pos pos n (by omega) (by omega)
    rw [h,spec_ok] at a; exact a.1) (by
    have a := RingProof.offer_safe pos pos n (by omega) (by omega)
    rw [h,spec_ok] at a; exact a.2.1))
  have bal := BoundaryProof.exhaustion pos n size
  simp [h,t] at bal
  obtain ⟨w,hw,_⟩ := spec_imp_exists (show ring.Record.pack r ⦃ _ => True ⦄ by simp [ring.Record.pack])
  have unpack := BoundaryProof.words r
  simp [hw] at unpack
  obtain ⟨out,ho,rfl⟩ := spec_imp_exists unpack
  simp [h,t,hw,ho,ring.writable,bal.2.1]
  grind

open event
variable {N : Usize}

theorem firstSlot (slots : Array Event N) (u : U64) (e : Event)
    (head : slots.val[0]? = some e) (h : e.state = .Free) (a : e.start.val ≠ 0)
    (b : e.end.val ≠ 0) (room : e.generation.val < 72057594037927935) :
    Pool.reserve_loop slots u 0#usize ⦃ r => r.2 = 0#usize ∧
      ∃ v, r.1.val[0]? = some v ∧ v.state = .Recording ⦄ := by
  have hn : 0 < N.val := by
    have l := List.getElem?_eq_some_iff.mp head
    simpa using l.choose
  obtain ⟨⟨ok1,v⟩,ac,yes,rec1,_⟩ := spec_imp_exists (start e u h a b room)
  dsimp at yes rec1
  subst ok1
  unfold Pool.reserve_loop
  apply loop.spec_decr_nat (fun _ => 0) (fun x => x = (slots,0#usize))
  · rintro _ rfl
    unfold Pool.reserve_loop.body
    have idx : slots.index_mut_usize 0#usize ⦃ r => r = (e,slots.set 0#usize) ⦄ := by
      unfold Array.index_mut_usize
      step*; simp_all
    obtain ⟨_,he,rfl⟩ := spec_imp_exists idx
    simp [global_simps,hn,he,ac,rec1]
  · rfl

theorem reserve (s : Pool N) (u : U64) (e : Event)
    (head : s.slots.val[0]? = some e) (h : e.state = .Free) (a : e.start.val ≠ 0)
    (b : e.end.val ≠ 0) (room : e.generation.val < 72057594037927935) :
    s.reserve u 1#u64 true ⦃ r => r.1 = .Some 0#usize ∧
      ∃ v, r.2.slots.val[0]? = some v ∧ v.state = .Recording ⦄ := by
  have hn : 0 < N.val := by simpa using (List.getElem?_eq_some_iff.mp head).choose
  obtain ⟨⟨t,i⟩,he,hi,hv⟩ := spec_imp_exists (firstSlot _ u _ head h a b room)
  dsimp at hi hv
  subst i
  unfold Pool.reserve CoreModels.core.num.U64.wrapping_add rust_primitives.arithmetic.wrapping_add_u64
  simp [he,global_simps,hn]
  step*; simp_all [global_simps]

theorem cycle (s : Pool N) (i : Usize) (e : Event)
    (head : s.slots.val[i.val]? = some e) (h : e.state = .Recording) :
    (do let (a,t) ← s.recorded i true
        let (b,u) ← t.recorded i true
        let (c,v) ← u.query i true false
        let (d,_) ← v.query i true false
        ok (a,b,c,d)) ⦃ r => r = (true,false,true,false) ⦄ := by
  have hn : i.val < N.val := by simpa using (List.getElem?_eq_some_iff.mp head).choose
  unfold Pool.recorded Pool.query
  simp only [show i < N by scalar_tac,ite_true]
  have idx (slots : Array Event N) :
      slots.index_mut_usize i = ok (slots.val[i.val]'(by simpa using hn),slots.set i) := by
    have hs : slots.index_mut_usize i ⦃ r => r = (slots.val[i.val]'(by simpa using hn),slots.set i) ⦄ := by
      unfold Array.index_mut_usize
      step*
    obtain ⟨_,he,rfl⟩ := spec_imp_exists hs
    exact he
  obtain ⟨_,he⟩ := List.getElem?_eq_some_iff.mp head
  simp [idx,Event.finish,Event.harvest,he,h,global_simps]
end LifecycleProof
