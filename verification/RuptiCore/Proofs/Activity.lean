import RuptiCore.Extraction

open Aeneas Aeneas.Std RustM WP rupti_core
set_option maxHeartbeats 2000000
namespace ActivityProof

def invariant (q : timeline.Fifo) : Prop :=
  q.head.val < 16384 ∧ q.tail.val < 16384 ∧ q.len.val < 16384 ∧
    (q.tail.val = q.head.val + q.len.val ∨ q.tail.val + 16384 = q.head.val + q.len.val)

theorem initial : timeline.Fifo.empty ⦃ q => invariant q ⦄ := by
  simp [timeline.Fifo.empty, invariant]

@[step] theorem next_slot (i : Usize) : timeline.next i ⦃ j => j.val = if i.val ≥ 16383 then 0 else i.val + 1 ⦄ := by
  unfold timeline.next
  step*

theorem enqueue (q : timeline.Fifo) (h : invariant q) :
    q.finish ⦃ r => invariant r ∧ r.head = q.head ∧
      r.len.val = min 16383 (q.len.val + 1) ⦄ := by
  unfold invariant at *
  unfold timeline.Fifo.finish
  step*; split_ifs at * <;> scalar_tac

theorem recycle (q : timeline.Fifo) (h : invariant q) (room : q.len.val < 16383) :
    timeline.previous q.head ⦃ i => i.val < 16384 ∧ i ≠ q.tail ⦄ := by
  unfold invariant at h
  unfold timeline.previous
  step* <;> scalar_tac

theorem retire (q : timeline.Fifo) (h : invariant q) (i : Usize) :
    q.retire i ⦃ r => invariant r ∧ r.tail = q.tail ∧
      (r = q ∨ r.len.val + 1 = q.len.val) ⦄ := by
  unfold invariant at *
  unfold timeline.Fifo.retire
  step*; split_ifs at * <;> scalar_tac

theorem progress (busy flush release : Bool) (n : Usize) (h : 0 < n.val) :
    timeline.poll busy flush release n ⦃ r => r.val < n.val ∧
      (busy → ¬flush → ¬release → r.val = 0) ⦄ := by
  unfold timeline.poll
  cases busy <;> cases flush <;> cases release <;> simp <;> step*

theorem borrowed (a b : U64) : timeline.start true a b ⦃ r => r = b ⦄ := by
  simp [timeline.start]

@[step] theorem fits (pos len n : Usize) :
    activity.advance pos len n ⦃ r => r.val = 0 ∨
      (r.val = pos.val + n.val ∧ pos.val < r.val ∧ r.val ≤ len.val ∧ r.val % 8 = 0) ⦄ := by
  unfold activity.advance
  step*; scalar_tac

@[step] theorem header (pos len : Usize) :
    activity.readable pos len ⦃ b => b → pos.val % 8 = 0 ∧ pos.val + 4 ≤ len.val ⦄ := by
  unfold activity.readable
  step*

@[step] theorem append (pos len count cap n : Usize) :
    activity.append pos len count cap n ⦃ r => r.val = 0 ∨
      (r.val = pos.val + n.val ∧ r.val ≤ len.val ∧ r.val % 8 = 0 ∧
       (cap.val = 0 ∨ count.val < cap.val)) ⦄ := by
  unfold activity.append
  step*

@[step] theorem sizes (k p : U32) :
    activity.size k p ⦃ n => n.val ≤ 224 ∧ n.val % 8 = 0 ⦄ := by
  unfold activity.size
  split <;> step*

@[step] theorem cursor (pos len : Usize) (k p : U32) :
    activity.cursor pos len k p ⦃ r => r.val = 0 ∨
      (pos.val < r.val ∧ r.val ≤ len.val ∧ r.val % 8 = 0) ⦄ := by
  unfold activity.cursor
  step*

theorem dispatch (n : Usize) :
    graph.per_node n ⦃ b => b = true ↔ 0 < n.val ∧ n.val ≤ 32 ⦄ := by
  unfold graph.per_node
  step*

theorem claim (s : graph.Replay) (pid : U64) :
    s.claim pid ⦃ r => (r.1 → s.owner.val = 0 ∧ r.2.owner = pid ∧ pid.val ≠ 0) ∧
      (¬r.1 → r.2 = s) ⦄ := by
  unfold graph.Replay.claim
  step*

theorem destroy (s : graph.Replay) (ok : Bool) :
    s.destroy ok ⦃ r => (ok → r.exec.val = 0 ∧ r.pending.val = 0) ∧
      (¬ok → r = s) ∧ r.owner = s.owner ⦄ := by
  unfold graph.Replay.destroy graph.Replay.discard CoreModels.core.num.U64.saturating_add
    CoreModels.rust_primitives.arithmetic.saturating_add_u64
  cases ok <;> split_ifs <;> simp_all [global_simps]

theorem release (s : graph.Replay) (ok : Bool) (live : s.exec.val ≠ 0) :
    s.release ok ⦃ r => r = s ⦄ := by
  unfold graph.Replay.release
  cases ok <;> step*

theorem capacity (f u : U8) (bound : u.val ≤ 64) :
    correlation.allocate f u ⦃ r => r.1.val ≤ r.2.val ∧ r.2.val ≤ 64 ⦄ := by
  unfold correlation.allocate
  step*

theorem overflow (s : correlation.Stack) (k : Usize) (id : U64)
    (full : s.used = 64#u8) (none : s.free = 0#u8) (valid : 0 < k.val ∧ k.val < 6) :
    s.push k id ⦃ r => r.1 = 12#i32 ∧ r.2 = s ⦄ := by
  unfold correlation.Stack.push correlation.valid correlation.allocate
  simp [full, none, valid, global_simps]

@[step] theorem domain (k : Usize) :
    correlation.valid k ⦃ b => b = true ↔ 0 < k.val ∧ k.val < 6 ⦄ := by
  unfold correlation.valid
  step*

@[step] theorem alloc (a b : U8) : correlation.allocate a b ⦃ _ => True ⦄ := by
  unfold correlation.allocate
  step*

theorem lifo (s : correlation.Stack) (k : Usize) (id : U64) (valid : 0 < k.val ∧ k.val < 6) :
    (do let (rc,t) ← s.push k id
        let (out,_) ← t.pop k
        ok (rc,out)) ⦃ r => r.1.val = 0 → r.2.1.val = 0 ∧ r.2.2 = id ⦄ := by
  have hv : correlation.valid k = ok true := by simp [correlation.valid,global_simps,valid]
  unfold correlation.Stack.push correlation.Stack.pop
  simp [hv]
  apply spec_bind (alloc s.free s.used)
  rintro ⟨i,u⟩ _
  by_cases hf : i = s.free <;> simp [hf] <;> split_ifs <;> step* <;> simp_all [global_simps]
  all_goals split_ifs <;> step*
  all_goals simp_all [global_simps]

theorem empty (s : correlation.Stack) (k : Usize) (valid : 0 < k.val ∧ k.val < 6)
    (h : s.heads.val[k.val]? = some 0#u8) :
    s.pop k ⦃ r => r.1.1.val = 18 ∧ r.2 = s ⦄ := by
  unfold correlation.Stack.pop
  step*; simp_all [global_simps]

theorem profiles (k p : U32) :
    activity.size k p ⦃ n => n.val =
      if k.val = 1 then (if p.val = 12 then 88 else 96)
      else if k.val = 2 then 88
      else if k.val = 3 ∨ k.val = 10 then (if p.val = 12 then 208 else if p.val = 13 then 216 else 224)
      else if k.val = 4 ∨ k.val = 5 then 40
      else if k.val = 12 ∨ k.val = 17 ∨ k.val = 36 then 56
      else if k.val = 22 then (if p.val = 12 then 96 else 112)
      else if k.val = 37 then 24
      else if k.val = 45 then 80
      else if k.val = 49 then 128
      else if k.val = 38 then (if p.val = 12 then 40 else 56)
      else if k.val = 39 then 24 else 0 ⦄ := by
  unfold activity.size
  have v1 : (1#32#uscalar : U32).val = 1 := by rfl
  have v2 : (2#32#uscalar : U32).val = 2 := by rfl
  have v3 : (3#32#uscalar : U32).val = 3 := by rfl
  have v4 : (4#32#uscalar : U32).val = 4 := by rfl
  have v5 : (5#32#uscalar : U32).val = 5 := by rfl
  have v10 : (10#32#uscalar : U32).val = 10 := by rfl
  have v12 : (12#32#uscalar : U32).val = 12 := by rfl
  have v17 : (17#32#uscalar : U32).val = 17 := by rfl
  have v22 : (22#32#uscalar : U32).val = 22 := by rfl
  have v37 : (37#32#uscalar : U32).val = 37 := by rfl
  have v45 : (45#32#uscalar : U32).val = 45 := by rfl
  have v49 : (49#32#uscalar : U32).val = 49 := by rfl
  have v36 : (36#32#uscalar : U32).val = 36 := by rfl
  have v38 : (38#32#uscalar : U32).val = 38 := by rfl
  have v39 : (39#32#uscalar : U32).val = 39 := by rfl
  split <;> step* <;> simp_all [global_simps]

theorem capture_balanced (d : U32) (room : d.val < 4294967295) :
    (do let n ← activity.capture d 0#i32 true
        activity.capture n 0#i32 false) ⦃ r => r.val = d.val ⦄ := by
  unfold activity.capture
  simp [global_simps, U32.rMax, room]
  step*

theorem preserve_boundary (s : timeline.Slot) :
    s.clear false ⦃ r => r.«end» = s.«end» ∧ r.work = .None ⦄ := by
  simp [timeline.Slot.clear]

theorem busy (s : graph.Replay) :
    s.complete 600#i32 ⦃ r => r.2 = s ⦄ := by
  by_cases h : s.pending = 0#u64 <;> simp [graph.Replay.complete,h,global_simps]

theorem armed (s : graph.Replay) :
    s.launch true ⦃ t => t.pending.val = 1 ∧ t.owner = s.owner ∧ t.exec = s.exec ⦄ := by
  simp [graph.Replay.launch]

theorem once (s : graph.Replay) :
    (do let (_,t) ← s.complete 0#i32
        t.complete 0#i32) ⦃ r => r.1.val = 0 ∧ r.2.pending.val = 0 ⦄ := by
  by_cases h : s.pending = 0#u64 <;> simp [graph.Replay.complete,h,global_simps]

theorem reserve (s : activity.Buffer) (n : Usize) :
    s.reserve n ⦃ r => (¬r.1 → r.2 = s) ∧
      (r.1 → r.2.used.val = s.used.val + n.val ∧ r.2.used.val ≤ s.capacity.val ∧
        r.2.used.val % 8 = 0 ∧ r.2.count.val = s.count.val + 1) ⦄ := by
  unfold activity.Buffer.reserve
  step*; simp_all [global_simps]; scalar_tac

theorem whole (x o p : U64) (live : x.val ≠ 0) :
    graph.route x o p 0#u64 true false ⦃ r => r.val = 2 ⦄ := by
  unfold graph.route graph.owned
  simp [global_simps,live]

theorem spliced (x p : U64) (live : x.val ≠ 0) (owner : p.val ≠ 0) :
    graph.route x p p x true false ⦃ r => r.val = 1 ⦄ := by
  simp [graph.route, graph.owned, global_simps, live, owner]

theorem captured (x o p i : U64) :
    graph.route x o p i true true ⦃ r => r.val = 0 ⦄ := by
  simp [graph.route]

theorem conservation (s : graph.Replay) (one : s.pending.val ≤ 1)
    (room : s.lost.val < 18446744073709551615) :
    s.destroy true ⦃ t => t.lost.val = s.lost.val + s.pending.val ∧ t.pending.val = 0 ⦄ := by
  unfold graph.Replay.destroy graph.Replay.discard CoreModels.core.num.U64.saturating_add
    CoreModels.rust_primitives.arithmetic.saturating_add_u64
  simp only [ite_true]
  split <;> simp_all [global_simps]
  simp only [UScalar.saturating_add, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
  change (BitVec.ofNat 64 (min 18446744073709551615 (s.lost.val+1))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  scalar_tac

theorem reset (s : correlation.Stack) :
    s.reset ⦃ t => t.free.val = 0 ∧ t.used.val = 0 ∧
      ∀ k : Nat, 0 < k → k < 6 → t.heads.val[k]? = some 0#u8 ⦄ := by
  unfold correlation.Stack.reset
  step*
  simp only [show (0#u8).val = 0 from rfl, true_and]
  intro k lo hi
  have opts : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases opts with rfl | rfl | rfl | rfl | rfl <;> simp_all [global_simps]

theorem checked_cursor (c : activity.Cursor) :
    c.check ⦃ rc => rc.val = 0 → c.pos.val % 8 = 0 ∧ c.pos.val + 4 ≤ c.len.val ⦄ := by
  unfold activity.Cursor.check
  step*

theorem cursor_progress (c : activity.Cursor) (k p : U32) :
    c.consume k p ⦃ r => r.1.val < 0 →
      c.skip ∧ ¬r.2.skip ∧ c.pos.val < r.2.pos.val ∧ r.2.pos.val ≤ c.len.val ⦄ := by
  unfold activity.Cursor.consume
  step*; scalar_tac

end ActivityProof
