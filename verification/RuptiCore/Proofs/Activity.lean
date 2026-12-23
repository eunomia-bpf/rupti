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

namespace ActivityProof

theorem fresh (last : U32) (live : Nat) :
    activity.next_handle last ⦃ n =>
      (n.val = 0 ↔ last.val ≥ 4294967294) ∧
      (n.val ≠ 0 → n.val = last.val + 1 ∧ n.val < 4294967295 ∧
        (live ≤ last.val → live ≠ n.val)) ⦄ := by
  unfold activity.next_handle
  step*; scalar_tac

theorem lookup (key stored : U64) (id : U32) :
    activity.lookup_handle key stored id ⦃ n =>
      n = (if key ≠ 0#u64 ∧ key = stored then id else 0#u32) ⦄ := by
  unfold activity.lookup_handle
  split_ifs <;> simp_all; grind

theorem probe (hash i : U32) :
    activity.intern_slot hash i ⦃ n =>
      n.val = (hash.val % 65536 + i.val % 65536) % 65536 ∧ n.val < 65536 ⦄ := by
  unfold activity.intern_slot
  step*

theorem probe_unique (hash i j : U32) (hi : i.val < 65536) (hj : j.val < 65536) :
    (do let a ← activity.intern_slot hash i
        let b ← activity.intern_slot hash j
        ok (a,b)) ⦃ p => p.1 = p.2 → i.val = j.val ⦄ := by
  apply spec_bind (probe hash i)
  intro a ha
  apply spec_bind (probe hash j)
  intro b hb
  simp only [spec_ok]
  intro h
  subst b
  omega

theorem intern (occupied same equal : Bool) :
    activity.intern_action occupied same equal ⦃ n =>
      (n.val = 1 ↔ ¬occupied) ∧ (n.val = 2 ↔ occupied ∧ same ∧ equal) ∧
      (n.val = 0 ↔ occupied ∧ ¬(same ∧ equal)) ⦄ := by
  cases occupied <;> cases same <;> cases equal <;> simp [activity.intern_action,global_simps]

theorem pool_limit (v : Usize) :
    activity.buffer_bound true v ⦃ n => n.val = min 64 v.val ∧
      (v.val > 0 → 0 < n.val ∧ n.val ≤ 64) ⦄ := by
  unfold activity.buffer_bound
  step*

theorem buffer_size (v : Usize) :
    activity.buffer_bound false v ⦃ n =>
      n.val = if 8 ≤ v.val ∧ v.val ≤ (IScalar.hcast .Usize CoreModels.core.num.Isize.MAX).val then v.val else 0 ⦄ := by
  unfold activity.buffer_bound
  step*

theorem rm_total (a i : U32) :
    activity.chip_id_from_rm a i ⦃ n => n.val ≤ 39 ⦄ := by
  unfold activity.chip_id_from_rm
  simp only [lift, bind_ok]
  split_ifs <;> try simp [global_simps]
  split <;> simp [global_simps]

theorem cc_total (a i : U32) :
    activity.chip_id_from_cc a i ⦃ n => n.val ≤ 39 ⦄ := by
  unfold activity.chip_id_from_cc
  split <;> (try split) <;> simp [global_simps]

theorem capture_should_remove_stream_spec (d : U32) (rc : I32) (hd : 0 < d.val) :
    (do let rm ← activity.capture_should_remove_stream rc
        let n ← activity.capture d rc false
        ok (rm, n)) ⦃ p =>
      (p.1 = true ↔ rc = 0#i32 ∨ rc = 901#i32) ∧
      (p.1 = true ↔ p.2.val < d.val) ⦄ := by
  unfold activity.capture_should_remove_stream activity.capture
  by_cases h0 : rc = 0#i32
  · subst h0
    have hgt : d > 0#u32 := by scalar_tac
    simp only [Bool.false_eq_true, ↓reduceIte, hgt]
    step*
  · by_cases h901 : rc = 901#i32
    · subst h901
      have hgt : d > 0#u32 := by scalar_tac
      simp only [h0, Bool.false_eq_true, ↓reduceIte, hgt]
      step*
    · simp only [h0, h901, Bool.false_eq_true, ↓reduceIte, decide_false]
      step*

theorem nvtx_marker_detail_spec (id : U32) :
    activity.nvtx_marker_detail id ⦃ d =>
      (id = 1#u32 → d = 1#u32) ∧
      ((id = 4#u32 ∨ id = 8#u32) → d = 2#u32) ∧
      (id ≠ 1#u32 → id ≠ 4#u32 → id ≠ 8#u32 → d = 4#u32) ∧
      (d = 1#u32 ∨ d = 2#u32 ∨ d = 4#u32) ⦄ := by
  unfold activity.nvtx_marker_detail
  by_cases h1 : id = 1#u32
  · simp [h1, spec_ok]
  · by_cases h4 : id = 4#u32
    · simp [h4, spec_ok]
    · by_cases h8 : id = 8#u32
      · simp [h8, spec_ok]
      · simp [h1, h4, h8, spec_ok]

theorem nvtx_should_shift_spec (pos cur home cap : U32) :
    activity.nvtx_should_shift pos cur home cap ⦃ r =>
      (r = true ↔
        cap ≠ 0#u32 ∧
        (cap.bv &&& (cap.bv - 1#32)) = 0#32 ∧
        ((pos.bv - home.bv) &&& (cap.bv - 1#32)).toNat <
        ((cur.bv - home.bv) &&& (cap.bv - 1#32)).toNat) ∧
      (cap = 0#u32 → r = false) ∧
      (pos = cur → r = false) ∧
      (cur = home → r = false) ⦄ := by
  unfold activity.nvtx_should_shift
  by_cases hc : cap = 0#u32
  · simp [hc, spec_ok]
  · simp only [hc, ↓reduceIte]
    step as ⟨i, hi_val, hi_le⟩
    step as ⟨i1, hi1_val, hi1_bv⟩
    have hi_bv : (i.bv : BitVec 32) = (cap.bv : BitVec 32) - 1#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by exact hi_le)]
      exact hi_val
    have hi1_bv' : (i1.bv : BitVec 32) = (cap.bv : BitVec 32) &&& (i.bv : BitVec 32) := hi1_bv
    have hi1_eq : (i1.bv : BitVec 32) = (cap.bv : BitVec 32) &&& ((cap.bv : BitVec 32) - 1#32) := by
      rw [hi1_bv', hi_bv]
    by_cases h1 : i1 = 0#u32
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hpow : ((cap.bv : BitVec 32) &&& ((cap.bv : BitVec 32) - 1#32)) = 0#32 := by
        rw [← hi1_eq, h1]; rfl
      unfold CoreModels.core.num.U32.wrapping_sub CoreModels.rust_primitives.arithmetic.wrapping_sub_u32
      simp only [bind_ok, lift, spec_ok]
      refine ⟨?_, fun h => h.elim, ?_, ?_⟩
      · simp only [hc, ne_eq, not_false_eq_true, hpow, true_and, decide_eq_true_eq]
        change (((pos.bv : BitVec 32) - (home.bv : BitVec 32)) &&& (i.bv : BitVec 32)).toNat <
               (((cur.bv : BitVec 32) - (home.bv : BitVec 32)) &&& (i.bv : BitVec 32)).toNat ↔ _
        rw [hi_bv]
      · intro h; subst h; simp
      · intro h
        subst h
        simp only [decide_eq_false_iff_not, not_lt]
        have hz : (((cur.bv : BitVec 32) - (cur.bv : BitVec 32)) &&& (i.bv : BitVec 32)).toNat = 0 := by simp
        change (((cur.bv : BitVec 32) - (cur.bv : BitVec 32)) &&& (i.bv : BitVec 32)).toNat ≤
               (((pos.bv : BitVec 32) - (cur.bv : BitVec 32)) &&& (i.bv : BitVec 32)).toNat
        omega
    · have hne : (i1 != 0#u32) = true := bne_iff_ne.mpr h1
      simp only [hne, ↓reduceIte, spec_ok]
      have hnpow : ((cap.bv : BitVec 32) &&& ((cap.bv : BitVec 32) - 1#32)) ≠ 0#32 := by
        intro h0
        have hv : i1.val = 0 := by
          change (i1.bv : BitVec 32).toNat = 0
          rw [hi1_eq, h0]
          rfl
        apply h1
        scalar_tac
      simp [hnpow]


theorem etbl_stream_arg_slot_spec (domain id : U32) :
    activity.etbl_stream_arg_slot domain id ⦃ s =>
      (-2 ≤ s.val ∧ s.val ≤ 8) ∧
      (domain ≠ 6#u32 ∧ domain ≠ 7#u32 → s = (-1)#i32) ∧
      (domain = 6#u32 ∧ (id = 62#u32 ∨ id = 64#u32) → s = 2#i32) ∧
      (domain = 6#u32 ∧ (id = 67#u32 ∨ id = 798#u32 ∨ id = 799#u32) → s = 3#i32) ∧
      (domain = 6#u32 ∧ (id = 778#u32 ∨ id = 779#u32) → s = 4#i32) ∧
      (domain = 6#u32 ∧ (id = 796#u32 ∨ id = 797#u32) → s = 7#i32) ∧
      (domain = 6#u32 ∧ (id = 776#u32 ∨ id = 777#u32) → s = 8#i32) ∧
      ((domain = 6#u32 ∧ (id = 652#u32 ∨ id = 653#u32)) ∨
       (domain = 7#u32 ∧ (id = 430#u32 ∨ id = 431#u32)) → s = (-2)#i32) ⦄ := by
  unfold activity.etbl_stream_arg_slot
  by_cases h7 : domain = 7#u32
  · subst h7
    simp only [↓reduceIte]
    split <;> simp only [spec_ok] <;>
      first
      | decide
      | (refine ⟨by decide, by intro h; exact (h.2 rfl).elim,
                 by rintro ⟨h, _⟩; exact absurd h (by decide),
                 by rintro ⟨h, _⟩; exact absurd h (by decide),
                 by rintro ⟨h, _⟩; exact absurd h (by decide),
                 by rintro ⟨h, _⟩; exact absurd h (by decide),
                 by rintro ⟨h, _⟩; exact absurd h (by decide), ?_⟩
         rintro (⟨h, _⟩ | ⟨_, rfl | rfl⟩)
         · exact absurd h (by decide)
         · exact (‹430#u32 = 430#u32 → False› rfl).elim
         · exact (‹431#u32 = 431#u32 → False› rfl).elim)
  · simp only [h7, ↓reduceIte]
    by_cases h6 : domain = 6#u32
    · subst h6
      simp only [↓reduceIte]
      split <;> simp only [spec_ok] <;>
        first
        | decide
        | (refine ⟨by decide, by intro h; exact (h.1 rfl).elim, ?_, ?_, ?_, ?_, ?_, ?_⟩
           · rintro ⟨_, rfl | rfl⟩
             · exact (‹62#u32 = 62#u32 → False› rfl).elim
             · exact (‹64#u32 = 64#u32 → False› rfl).elim
           · rintro ⟨_, rfl | rfl | rfl⟩
             · exact (‹67#u32 = 67#u32 → False› rfl).elim
             · exact (‹798#u32 = 798#u32 → False› rfl).elim
             · exact (‹799#u32 = 799#u32 → False› rfl).elim
           · rintro ⟨_, rfl | rfl⟩
             · exact (‹778#u32 = 778#u32 → False› rfl).elim
             · exact (‹779#u32 = 779#u32 → False› rfl).elim
           · rintro ⟨_, rfl | rfl⟩
             · exact (‹796#u32 = 796#u32 → False› rfl).elim
             · exact (‹797#u32 = 797#u32 → False› rfl).elim
           · rintro ⟨_, rfl | rfl⟩
             · exact (‹776#u32 = 776#u32 → False› rfl).elim
             · exact (‹777#u32 = 777#u32 → False› rfl).elim
           · rintro (⟨_, rfl | rfl⟩ | ⟨h, _⟩)
             · exact (‹652#u32 = 652#u32 → False› rfl).elim
             · exact (‹653#u32 = 653#u32 → False› rfl).elim
             · exact absurd h (by decide))
    · simp [h6, h7, spec_ok]


private theorem min_mul_min (x y m : Nat) : min (min x m * y) m = min (x * y) m := by
  by_cases hy : y = 0
  · subst hy; simp
  · by_cases hx : x ≤ m
    · simp [Nat.min_eq_left hx]
    · have h1 : m ≤ m * y := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hy)
      have h2 : m ≤ x * y := Nat.le_trans h1 (Nat.mul_le_mul_right y (by omega))
      simp [Nat.min_eq_right (by omega : m ≤ x), Nat.min_eq_right h1, Nat.min_eq_right h2]

theorem buffer_is_ordered_kind_spec (kind : U32) :
    activity.buffer_is_ordered_kind kind ⦃ ok_ord =>
      ok_ord = true ↔ (kind = 12#u32 ∨ kind = 13#u32) ⦄ := by
  unfold activity.buffer_is_ordered_kind
  by_cases h12 : kind = 12#u32
  · simp [h12, spec_ok]
  · by_cases h13 : kind = 13#u32 <;> simp [h12, h13, spec_ok]

theorem buffer_probe_count_spec (pool : Usize) (ordered reserve_ordered : Bool) :
    activity.buffer_probe_count pool ordered reserve_ordered ⦃ cnt =>
      let p := min pool.val 64
      (p = 0 → cnt.val = 0) ∧
      (p > 0 → ordered = true → cnt.val = 1) ∧
      (p > 1 → ordered = false → reserve_ordered = true → cnt.val = p - 1) ∧
      (p > 0 → ordered = false → (reserve_ordered = false ∨ p = 1) → cnt.val = p) ∧
      cnt.val ≤ p ⦄ := by
  unfold activity.buffer_probe_count
  by_cases hp : pool > 64#usize <;> simp only [hp, ↓reduceIte] <;>
    step* <;> cases ordered <;> cases reserve_ordered <;> step* <;> scalar_tac

theorem buffer_probe_slot_spec
    (pool step_i tid : Usize) (per_thread ordered reserve_ordered : Bool) :
    activity.buffer_probe_slot pool step_i tid per_thread ordered reserve_ordered ⦃ slot =>
      let p := min pool.val 64
      (p = 0 → slot.val = 0) ∧
      (p > 0 → slot.val < p) ∧
      (ordered = true → slot.val = 0) ∧
      (ordered = false → reserve_ordered = true → p > 1 → 1 ≤ slot.val ∧ slot.val < p) ⦄ := by
  unfold activity.buffer_probe_slot
  by_cases hp : pool > 64#usize <;> simp only [hp, ↓reduceIte] <;>
    step* <;> cases ordered <;> cases reserve_ordered <;> cases per_thread <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> step* <;>
    (try have hmlt := Nat.mod_lt i1.val (by scalar_tac : 0 < span.val)) <;>
    have hmlt2 := Nat.mod_lt i1.val (by scalar_tac : 0 < pool.val) <;>
    scalar_tac

theorem sync_mem_op_kind_spec (domain id : U32) :
    activity.sync_mem_op_kind domain id ⦃ op =>
      (domain ≠ 1#u32 ∧ domain ≠ 2#u32 → op = 0#u32) ∧
      (op ≠ 0#u32 → 2 ≤ op.val % 8 ∧ op.val % 8 ≤ 5 ∧ 1 ≤ op.val / 16 ∧ op.val / 16 ≤ 7) ∧
      (domain = 1#u32 ∧ id = 29#u32 → op = 59#u32) ∧
      (domain = 1#u32 ∧ id = 31#u32 → op = 75#u32) ∧
      (domain = 1#u32 ∧ id = 33#u32 → op = 51#u32) ∧
      (domain = 1#u32 ∧ id = 244#u32 → op = 91#u32) ∧
      (domain = 2#u32 ∧ id = 21#u32 → op = 91#u32) ∧
      (domain = 2#u32 ∧ id = 23#u32 → op = 108#u32) ∧
      (domain = 2#u32 ∧ id = 24#u32 → op = 20#u32) ∧
      (domain = 2#u32 ∧ id = 140#u32 → op = 123#u32) ⦄ := by
  unfold activity.sync_mem_op_kind
  by_cases hd1 : domain = 1#u32
  · subst hd1
    simp only [↓reduceIte]
    split <;> simp only [spec_ok] <;>
      first
      | decide
      | (refine ⟨by intro h; exact (h.1 rfl).elim, by decide, ?_, ?_, ?_, ?_,
                 by rintro ⟨h, _⟩; exact absurd h (by decide),
                 by rintro ⟨h, _⟩; exact absurd h (by decide),
                 by rintro ⟨h, _⟩; exact absurd h (by decide),
                 by rintro ⟨h, _⟩; exact absurd h (by decide)⟩
         · rintro ⟨_, rfl⟩; exact (‹29#u32 = 29#u32 → False› rfl).elim
         · rintro ⟨_, rfl⟩; exact (‹31#u32 = 31#u32 → False› rfl).elim
         · rintro ⟨_, rfl⟩; exact (‹33#u32 = 33#u32 → False› rfl).elim
         · rintro ⟨_, rfl⟩; exact (‹244#u32 = 244#u32 → False› rfl).elim)
  · simp only [hd1, ↓reduceIte]
    by_cases hd2 : domain = 2#u32
    · subst hd2
      simp only [↓reduceIte]
      split <;> simp only [spec_ok] <;>
        first
        | decide
        | (refine ⟨by intro h; exact (h.2 rfl).elim, by decide,
                   by rintro ⟨h, _⟩; exact absurd h (by decide),
                   by rintro ⟨h, _⟩; exact absurd h (by decide),
                   by rintro ⟨h, _⟩; exact absurd h (by decide),
                   by rintro ⟨h, _⟩; exact absurd h (by decide),
                   ?_, ?_, ?_, ?_⟩
           · rintro ⟨_, rfl⟩; exact (‹21#u32 = 21#u32 → False› rfl).elim
           · rintro ⟨_, rfl⟩; exact (‹23#u32 = 23#u32 → False› rfl).elim
           · rintro ⟨_, rfl⟩; exact (‹24#u32 = 24#u32 → False› rfl).elim
           · rintro ⟨_, rfl⟩; exact (‹140#u32 = 140#u32 → False› rfl).elim)
    · simp [hd1, hd2, spec_ok]

theorem sat_mul_u64_spec (a b : U64) :
    activity.sat_mul_u64 a b ⦃ r =>
      r.val = min (a.val * b.val) U64.max ⦄ := by
  unfold activity.sat_mul_u64
  have hrmax : U64.rMax = U64.max := by simp [U64.rMax, U64.max, U64.numBits]
  have hmax_val : core.num.U64.MAX.val = U64.max := by
    unfold core.num.U64.MAX; scalar_tac
  by_cases ha : a = 0#u64
  · subst ha; simp [spec_ok]
  · by_cases hb : b = 0#u64
    · subst hb; simp [spec_ok, ha]
    · simp only [ha, hb, ↓reduceIte]
      have hbpos : 0 < b.val := by scalar_tac
      step as ⟨q, hq⟩
      have hq_eq : q.val = U64.max / b.val := by
        rw [hq, hrmax]
      by_cases hgt : a > q
      · simp only [hgt, ↓reduceIte, spec_ok]
        have h1 : q.val < a.val := by scalar_tac
        have h2 : U64.max < (U64.max / b.val + 1) * b.val := by
          have hmod := Nat.div_add_mod U64.max b.val
          have hlt := Nat.mod_lt U64.max hbpos
          have hstep : (U64.max / b.val + 1) * b.val = b.val * (U64.max / b.val) + b.val := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          omega
        have h3 : (U64.max / b.val + 1) * b.val ≤ a.val * b.val :=
          Nat.mul_le_mul_right b.val (by omega)
        rw [hmax_val]
        omega
      · simp only [hgt, ↓reduceIte]
        have hle : a.val * b.val ≤ U64.max := by
          have h1 : a.val ≤ U64.max / b.val := by scalar_tac
          calc a.val * b.val ≤ (U64.max / b.val) * b.val := Nat.mul_le_mul_right b.val h1
            _ ≤ U64.max := Nat.div_mul_le_self U64.max b.val
        step as ⟨prod, hprod⟩
        scalar_tac

theorem alloc_extent_bytes_spec (row h d elem : U64) :
    activity.alloc_extent_bytes row h d elem ⦃ r =>
      r.val = min (row.val * h.val * d.val * elem.val) U64.max ⦄ := by
  unfold activity.alloc_extent_bytes
  apply spec_bind (sat_mul_u64_spec row h)
  intro i hi
  apply spec_bind (sat_mul_u64_spec i d)
  intro i1 hi1
  apply spec_mono (sat_mul_u64_spec i1 elem)
  intro r hr
  rw [hr, hi1, hi, min_mul_min, Nat.mul_assoc, min_mul_min, ← Nat.mul_assoc]

private theorem hcast_i32_pos (v : I32) (h : v > 0#i32) :
    (IScalar.hcast .U64 v).val = v.val.toNat := by
  have h0 : 0 ≤ v.bv.toInt := by change 0 ≤ v.val; scalar_tac
  have hmsb : v.bv.msb = false := by
    rw [BitVec.msb_eq_toInt, decide_eq_false_iff_not]
    omega
  have hse : BitVec.signExtend 64 v.bv = BitVec.setWidth 64 v.bv :=
    BitVec.signExtend_eq_setWidth_of_msb_false hmsb
  have hnat : (BitVec.signExtend 64 v.bv).toNat = v.bv.toNat := by
    rw [hse, BitVec.toNat_setWidth]
    have hlt : v.bv.toNat < 2 ^ 64 := Nat.lt_trans v.bv.isLt (by decide)
    exact Nat.mod_eq_of_lt hlt
  have hti : v.bv.toInt = ↑v.bv.toNat := by
    have hcond := BitVec.toInt_eq_toNat_cond v.bv
    have hlt := v.bv.isLt
    split_ifs at hcond <;> omega
  change (BitVec.signExtend 64 v.bv).toNat = v.bv.toInt.toNat
  rw [hnat, hti]
  rfl

theorem channel_elem_bytes_spec (x y z w : I32) :
    activity.channel_elem_bytes x y z w ⦃ r =>
      let bx := if 0 < x.val then x.val.toNat else 0
      let by_ := if 0 < y.val then y.val.toNat else 0
      let bz := if 0 < z.val then z.val.toNat else 0
      let bw := if 0 < w.val then w.val.toNat else 0
      r.val = (bx + by_ + bz + bw + 7) / 8 ∧ r.val ≤ 1073741824 ⦄ := by
  unfold activity.channel_elem_bytes
  by_cases hx : x > 0#i32 <;> by_cases hy : y > 0#i32 <;>
    by_cases hz : z > 0#i32 <;> by_cases hw : w > 0#i32 <;>
    simp only [hx, hy, hz, hw, ↓reduceIte] <;>
    (try have hx' := hcast_i32_pos x hx) <;>
    (try have hy' := hcast_i32_pos y hy) <;>
    (try have hz' := hcast_i32_pos z hz) <;>
    (try have hw' := hcast_i32_pos w hw) <;>
    step*

end ActivityProof
