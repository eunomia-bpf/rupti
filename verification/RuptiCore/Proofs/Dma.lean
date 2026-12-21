import RuptiCore.Extraction
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 3000000
namespace DmaProof

def distance (g p n : Nat) := if g ≤ p then p-g else n-g+p

@[step] theorem next (g p n : U32) :
    fecs.next g p n ⦃ r =>
      (r = .None ↔ g.val ≥ n.val ∨ p.val ≥ n.val ∨ g.val = p.val) ∧
      ∀ i, r = .Some i → i.val < n.val ∧
      distance i.val p.val n.val + 1 = distance g.val p.val n.val ⦄ := by
  unfold fecs.next
  step* <;> simp_all [distance,global_simps] <;> split_ifs <;> scalar_tac

theorem span (g a n : U64) (o : Bool) :
    pma.span g a n o ⦃ r => ∀ x y t, r = .Some (x,y,t) →
      o = false ∧ x.val + y.val = a.val ∧ t.val < n.val ∧ g.val+x.val ≤ n.val ∧
      (g.val+a.val = t.val ∨ g.val+a.val = n.val+t.val) ⦄ := by
  unfold pma.span
  step* <;> simp_all [global_simps] <;> scalar_tac

theorem bracket (i n u b : Usize) :
    graph.bracket i n u b ⦃ r => ∀ a k z, r = .Some (a,k,z) →
      a.val = 3*i.val ∧ a.val+1 = k.val ∧ k.val+1 = z.val ∧ z.val < 3*n.val ∧
      u.val+1 ≤ b.val ∧ u.val+1 ≤ 32 ⦄ := by
  unfold graph.bracket
  step*

theorem bridge (i j n : Usize) (l r : Bool) :
    graph.bridge i j n l r ⦃ v => ∀ a b, v = .Some (a,b) →
      a.val = 3*i.val + (if l then 2 else 1) ∧
      b.val = 3*j.val + (if r then 0 else 1) ∧
      3*i.val+1 ≤ a.val ∧ a.val < b.val ∧ b.val ≤ 3*j.val+1 ∧ 3*j.val+1 < 3*n.val ⦄ := by
  unfold graph.bridge
  cases l <;> cases r <;> step* <;> simp_all [global_simps] <;> scalar_tac

theorem drain (s : graph.Slot) :
    graph.take s ⦃ r => r.1 = (s.start,s.end) ∧ r.2.start = 0#u64 ∧ r.2.end = 0#u64 ⦄ := by
  unfold graph.take
  step*

theorem fork (a b x y : U64) (h : a ≠ b) :
    graph.owned a b x y ⦃ r => r = false ⦄ := by
  unfold graph.owned
  step*

theorem decode (w : Array U64 4#usize) :
    fecs.decode w ⦃ r => ∀ x, r = .Some x → x.kind = 134#u16 ∨ x.kind = 2#u16 ⦄ := by
  unfold fecs.decode
  step*

@[step] theorem elapsed (t s : U64) (v : U32) :
    fecs.elapsed t s v ⦃ r => r.val ≤ t.val ⦄ := by
  unfold fecs.elapsed
  step*

theorem interval (s : fecs.State) (tag : U8) (t : U64) :
    fecs.step s tag t ⦃ r => r.1.1.val ≤ t.val ∧ r.1.2.val ≤ t.val ⦄ := by
  unfold fecs.step CoreModels.core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
  split <;> step*

theorem reset (s : fecs.State) (t : U64) (tag : U8) :
    fecs.step s tag t ⦃ r => tag = 254#u8 → r.2.flags = 0#u32 ⦄ := by
  unfold fecs.step CoreModels.core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
  split <;> step* <;> (first | decide | simp_all)
  · decide
  · intro he
    subst tag
    contradiction

theorem reg (p : pma.ChipProfile) (r : pma.RegOp) :
    pma.valid p r ⦃ b => b = true → r.op.val ≤ 1 ∧ r.kind.val ≤ 1 ∧
      r.offset &&& 3#u32 = 0#u32 ∧ p.first.val ≤ r.offset.val ∧ r.mask.val ≠ 0 ∧
      r.offset.val+4 ≤ (if r.op = 0#u8 then p.read_end.val else p.write_end.val) ⦄ := by
  unfold pma.valid
  split <;> step*

@[step] theorem join (p e : U32) (t c : U64) :
    report.join p t e c ⦃ r => ∀ v, r = .Some v → p = e ∧ v = (c,t) ⦄ := by
  unfold report.join
  step*

theorem consume (w : Slice (Array U64 2#usize)) (g p e : U32) (c : U64) :
    report.consume w g p e c ⦃ r => ∀ i id t, r = .Some (i,id,t) →
      id = c ∧ i.val < w.val.length ⦄ := by
  unfold report.consume CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  step*
  simp_all
  grind
end DmaProof

namespace DmaProof
def accepts (w : Slice (Array U64 2#usize)) (g p e : U32) : Prop :=
  g.val < w.val.length % 2^32 ∧ p.val < w.val.length % 2^32 ∧ g.val ≠ p.val ∧
    ∃ v, w.val[g.val]? = some v ∧ (v.val[0]'(by simp)).val % 2^32 = e.val

@[local step] theorem next_full (g p n : U32) :
    fecs.next g p n ⦃ r =>
      (r = .None ↔ g.val ≥ n.val ∨ p.val ≥ n.val ∨ g.val = p.val) ∧
      ∀ i, r = .Some i → i.val = (if g.val+1 = n.val then 0 else g.val+1) ⦄ := by
  unfold fecs.next
  step*; simp_all [global_simps]; scalar_tac

@[local step] theorem join_full (p e : U32) (t c : U64) :
    report.join p t e c ⦃ r => (r = .None ↔ p ≠ e) ∧ ∀ v, r = .Some v → p = e ∧ v = (c,t) ⦄ := by
  unfold report.join
  step*

theorem consume_exact (w : Slice (Array U64 2#usize)) (g p e : U32) (c : U64) :
    report.consume w g p e c ⦃ r => (r = .None ↔ ¬ accepts w g p e) ∧
      (r ≠ .None ↔ accepts w g p e) ∧
      ∀ i id t, r = .Some (i,id,t) →
        i.val = (if g.val + 1 = w.val.length % 2^32 then 0 else g.val + 1) ∧
        id = c ∧ ∃ v, w.val[g.val]? = some v ∧ v.val[1]? = some t ⦄ := by
  unfold report.consume CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  have hm := Nat.mod_le w.val.length (2^32)
  step* <;> simp_all [accepts,global_simps]; grind
end DmaProof

namespace DmaProof
def duration (t start : U64) (valid : U32) := if valid.val = 0 then 0 else t.val-start.val

@[local step] theorem elapsedExact (t s : U64) (v : U32) :
    fecs.elapsed t s v ⦃ r => r.val = duration t s v ⦄ := by
  unfold fecs.elapsed duration
  step* <;> simp_all [global_simps]; scalar_tac

def transition (s : fecs.State) (tag : U8) (t : U64) : Nat × Nat × fecs.State :=
  let run := duration t s.active (s.flags &&& 1#u32)
  let save := (run,duration t s.request (s.flags &&& 2#u32),{s with save := t,flags := 4#u32})
  match tag with
  | 4#uscalar => (0,0,{s with restore := t,flags := 8#u32})
  | 5#uscalar | 6#uscalar => (0,duration t s.restore (s.flags &&& 8#u32),{s with active := t,flags := 1#u32})
  | 1#uscalar => (0,0,{s with request := t,flags := s.flags ||| 2#u32})
  | 2#uscalar => save
  | 3#uscalar | 7#uscalar => (run,duration t s.save (s.flags &&& 4#u32),{s with flags := 0#u32})
  | 254#uscalar => (0,0,{s with flags := 0#u32,resets := UScalar.saturating_add s.resets 1#u64})
  | _ => if 10#u8 ≤ tag ∧ tag ≤ 13#u8 then save else (0,0,s)

theorem intervalExact (s : fecs.State) (tag : U8) (t : U64) :
    fecs.step s tag t ⦃ r => (r.1.1.val,r.1.2.val,r.2) = transition s tag t ⦄ := by
  unfold fecs.step CoreModels.core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
  unfold transition
  split <;> step* <;> simp_all [global_simps,duration]; grind
end DmaProof
