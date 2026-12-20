import RuptiCore.Proofs.Dma
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 4000000
namespace ProtocolProof

theorem drops (h : fecs.Header) (n : U32) (read lost vars : Nat) :
    fecs.acknowledge h n ⦃ r => ∀ i d v, r = .Some (i,d,v) →
      i.val < n.val ∧ lost+d.val = lost+h.dropped.val ∧ vars+v.val = vars+h.var_dropped.val ∧
      read+1 + DmaProof.distance i.val h.put.val n.val + lost+d.val =
      read + DmaProof.distance h.get.val h.put.val n.val + lost+h.dropped.val ⦄ := by
  unfold fecs.acknowledge
  step*

theorem registered (s : graph.Slot) (n f a z : U64) :
    (do let (b,r) ← graph.register s n f a z
        let (pair,t) ← graph.take r
        let (again,_) ← graph.take t
        ok (b,pair,again)) ⦃ r =>
      (r.1 = true → s.start = 0#u64 ∧ s.end = 0#u64 ∧ a ≠ z ∧ r.2.1 = (a,z)) ∧
      (r.1 = false → r.2.1 = (s.start,s.end)) ∧ r.2.2 = (0#u64,0#u64) ⦄ := by
  unfold graph.register graph.take
  split_ifs <;> simp_all
  scalar_tac

theorem ready (s : Slice U32) (d : U32) :
    graph.ready s d ⦃ r => ∀ i, r = .Some i → i.val < s.val.length ∧ i.val < 32 ⦄ := by
  unfold graph.ready graph.ready_loop CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  have loopBound : graph.ready_loop s d 0#usize ⦃ i => i.val ≤ s.val.length ⦄ := by
    unfold graph.ready_loop
    apply loop.spec_decr_nat (fun i => s.val.length - i.val) (fun i => i.val ≤ s.val.length)
    · intro i hi
      unfold graph.ready_loop.body CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
      step*
    · scalar_tac
  unfold graph.ready_loop at loopBound
  apply spec_bind loopBound
  intro i hi
  step*

/-- The new bridge and local brackets give a path between original kernels
    even independently of the retained input edge. -/
def path (i j a b : Nat) :=
  Relation.ReflTransGen (fun x y => (x = i ∧ y = a) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = j)) i j

theorem reach (i j n : Usize) (l r : Bool) :
    graph.bridge i j n l r ⦃ v => ∀ a b, v = .Some (a,b) →
      3*i.val+1 ≤ a.val ∧ a.val < b.val ∧ b.val ≤ 3*j.val+1 ∧
      path (3*i.val+1) (3*j.val+1) a.val b.val ⦄ := by
  apply spec_mono (DmaProof.bridge i j n l r)
  intro v hv a b h
  obtain ⟨_,_,ha,hb,hc,_⟩ := hv a b h
  refine ⟨ha,hb,hc,?_⟩
  unfold path
  exact .tail (.tail (.tail .refl (.inl ⟨rfl,rfl⟩)) (.inr (.inl ⟨rfl,rfl⟩))) (.inr (.inr ⟨rfl,rfl⟩))

def valid (p : pma.ChipProfile) (r : pma.RegOp) :=
  r.op.val ≤ 1 ∧ r.kind.val ≤ 1 ∧ r.offset &&& 3#u32 = 0#u32 ∧ p.first.val ≤ r.offset.val ∧
  r.mask.val ≠ 0 ∧ r.offset.val+4 ≤ (if r.op = 0#u8 then p.read_end.val else p.write_end.val)

@[step] theorem one (p : pma.ChipProfile) (r : pma.RegOp) :
    pma.valid p r ⦃ b => b = true → valid p r ⦄ := DmaProof.reg p r

def checked (p : pma.ChipProfile) (s : Slice pma.RegOp) (i : Nat) :=
  ∀ j (hj : j < s.val.length), j < i → valid p s.val[j]

@[step] theorem scan (p : pma.ChipProfile) (s : Slice pma.RegOp) :
    pma.validate_loop p s true 0#usize ⦃ b => b = true → checked p s s.val.length ⦄ := by
  unfold pma.validate_loop
  apply loop.spec_decr_nat (fun r => s.val.length - r.2.val) (fun r => r.1 = true → checked p s r.2.val)
  · rintro ⟨b,i⟩ hi
    unfold pma.validate_loop.body CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
    step* <;> unfold checked at * <;> simp_all <;> grind
  · simp [checked]

theorem batch (p : pma.ChipProfile) (s : Slice pma.RegOp) :
    pma.validate p s ⦃ b => b = true → 0 < s.val.length ∧ s.val.length ≤ 124 ∧ checked p s s.val.length ⦄ := by
  unfold pma.validate CoreModels.core.slice.Slice.is_empty CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  step*

theorem pushbuffer (w : Array U32 5#usize) :
    report.pushbuffer w ⦃ r => ∀ a p, r = .Some (a,p) → p = w.val[3]'(by simp) ⦄ := by
  unfold report.pushbuffer report.release16
  step*

theorem qmd (w : Array U32 32#usize) (b : Bool) (i : U8) :
    report.qmd w b i ⦃ r => ∀ a p, r = .Some (a,p) → i.val < 2 ⦄ := by
  unfold report.qmd
  step*
  split <;> step*
end ProtocolProof

namespace ProtocolProof
theorem sm (b : Bool) (g t s count limit : U32) :
    pma.sm_base b g t s count limit ⦃ r => ∀ a, r = .Some a →
    g.val < 63 ∧ t.val < count.val ∧ s.val < 2 ∧ a.val+296 < 2^32 ⦄ := by
  unfold pma.sm_base
  step*
  split <;> step*

@[step] theorem delta_loop (w : Slice U32) (p o z : Array U32 4#usize) :
    pma.deltas_loop w p o 0#usize z z true ⦃ r => r.1.val.length = 4 ⦄ := by
  unfold pma.deltas_loop
  apply loop.spec_decr_nat (fun r => 4 - r.1.val) (fun r => r.1.val ≤ 4)
  · rintro ⟨i,n,v,b⟩ h
    unfold pma.deltas_loop.body CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
      CoreModels.core.num.U32.wrapping_sub rust_primitives.arithmetic.wrapping_sub_u32
    step*
    split <;> step*
    split <;> step*
  · scalar_tac

theorem deltas (w : Slice U32) (p o : Array U32 4#usize) :
    pma.deltas w p o ⦃ r => r.1 = .None → r.2 = p ⦄ := by
  have h := CoreModels.core.array.U32.repeat_spec 4#usize 0#u32
  have init : CoreModels.core.array.repeat 4#usize CoreModels.core.U32.Insts.CoreCloneClone 0#u32
      ⦃ a => a = Array.repeat 4#usize 0#u32 ⦄ := by
    generalize CoreModels.core.array.repeat 4#usize CoreModels.core.U32.Insts.CoreCloneClone 0#u32 = x at *
    cases x <;> simp_all [Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.apply]
  unfold pma.deltas
  apply spec_bind init
  intro a ha
  step*

@[step] theorem identity (r : fecs.Record) :
    fecs.identity r ⦃ v => ∀ p m, v = .Some (p,m) → p.val ≤ r.pid_mig.val ⦄ := by
  unfold fecs.identity
  split <;> step*

@[step] theorem clear (s : Slice fecs.Context) :
    fecs.track_loop0 s 0#usize ⦃ r => r.val.length = s.val.length ⦄ := by
  unfold fecs.track_loop0
  apply loop.spec_decr_nat (fun x => s.val.length - x.2.val)
    (fun x => x.1.val.length = s.val.length ∧ x.2.val ≤ s.val.length)
  · rintro ⟨t,i⟩ hi
    unfold fecs.track_loop0.body CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
    step*
    simp_all
    scalar_tac
  · simp

@[step] theorem clear_gap (s : Slice fecs.Context) :
    fecs.track_loop1 s 0#usize ⦃ r => r.val.length = s.val.length ⦄ := clear s

attribute [local step] DmaProof.interval

theorem track (s : Slice fecs.Context) (r : fecs.Record) (gap : Bool) :
    fecs.track s r gap ⦃ out => out.2.val.length = s.val.length ∧
      ∀ a b, out.1 = .Some (a,b) → a.val ≤ r.timestamp.val ∧ b.val ≤ r.timestamp.val ⦄ := by
  unfold fecs.track CoreModels.core.slice.Slice.is_empty CoreModels.core.slice.Slice.len
    rust_primitives.slice.slice_length fecs.State.Insts.CoreDefaultDefault.default
    CoreModels.core.U64.Insts.CoreDefaultDefault.default CoreModels.core.U32.Insts.CoreDefaultDefault.default
  step*
  cases p
  step* <;> split_ifs <;> step* <;> simp_all
  all_goals
    rintro a b h
    subst p1
    exact ⟨by assumption,by assumption⟩
end ProtocolProof
