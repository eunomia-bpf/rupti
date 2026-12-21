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

namespace ProtocolProof

def releaseWords (r : core.option.Option (U64 × U32)) : Option (Nat × U32) :=
  match r with
  | .None => none
  | .Some (a,p) => some (a.val,p)

theorem packet_exact (w : Array U32 5#usize) :
    report.pushbuffer w ⦃ r =>
      releaseWords r =
        if (w.val[0]'(by simp)).val &&& 0xffff1fff = 0x20040004 ∧
           (w.val[4]'(by simp)).val &&& 0x100001f = 2 then
          some (((w.val[1]'(by simp)).val &&& 255) <<< 32 % U64.size |||
            (w.val[2]'(by simp)).val &&& 0xfffffffc, w.val[3]'(by simp))
        else none ⦄ := by
  unfold report.pushbuffer report.release16
  step* <;> simp_all [global_simps,releaseWords]

def descriptor (w : Array U32 32#usize) (b : Bool) (i : U8) : Option (Nat × U32) :=
  if i.val > 1 then none else
  let j := if b then (if i.val = 1 then 24 else 15) else (if i.val = 1 then 28 else 24)
  have h : j ≤ 28 := by unfold j; split_ifs <;> decide
  let high := (w.val[j+1]'(by simp; omega)).val
  let enabled := if b then
      decide ((w.val[14]'(by simp)).val >>> 20 &&& 15 = 5 ∧
        (w.val[9]'(by simp)).val >>> (i.val*16) &&& 7 = 1)
    else decide ((w.val[18]'(by simp)).val >>> 4 &&& 15 = 3 ∧ high &&& 0xc0800000 = 0x800000)
  if enabled then some (((high &&& (if b then 0x1ffffff else 255)) <<< 32 % U64.size |||
    (w.val[j]'(by simp; omega)).val), w.val[j+2]'(by simp; omega)) else none

theorem qmd_exact (w : Array U32 32#usize) (b : Bool) (i : U8) :
    report.qmd w b i ⦃ r => releaseWords r = descriptor w b i ⦄ := by
  by_cases bad : i.val > 1
  · simp [report.qmd,descriptor,bad,global_simps,releaseWords]
  have slots : i = 0#u8 ∨ i = 1#u8 := by scalar_tac
  rcases slots with rfl|rfl <;> cases b <;> unfold report.qmd <;> step*
  all_goals (try split <;> step*)
  all_goals simp_all [descriptor,releaseWords,global_simps]

end ProtocolProof

namespace ProtocolProof
def keyOf (r : fecs.Record) : Option (Nat × Nat) :=
  if r.kind.val = 134 then some (r.pid_mig.val,0)
  else if r.kind.val = 2 then some (r.pid_mig.val &&& 0xffffffff,(r.pid_mig.val >>> 48) % 65536)
  else none

theorem key_exact (r : fecs.Record) :
    fecs.identity r ⦃ v => (match v with
      | .Some (pid,mig) => some (pid.val,mig.val)
      | .None => none) = keyOf r ⦄ := by
  unfold fecs.identity
  split <;> step* <;> simp_all [keyOf,global_simps,
    show (134#16#uscalar : U16).val = 134 by rfl,show (2#16#uscalar : U16).val = 2 by rfl]

def cold : fecs.State := ⟨0#u64,0#u64,0#u64,0#u64,0#u64,0#u32⟩

def lookup (c : fecs.Context) (r : fecs.Record) (p : U64) (m : U16) :=
  if c.pid = p ∧ c.vm = r.vm ∧ c.mig = m ∧ c.id = r.context then c.state else cold

theorem cache (s : Slice fecs.Context) (r : fecs.Record) (p : U64) (m : U16)
    (key : fecs.identity r = ok (.Some (p,m))) (live : r.tag ≠ 254#u8)
    (size : 0 < s.val.length) :
    fecs.track s r false ⦃ out =>
      let j := r.context.val % s.val.length
      let c := s.val[j]'(Nat.mod_lt _ size)
      ∃ pair state, fecs.step (lookup c r p m) r.tag r.timestamp = ok (pair,state) ∧
        out.1 = .Some pair ∧ out.2.val = s.val.set j ⟨p,r.vm,m,r.context,state⟩ ⦄ := by
  have one (st : fecs.State) : fecs.step st r.tag r.timestamp ⦃ z =>
      fecs.step st r.tag r.timestamp = ok z ⦄ := by
    obtain ⟨z,h,_⟩ := spec_imp_exists (DmaProof.interval st r.tag r.timestamp)
    simp [h]
  unfold fecs.track CoreModels.core.slice.Slice.is_empty CoreModels.core.slice.Slice.len
    rust_primitives.slice.slice_length fecs.State.Insts.CoreDefaultDefault.default
    CoreModels.core.U64.Insts.CoreDefaultDefault.default CoreModels.core.U32.Insts.CoreDefaultDefault.default
  simp only [key,bind_ok,Bool.false_eq_true,ite_false,live]
  step*; split_ifs <;> step*
  all_goals simp_all [lookup,cold,global_simps]
  grind
end ProtocolProof

namespace ProtocolProof
def wipe (c : fecs.Context) := { c with state := { c.state with flags := 0#u32 } }

theorem gap_reset (s : Slice fecs.Context) :
    fecs.track_loop0 s 0#usize ⦃ t => t.val = s.val.map wipe ⦄ := by
  unfold fecs.track_loop0
  apply loop.spec_decr_nat (fun x => s.val.length - x.2.val)
    (fun x => x.1.val.length = s.val.length ∧ x.2.val ≤ s.val.length ∧
      ∀ j (hj : j < x.1.val.length) (hs : j < s.val.length),
        x.1.val[j] = if j < x.2.val then wipe s.val[j] else s.val[j])
  · rintro ⟨t,i⟩ inv
    unfold fecs.track_loop0.body CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
    step*
    all_goals subst_vars; simp [global_simps,List.getElem_set] at *
    all_goals first
      | apply List.ext_getElem <;> simp_all; grind
      | grind [wipe]
  · simp

theorem reset_tag (s : Slice fecs.Context) :
    fecs.track_loop1 s 0#usize ⦃ t => t.val = s.val.map wipe ⦄ := gap_reset s
end ProtocolProof

namespace ProtocolProof

theorem invalidKey (s : Slice fecs.Context) (r : fecs.Record) (gap : Bool)
    (bad : fecs.identity r = ok .None) :
    fecs.track s r gap = ok (.None,s) := by
  simp [fecs.track,bad]

set_option maxHeartbeats 12000000 in
theorem interrupted (s : Slice fecs.Context) (r : fecs.Record) (p : U64) (m : U16) (gap : Bool)
    (key : fecs.identity r = ok (.Some (p,m))) (reset : gap ∨ r.tag = 254#u8)
    (size : 0 < s.val.length) :
    fecs.track s r gap ⦃ out =>
      let j := r.context.val % s.val.length
      let c := wipe (s.val[j]'(Nat.mod_lt _ size))
      ∃ pair state, fecs.step (lookup c r p m) r.tag r.timestamp = ok (pair,state) ∧
        out.1 = .Some pair ∧ out.2.val = (s.val.map wipe).set j ⟨p,r.vm,m,r.context,state⟩ ⦄ := by
  have one (st : fecs.State) : fecs.step st r.tag r.timestamp ⦃ z =>
      fecs.step st r.tag r.timestamp = ok z ⦄ := by
    obtain ⟨z,h,_⟩ := spec_imp_exists (DmaProof.interval st r.tag r.timestamp)
    simp [h]
  unfold fecs.track CoreModels.core.slice.Slice.is_empty CoreModels.core.slice.Slice.len
    rust_primitives.slice.slice_length fecs.State.Insts.CoreDefaultDefault.default
    CoreModels.core.U64.Insts.CoreDefaultDefault.default CoreModels.core.U32.Insts.CoreDefaultDefault.default
  cases gap
  · have tag : r.tag = 254#u8 := by simpa using reset
    simp only [key,bind_ok,Bool.false_eq_true,ite_false,show (r.tag = 254#u8) = True by simp [tag],ite_true]
    apply spec_bind (reset_tag s)
    intro z hz
    step*; split_ifs <;> step*
    all_goals simp_all [lookup,cold,global_simps,wipe]
    all_goals grind
  · simp only [key,bind_ok,ite_true]
    apply spec_bind (gap_reset s)
    intro z hz
    step*; split_ifs <;> step*
    all_goals simp_all [lookup,cold,global_simps,wipe]
    all_goals grind
end ProtocolProof
