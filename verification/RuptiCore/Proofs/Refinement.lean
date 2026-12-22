import RuptiCore.Proofs.Dispatch
import RuptiCore.Proofs.Completeness
import RuptiCore.Proofs.Lifecycle
import RuptiCore.Proofs.Contracts
import RuptiCore.Proofs.Stack
import RuptiCore.Proofs.Records

open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 4000000
namespace Refinement

/-- One serial lane, one queue and one sampler configuration. Accounting
uses mathematical integers so that a trace can outlive a machine counter. -/
structure State where
  ids : correlation.Stack
  lane : timeline.Fifo
  timer : clock.Clock
  graph : graph.Replay
  contexts : Slice fecs.Context
  capacity : U64
  head : U64
  tail : U64
  attempts : Nat
  drops : Nat
  submitted : Nat
  retired : Nat
  refused : Nat
  cursor : U64
  previous : Array U32 4#usize
  wide : Bool
  partials : Slice pc.Partial
  samples : Array pc.Sample 4#usize
  hot : Slice pc.Hot

def Invariant (s : State) : Prop :=
  RingProof.valid s.capacity s.head s.tail s.attempts s.drops ∧
  ActivityProof.invariant s.lane ∧
  s.submitted = s.retired + s.lane.len.val + s.refused ∧
  (∀ j (hj : j < s.partials.val.length), s.partials.val[j].used.val < (if s.wide then 9 else 8))

inductive TraceOp
  | push (k : Usize) (v : U64)
  | pop (k : Usize)
  | reset
  | encode (work : activity.Work) (start stop : U64) (rc : I32)
  | prepare (u : U64) (w : activity.Work) (last : CoreModels.core.option.Option activity.Work)
  | enqueue
  | retire
  | offer
  | take
  | conflict
  | convert (gpu : U64)
  | replay (armed : Bool)
  | complete (status : I32)
  | switchContext (record : fecs.Record) (gap : Bool)
  | report (words : Slice (Array U64 2#usize)) (get put key : U32) (id : U64)
  | span (available size : U64) (overflow : Bool)
  | deltas (words : Slice U32) (offsets : Array U32 4#usize)
  | validate (profile : pma.ChipProfile) (ops : Slice pma.RegOp)
  | feed (state : pc.Partial) (byte : U8)
  | packet (data : Array U8 32#usize)
  | credit (addr key n active issued : U64)

abbrev Opt := CoreModels.core.option.Option

abbrev Result : TraceOp → Type
  | .push .. => I32 × correlation.Stack
  | .pop .. => (I32 × U64) × correlation.Stack
  | .reset => correlation.Stack
  | .encode .. => Array U64 28#usize
  | .prepare .. => Opt Bool × timeline.Fifo
  | .enqueue | .retire => timeline.Fifo
  | .offer => U64 × Bool
  | .take => U64 × U64
  | .conflict => Unit
  | .convert .. => Opt U64 × clock.Clock
  | .replay .. => graph.Replay
  | .complete .. => I32 × graph.Replay
  | .switchContext .. => Opt (U64 × U64) × Slice fecs.Context
  | .report .. => Opt (U32 × U64 × U64)
  | .span .. => Opt (U64 × U64 × U64)
  | .deltas .. => Opt (Array U32 4#usize) × Array U32 4#usize
  | .validate .. => Bool
  | .feed .. => Opt pc.Sample × pc.Partial
  | .packet .. => Opt (pc.Header × Usize) × Slice pc.Partial × Array pc.Sample 4#usize
  | .credit .. => Slice pc.Hot

def transition (s : State) : (op : TraceOp) → RustM (Result op)
  | .push k v => s.ids.push k v
  | .pop k => s.ids.pop k
  | .reset => s.ids.reset
  | .encode w a b rc => activity.encode w a b rc
  | .prepare u w last => s.lane.prepare u w last
  | .enqueue => s.lane.finish
  | .retire => s.lane.retire s.lane.head
  | .offer => ring.offer s.head s.tail s.capacity
  | .take => ring.take s.head s.tail s.capacity
  | .conflict => ok ()
  | .convert t => s.timer.convert t
  | .replay b => do let g ← s.graph.discard; g.launch b
  | .complete rc => s.graph.complete rc
  | .switchContext r gap => fecs.track s.contexts r gap
  | .report w g p k id => report.consume w g p k id
  | .span a n o => pma.span s.cursor a n o
  | .deltas w o => pma.deltas w s.previous o
  | .validate p ops => pma.validate p ops
  | .feed st byte => st.feed byte s.wide
  | .packet d => pc.packet d s.partials s.wide s.samples
  | .credit p k n a i => pc.add s.hot p k n a i

def commit (s : State) : (op : TraceOp) → Result op → State
  | .push .., r => {s with ids := r.2}
  | .pop .., r => {s with ids := r.2}
  | .reset, r => {s with ids := r}
  | .prepare .., r => {s with lane := r.2}
  | .enqueue, r => {s with lane := r, submitted := s.submitted+1, refused := s.refused + (if s.lane.len.val = 16383 then 1 else 0)}
  | .retire, r => {s with lane := r, retired := s.retired + (s.lane.len.val - r.len.val)}
  | .offer, r => {s with head := r.1, attempts := s.attempts+1, drops := s.drops + r.2.toNat}
  | .take, r => {s with tail := r.1}
  | .conflict, _ => {s with attempts := s.attempts+1, drops := s.drops+1}
  | .convert .., r => {s with timer := r.2}
  | .replay .., r => {s with graph := r}
  | .complete .., r => {s with graph := r.2}
  | .switchContext .., r => {s with contexts := r.2}
  | .span .., r => match r with
    | .None => s
    | .Some (_,_,t) => {s with cursor := t}
  | .deltas .., r => {s with previous := r.2}
  | .packet .., r => {s with partials := r.2.1, samples := r.2.2}
  | .credit .., r => {s with hot := r}
  | _, _ => s

/-- Allowed observations at the interface of each operation. -/
def AbstractProfiler (s : State) : (op : TraceOp) → Result op → Prop
  | .push k v, r => (r.1.val ≠ 0 → r.2 = s.ids) ∧
      (r.1.val = 0 → 0 < k.val ∧ k.val < 6 ∧ StackProof.top r.2 k v ∧
        ∀ j, j ≠ k.val → r.2.heads.val[j]? = s.ids.heads.val[j]?)
  | .pop k, r => (r.1.1.val ≠ 0 → r.2 = s.ids) ∧
      (r.1.1.val = 0 → 0 < k.val ∧ k.val < 6 ∧ StackProof.top s.ids k r.1.2 ∧
        r.2.heads.val[k.val]? = s.ids.links.val[r.2.free.val]? ∧
        ∀ j, j ≠ k.val → r.2.heads.val[j]? = s.ids.heads.val[j]?)
  | .reset, r => r.free.val = 0 ∧ r.used.val = 0 ∧ ∀ k : Nat, 0 < k → k < 6 → r.heads.val[k]? = some 0#u8
  | .encode w a _ _, r => (r.val[0]'(by simp)).val % 4294967296 = w.kind.val ∧
      (w.kind.val = 3 ∨ w.kind.val = 10 → r.val[2]? = some a ∧
       (r.val[3]'(by simp)).val ≥ a.val ∧ (r.val[11]'(by simp)).val / 4294967296 = w.id.val)
  | .prepare u w last, r =>
      r.2.head = s.lane.head ∧ r.2.tail = s.lane.tail ∧ r.2.len = s.lane.len ∧ r.2.chain = false ∧
      (r.1 = .None ↔ s.lane.len.val ≥ 16383) ∧
      (r.1 = .Some true → s.lane.chain ∧ s.lane.stream = u ∧ s.lane.len.val ≠ 0 ∧
        (w.kind.val = 1 ∨ w.kind.val = 2 ∨ w.kind.val = 3 ∨ w.kind.val = 10) ∧
        ∃ prev, last = .Some prev ∧ prev.stream = w.stream ∧
          (prev.kind.val = 1 ∨ prev.kind.val = 2 ∨ prev.kind.val = 3 ∨ prev.kind.val = 10))
  | .enqueue, r => ActivityProof.invariant r ∧ r.head = s.lane.head ∧ r.len.val = min 16383 (s.lane.len.val+1)
  | .retire, r => ActivityProof.invariant r ∧ r.tail = s.lane.tail ∧ (r = s.lane ∨ r.len.val+1 = s.lane.len.val)
  | .offer, r => s.tail.val ≤ r.1.val ∧ r.1.val-s.tail.val ≤ s.capacity.val ∧
      r.1.val + r.2.toNat = s.head.val+1
  | .take, r => s.tail.val ≤ r.1.val ∧ r.1.val ≤ s.head.val ∧ s.head.val-r.1.val ≤ s.capacity.val ∧
      (r.1 = s.tail ∨ (r.1.val = s.tail.val+1 ∧ r.2.val = s.tail.val+s.capacity.val))
  | .conflict, _ => True
  | .convert t, r => s.timer.last.val ≤ r.2.last.val ∧
      (r.1 = .None ↔ s.timer.dg.val = 0 ∨ t.val < s.timer.gpu.val ∨ ClockProof.affine s.timer t ≥ 2^64) ∧
      ∀ v, r.1 = .Some v → v = r.2.last ∧ v.val = max s.timer.last.val (ClockProof.affine s.timer t)
  | .replay b, r => r.pending.val = b.toNat ∧ s.graph.lost.val ≤ r.lost.val
  | .complete rc, r => (rc.val = 600 → r.2 = s.graph) ∧
      (r.1.val = 1 → s.graph.pending.val ≠ 0 ∧ rc.val = 0 ∧ r.2.pending.val = 0)
  | .switchContext v _, r => r.2.val.length = s.contexts.val.length ∧
      ∀ a b, r.1 = .Some (a,b) → a.val ≤ v.timestamp.val ∧ b.val ≤ v.timestamp.val
  | .report w g _ k id, r => ∀ i c t, r = .Some (i,c,t) →
      i ≠ g ∧ c = id ∧ i.val < w.val.length ∧ ∃ v, w.val[g.val]? = some v ∧
        (v.val[0]'(by simp)).val % 2^32 = k.val ∧ v.val[1]? = some t
  | .span a n o, r => (r ≠ .None ↔ ¬o ∧ s.cursor.val < n.val ∧ a.val ≤ n.val) ∧
      ∀ x y t, r = .Some (x,y,t) → o = false ∧ x.val+y.val = a.val ∧
      t.val < n.val ∧ s.cursor.val+x.val ≤ n.val ∧
      (s.cursor.val+a.val = t.val ∨ s.cursor.val+a.val = n.val+t.val)
  | .deltas .., r => (r.1 = .None → r.2 = s.previous) ∧
      ∀ v, r.1 = .Some v → ContractProof.difference s.previous r.2 v 4
  | .validate p ops, b => b = true ↔ 0 < ops.val.length ∧ ops.val.length ≤ 124 ∧ Completeness.prefixOK p ops ops.val.length
  | .feed .., r => r.2.used.val < (if s.wide then 9 else 8) ∧ ∀ v, r.1 = .Some v → SamplingProof.decoded v
  | .packet .., r => r.2.1.val.length = s.partials.val.length ∧
      (∀ j (hj : j < r.2.1.val.length), r.2.1.val[j].used.val < (if s.wide then 9 else 8)) ∧
      ∀ h n, r.1 = .Some (h,n) → h.tpc.val < s.partials.val.length ∧ n.val ≤ 4 ∧ h.len.val ≤ 28
  | .credit .., r => SamplingProof.monotone s.hot r

theorem discard (g : graph.Replay) :
    g.discard ⦃ r => r.pending.val = 0 ∧ g.lost.val ≤ r.lost.val ⦄ := by
  unfold graph.Replay.discard CoreModels.core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
  step*; simp_all [global_simps]; exact PcProof.sat _ _

theorem single (s : State) (op : TraceOp) (h : Invariant s) :
    transition s op ⦃ r => AbstractProfiler s op r ⦄ := by
  obtain ⟨⟨le,bound,_⟩,lane,_,valid⟩ := h
  cases op <;> simp only [transition,AbstractProfiler]
  · exact StackProof.push _ _ _
  · exact StackProof.pop _ _
  · exact ActivityProof.reset _
  · exact RecordProof.encode _ _ _ _
  · exact LifecycleProof.prepare _ _ _ _
  · exact ActivityProof.enqueue _ lane
  · exact ActivityProof.retire _ lane _
  · exact RingProof.offer_safe _ _ _ le bound
  · exact RingProof.take_safe _ _ _ le bound
  · simp
  · exact ContractProof.clock _ _
  · rename_i b
    apply spec_bind (discard _)
    intro g hg
    cases b
    · simp [graph.Replay.launch]
      apply spec_mono (discard _)
      intro t ht
      exact ⟨ht.1,le_trans hg.2 ht.2⟩
    · simp [graph.Replay.launch,hg.2]
  · unfold graph.Replay.complete
    split_ifs <;> simp_all [global_simps]
    apply spec_bind (discard _)
    intros; simp
  · exact ProtocolProof.track _ _ _
  · exact ContractProof.report _ _ _ _ _
  · rename_i a n o
    obtain ⟨v,eq,hv⟩ := spec_imp_exists (BoundaryProof.span s.cursor a n o)
    have splitSpan := DmaProof.span s.cursor a n o
    rw [eq] at splitSpan ⊢
    exact (spec_ok _).mpr ⟨hv,(spec_ok _).mp splitSpan⟩
  · exact ContractProof.deltas _ _ _
  · exact Completeness.validate _ _
  · exact SamplingProof.byte _ _ _
  · exact SamplingProof.packet _ _ _ _ valid
  · exact SamplingProof.hot _ _ _ _ _ _

def Progress (s t : State) : Prop :=
  s.timer.last.val ≤ t.timer.last.val ∧ s.drops ≤ t.drops ∧ s.refused ≤ t.refused ∧
  SamplingProof.monotone s.hot t.hot

theorem preserve (s : State) (op : TraceOp) (r : Result op) (h : Invariant s)
    (a : AbstractProfiler s op r) : Invariant (commit s op r) ∧ Progress s (commit s op r) := by
  obtain ⟨ring,lane,balance,valid⟩ := h
  cases op <;> simp only [AbstractProfiler] at a
  case span =>
    cases r <;> simp [commit,Invariant,Progress,SamplingProof.monotone,ring,lane,balance,valid]
    exact valid
  all_goals simp [commit,Invariant,Progress,SamplingProof.monotone,ring,lane,balance,valid]
  all_goals try exact valid
  all_goals try exact a.1
  all_goals try exact a.2.1
  all_goals try exact a
  case prepare =>
    simp [ActivityProof.invariant,a.1,a.2.1,a.2.2.1]
    exact lane
  case enqueue =>
    refine ⟨a.1,?_⟩
    unfold ActivityProof.invariant at lane
    split_ifs <;> omega
  case retire =>
    refine ⟨a.1,?_⟩
    rcases a.2.2 with h|h
    · rw [h]; simp
    · omega
  all_goals unfold RingProof.valid at *; omega

/-- Typed observations keep returned data and mutated storage together. -/
def run : List TraceOp → State → RustM (List ((op : TraceOp) × Result op) × State)
  | [], s => ok ([],s)
  | op :: xs, s => do
    let r ← transition s op
    let (ys,t) ← run xs (commit s op r)
    ok (⟨op,r⟩ :: ys,t)

inductive Refines : State → List TraceOp → List ((op : TraceOp) × Result op) → State → Prop
  | nil {s} : Refines s [] [] s
  | cons {s t op xs ys} {r : Result op} :
      AbstractProfiler s op r → Invariant (commit s op r) →
      Refines (commit s op r) xs ys t → Refines s (op::xs) (⟨op,r⟩::ys) t

theorem trace (xs : List TraceOp) (s : State) (h : Invariant s) :
    run xs s ⦃ out => Refines s xs out.1 out.2 ∧ Invariant out.2 ∧ Progress s out.2 ⦄ := by
  induction xs generalizing s with
  | nil =>
    simp only [run,spec_ok]
    exact ⟨.nil,h,by simp [Progress,SamplingProof.monotone]⟩
  | cons op xs ih =>
    simp only [run]
    apply spec_bind (single s op h)
    intro r hr
    obtain ⟨hv,hp⟩ := preserve s op r h hr
    apply spec_bind (ih _ hv)
    rintro ⟨ys,t⟩ ⟨path,inv,ht⟩
    apply (spec_ok _).mpr
    refine ⟨.cons hr hv path,inv,le_trans hp.1 ht.1,le_trans hp.2.1 ht.2.1,
      le_trans hp.2.2.1 ht.2.2.1, hp.2.2.2.1.trans ht.2.2.2.1,?_⟩
    intro j hj hk
    have hm : j < (commit s op r).hot.val.length := hp.2.2.2.1 ▸ hj
    exact le_trans (hp.2.2.2.2 j hj hm) (ht.2.2.2.2 j hm hk)
end Refinement

namespace Refinement
theorem plan (kind : I32) (rank n used budget : Usize) :
    graph.plan kind rank n used budget ⦃ r =>
      (r ≠ .None ↔ kind.val = 0 ∧ rank.val < n.val ∧ n.val ≤ 32 ∧
        used.val < budget.val ∧ used.val < n.val) ∧
      ∀ a b c, r = .Some (a,b,c) → a.val = 3*rank.val ∧ b.val = a.val+1 ∧
        c.val = a.val+2 ∧ c.val < 3*n.val ∧ used.val+1 ≤ budget.val ⦄ := by
  unfold graph.plan graph.bracket
  step*; simp_all [global_simps]; scalar_tac

theorem advance (s : Slice U32) (d : U32) :
    graph.advance s d ⦃ r => ∀ i next, r = .Some (i,next) →
      ∃ h : i.val < s.val.length, i.val < 32 ∧ (s.val[i.val]'h &&& (~~~d)) = 0#u32 ∧
      ∃ bit : U32, bit.val = (1 <<< i.val) % U32.size ∧ (d &&& bit) = 0#u32 ∧ next = d ||| bit ⦄ := by
  have scan : graph.ready_loop s d 0#usize ⦃ i =>
      ∀ h : i.val < s.val.length, i.val < 32 →
       (s.val[i.val]'h &&& (~~~d)) = 0#u32 ∧
        ∃ bit : U32, bit.val = (1 <<< i.val) % U32.size ∧ (d &&& bit) = 0#u32 ⦄ := by
    unfold graph.ready_loop
    apply loop.spec_decr_nat (fun i => s.val.length - i.val) (fun _ => True)
    · intro i _
      unfold graph.ready_loop.body CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
      step*
    · trivial
  have ready : graph.ready s d ⦃ r => ∀ i, r = .Some i →
      ∃ h : i.val < s.val.length, i.val < 32 ∧ (s.val[i.val]'h &&& (~~~d)) = 0#u32 ∧
      ∃ bit : U32, bit.val = (1 <<< i.val) % U32.size ∧ (d &&& bit) = 0#u32 ⦄ := by
    unfold graph.ready CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
    apply spec_bind scan
    intro i hi
    step*
  unfold graph.advance
  apply spec_bind ready
  intro r hr
  cases r with
  | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  | some i =>
    obtain ⟨h,lt,deps,bit,eq,free⟩ := hr i rfl
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, global_simps, show ¬ 32 ≤ i.val by omega]
    step*
end Refinement

namespace Refinement
-- Each successor is an actual return of the planner for this source rank.
-- A callback failure aborts the traversal and leaves a finite prefix.
inductive Splice (n budget : Usize) : Nat → Nat → List Nat → Prop where
  | start : Splice n budget 0 0 []
  | skip {i u : Usize} {k : I32} {xs} (prev : Splice n budget i.val u.val xs)
      (call : graph.plan k i n u budget = ok .None) :
      Splice n budget (i.val+1) u.val xs
  | pair {i u : Usize} {k : I32} {xs} {a b c : Usize} (prev : Splice n budget i.val u.val xs)
      (call : graph.plan k i n u budget = ok (.Some (a,b,c))) :
      Splice n budget (i.val+1) (u.val+1) (a.val :: b.val :: c.val :: xs)

theorem brackets {n budget rank used slots} (h : Splice n budget rank used slots) :
    used ≤ budget.val ∧ slots.length = 3*used ∧ slots.Nodup ∧
    ∀ x ∈ slots, x < 3*rank ∧ x < 3*n.val := by
  induction h with
  | start => simp
  | skip prev call ih =>
    refine ⟨ih.1,ih.2.1,ih.2.2.1,fun x hx => ?_⟩
    have := ih.2.2.2 x hx
    omega
  | @pair i u k xs a b c prev call ih =>
    have spec := plan k i n u budget
    rw [call] at spec
    obtain ⟨aa,bb,cc,hi,limit⟩ := ((spec_ok _).mp spec).2 a b c rfl
    obtain ⟨_,len,unique,bound⟩ := ih
    refine ⟨limit,by simp; omega,?_,?_⟩
    · have out : ∀ x : Nat, 3*i.val ≤ x → x ∉ xs := by
        intro x le hx
        have := bound x hx
        omega
      simp only [List.nodup_cons,List.mem_cons]
      grind
    · intro x hx
      simp only [List.mem_cons] at hx
      grind

end Refinement

namespace Refinement
abbrev Triple := Usize × Usize × Usize
def emit (p : Opt Triple) (xs : List Nat) :=
  match p with
  | .None => xs
  | .Some (a,b,c) => a.val :: b.val :: c.val :: xs

-- A successful call carries the exact Kahn choice and the planner result.
theorem spliceStep (s : Slice U32) (k : Array I32 32#usize) (d : U32) (i u b : Usize) :
    graph.splice_step s k d i u b ⦃ r => ∀ j t v p, r = .Some (j,t,v,p) →
      i.val < 32 ∧ graph.advance s d = ok (.Some (j,t)) ∧
      ∃ kind, k.val[j.val]? = some kind ∧ graph.plan kind i s.len u b = ok p ∧
        v.val = match p with | .None => u.val | .Some _ => u.val+1 ⦄ := by
  obtain ⟨a,ha,qa⟩ := spec_imp_exists (advance s d)
  unfold graph.splice_step core.slice.Slice.len rust_primitives.slice.slice_length
  cases a with
  | none => simp [ha,core.option.Option.Insts.CoreOpsTry_traitTry.branch,core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  | some a =>
    obtain ⟨j,t⟩ := a
    obtain ⟨_,lt,_⟩ := qa j t rfl
    simp [ha,core.option.Option.Insts.CoreOpsTry_traitTry.branch,core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,global_simps,show ¬32 ≤ j.val by omega]
    split_ifs <;> try simp
    have idx : k.index_usize j ⦃ w => k.val[j.val]? = some w ⦄ := by
      unfold Array.index_usize
      step*; simp_all
    apply spec_bind idx
    intro w hw
    obtain ⟨p,hp,_⟩ := spec_imp_exists (plan w i s.len u b)
    cases p <;> simp [hp] <;> step*

structure Prefix where
  rank : Usize
  used : Usize
  mask : U32
  slots : List Nat

def spliceFold (s : Slice U32) (k : Array I32 32#usize) (b : Usize) :
    Nat → Prefix → RustM Prefix
  | 0, q => ok q
  | fuel+1, q => do
    let r ← graph.splice_step s k q.mask q.rank q.used b
    match r with
    | .None => ok q
    | .Some (_,t,v,p) =>
      let i ← q.rank + 1#usize
      spliceFold s k b fuel ⟨i,v,t,emit p q.slots⟩

theorem splicePrefix (s : Slice U32) (k : Array I32 32#usize) (b : Usize) (fuel : Nat) (q : Prefix)
    (prev : Splice s.len b q.rank.val q.used.val q.slots) :
    spliceFold s k b fuel q ⦃ r => Splice s.len b r.rank.val r.used.val r.slots ⦄ := by
  induction fuel generalizing q with
  | zero => simpa [spliceFold]
  | succ fuel ih =>
    simp only [spliceFold]
    apply spec_bind (spliceStep _ _ _ _ _ _)
    intro r hr
    cases r with
    | none => exact (spec_ok _).mpr prev
    | some y =>
      obtain ⟨j,t,v,p⟩ := y
      obtain ⟨lt,_,kind,_,call,count⟩ := hr j t v p rfl
      have inc : (q.rank + 1#usize : RustM Usize) ⦃ i => i.val = q.rank.val+1 ⦄ := by step*
      apply spec_bind inc
      intro i hi
      apply ih
      dsimp
      rw [hi,count]
      cases p with
      | none => exact .skip prev call
      | some triple =>
        obtain ⟨a,m,z⟩ := triple
        exact .pair prev call

def splice (s : Slice U32) (k : Array I32 32#usize) (b : Usize) :=
  spliceFold s k b s.val.length ⟨0#usize,0#usize,0#u32,[]⟩

theorem constructs (s : Slice U32) (k : Array I32 32#usize) (b : Usize) :
    splice s k b ⦃ r => Splice s.len b r.rank.val r.used.val r.slots ∧
      r.used.val ≤ b.val ∧ r.slots.length = 3*r.used.val ∧ r.slots.Nodup ∧
      ∀ x ∈ r.slots, x < 3*r.rank.val ∧ x < 3*s.len.val ⦄ := by
  unfold splice
  apply spec_mono (splicePrefix _ _ _ _ _ .start)
  exact fun _ h => ⟨h, brackets h⟩

theorem instantiate (s : graph.Replay) (x : U64) :
    s.instantiate x ⦃ r => (r.1 ↔ x ≠ 0#u64 ∧ s.owner ≠ 0#u64 ∧ s.exec = 0#u64 ∧ s.pending = 0#u64) ∧
      (r.1 → r.2 = {s with exec := x}) ∧ (¬r.1 → r.2 = s) ⦄ := by
  unfold graph.Replay.instantiate
  split_ifs <;> simp_all [global_simps]
  scalar_tac

theorem reclaim (s : graph.Replay) (pid : U64) :
    s.reclaim pid ⦃ b => b ↔ pid ≠ 0#u64 ∧ s.owner = pid ∧ s.exec = 0#u64 ∧ s.pending = 0#u64 ⦄ := by
  unfold graph.Replay.reclaim
  split_ifs <;> simp_all

theorem lifecycle (s : graph.Replay) (pid x : U64) (free : s.owner = 0#u64)
    (idle : s.pending = 0#u64) (empty : s.exec = 0#u64) (p : pid ≠ 0#u64) (e : x ≠ 0#u64) :
    (do let (_,a) ← s.claim pid
        let (_,b) ← a.instantiate x
        let c ← b.launch true
        let (_,d) ← c.complete 600#i32
        let early ← d.reclaim pid
        let (_,f) ← d.complete 0#i32
        let live ← f.reclaim pid
        let t ← f.destroy true
        let allowed ← t.reclaim pid
        let z ← t.release true
        ok (early,live,allowed,z)) ⦃ r => r = (false,false,true,s) ⦄ := by
  simp [graph.Replay.claim,graph.Replay.instantiate,graph.Replay.launch,graph.Replay.complete,
    graph.Replay.reclaim,graph.Replay.destroy,graph.Replay.discard,graph.Replay.release,free,idle,empty,p,e]
  cases s
  simp_all
end Refinement

namespace Refinement

def EdgeSafe (p : Array U64 96#usize) (n : Usize) (a b : U64) (r : Opt (Usize × Usize × Bool)) :=
  ∀ x y link, r = .Some (x,y,link) →
      x.val < y.val ∧ y.val < 3*n.val ∧
      ∃ i j, p.val[3*i+1]? = some a ∧ p.val[3*j+1]? = some b ∧
        3*i+1 ≤ x.val ∧ x.val ≤ 3*i+2 ∧ 3*j ≤ y.val ∧ y.val ≤ 3*j+1 ∧
        (link ↔ x.val = 3*i+2 ∨ y.val = 3*j)

theorem spliceEdge (p : Array U64 96#usize) (slots : Array graph.Slot 32#usize) (n : Usize) (a b : U64) :
    graph.splice_edge p slots n a b ⦃ r => EdgeSafe p n a b r ⦄ := by
  obtain ⟨l,hl,ql⟩ := spec_imp_exists (DispatchProof.rank p a)
  obtain ⟨r,hr,qr⟩ := spec_imp_exists (DispatchProof.rank p b)
  unfold graph.splice_edge
  cases l <;> cases r <;> simp [hl,hr,core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  all_goals try solve | simp [EdgeSafe]
  rename_i i j
  obtain ⟨hi,src⟩ := ql i rfl
  obtain ⟨hj,bj⟩ := qr j rfl
  split_ifs <;> try solve | simp [EdgeSafe]
  have idx (v : Usize) (lt : v.val < 32) : slots.index_usize v ⦃ w => slots.val[v.val]? = some w ⦄ := by
    unfold Array.index_usize
    step*; simp_all
  apply spec_bind (idx i hi)
  intro u _
  apply spec_bind (idx j hj)
  intro w _
  apply spec_bind (DmaProof.bridge _ _ _ _ _)
  intro opt h
  cases opt with
  | none => simp [EdgeSafe]
  | some pair =>
    obtain ⟨x,y⟩ := pair
    have post := h x y rfl
    simp
    split <;> simp only [spec_ok] <;> unfold EdgeSafe <;> intro x' y' link eq <;> cases eq
    all_goals
      refine ⟨post.2.2.2.1,by omega,i.val,j.val,src,bj,?_⟩
      split_ifs at * <;> simp_all [global_simps]
end Refinement

namespace Refinement

-- The registry owns two handles per selected rank, a completion and
-- at most one private reference. The caller's epoch is never released.
theorem eventBudget (s : Slice U32) (k : Array I32 32#usize) (b : Usize) (privateRef : Bool) :
    splice s k b ⦃ r => r.used.val ≤ 32 ∧ r.used.val ≤ b.val ∧
      2*r.used.val + 1 + privateRef.toNat ≤ 66 ⦄ := by
  have limit {n budget rank used slots} (h : Splice n budget rank used slots) : used ≤ 32 := by
    induction h with
    | start => decide
    | skip _ _ ih => exact ih
    | @pair i u kind xs a m z _ call _ =>
      have spec := plan kind i n u budget
      rw [call,spec_ok] at spec
      have := spec.1.mp (by simp)
      omega
  apply spec_mono (constructs s k b)
  intro r hr
  have count := limit hr.1
  exact ⟨count,hr.2.1,by cases privateRef <;> simp <;> omega⟩

def teardown (s : graph.Replay) (pid : U64) (driver freed : Bool) := do
  let t ← s.destroy driver
  let allowed ← t.reclaim pid
  if allowed then
    let z ← t.release freed
    ok (allowed,z)
  else ok (allowed,t)

theorem teardownSafe (s : graph.Replay) (pid : U64) (driver freed : Bool)
    (owner : s.owner = pid) (localPid : pid ≠ 0#u64) (live : s.exec ≠ 0#u64) :
    teardown s pid driver freed ⦃ r =>
      r.1 = driver ∧ (¬driver → r.2 = s) ∧
      (r.1 → r.2.pending = 0#u64 ∧ r.2.exec = 0#u64) ∧
      r.2.owner = (if driver && freed then 0#u64 else pid) ⦄ := by
  unfold teardown
  cases driver <;> cases freed <;> by_cases idle : s.pending = 0#u64 <;>
    simp [graph.Replay.destroy,graph.Replay.discard,graph.Replay.reclaim,graph.Replay.release,
      CoreModels.core.num.U64.saturating_add,rust_primitives.arithmetic.saturating_add_u64,
      idle,owner,localPid,live]
end Refinement
