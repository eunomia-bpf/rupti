import RuptiCore.Verification.WeakMemory

namespace WeakMemory

variable {E : Type} {g : Graph E} {m : Arch}

-- A successful native compare-exchange observes the previous users word.
-- Failed and denied calls make no modification to that word.
open Aeneas Aeneas.Std RustM WP rupti_core
structure Gate where
  active : List ThreadId
  finalizing : Bool
  exiting : Bool

def Gate.count (s : Gate) := s.active.length
def Gate.word (s : Gate) := s.count + s.finalizing.toNat * 2^30 + s.exiting.toNat * 2^31
def Gate.safe (s : Gate) := s.finalizing = true → s.active = []

def CAS (close : Bool) (before after : Nat) : Prop :=
  ∃ u e r : U32, u.val = before ∧ ring.gate u close e = ok r ∧ r ≠ u ∧ r.val = after

theorem CAS.effect {close a b} (h : CAS close a b) :
    a < 2^30-1 ∧ (close → a = 0) ∧ b = if close then 2^30 else a+1 := by
  obtain ⟨u,e,r,rfl,call,changed,rfl⟩ := h
  have spec := Concurrency.admission u e close
  rw [call] at spec
  obtain ⟨iff,write⟩ := (spec_ok _).mp spec
  exact ⟨(iff.mp changed).2.1,(iff.mp changed).2.2,write changed⟩

inductive Update (s : Gate) (t : ThreadId) (a b : Nat) : Gate → Prop where
  | enter (call : CAS false a b) : Update s t a b {s with active := t :: s.active}
  | finish (owns : t ∈ s.active) (sub : b = a-1) : Update s t a b {s with active := s.active.erase t}
  | close (call : CAS true a b) : Update s t a b {s with finalizing := true}
  | reopen (held : s.finalizing) (clear : b = a-2^30) : Update s t a b {s with finalizing := false}
  | exit (set : b = if s.exiting then a else a+2^31) : Update s t a b {s with exiting := true}

inductive History (g : Graph E) : E → Gate → Prop where
  | initial (e : E) (zero : g.val e = 0) : History g e ⟨[],false,false⟩
  | step {s u a b} (past : History g a s) (next : rmw g a b)
      (action : Update s (g.thread b) (g.val a) (g.val b) u) : History g b u

theorem emptyGate {s : Gate} (zero : s.word = 0) : s.active = [] := by
  unfold Gate.word Gate.count at zero
  apply List.length_eq_zero_iff.mp
  omega

theorem invariant {s : Gate} {a} (h : History g a s) :
    s.safe ∧ g.val a = s.word ∧ s.count < 2^30 := by
  induction h with
  | initial _ zero => exact ⟨by simp [Gate.safe],zero,by decide⟩
  | @step s u a b past next action ih =>
    obtain ⟨safe,val,bound⟩ := ih
    cases action with
    | enter call =>
      have h := call.effect
      cases hf : s.finalizing <;> cases hx : s.exiting <;>
        simp [Gate.safe,Gate.word,Gate.count,hf,hx] at * <;> omega
    | close call =>
      have h := call.effect
      have empty := emptyGate (val.symm.trans (h.2.1 rfl))
      cases hx : s.exiting <;> simp [Gate.safe,Gate.word,Gate.count,empty,hx] at * <;> omega
    | finish owns sub =>
      have pos := List.length_pos_of_mem owns
      refine ⟨fun hf => False.elim (by rw [safe hf] at owns; cases owns),?_⟩
      simp only [Gate.word,Gate.count,List.length_erase_of_mem owns] at *
      omega
    | reopen held clear =>
      simp [Gate.safe,Gate.word,Gate.count,held] at *
      omega
    | exit set =>
      refine ⟨safe,?_,bound⟩
      cases hx : s.exiting <;> simp [Gate.word,Gate.count,hx] at * <;> omega

theorem noReclaim (v : Valid g m) {s : Gate} {a b t} (h : History g a s)
    (active : t ∈ s.active) (next : rmw g a b) :
    s.finalizing = false ∧ g.input b ≠ 0 := by
  obtain ⟨ok,val,_⟩ := invariant h
  have ne : s.active ≠ [] := by intro e; simp [e] at active
  refine ⟨Bool.eq_false_iff.mpr (fun yes => ne (ok yes)),?_⟩
  rw [← (v.typed next.1).2.2.2,val]
  exact fun zero => ne (emptyGate zero)

theorem reclaimOrder (m : Arch) {x a b c y : E} (work : po g x a)
    (release : g.rel a) (seq : Sequence g a b) (last : rmw g b c)
    (acq : g.acq c) (cleanup : po g c y) :
    order g m x y := by
  exact concat (fenced m ⟨work,.inl release⟩)
    (concat (sync m (.inl ⟨⟨b,seq,last.1⟩,release,acq⟩)) (fenced m ⟨cleanup,.inr (.inl acq)⟩))

-- An interrupt can arrive at every position, including within another
-- interrupt. The TLS guard is held for the whole outer frame.
open Redlines

theorem interrupts (s : Frame) (xs : List Operation) :
    xs.foldl step (Redlines.guard s) =
    (xs.filter (fun op => match op with | .asyncSignal => false | _ => true)).foldl step (Redlines.guard s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons op xs ih =>
    have keep : Redlines.guard (step (Redlines.guard s) op) = step (Redlines.guard s) op := by
      by_cases small : s.depth < 64 <;> cases op <;> simp [Redlines.guard,step,notify,small]
    rw [List.foldl_cons, ← keep, ih, keep]
    cases op <;> simp [Redlines.guard,step]; rfl

-- After the child handler every subsequent admission or drain is a no-op.
theorem forked (e : U32) (xs : List Bool) (u : U32) :
    ring.fork_gen e true ⦃ epoch => epoch = CoreModels.core.num.U32.MAX ∧
      xs.foldlM (fun word close => ring.gate word close epoch) u = ok u ⦄ := by
  unfold ring.fork_gen
  simp only [ite_true, spec_ok, true_and]
  induction xs with
  | nil => rfl
  | cons close rest ih =>
    simp [List.foldlM,ring.gate] at ih ⊢
    exact ih

end WeakMemory
