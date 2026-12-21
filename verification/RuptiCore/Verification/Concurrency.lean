import RuptiCore.Verification.WeakMemory

namespace WeakMemory

variable {E : Type} {g : Graph E} {m : Arch}

-- Modification order of the single users word. A failed admission after
-- closure still has an increment and a matching decrement. Keep those
-- outstanding retries separate from calls that can access storage.
structure Gate where
  active : List ThreadId
  retries : Nat
  finalizing : Bool
  exiting : Bool

def Gate.count (s : Gate) := s.active.length + s.retries
def Gate.word (s : Gate) := s.count + s.finalizing.toNat * 2^30 + s.exiting.toNat * 2^31
def Gate.canClose (s : Gate) := s.word = 0
def Gate.safe (s : Gate) := s.finalizing = true → s.active = []

inductive Update (s : Gate) (t : ThreadId) : Gate → Prop where
  | enter (openF : s.finalizing = false) (openX : s.exiting = false) :
      Update s t {s with active := t :: s.active}
  | denied (closed : s.finalizing || s.exiting) :
      Update s t {s with retries := s.retries+1}
  | undo (pos : 0 < s.retries) : Update s t {s with retries := s.retries-1}
  | finish (owns : t ∈ s.active) : Update s t {s with active := s.active.erase t}
  | close (zero : s.canClose) : Update s t {s with finalizing := true}
  | reopen (held : s.finalizing) : Update s t {s with finalizing := false}
  | exit : Update s t {s with exiting := true}

inductive History (g : Graph E) : E → Gate → Prop where
  | initial (e : E) (zero : g.val e = 0) : History g e ⟨[],0,false,false⟩
  | step {s u a b} (past : History g a s) (next : rmw g a b)
      (action : Update s (g.thread b) u) (room : u.count < 2^30)
      (result : g.val b = u.word) : History g b u

theorem emptyGate {s : Gate} (zero : s.canClose) : s.active = [] := by
  unfold Gate.canClose Gate.word Gate.count at zero
  apply List.length_eq_zero_iff.mp
  omega

theorem invariant {s : Gate} {a} (h : History g a s) :
    s.safe ∧ g.val a = s.word ∧ s.count < 2^30 := by
  induction h with
  | initial _ zero => exact ⟨by simp [Gate.safe],zero,by decide⟩
  | step _ _ action room result ih =>
    refine ⟨?_,result,room⟩
    have ok := ih.1
    unfold Gate.safe at *
    cases action with
    | close zero => have h := emptyGate zero; exact fun _ => h
    | finish owns => exact fun hf => False.elim (by rw [ok hf] at owns; cases owns)
    | enter hf _ => simp [hf]
    | reopen => simp
    | _ => exact ok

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

-- The child handler latches the flag. Inherited forwarding targets are
-- external calls. Only profiler-issued effects are represented here.
inductive Request where | observe | resolve | finalize | flush | fork

def childStep (s : Bool × List Request) (op : Request) : Bool × List Request :=
  if s.1 then s else match op with
  | .fork => (true,s.2)
  | _ => (false,op :: s.2)

theorem forked (xs : List Request) (effects : List Request) :
    (Request.fork :: xs).foldl childStep (false,effects) = (true,effects) := by
  change xs.foldl childStep (true,effects) = _
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

end WeakMemory
