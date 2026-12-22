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

namespace WeakMemory
open Aeneas Aeneas.Std RustM WP rupti_core
variable {E : Type} {g : Graph E}

-- The operands come from the same entry points as the C11 RMWs.
inductive Shim (g : Graph E) (s : Gate) (a b : E) : Gate → Prop where
  | enter (acq : g.acq b) (rel : g.rel b) (call : CAS false (g.val a) (g.val b)) :
      Shim g s a b {s with active := g.thread b :: s.active}
  | close (acq : g.acq b) (rel : g.rel b) (call : CAS true (g.val a) (g.val b)) :
      Shim g s a b {s with finalizing := true}
  | finish (rel : g.rel b) (owns : g.thread b ∈ s.active) {arg : U32}
      (operand : ring.gate_operand 0#u32 = ok arg) (sub : g.val b = g.val a - arg.val) :
      Shim g s a b {s with active := s.active.erase (g.thread b)}
  | reopen (acq : g.acq b) (rel : g.rel b) (held : s.finalizing) {arg : U32}
      (operand : ring.gate_operand 1#u32 = ok arg) (clear : g.val b = g.val a &&& arg.val) :
      Shim g s a b {s with finalizing := false}
  | shutdown (acq : g.acq b) (rel : g.rel b) {arg : U32}
      (operand : ring.gate_operand 2#u32 = ok arg) (set : g.val b = g.val a ||| arg.val) :
      Shim g s a b {s with exiting := true}

theorem operands : ring.gate_operand 0#u32 = ok 1#u32 ∧
    ring.gate_operand 1#u32 = ok 3221225471#u32 ∧
    ring.gate_operand 2#u32 = ok 2147483648#u32 := ⟨rfl,rfl,rfl⟩

private theorem sameReturn {a b : U32} (h : ok a = ok b) : a = b := by
  have eq : ok a ⦃ y => y = a ⦄ := (spec_ok _).mpr rfl
  rw [h,spec_ok] at eq
  exact eq.symm

theorem shimStep {s u : Gate} {a b : E} (past : History g a s) (op : Shim g s a b u) :
    Update s (g.thread b) (g.val a) (g.val b) u := by
  obtain ⟨safe,word,bound⟩ := invariant past
  cases op with
  | enter _ _ call => exact .enter call
  | close _ _ call => exact .close call
  | finish _ own arg sub =>
    apply Update.finish own
    rw [operands.1] at arg
    have val := sameReturn arg
    rw [sub,← val]
    rfl
  | reopen _ _ held arg clear =>
    apply Update.reopen held
    rw [operands.2.1] at arg
    have val := sameReturn arg
    rw [clear,word,← val]
    have empty := safe held
    cases hx : s.exiting <;> simp [Gate.word,Gate.count,held,empty,hx]
  | shutdown _ _ arg set =>
    apply Update.exit
    rw [operands.2.2] at arg
    have val := sameReturn arg
    rw [set,word,← val]
    let low := s.count + s.finalizing.toNat * 2^30
    have lt : low < 2^31 := by
      unfold low
      cases s.finalizing <;> simp <;> omega
    have mask := Nat.or_two_pow_eq_add_of_lt lt
    change (low + s.exiting.toNat * 2^31) ||| 2^31 = _
    cases hx : s.exiting
    · simpa [Gate.word,hx,low] using mask
    · simp only [Bool.toNat_true,one_mul,ite_true,Gate.word,hx]
      change (low + 2^31) ||| 2^31 = low + 2^31
      rw [← mask,Nat.or_assoc,Nat.or_self]

inductive ShimHistory (g : Graph E) : E → Gate → Prop where
  | zero (a : E) (init : g.val a = 0) : ShimHistory g a ⟨[],false,false⟩
  | step {a b s u} (past : ShimHistory g a s) (next : rmw g a b)
      (call : Shim g s a b u) : ShimHistory g b u

theorem shimHistory {a s} (h : ShimHistory g a s) : History g a s := by
  induction h with
  | zero a init => exact .initial a init
  | step _ next call ih => exact .step ih next (shimStep ih call)

theorem shutdownClosed {a b s u} (h : ShimHistory g a s) (closed : s.exiting)
    (op : Shim g s a b u) :
    u.exiting ∧ u.count ≤ s.count ∧ ∀ t, t ∈ u.active → t ∈ s.active := by
  have word := (invariant (shimHistory h)).2.1
  have high : 2^31 ≤ g.val a := by simp [word,Gate.word,closed]
  cases op with
  | enter _ _ call | close _ _ call => have := call.effect; omega
  | finish _ owns _ _ =>
    exact ⟨closed, by simp [Gate.count,List.length_erase_of_mem owns],fun _ mem => List.mem_of_mem_erase mem⟩
  | _ => simp [Gate.count,closed]

theorem forkHandler (e u : U32) (registered child : Bool) (requests : List Bool) :
    ring.fork_event e registered child ⦃ epoch =>
      (registered ∧ ¬child → epoch = e) ∧
      (¬registered ∨ child → epoch = CoreModels.core.num.U32.MAX ∧
        requests.foldlM (fun word close => ring.gate word close epoch) u = ok u) ⦄ := by
  have h := forked e requests u
  simp [ring.fork_gen] at h
  cases registered <;> cases child <;> simp [ring.fork_event,ring.fork_gen,h]
end WeakMemory

namespace WeakMemory
open Aeneas Aeneas.Std RustM WP rupti_core

theorem callback (u e : U32) :
    ring.callback_open u e ⦃ allowed =>
      allowed ↔ u.val < 2^31 ∧ e ≠ CoreModels.core.num.U32.MAX ⦄ := by
  unfold ring.callback_open
  step*

theorem noCallback {E : Type} {g : Graph E} {a s} (h : ShimHistory g a s)
    (u e : U32) (read : u.val = g.val a) (terminal : s.exiting ∨ e = CoreModels.core.num.U32.MAX) :
    ring.callback_open u e ⦃ allowed => allowed = false ⦄ := by
  apply spec_mono (callback u e)
  intro allowed ha
  apply Bool.eq_false_iff.mpr
  intro yes
  have exit := terminal.resolve_right (ha.mp yes).2
  have bound := (ha.mp yes).1
  rw [read,(invariant (shimHistory h)).2.1] at bound
  simp [Gate.word,exit] at bound

theorem finishCount {E : Type} {g : Graph E} {a s} (h : ShimHistory g a s)
    (t : ThreadId) (owns : t ∈ s.active) :
    ring.gate_operand 0#u32 ⦃ arg =>
      let u := {s with active := s.active.erase t}
      arg.val ≤ g.val a ∧ g.val a - arg.val = u.word ∧ u.count + 1 = s.count ⦄ := by
  rw [operands.1,spec_ok]
  have pos := List.length_pos_of_mem owns
  simp [Gate.count,Gate.word,(invariant (shimHistory h)).2.1,List.length_erase_of_mem owns]
  omega
end WeakMemory
