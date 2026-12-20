import RuptiCore.Extraction

open Aeneas Aeneas.Std RustM WP rupti_core
set_option maxHeartbeats 1000000
namespace EventProof
open event
deriving instance DecidableEq for event.State
variable {N : Usize}

def occupied (s : Event) : Bool :=
  match s.state with
  | .Recording | .Pending => true
  | _ => false

theorem bounded (p : Pool N) :
    (p.slots.val.filter occupied).length ≤ N.val := by
  simpa using List.length_filter_le occupied p.slots.val

theorem stale (s : Event) (g : U64) (h : g ≠ s.generation) :
    s.accepts g ⦃ b => b = false ⦄ := by
  unfold Event.accepts
  cases s.state <;> simp [Ne.symm h]

theorem fork_reset (s : Event) :
    s.reset ⦃ r => r.generation = s.generation ∧ r.state = State.Free ⦄ := by
  simp [Event.reset, Event.EMPTY]

@[step] theorem acquire (s : Event) (stream : U64) :
    s.acquire stream ⦃ r => r.2.start = s.start ∧ r.2.end = s.end ∧
      (r.1 = true → s.state = State.Free ∧ r.2.state = State.Recording ∧
        r.2.generation.val = s.generation.val + 1) ∧
      (r.1 = false → occupied s = occupied r.2 ∧ r.2.generation = s.generation) ⦄ := by
  unfold Event.acquire
  cases hs : s.state <;> simp [occupied, hs]
  step*

@[step] theorem finish (s : Event) (success : Bool) :
    s.finish success ⦃ r => r.2.start = s.start ∧ r.2.end = s.end ∧
      r.2.generation = s.generation ∧
      (r.1 = true ↔ s.state = State.Recording) ∧
      r.2.state = (if s.state = State.Recording then
        if success then State.Pending else State.Retired else s.state) ⦄ := by
  unfold Event.finish
  cases hs : s.state <;> cases success <;> simp

@[step] theorem harvest (s : Event) (ready error : Bool) :
    s.harvest ready error ⦃ r => r.2.start = s.start ∧ r.2.end = s.end ∧
      r.2.generation = s.generation ∧
      (r.1 = true ↔ s.state = State.Pending ∧ ready ∧ ¬error) ∧
      (r.1 = true → r.2.state = State.Free) ∧
      (s.state = State.Pending → error → r.2.state = State.Retired) ⦄ := by
  unfold Event.harvest
  cases hs : s.state <;> cases ready <;> cases error <;> simp

theorem no_double (s : Event) :
    (do let (a,t) ← s.harvest true false; let (b,_) ← t.harvest true false; ok (a,b))
      ⦃ r => r.1 = true → r.2 = false ⦄ := by
  step*

theorem fork_stale (s : Event) (a b stream : U64) :
    (do let reset ← s.reset
        let (_, next) ← Event.acquire { reset with start := a, «end» := b } stream
        next.accepts s.generation) ⦃ r => r = false ⦄ := by
  simp [Event.reset, Event.EMPTY, Event.acquire, Event.accepts]
  split_ifs <;> simp
  step*

@[step] theorem scan (slots : Aeneas.Std.Array Event N) (stream : U64) (i : Usize)
    (h : i.val ≤ N.val) :
    Pool.reserve_loop slots stream i ⦃ r => r.2.val ≤ N.val ⦄ := by
  unfold Pool.reserve_loop
  apply loop.spec_decr_nat (fun x => N.val - x.2.val) (fun x => x.2.val ≤ N.val)
  · rintro ⟨a,j⟩ hj
    simp only [Pool.reserve_loop.body] at *
    step*
  · exact h

theorem reserve_safe (p : Pool N) (stream every : U64) (enabled : Bool) :
    p.reserve stream every enabled ⦃ r => ∀ i, r.1 = CoreModels.core.option.Option.Some i →
      i.val < N.val ⦄ := by
  unfold Pool.reserve CoreModels.core.num.U64.wrapping_add
    CoreModels.rust_primitives.arithmetic.wrapping_add_u64 CoreModels.core.num.U64.saturating_add
    CoreModels.rust_primitives.arithmetic.saturating_add_u64
  step*

theorem recorded_safe (p : Pool N) (i : Usize) (success : Bool) :
    p.recorded i success ⦃ r => r.1 = true → i.val < N.val ⦄ := by
  unfold Pool.recorded
  step*

theorem query_safe (p : Pool N) (i : Usize) (ready error : Bool) :
    p.query i ready error ⦃ r => r.1 = true → i.val < N.val ∧ ready ∧ ¬error ⦄ := by
  unfold Pool.query
  step*

theorem recycle (s : Event) (stream : U64) :
    (do let (a,t) ← s.acquire stream
        let (b,u) ← t.finish true
        let (c,v) ← u.harvest true false
        ok (a,b,c,v)) ⦃ r => r.1 = true →
          r.2.1 = true ∧ r.2.2.1 = true ∧ r.2.2.2.state = State.Free ∧
          r.2.2.2.generation.val = s.generation.val + 1 ⦄ := by
  step*

end EventProof
