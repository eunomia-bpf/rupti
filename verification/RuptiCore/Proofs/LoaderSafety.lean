import RuptiCore.Proofs.Concurrency

namespace LoaderSafety

inductive Library where | shim | runtime | driver | cupti
  deriving DecidableEq

abbrev Ptr := { x : Nat // 0 < x }
inductive Phase where
  | uninit | resolving | resolved (p : Ptr) | unavailable

-- One cache per lookup site, shared across threads. The recursion bit is
-- common to all sites on a given thread. A miss leaves the cache empty.
structure State where
  cache : Nat → Option Ptr
  busy : Nat → Bool
  missed : Nat → Bool
  loaded : Library → Bool

-- The loader supplies candidates, never a reference into an unloaded DSO.
-- A local handle is tried only when RTLD_NEXT found no definition.
structure Lookup where
  next : Option Ptr
  localHandle : Option Ptr
  pinned : Ptr → Bool

def resolve (l : Lookup) : Option Ptr :=
  (l.next.or l.localHandle).filter l.pinned

theorem pinned_target (l : Lookup) (p : Ptr) (h : resolve l = some p) :
    l.pinned p ∧ (l.next = some p ∨ (l.next = none ∧ l.localHandle = some p)) := by
  cases hn : l.next <;> cases hl : l.localHandle <;> simp [resolve,hn,hl,Option.filter] at h ⊢ <;> grind

def initial : State := ⟨fun _ => none, fun _ => false, fun _ => false, fun _ => false⟩

def phase (s : State) (t k : Nat) : Phase :=
  match s.cache k with
  | some p => .resolved p
  | none => if s.busy t then .resolving else if s.missed k then .unavailable else .uninit

inductive Decision where | forward (p : Ptr) | absent | lookup
  deriving DecidableEq

def call (s : State) (t k : Nat) (closed : Bool) : Decision :=
  match s.cache k with
  | some p => .forward p
  | none => if s.busy t || closed then .absent else .lookup

inductive Action where
  | constructor (lib : Library)
  | dlopen (lib : Library)
  | enter (t k : Nat) (closed : Bool)
  | finish (t k : Nat) (pinned : Option Ptr)

def advance (s : State) : Action → State
  | .constructor lib | .dlopen lib => { s with loaded := Function.update s.loaded lib true }
  | .enter t k closed =>
    if call s t k closed = .lookup then { s with busy := Function.update s.busy t true } else s
  | .finish t k pinned =>
    if s.busy t then
      { s with busy := Function.update s.busy t false
               cache := Function.update s.cache k ((s.cache k).or pinned)
               missed := Function.update s.missed k pinned.isNone }
    else s

theorem recursive_pass (s : State) (t k : Nat) (closed : Bool) (guard : s.busy t = true) :
    call s t k closed ≠ .lookup ∧ advance s (.enter t k closed) = s := by
  cases e : s.cache k <;> simp [advance,call,e,guard]

theorem depth_one {s : State} {t k : Nat} {b : Bool} (h : call s t k b = .lookup)
    (other : Nat) : call (advance s (.enter t k b)) t other false ≠ .lookup := by
  apply (recursive_pass _ _ _ _ _).1
  simp [advance,h]

theorem cached (s : State) (t k : Nat) (closed : Bool) (p : Ptr) (h : s.cache k = some p) :
    phase s t k = .resolved p ∧ call s t k closed = .forward p ∧
    advance s (.enter t k closed) = s := by simp [phase,call,advance,h]

theorem stable {s : State} {k p} (h : s.cache k = some p) (op : Action) :
    (advance s op).cache k = some p := by
  cases op with
  | finish t j cand =>
    by_cases same : k = j
    · subst j; simp [advance]; split <;> simp [h]
    · simp [advance]; split <;> simp [same,h]
  | enter t j closed => simp [advance]; split <;> exact h
  | _ => exact h

theorem arbitrary_order {s : State} {k p} (h : s.cache k = some p)
    (xs : List Action) (t : Nat) (b : Bool) :
    call (xs.foldl advance s) t k b = .forward p := by
  induction xs generalizing s with
  | nil => simp [call,h]
  | cons op xs ih => exact ih (stable h op)

theorem before_init (t k : Nat) : call initial t k false = .lookup := rfl

theorem retry {s : State} {t k} (empty : s.cache k = none) (busy : s.busy t = true)
    (lib : Library) :
    let failed := advance s (.finish t k none)
    phase failed t k = .unavailable ∧ call (advance failed (.dlopen lib)) t k false = .lookup := by
  simp [advance,phase,call,busy,empty]

theorem publish {s : State} {t k} (empty : s.cache k = none) (busy : s.busy t = true)
    (p : Ptr) : phase (advance s (.finish t k (some p))) t k = .resolved p := by
  simp [advance,phase,busy,empty]

-- Rank counts remaining shim actions, assuming the external lookup returns.
def cost (s : State) (t k : Nat) : Nat := if call s t k false = .lookup then 2 else 1

theorem termination (s : State) (t k j : Nat) (lookup : call s t k false = .lookup) :
    cost (advance s (.enter t k false)) t j < cost s t k := by
  simp [cost,lookup,depth_one lookup j]

theorem constructor_order (s : State) (libs : List Library) (t k : Nat) (b : Bool) :
    call ((libs.map Action.constructor).foldl advance s) t k b = call s t k b := by
  induction libs generalizing s with
  | nil => rfl
  | cons lib libs ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    rfl

theorem nested_trace (s : State) (t : Nat) (keys : List Nat) (busy : s.busy t = true) :
    (keys.map (fun k => Action.enter t k false)).foldl advance s = s := by
  induction keys with
  | nil => rfl
  | cons k keys ih => rw [List.map_cons,List.foldl_cons,(recursive_pass _ _ _ _ busy).2,ih]

end LoaderSafety
