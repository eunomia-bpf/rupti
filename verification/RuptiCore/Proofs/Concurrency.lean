import RuptiCore.Proofs.Completeness

namespace Concurrency

-- Tickets are absolute turns. A slot remains owned even after tail advances.
inductive Phase where
  | free (next : Nat)
  | writing (ticket thread words : Nat)
  | ready (ticket : Nat)
  | reading (ticket thread words : Nat)
  deriving DecidableEq

structure State where
  head : Nat
  tail : Nat
  attempts : Nat
  dropped : Nat
  slot : Nat → Phase

def init : State := ⟨0,0,0,0,Phase.free⟩

def put (s : State) (i : Nat) (p : Phase) : State :=
  { s with slot := Function.update s.slot i p }

-- CAS compares against the sampled cursor, even after arbitrary preemption.
-- A rejected offer, stale load or lost CAS is a single failed attempt.
inductive Step (n : Nat) (s : State) : State → Prop where
  | claim (p t : Nat) (wins : p = s.head) (room : p < s.tail+n)
      (nowrap : p+n < 2^64) (free : s.slot (p%n) = .free p) :
      Step n s { put s (p%n) (.writing p t 0) with head := p+1, attempts := s.attempts+1 }
  | write (p t i : Nat) (owner : s.slot (p%n) = .writing p t i) (bound : i < 8) :
      Step n s (put s (p%n) (.writing p t (i+1)))
  | publish (p t : Nat) (full : s.slot (p%n) = .writing p t 8) :
      Step n s (put s (p%n) (.ready p))
  | take (p t : Nat) (wins : p = s.tail) (live : p < s.head)
      (acquire : s.slot (p%n) = .ready p) :
      Step n s { put s (p%n) (.reading p t 0) with tail := p+1 }
  | read (p t i : Nat) (owner : s.slot (p%n) = .reading p t i) (bound : i < 8) :
      Step n s (put s (p%n) (.reading p t (i+1)))
  | recycle (p t : Nat) (done : s.slot (p%n) = .reading p t 8) :
      Step n s (put s (p%n) (.free (p+n)))
  | conflict : Step n s { s with attempts := s.attempts+1, dropped := s.dropped+1 }
  | pause : Step n s s

inductive Trace (n : Nat) (a : State) : State → Prop where
  | nil : Trace n a a
  | next {b c} : Trace n a b → Step n b c → Trace n a c

def Balanced (n : Nat) (s : State) :=
  s.tail ≤ s.head ∧ s.head ≤ s.tail+n ∧ s.attempts = s.tail + (s.head-s.tail) + s.dropped

theorem conservation {n s} (h : Trace n init s) : Balanced n s := by
  induction h with
  | nil => simp [Balanced, init]
  | next _ step ih =>
    cases step <;> simp only [Balanced, put] at * <;> omega

theorem monotone {n a b} (h : Trace n a b) : a.head ≤ b.head ∧ a.tail ≤ b.tail := by
  induction h with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | next _ step ih => cases step <;> (try simp only [put]) <;> omega

-- Instantiate with the state immediately after one CAS and before the next.
theorem distinct_claims {n a b p q} (h : Trace n a b) (first : a.head = p+1)
    (second : b.head = q) : p < q := by have := (monotone h).1; omega

theorem consumed_once {n a b p q} (h : Trace n a b) (first : a.tail = p+1)
    (second : b.tail = q) : p < q := by have := (monotone h).2; omega

theorem exclusive {s : State} {n p q t u i j : Nat} (same : p%n = q%n)
    (a : s.slot (p%n) = .writing p t i) (b : s.slot (q%n) = .writing q u j) :
    p = q ∧ t = u ∧ i = j := by rw [same,b] at a; cases a; simp

theorem no_overwrite {s : State} {n p q t u i j : Nat} (same : p%n = q%n)
    (a : s.slot (p%n) = .reading p t i) (b : s.slot (q%n) = .writing q u j) :
    False := by rw [same,b] at a; contradiction

-- Each try either acquires its own finite suffix or returns a miss. Peer
-- suspension does not promise delivery of an unpublished head.
def suffix : Phase → Nat
  | .writing _ _ i | .reading _ _ i => 8-i+1
  | _ => 0

theorem survivor (s : State) (n p t : Nat) :
    ∃ next, Step n s next ∧ next.attempts = s.attempts+1 ∧
      (next.dropped = s.dropped+1 ∨ next.slot (p%n) = .writing p t 0) := by
  by_cases h : p = s.head ∧ p < s.tail+n ∧ p+n < 2^64 ∧ s.slot (p%n) = .free p
  · exact ⟨_, .claim p t h.1 h.2.1 h.2.2.1 h.2.2.2, rfl, Or.inr (by simp [put])⟩
  · exact ⟨_, .conflict, rfl, Or.inl rfl⟩

theorem finish_without_peers (s : State) (n p t i : Nat) (bound : i ≤ 8)
    (own : s.slot (p%n) = .writing p t i ∨ s.slot (p%n) = .reading p t i) :
    ∃ a, Step n s a ∧ suffix (a.slot (p%n)) < suffix (s.slot (p%n)) := by
  rcases own with h|h <;> by_cases e : i = 8
  · subst i; exact ⟨_, .publish p t h, by simp [put,h,suffix]⟩
  · exact ⟨_, .write p t i h (by omega), by simp [put,h,suffix]; omega⟩
  · subst i; exact ⟨_, .recycle p t h, by simp [put,h,suffix]⟩
  · exact ⟨_, .read p t i h (by omega), by simp [put,h,suffix]; omega⟩

-- Per-location ARMv8 acquire/release fragment. Only program order and
-- synchronizing reads create HB edges. No total order across locations.
inductive Event where
  | zero (slot : Nat) (i : Fin 8)
  | write (p : Nat) (i : Fin 8)
  | release (p : Nat)
  | acquire (p : Nat)
  | read (p : Nat) (i : Fin 8)
  | recycle (p : Nat)
  | reuse (p : Nat)

inductive po : Event → Event → Prop where
  | publish (p i) : po (.write p i) (.release p)
  | observe (p i) : po (.acquire p) (.read p i)
  | retire (p i) : po (.read p i) (.recycle p)
  | begin (p i) : po (.reuse p) (.write p i)

inductive co (n : Nat) : Event → Event → Prop where
  | initial (p i) : co n (.zero (p%n) i) (.write p i)
  | word (p q i) : p%n = q%n → p < q → co n (.write p i) (.write q i)
  | ready (p) : co n (.release p) (.recycle p)
  | next (p) : co n (.recycle p) (.release (p+n))

inductive sw (rf : Event → Event → Prop) : Event → Event → Prop where
  | ready (p) : rf (.release p) (.acquire p) → sw rf (.release p) (.acquire p)
  | reuse (p q) : rf (.recycle p) (.reuse q) → sw rf (.recycle p) (.reuse q)

inductive HB (rf : Event → Event → Prop) : Event → Event → Prop where
  | localOrder {a b} : po a b → HB rf a b
  | sync {a b} : sw rf a b → HB rf a b
  | trans {a b c} : HB rf a b → HB rf b c → HB rf a c

-- The source of a load has the same location and value. A ready turn
-- cannot be the initial sentinel or a recycle value on that slot.
inductive Source where | initial | publish (q : Nat) | retire (q : Nat)
def matchesTurn (n p : Nat) : Source → Prop
  | .initial => p+1 = 2^64-1
  | .publish q => p+1 = q+1
  | .retire q => p+1 = q+n ∧ p%n = q%n

theorem unique_release {n p : Nat} (cap : 2 ≤ n) (room : p+n < 2^64)
    (src : Source) (h : matchesTurn n p src) : src = .publish p := by
  cases src <;> simp only [matchesTurn] at h
  · omega
  · congr 1; omega
  · have he : (p+1)%n = p%n := by rw [h.1, Nat.add_mod_right, h.2]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega)] at he
    have := Nat.mod_lt p (show 0 < n by omega)
    by_cases e : p%n+1 < n
    · rw [Nat.mod_eq_of_lt e] at he; omega
    · rw [show p%n+1 = n by omega, Nat.mod_self] at he; omega

variable {rf : Event → Event → Prop}

theorem visible {p} (ready : rf (.release p) (.acquire p)) (i : Fin 8) :
    HB rf (.write p i) (.read p i) :=
  .trans (.localOrder (.publish p i)) (.trans (.sync (.ready p ready)) (.localOrder (.observe p i)))

theorem reuse_order {p q} (free : rf (.recycle p) (.reuse q)) (i : Fin 8) :
    HB rf (.read p i) (.write q i) :=
  .trans (.localOrder (.retire p i)) (.trans (.sync (.reuse p q free)) (.localOrder (.begin q i)))

structure Coherent (n : Nat) (rf : Event → Event → Prop) : Prop where
  irreflexive : ∀ e, ¬HB rf e e
  readWrite : ∀ {r w}, rf w r → ¬HB rf r w
  writeRead : ∀ {a b r}, co n a b → HB rf b r → ¬rf a r
  -- A successful later writer acquired the previous recycle. Each
  -- intervening lap was published and consumed before it could be reused.
  handoff : ∀ {p q i}, rf (.write q i) (.read p i) → ∀ k, p+k*n < q →
    rf (.recycle (p+k*n)) (.reuse (p+k*n+n)) ∧
    (p+k*n+n < q → rf (.release (p+k*n+n)) (.acquire (p+k*n+n)))

theorem laps {n p q i} (g : Coherent n rf) (cap : 2 ≤ n)
    (source : rf (.write q i) (.read p i)) (k : Nat) (bound : p+k*n+n ≤ q) :
    HB rf (.read p i) (.write (p+k*n+n) i) := by
  induction k with
  | zero =>
    have h := (g.handoff source 0 (by omega)).1
    simpa using reuse_order h i
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at bound ⊢
    have h := (g.handoff source k (by omega)).2 (by omega)
    have next := (g.handoff source (k+1) (by rw [Nat.succ_mul, ← Nat.add_assoc]; omega)).1
    rw [Nat.succ_mul, ← Nat.add_assoc] at next
    exact .trans (.trans (ih (by omega)) (visible h i)) (reuse_order next i)

theorem later_lap {p q n : Nat} (same : q%n = p%n) (gt : p < q) :
    ∃ k, q = p+k*n+n := by
  have hp := Nat.mod_add_div p n
  have hq := Nat.mod_add_div q n
  have lt : p/n < q/n := by
    by_contra h
    have := Nat.mul_le_mul_left n (Nat.le_of_not_lt h)
    omega
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (show p/n+1 ≤ q/n by omega)
  rw [h,Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_comm n k] at hq
  exact ⟨k,by omega⟩

theorem no_torn {n p} (cap : 2 ≤ n) (g : Coherent n rf) (ready : rf (.release p) (.acquire p))
    (fromWord : Fin 8 → Nat) (same : ∀ i, fromWord i % n = p%n)
    (reads : ∀ i, rf (.write (fromWord i) i) (.read p i)) : ∀ i, fromWord i = p := by
  intro i
  rcases lt_trichotomy (fromWord i) p with lt|eq|gt
  · exact False.elim (g.writeRead (.word _ _ i (same i) lt) (visible ready i) (reads i))
  · exact eq
  · obtain ⟨k,hk⟩ := later_lap (same i) gt
    have h := laps g cap (reads i) k (by omega)
    rw [← hk] at h
    exact False.elim (g.readWrite (reads i) h)

-- The ready-turn load must have an observed sequence source. No assumption
-- about the contents of initially zero words is necessary.
theorem initialized {n p} (cap : 2 ≤ n) (room : p+n < 2^64) (g : Coherent n rf)
    (src : Source) (observed : matchesTurn n p src)
    (load : ∀ q, src = .publish q → rf (.release q) (.acquire p)) (i : Fin 8) :
    HB rf (.write p i) (.read p i) ∧ ¬rf (.zero (p%n) i) (.read p i) := by
  have h := visible (load p (unique_release cap room src observed)) i
  exact ⟨h,g.writeRead (.initial p i) h⟩

theorem unique_recycle {p n q : Nat} (cap : 2 ≤ n)
    (same : q%n = p%n) (seq : q+1 = p ∨ q+n = p) : q+n = p := by
  rcases seq with h|h
  · obtain ⟨k,hk⟩ := later_lap same.symm (by omega : q < p)
    omega
  · exact h

-- The two cursor CAS actions refine a ticket FIFO with permitted
-- spurious try failures. Payload steps are invisible to this projection.
inductive FIFO (n : Nat) (h t : Nat) : Nat → Nat → Prop where
  | enqueue : h < t+n → FIFO n h t (h+1) t
  | dequeue : t < h → FIFO n h t h (t+1)
  | stutter : FIFO n h t h t

theorem linearize {n a b} (op : Step n a b) :
    FIFO n a.head a.tail b.head b.tail := by
  cases op with
  | claim p t win room _ _ => subst p; exact .enqueue room
  | take p t win live _ => subst p; exact .dequeue live
  | _ => exact .stutter

open Aeneas Aeneas.Std RustM WP rupti_core in
theorem admitted (h t n : U64) :
    ring.offer h t n ⦃ r => r.2 = false →
      r.1.val = h.val+1 ∧ 2 ≤ n.val ∧ h.val+n.val < 2^64 ∧
      t.val ≤ h.val ∧ h.val < t.val+n.val ⦄ := by
  unfold ring.offer
  step* <;> simp_all [global_simps,U64.rMax] <;> scalar_tac

open Aeneas Aeneas.Std RustM WP rupti_core in
theorem physical_slot (p : U64) :
    ring.index p 1024#u64 ⦃ i => i.val = p.val % 1024 ⦄ := by
  unfold ring.index
  step*; simp_all [global_simps]
  exact Nat.and_two_pow_sub_one_eq_mod p.val 10

open Aeneas Aeneas.Std RustM WP rupti_core in
theorem graph_slot (p : U64) :
    ring.index p 64#u64 ⦃ i => i.val = p.val % 64 ⦄ := by
  unfold ring.index
  step*; simp_all [global_simps]
  exact Nat.and_two_pow_sub_one_eq_mod p.val 6

theorem publication {n p} (cap : 2 ≤ n) (room : p+n < 2^64) (g : Coherent n rf)
    (src : Source) (observed : matchesTurn n p src)
    (load : ∀ q, src = .publish q → rf (.release q) (.acquire p))
    (sources : ∀ i, rf (.zero (p%n) i) (.read p i) ∨
      ∃ q, q%n = p%n ∧ rf (.write q i) (.read p i)) :
    ∀ i, HB rf (.write p i) (.read p i) ∧ rf (.write p i) (.read p i) := by
  have init := initialized cap room g src observed load
  have later : ∀ i, ∃ q, q%n = p%n ∧ rf (.write q i) (.read p i) :=
    fun i => (sources i).resolve_left (init i).2
  choose f eq read using later
  have ready := load p (unique_release cap room src observed)
  intro i
  have same := no_torn cap g ready f eq read i
  exact ⟨(init i).1, by simpa [same] using read i⟩

structure Config where
  enabled : Nat
  perThread : Bool
  drops : Nat

inductive Change where | enable (k : Nat) | disable (k : Nat) | configure (b : Bool)
                       | loss (n : Nat) | collect

def update (s : Config) : Change → Config
  | .enable k => { s with enabled := s.enabled ||| 2^k }
  | .disable k => { s with enabled := s.enabled - (s.enabled &&& 2^k) }
  | .configure b => { s with perThread := b }
  | .loss k => { s with drops := min (2^64-1) (s.drops+k) }
  | .collect => { s with drops := 0 }

theorem counter {s : Config} (h : s.drops < 2^64) (op : Change) :
    (update s op).drops < 2^64 ∧ (op ≠ .collect → s.drops ≤ (update s op).drops) := by
  cases op <;> simp [update] <;> omega

theorem loss_trace (s : Config) (h : s.drops < 2^64) (xs : List Change)
    (epoch : Change.collect ∉ xs) :
    s.drops ≤ (xs.foldl update s).drops ∧ (xs.foldl update s).drops < 2^64 := by
  induction xs generalizing s with
  | nil => exact ⟨le_rfl,h⟩
  | cons op xs ih =>
    simp only [List.mem_cons,not_or] at epoch
    obtain ⟨bound,inc⟩ := counter h op
    obtain ⟨le,ok⟩ := ih _ bound epoch.2
    exact ⟨Nat.le_trans (inc (Ne.symm epoch.1)) le,ok⟩

end Concurrency

namespace Concurrency
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 4000000

theorem tags (b : Bool) :
    ring.orders b = ok (1#u8, if b then 0#u8 else 2#u8, 0#u8, 2#u8) := by
  cases b <;> rfl

theorem reserve (b : Bool) (h t n s : U64) :
    ring.claim b h t n s ⦃ r => ∀ x y, r = .Some (x,y) →
      2 ≤ n.val ∧ (if b then h.val else t.val) + n.val < 2^64 ∧
      x.val = (if b then h.val else t.val) + 1 ∧
      (if b then y = x ∧ t.val ≤ h.val ∧ h.val < t.val+n.val ∧
        (n.val ≤ h.val → s.val = h.val)
       else y.val = t.val+n.val ∧ s.val = t.val+1 ∧ t.val < h.val) ⦄ := by
  unfold ring.claim
  cases b
  · apply spec_bind (Completeness.take h t n)
    intro r hr
    rcases r with ⟨x,y⟩
    step*
  · apply spec_bind (Completeness.offer h t n)
    rintro ⟨x,lost⟩ hr
    obtain ⟨b,eq,hb⟩ := spec_imp_exists (BoundaryProof.writable s h n)
    cases lost <;> cases b <;> simp_all [global_simps]; grind

theorem admission (u e : U32) (close : Bool) :
    ring.gate u close e ⦃ r =>
      (r ≠ u ↔ e ≠ core.num.U32.MAX ∧ u.val < 2^30-1 ∧ (close → u.val = 0)) ∧
      (r ≠ u → r.val = if close then 2^30 else u.val+1) ⦄ := by
  unfold ring.gate
  cases close <;> step*

theorem generation (e : U32) (child : Bool) :
    ring.fork_gen e child ⦃ r =>
      r.val = if child then 2^32-1 else min (2^32-1) (e.val+1) ⦄ := by
  unfold ring.fork_gen CoreModels.core.num.U32.saturating_add rust_primitives.arithmetic.saturating_add_u32
  cases child <;> simp [global_simps, UScalar.saturating_add, U32.rMax, U32.max_eq]
  change (BitVec.ofNat 32 (min 4294967295 (e.val+1))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end Concurrency
