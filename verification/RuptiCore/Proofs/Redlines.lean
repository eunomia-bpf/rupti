import RuptiCore.Proofs.MemorySafety
import RuptiCore.Proofs.LoaderSafety

namespace Redlines

inductive Callback where | events | graph | subscriber | request | complete | timestamp

-- Only a loaned output or the subscriber correlation word may be changed.
-- Host code may set errno and need not share the shim's allocation policy.
structure Return where
  errno : Int
  normal : Bool
  retained : Bool
  writable : Nat → Prop
  changed : Nat → Prop

def Rely (k : Callback) (r : Return) :=
  r.normal = true ∧ r.retained = false ∧
  ∀ a, r.changed a → r.writable a ∧ k ≠ .timestamp ∧ k ≠ .complete

structure Frame where
  errno : Int
  depth : Nat
  correlation : Nat
  busy : Bool

def notify (s : Frame) (r : Return) : Frame :=
  let after := { s with errno := r.errno }
  { after with errno := s.errno }

theorem callback_frame (k : Callback) (r : Return) (s : Frame) (ok : Rely k r) :
    notify s r = s ∧ r.normal ∧ ∀ a, ¬r.writable a → ¬r.changed a := by
  exact ⟨rfl,ok.1,fun a deny hit => deny (ok.2.2 a hit).1⟩

-- Pre-call hooks restore the input to the real CUDA call. Post-call hooks
-- must keep the errno produced by that real call, even on failure.
def around (s : Frame) (pre post : List Return) (real : Int → Int) : Frame :=
  let t := pre.foldl notify s
  post.foldl notify { t with errno := real t.errno }

theorem restored (s : Frame) (xs : List Return) : xs.foldl notify s = s := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem host_errno (s : Frame) (pre post : List Return) (real : Int → Int) :
    (around s pre post real).errno = real s.errno ∧ (around s pre post id).errno = s.errno := by
  simp [around,restored]

inductive Operation where
  | push | pop | asyncSignal | observe (k : Callback) (r : Return)

def step (s : Frame) : Operation → Frame
  | .push => if s.depth < 64 then { s with depth := s.depth+1 } else s
  | .pop => { s with depth := s.depth-1 }
  | .asyncSignal => if s.busy then s else { s with busy := true }
  | .observe _ r => notify s r

def guard (s : Frame) := { s with busy := true }

theorem interrupt (s : Frame) (op : Operation) :
    step (step (guard s) op) .asyncSignal = step (guard s) op := by
  by_cases h : s.depth < 64 <;> cases op <;> simp [step,guard,notify,h]

theorem arbitrary_signal (s : Frame) (before after : List Operation) :
    (before ++ .asyncSignal :: after).foldl step (guard s) =
      (before ++ after).foldl step (guard s) := by
  have busy : (before.foldl step (guard s)).busy = true := by
    induction before generalizing s with
    | nil => rfl
    | cons op xs ih =>
      have h : guard (step (guard s) op) = step (guard s) op := by
        by_cases h : s.depth < 64 <;> cases op <;> simp [guard,step,h,notify]
      rw [List.foldl_cons, ← h]
      exact ih _
  rw [List.foldl_append,List.foldl_append,List.foldl_cons]
  simp [step,busy]

theorem stack_trace (s : Frame) (xs : List Operation) (h : s.depth ≤ 64) :
    (xs.foldl step s).depth ≤ 64 ∧ (xs.foldl step s).errno = s.errno := by
  induction xs generalizing s with
  | nil => exact ⟨h,rfl⟩
  | cons op xs ih =>
    have ok : (step s op).depth ≤ 64 ∧ (step s op).errno = s.errno := by
      cases op <;> simp [step,notify] <;> (try split_ifs) <;> (try simp) <;> omega
    exact ⟨(ih _ ok.1).1, (ih _ ok.1).2.trans ok.2⟩

open Aeneas Aeneas.Std RustM WP rupti_core in
theorem stack_full (s : correlation.Stack) (k : Usize) (id : U64)
    (full : s.used = 64#u8) (none : s.free = 0#u8) (valid : 0 < k.val ∧ k.val < 6) :
    s.push k id ⦃ r => r.1 = 12#i32 ∧ r.2 = s ⦄ :=
  ActivityProof.overflow s k id full none valid

def safeCallback (r : Return) (regions : MemorySafety.RegionMap) (id : Nat) :=
  ∀ x, r.writable x → MemorySafety.Contains (regions.get (.output id)) x

theorem callback_isolation {k r regions id} (ok : Rely k r) (loan : safeCallback r regions id)
    {x j} (other : j ≠ .output id) (atOther : MemorySafety.Contains (regions.get j) x) :
    ¬r.changed x := by
  intro changed
  exact other (regions.separate _ _ x atOther (loan x (ok.2.2 x changed).1))

structure FD where
  number : Int
  live : Bool
  cloexec : Bool

-- No descriptor acquisition in the library. CLOEXEC is a condition on
-- the party that opens a descriptor. A failed ioctl publishes no result.
def ioctl (fd : FD) (old response : Nat) : Nat :=
  if 3 ≤ fd.number ∧ fd.live then response else old

theorem fd_failure (fd : FD) (old v : Nat) (h : fd.number < 3 ∨ fd.live = false) :
    ioctl fd old v = old := by
  simp [ioctl]; grind

def exec (fd : FD) := { fd with live := fd.live && !fd.cloexec }

theorem cloexec (fd : FD) (old v : Nat) (h : fd.cloexec) : ioctl (exec fd) old v = old :=
  fd_failure _ _ _ (Or.inr (by simp [exec,h]))

structure Gate where
  owner : Nat
  active : Nat
  closed : Bool
  mapped : Bool

inductive Control where | enter (pid : Nat) | leave | shutdown | finalize

def control (s : Gate) : Control → Gate
  | .enter pid => if !s.closed && pid == s.owner then { s with active := s.active+1 } else s
  | .leave => { s with active := s.active-1 }
  | .shutdown => { s with closed := true }
  | .finalize => if s.active = 0 then { s with closed := true } else s

theorem no_unmap (s : Gate) (xs : List Control) :
    (xs.foldl control s).mapped = s.mapped := by
  induction xs generalizing s with
  | nil => rfl
  | cons op xs ih =>
    rw [List.foldl_cons,ih]
    cases op <;> simp [control] <;> split <;> rfl

theorem no_reopen (s : Gate) (xs : List Control) (closed : s.closed = true) :
    (xs.foldl control s).closed = true ∧ (xs.foldl control s).active ≤ s.active := by
  induction xs generalizing s with
  | nil => exact ⟨closed,le_rfl⟩
  | cons op xs ih =>
    have ok : (control s op).closed = true ∧ (control s op).active ≤ s.active := by
      cases op <;> simp [control,closed]
      split <;> simp [closed]
    exact ⟨(ih _ ok.1).1, Nat.le_trans (ih _ ok.1).2 ok.2⟩

theorem no_teardown (s : Gate) (busy : 0 < s.active) : control s .finalize = s := by
  simp [control,Nat.ne_of_gt busy]

-- Effects emitted by the profiler itself. External callbacks have a
-- separate return contract. The ABI checks are enforced on built DSOs.
inductive Effect where | atomic | tls | copy | callback | allocate | unwind | stdio | disk | lock

def effects : Operation → List Effect
  | .observe .. => [.tls,.callback,.tls]
  | .push | .pop => [.atomic,.tls,.copy,.atomic]
  | .asyncSignal => [.tls]

def Silent (e : Effect) : Prop :=
  e ≠ .allocate ∧ e ≠ .unwind ∧ e ≠ .stdio ∧ e ≠ .disk ∧ e ≠ .lock

theorem silent (xs : List Operation) : ∀ e ∈ xs.flatMap effects, Silent e := by
  intro e he
  obtain ⟨op,_,h⟩ := List.mem_flatMap.mp he
  cases op <;> simp [effects] at h <;> unfold Silent <;> grind

structure Binary where
  exports : Nat
  libcOnly : Bool
  glibcThrough234 : Bool
  noPanic : Bool
  noStd : Bool
  forbiddenImports : Nat

-- tests/check_abi_provenance.py reconstructs these declarations for each ELF.
def hostFacts : Binary := ⟨45, true, true, true, true, 0⟩
def cuptiFacts : Binary := ⟨51, true, true, true, true, 0⟩
def shimFacts : Bool × Nat := (true, 1536)

def Binary.checked (b : Binary) (n : Nat) : Prop :=
  b.exports = n ∧ b.libcOnly ∧ b.glibcThrough234 ∧ b.noPanic ∧ b.noStd ∧ b.forbiddenImports = 0

def Accepted : Prop :=
  hostFacts.checked 45 ∧ cuptiFacts.checked 51 ∧ shimFacts.1 ∧ shimFacts.2 ≤ 1536

theorem checkedArtifacts : Accepted := by
  simp [Accepted,Binary.checked,hostFacts,cuptiFacts,shimFacts]

open Aeneas Aeneas.Std RustM WP rupti_core in
theorem drain (users epoch : U32) (busy : users.val ≠ 0) :
    ring.gate users true epoch ⦃ next => next = users ⦄ := by
  apply spec_mono (Concurrency.admission users epoch true)
  intro r spec
  by_contra changed
  exact busy ((spec.1.mp changed).2.2 rfl)

open Concurrency

theorem seven (g : Gate) (pid : Nat) (child : pid ≠ g.owner)
    (s : Frame) (h : s.depth ≤ 64) (op : Operation) (xs : List Operation)
    (fd : FD) (old v : Nat) (bad : fd.number < 3 ∨ fd.live = false) (cs : List Control)
    (cfg : Config) (bound : cfg.drops < 2^64) (change : Change) :
    control g (.enter pid) = g ∧
    (step (step (guard s) op) .asyncSignal = step (guard s) op ∧ (xs.foldl step s).depth ≤ 64) ∧
    (xs.foldl step s).errno = s.errno ∧ ioctl fd old v = old ∧
    (cs.foldl control g).mapped = g.mapped ∧
    ((∀ e ∈ xs.flatMap effects, Silent e) ∧ (update cfg change).drops < 2^64 ∧
      MemorySafety.ringBytes = 73752) ∧
    Accepted := by
  exact ⟨by simp [control,child], ⟨interrupt s op,(stack_trace s xs h).1⟩,
    (stack_trace s xs h).2, fd_failure fd old v bad,no_unmap g cs,
    ⟨silent xs,(counter bound change).1,rfl⟩,checkedArtifacts⟩

end Redlines
