import RuptiCore.Proofs.Activity

namespace TimelineProof
open scoped Classical
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 3000000

theorem lane (a : U64) (c u : Usize) :
    timeline.accepts a c u ⦃ b => b ↔ a = 0#u64 ∨ c = u ⦄ := by
  unfold timeline.accepts
  step*

def validPair (s : timeline.Slot) (b : Bool) (prev : U64) :=
  let a := if b then prev else s.start
  a ≠ 0#u64 ∧ s.end ≠ 0#u64 ∧ a ≠ s.end

theorem insert (s : timeline.Slot) (w : activity.Work) (b : Bool) (prev : U64) :
    s.insert w b prev ⦃ r =>
      (r.1 ↔ s.work = .None ∧ validPair s b prev) ∧
      (r.1 → r.2.work = .Some w ∧ r.2.chained = b ∧ r.2.start = s.start ∧ r.2.end = s.end) ∧
      (¬r.1 → r.2 = s) ⦄ := by
  cases h : s.work <;> cases b <;>
    simp [timeline.Slot.insert,timeline.Slot.stage,timeline.start,validPair,h,CoreModels.core.option.Option.is_some] <;>
    split_ifs <;> simp_all

theorem commit (q : timeline.Fifo) (s : timeline.Slot) (ok recorded : Bool)
    (inv : ActivityProof.invariant q) (room : q.len.val < 16383) :
    q.commit s ok recorded ⦃ r =>
      ActivityProof.invariant r.1 ∧
      (if ok && recorded then r.1.len.val = q.len.val+1 ∧ r.2 = s
       else r.1 = q ∧ r.2.work = .None ∧ r.2.end = if ok then 0#u64 else s.end) ⦄ := by
  cases ok <;> cases recorded <;> simp [timeline.Fifo.commit,timeline.Slot.clear,inv]
  apply spec_bind (ActivityProof.enqueue q inv)
  intro t ht
  simp [ht.1,ht.2.2]; omega

theorem resolve (s : timeline.Slot) (rc : I32) (release : Bool) :
    s.resolve rc release ⦃ r =>
      if s.work = .None ∨ (rc = 600#i32 ∧ ¬release) then r = (.None,s)
      else r.1 = s.work ∧ r.2.work = .None ∧ r.2.start = s.start ∧
        r.2.end = if rc = 0#i32 then s.end else 0#u64 ⦄ := by
  cases h : s.work <;> cases release <;>
    simp [timeline.Slot.resolve,timeline.Slot.clear,h,CoreModels.core.option.Option.is_none,CoreModels.core.option.Option.is_some] <;>
    split_ifs <;> simp_all [global_simps]

def PollSafe (q : timeline.Fifo) (s : timeline.Slot) (i : Usize) (rc : I32) (release : Bool)
    (r : core.option.Option activity.Work × timeline.Fifo × timeline.Slot) :=
  ActivityProof.invariant r.2.1 ∧ r.2.1.tail = q.tail ∧
  (i ≠ q.head → r.2.1 = q) ∧
  (r.2.1 = q ∨ r.2.1.len.val+1 = q.len.val) ∧
  (if rc = 600#i32 ∧ ¬release ∧ s.work ≠ .None then r = (.None,q,s)
   else r.1 = s.work ∧ r.2.2.work = .None)

theorem poll (q : timeline.Fifo) (s : timeline.Slot) (i : Usize) (rc : I32) (release : Bool)
    (inv : ActivityProof.invariant q) :
    q.poll_step i s rc release ⦃ r => PollSafe q s i rc release r ⦄ := by
  have ret := ActivityProof.retire q inv i
  obtain ⟨t,eq,ht⟩ := spec_imp_exists ret
  have other : i ≠ q.head → t = q := by
    intro h
    simp [timeline.Fifo.retire,Ne.symm h] at eq
    grind
  unfold timeline.Fifo.poll_step PollSafe
  apply spec_bind (resolve s rc release)
  rintro ⟨w,u⟩ hu
  dsimp at *
  split at hu
  · cases hu
    cases hw : s.work <;>
      simp_all [CoreModels.core.option.Option.is_none,CoreModels.core.option.Option.is_some]
  · simp [hu.1,hu.2.1,CoreModels.core.option.Option.is_none,CoreModels.core.option.Option.is_some,eq,ht.1,ht.2.1,ht.2.2]
    grind

theorem once (s : timeline.Slot) (rc : I32) :
    (do let (w,t) ← s.resolve rc true
        let (again,u) ← t.resolve rc true
        let (pair,v) ← u.release
        let (second,z) ← v.release
        ok (w,again,pair,second,z)) ⦃ r =>
      r.1 = s.work ∧ r.2.1 = .None ∧ r.2.2.1.1 = s.start ∧
      r.2.2.1.2 = (if s.work = .None ∨ rc = 0#i32 then s.end else 0#u64) ∧
      r.2.2.2.1 = (0#u64,0#u64) ∧ r.2.2.2.2.work = .None ⦄ := by
  cases h : s.work <;>
    simp [timeline.Slot.resolve,timeline.Slot.clear,timeline.Slot.release,timeline.Slot.empty,
      h,CoreModels.core.option.Option.is_none,CoreModels.core.option.Option.is_some]; split_ifs <;> simp_all [global_simps]

open Aeneas Aeneas.Std RustM WP rupti_core in
theorem offsets (a b : U64) :
    timeline.bounds a b ⦃ r => r.1.val = max a.val b.val ∧
      r.2.val = b.val - a.val ∧ a.val + r.2.val = r.1.val ⦄ := by
  unfold timeline.bounds
  step* <;> simp_all [global_simps]; scalar_tac

theorem times (e a b : U64) :
    timeline.stamp e a b ⦃ r => r.1.val = max a.val b.val ∧
      r.2.1.val = min (2^64-1) (e.val+a.val) ∧ r.2.2.val = min (2^64-1) (e.val+r.1.val) ∧
      e.val ≤ r.2.1.val ∧ r.2.1.val ≤ r.2.2.val ⦄ := by
  have sat (x y : U64) : (UScalar.saturating_add x y).val = min (2^64-1) (x.val+y.val) := by
    simp only [UScalar.saturating_add, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
    change (BitVec.ofNat 64 (min 18446744073709551615 (x.val+y.val))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  unfold timeline.stamp
  apply spec_bind (offsets a b)
  rintro ⟨carry,len⟩ h
  dsimp at h
  simp [timeline.interval,CoreModels.core.num.U64.saturating_add,rust_primitives.arithmetic.saturating_add_u64,sat]
  scalar_tac
end TimelineProof

namespace TimelineProof
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels

def contents : core.option.Option activity.Work → List activity.Work
  | .None => []
  | .Some w => [w]

-- Polling a slot any number of times partitions its work into reported
-- completions (including explicit losses) and the still-owned suffix.
def visits : List (I32 × Bool) → timeline.Slot → RustM (List activity.Work × timeline.Slot)
  | [], s => ok ([],s)
  | (rc,release)::xs, s => do
    let (w,t) ← s.resolve rc release
    let (out,u) ← visits xs t
    ok (contents w ++ out,u)

theorem balance (xs : List (I32 × Bool)) (s : timeline.Slot) :
    visits xs s ⦃ r => r.1 ++ contents r.2.work = contents s.work ⦄ := by
  induction xs generalizing s with
  | nil => simp [visits]
  | cons x xs ih =>
    obtain ⟨rc,release⟩ := x
    simp only [visits]
    apply spec_bind (resolve s rc release)
    rintro ⟨w,t⟩ h
    apply spec_bind (ih t)
    rintro ⟨out,u⟩ hu
    dsimp at h hu
    apply (spec_ok _).mpr
    change contents w ++ out ++ contents u.work = contents s.work
    rw [List.append_assoc,hu]
    split at h
    · cases h; rfl
    · simp [h.1,h.2.1,contents]

theorem span_bounds (e a d : U64) :
    timeline.span e a d ⦃ r =>
      r.1.val = min (2^64-1) (a.val + d.val) ∧
      r.2.1.val = min (2^64-1) (e.val + a.val) ∧
      r.2.2.val = min (2^64-1) (r.2.1.val + d.val) ∧
      e.val ≤ r.2.1.val ∧ r.2.1.val ≤ r.2.2.val ∧
      (e.val + a.val + d.val < 2^64 → r.2.2.val - r.2.1.val = d.val) ⦄ := by
  have sat (x y : U64) : (UScalar.saturating_add x y).val = min (2^64-1) (x.val + y.val) := by
    simp only [UScalar.saturating_add, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
    change (BitVec.ofNat 64 (min 18446744073709551615 (x.val + y.val))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  unfold timeline.span
  simp [timeline.interval, CoreModels.core.num.U64.saturating_add,
    rust_primitives.arithmetic.saturating_add_u64, sat]
  scalar_tac

theorem reanchor_monotonic (floor before after : U64) :
    timeline.reanchor floor before after ⦃ r =>
      floor.val ≤ r.val ∧ before.val + (after.val - before.val) / 2 ≤ r.val ⦄ := by
  unfold timeline.reanchor timeline.anchor
  split_ifs with h
  · step* <;> scalar_tac
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨next, hnext⟩
    split_ifs <;> simp only [spec_ok] <;> scalar_tac

theorem advance_floor_max (floor end_ns : U64) :
    timeline.advance_floor floor end_ns ⦃ r => r.val = max floor.val end_ns.val ⦄ := by
  unfold timeline.advance_floor
  step* <;> scalar_tac

theorem stale_anchor_spec (e now age : U64) :
    timeline.stale_anchor e now age ⦃ b => b ↔ now.val - e.val ≥ age.val ⦄ := by
  have sat (x y : U64) : (UScalar.saturating_sub x y).val = x.val - y.val := by
    simp only [UScalar.saturating_sub]
    change (BitVec.ofNat 64 (x.val - y.val)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]
  unfold timeline.stale_anchor
  simp [CoreModels.core.num.U64.saturating_sub,
    rust_primitives.arithmetic.saturating_sub_u64, sat]

end TimelineProof
