import Rupti.Proofs.Activity

namespace TimelineProof
open scoped Classical
open Aeneas Aeneas.Std RustM WP rupti CoreModels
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

open Aeneas Aeneas.Std RustM WP rupti in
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
open Aeneas Aeneas.Std RustM WP rupti CoreModels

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









set_option maxHeartbeats 4000000

structure TlLog where
  nextEv : core.option.Option U64
  putOk : Bool
  readyRc : I32
  elapsedVal : core.option.Option U64
  nowTs : U64
  epochVal : U64
  drops : Nat
  emits : Nat
  losts : Nat
  lastEmitStart : U64
  lastEmitEnd : U64

def tlLogInst : timeline.TimelineOs TlLog where
  make_event s := ok (s.nextEv, s)
  drop_event s _ := ok { s with drops := s.drops + 1 }
  put_event s _ _ := ok (s.putOk, s)
  ready_event s _ := ok (s.readyRc, s)
  elapsed_ns s _ _ := ok (s.elapsedVal, s)
  timestamp s := ok (s.nowTs, s)
  lost s := ok { s with losts := s.losts + 1 }
  emit_work s _ a b := ok { s with emits := s.emits + 1, lastEmitStart := a, lastEmitEnd := b }
  chain_epoch s := ok s.epochVal

theorem timeline_core_new_spec :
    timeline.TimelineCore.new ⦃ t =>
      t.context = 0#usize ∧ t.anchor = 0#u64 ∧ t.epoch = 0#u64 ∧
      t.max_end_ns = 0#u64 ∧ t.last_end_ns = none ∧ ActivityProof.invariant t.q ⦄ := by
  unfold timeline.TimelineCore.new timeline.Fifo.empty ActivityProof.invariant
  simp

theorem timeline_emit_resolved_ops_spec (self : timeline.TimelineCore) (s : TlLog)
    (w : activity.Work) (q : I32) (chained : Bool) (own_start prev end_h : U64)
    (cached : core.option.Option U64) :
    self.emit_resolved_ops tlLogInst s w q chained own_start prev end_h cached ⦃ res =>
      res.1.q = self.q ∧ self.max_end_ns.val ≤ res.1.max_end_ns.val ∧
      s.drops ≤ res.2.drops ∧ s.emits ≤ res.2.emits ∧ s.losts ≤ res.2.losts ∧
      (q ≠ 0#i32 → res.1 = self ∧ res.2.losts = s.losts + 1 ∧ res.2.drops = s.drops + 1) ∧
      (q = 0#i32 → s.emits < res.2.emits →
        res.2.lastEmitStart.val ≤ res.2.lastEmitEnd.val ∧
        res.2.lastEmitEnd.val ≤ res.1.max_end_ns.val) ⦄ := by
  unfold timeline.TimelineCore.emit_resolved_ops
  have hst : timeline.start chained own_start prev ⦃ _ => True ⦄ := by
    unfold timeline.start; split_ifs <;> simp
  apply spec_bind hst; intro s_ev _
  split
  · rename_i hne
    have hqne : q ≠ 0#i32 := bne_iff_ne.mp hne
    dsimp only [tlLogInst]; simp only [bind_ok]
    apply (spec_ok _).mpr
    exact ⟨rfl, Nat.le_refl _, by dsimp only; omega, Nat.le_refl _, by dsimp only; omega,
      fun _ => ⟨rfl, rfl, rfl⟩, fun h => (hqne h).elim⟩
  · rename_i hnot
    have hq : q = 0#i32 := by
      by_contra hne; exact hnot (bne_iff_ne.mpr hne)
    have hoff : (if chained = true then
        match cached with
        | none => do
          let (offset1, os2) ← tlLogInst.elapsed_ns s self.anchor s_ev
          ok (self, os2, offset1)
        | some _ => ok (self, s, cached)
      else do
        let (offset1, os2) ← tlLogInst.elapsed_ns s self.anchor s_ev
        ok (self, os2, offset1)) ⦃ p => p.1 = self ∧ p.2.1 = s ⦄ := by
      cases chained <;> cases cached <;> simp [tlLogInst]
    apply spec_bind hoff
    rintro ⟨self1, os1, off⟩ ⟨hself1, hos1⟩
    dsimp only at hself1 hos1
    subst hself1; subst hos1
    cases off with
    | none =>
      dsimp only [tlLogInst]; simp only [bind_ok]
      apply (spec_ok _).mpr
      exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by dsimp only; omega,
        fun h => (h hq).elim, fun _ h => by dsimp only at h; omega⟩
    | some a =>
      have hel : tlLogInst.elapsed_ns os1 s_ev end_h ⦃ p => p.2 = os1 ⦄ := by
        simp [tlLogInst]
      apply spec_bind hel
      rintro ⟨odur, os2⟩ hos2
      dsimp only at hos2; subst hos2
      cases odur with
      | none =>
        dsimp only [tlLogInst]; simp only [bind_ok]
        apply (spec_ok _).mpr
        exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by dsimp only; omega,
          fun h => (h hq).elim, fun _ h => by dsimp only at h; omega⟩
      | some dur =>
        apply spec_bind (span_bounds self1.epoch a dur)
        rintro ⟨carry, t, u⟩ ⟨_, _, _, _, htu, _⟩
        dsimp only at htu
        apply spec_bind (advance_floor_max self1.max_end_ns u)
        intro fl hfl
        dsimp only [tlLogInst]; simp only [bind_ok]
        apply (spec_ok _).mpr
        exact ⟨rfl, by dsimp only; omega, Nat.le_refl _, by dsimp only; omega, Nat.le_refl _,
          fun h => (h hq).elim, fun _ _ => ⟨htu, by dsimp only; omega⟩⟩

theorem timeline_poll_one_ops_spec (self : timeline.TimelineCore) (s : TlLog)
    (slot : timeline.Slot) (i : Usize) (prev : U64) (release : Bool)
    (inv : ActivityProof.invariant self.q) :
    self.poll_one_ops tlLogInst s slot i prev release ⦃ res =>
      ActivityProof.invariant res.2.1.q ∧ self.max_end_ns.val ≤ res.2.1.max_end_ns.val ∧
      s.drops ≤ res.2.2.1.drops ∧ s.emits ≤ res.2.2.1.emits ∧ s.losts ≤ res.2.2.1.losts ⦄ := by
  unfold timeline.TimelineCore.poll_one_ops
  have hw : CoreModels.core.option.Option.is_some slot.work ⦃ _ => True ⦄ := by
    cases slot.work <;> simp [CoreModels.core.option.Option.is_some]
  apply spec_bind hw; intro has_work _
  have hq : (if has_work = true then do
      let (q1, os2) ← tlLogInst.ready_event s slot.end
      ok (os2, q1)
    else ok (s, 0#i32)) ⦃ p => p.1 = s ⦄ := by
    cases has_work <;> simp [tlLogInst]
  apply spec_bind hq; rintro ⟨os1, q⟩ hos1
  dsimp only at hos1; subst hos1
  apply spec_bind (poll self.q slot i q release inv)
  rintro ⟨resolved, f, slot1⟩ hpoll
  have hbusy : CoreModels.core.option.Option.is_some slot1.work ⦃ _ => True ⦄ := by
    cases slot1.work <;> simp [CoreModels.core.option.Option.is_some]
  apply spec_bind hbusy; intro busy _
  cases resolved with
  | none =>
    apply (spec_ok _).mpr
    exact ⟨hpoll.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | some w =>
    apply spec_bind (timeline_emit_resolved_ops_spec
      { self with last_end_ns := none, q := f } os1 w q slot1.chained slot1.start prev slot.end self.last_end_ns)
    rintro ⟨self1, os2⟩ ⟨hq1, hm1, hd1, he1, hl1, _, _⟩
    dsimp only at hq1 hm1 hd1 he1 hl1
    apply (spec_ok _).mpr
    exact ⟨hq1 ▸ hpoll.1, hm1, hd1, he1, hl1⟩

private theorem mask_16383_lt (x : Usize) : (x &&& 16383#usize).val < 16384 := by
  have hmask : (x &&& 16383#usize).val = x.val % 16384 := by
    change (x.val &&& 16383) = x.val % 16384
    exact Nat.and_two_pow_sub_one_eq_mod x.val 14
  rw [hmask]
  exact Nat.mod_lt x.val (by decide)

theorem timeline_poll_ops_loop_spec (self : timeline.TimelineCore) (s : TlLog)
    (slots : Slice timeline.Slot) (flush release : Bool) (i left : Usize)
    (hlen : 16384 ≤ slots.val.length) (inv : ActivityProof.invariant self.q) :
    self.poll_ops_loop tlLogInst s slots flush release i left ⦃ res =>
      ActivityProof.invariant res.1.q ∧ res.2.2.val.length = slots.val.length ∧
      self.max_end_ns.val ≤ res.1.max_end_ns.val ∧
      s.drops ≤ res.2.1.drops ∧ s.emits ≤ res.2.1.emits ∧ s.losts ≤ res.2.1.losts ⦄ := by
  unfold timeline.TimelineCore.poll_ops_loop
  apply loop.spec_decr_nat
    (fun st => st.2.2.2.2.val)
    (fun st => ActivityProof.invariant st.1.q ∧ st.2.2.1.val.length = slots.val.length ∧
      self.max_end_ns.val ≤ st.1.max_end_ns.val ∧
      s.drops ≤ st.2.1.drops ∧ s.emits ≤ st.2.1.emits ∧ s.losts ≤ st.2.1.losts)
  · rintro ⟨self1, os1, slots1, i1, left1⟩ ⟨hinv1, hlen1, hm1, hd1, he1, hl1⟩
    dsimp only at hinv1 hlen1 hm1 hd1 he1 hl1 ⊢
    unfold timeline.TimelineCore.poll_ops_loop.body
    split
    · rename_i hne
      have hlz : left1 ≠ 0#usize := bne_iff_ne.mp hne
      have hprev : timeline.previous i1 ⦃ _ => True ⦄ := by
        unfold timeline.previous; step*
      apply spec_bind hprev; intro p1 _
      have hsub : (timeline.N - 1#usize : RustM Usize) ⦃ r => r = 16383#usize ⦄ := by
        unfold timeline.N; step*
      apply spec_bind hsub; intro n1 hn1; subst hn1
      simp only [lift, bind_ok]
      have hpi : (p1 &&& 16383#usize).val < slots1.val.length := by
        have := mask_16383_lt p1; omega
      have hci : (i1 &&& 16383#usize).val < slots1.val.length := by
        have := mask_16383_lt i1; omega
      step as ⟨sp, _⟩
      step as ⟨sc, back, _, _, hback⟩
      apply spec_bind (timeline_poll_one_ops_spec self1 os1 sc i1 sp.end release hinv1)
      rintro ⟨busy, self2, os2, sc2⟩ ⟨hinv2, hm2, hd2, he2, hl2⟩
      dsimp only at hinv2 hm2 hd2 he2 hl2
      have hpl : timeline.poll busy flush release left1 ⦃ l2 => l2.val < left1.val ⦄ := by
        unfold timeline.poll
        have hpos : 0 < left1.val := by
          by_contra h0; apply hlz; scalar_tac
        step*
      apply spec_bind hpl; intro left2 hleft2
      have hnx : timeline.next i1 ⦃ _ => True ⦄ := by
        unfold timeline.next; step*
      apply spec_bind hnx; intro i2 _
      have hblen : (back sc2).val.length = slots1.val.length := by rw [hback]; simp [Slice.set]
      apply (spec_ok _).mpr
      exact ⟨hinv2, hblen.trans hlen1, Nat.le_trans hm1 hm2,
        Nat.le_trans hd1 hd2, Nat.le_trans he1 he2, Nat.le_trans hl1 hl2, hleft2⟩
    · apply (spec_ok _).mpr
      exact ⟨hinv1, hlen1, hm1, hd1, he1, hl1⟩
  · exact ⟨inv, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem timeline_poll_ops_spec (self : timeline.TimelineCore) (s : TlLog)
    (slots : Slice timeline.Slot) (flush release : Bool)
    (inv : ActivityProof.invariant self.q) :
    self.poll_ops tlLogInst s slots flush release ⦃ res =>
      ActivityProof.invariant res.1.q ∧ res.2.2.val.length = slots.val.length ∧
      self.max_end_ns.val ≤ res.1.max_end_ns.val ∧
      (slots.val.length < 16384 → res = (self, s, slots)) ∧
      (16384 ≤ slots.val.length → (flush = true ∨ res.1.q.len = 0#usize) →
        res.1.last_end_ns = none) ⦄ := by
  unfold timeline.TimelineCore.poll_ops
  simp only [CoreModels.core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  split
  · rename_i hlt
    have hl : slots.val.length < 16384 := by unfold timeline.N at hlt; scalar_tac
    apply (spec_ok _).mpr
    exact ⟨inv, rfl, Nat.le_refl _, fun _ => rfl, fun h => by omega⟩
  · rename_i hge'
    have hge : 16384 ≤ slots.val.length := by unfold timeline.N at hge'; scalar_tac
    have hscan : self.q.scan flush ⦃ p => ActivityProof.invariant p.2 ⦄ := by
      unfold timeline.Fifo.scan ActivityProof.invariant at *
      cases flush <;> simp [inv]
    apply spec_bind hscan; rintro ⟨left, f⟩ hinvf
    dsimp only at hinvf
    have hlim : (if flush = true then ok (f, left) else do
        let i1 ← if left > 64#usize then ok 64#usize else ok left
        ok (f, i1)) ⦃ p => p.1 = f ⦄ := by
      cases flush
      · split
        · rename_i h; cases h
        · have hi1 : (if left > 64#usize then ok 64#usize else ok left) ⦃ _ => True ⦄ := by
            split <;> exact (spec_ok _).mpr trivial
          apply spec_bind hi1; intro _ _; exact (spec_ok _).mpr rfl
      · apply (spec_ok _).mpr; rfl
    apply spec_bind hlim; rintro ⟨f1, left1⟩ hf1
    dsimp only at hf1; subst hf1
    apply spec_bind (timeline_poll_ops_loop_spec { self with q := f1 } s slots flush release self.q.head left1 hge hinvf)
    rintro ⟨self1, os1, slots1⟩ ⟨hinv1, hlen1, hm1, _, _, _⟩
    dsimp only at hinv1 hlen1 hm1
    cases flush with
    | true =>
      apply (spec_ok _).mpr
      exact ⟨hinv1, hlen1, hm1, fun h => by omega, fun _ _ => rfl⟩
    | false =>
      have hpost : (if self1.q.len = 0#usize then
          ok ({ self1 with last_end_ns := none }, os1, slots1)
        else ok (self1, os1, slots1)) ⦃ res =>
          ActivityProof.invariant res.1.q ∧ res.2.2.val.length = slots.val.length ∧
          self.max_end_ns.val ≤ res.1.max_end_ns.val ∧
          (slots.val.length < 16384 → res = (self, s, slots)) ∧
          (16384 ≤ slots.val.length → (false = true ∨ res.1.q.len = 0#usize) →
            res.1.last_end_ns = none) ⦄ := by
        split
        · apply (spec_ok _).mpr
          exact ⟨hinv1, hlen1, hm1, fun h => by omega, fun _ _ => rfl⟩
        · rename_i hnz
          apply (spec_ok _).mpr
          refine ⟨hinv1, hlen1, hm1, fun h => by omega, fun _ ho => ?_⟩
          rcases ho with hf | hz
          · cases hf
          · exact (hnz hz).elim
      exact hpost

theorem timeline_calibrate_ops_rollback (self : timeline.TimelineCore) (s : TlLog)
    (ctx : Usize) (stream ev : U64)
    (h0 : self.anchor = 0#u64) (hev : s.nextEv = some ev) (hfail : s.putOk = false) :
    self.calibrate_ops tlLogInst s ctx stream ⦃ res =>
      res.1 = false ∧ res.2.1 = self ∧ res.2.2.drops = s.drops + 1 ⦄ := by
  unfold timeline.TimelineCore.calibrate_ops
  simp [h0, hev, hfail, tlLogInst]

theorem timeline_calibrate_ops_spec (self : timeline.TimelineCore) (s : TlLog)
    (ctx : Usize) (stream : U64) (inv : ActivityProof.invariant self.q) :
    self.calibrate_ops tlLogInst s ctx stream ⦃ res =>
      ActivityProof.invariant res.2.1.q ∧ res.2.1.max_end_ns = self.max_end_ns ∧
      s.drops ≤ res.2.2.drops ∧
      (self.anchor = 0#u64 → res.1 = true →
        res.2.1.context = ctx ∧ self.max_end_ns.val ≤ res.2.1.epoch.val) ∧
      (self.anchor ≠ 0#u64 → res.1 = true ∧ res.2.1.anchor = self.anchor) ⦄ := by
  unfold timeline.TimelineCore.calibrate_ops
  split
  · rename_i h0
    have hmk : tlLogInst.make_event s ⦃ p => p.2 = s ⦄ := by simp [tlLogInst]
    apply spec_bind hmk; rintro ⟨omk, s1⟩ hs1; dsimp only at hs1; subst hs1
    cases omk with
    | none =>
      apply (spec_ok _).mpr
      exact ⟨inv, rfl, Nat.le_refl _, fun _ h => Bool.noConfusion h, fun h => (h h0).elim⟩
    | some ev =>
      have hts1 : tlLogInst.timestamp s1 ⦃ p => p.2 = s1 ⦄ := by simp [tlLogInst]
      apply spec_bind hts1; rintro ⟨t1, s2⟩ hs2; dsimp only at hs2; subst hs2
      have hput : tlLogInst.put_event s2 ev stream ⦃ p => p.2 = s2 ⦄ := by simp [tlLogInst]
      apply spec_bind hput; rintro ⟨okp, s3⟩ hs3; dsimp only at hs3; subst hs3
      cases okp with
      | false =>
        dsimp only [tlLogInst]; simp only [bind_ok]
        apply (spec_ok _).mpr
        exact ⟨inv, rfl, by dsimp only; omega, fun _ h => Bool.noConfusion h, fun h => (h h0).elim⟩
      | true =>
        have hts2 : tlLogInst.timestamp s3 ⦃ p => p.2 = s3 ⦄ := by simp [tlLogInst]
        apply spec_bind hts2; rintro ⟨t2, s4⟩ hs4; dsimp only at hs4; subst hs4
        apply spec_bind (reanchor_monotonic self.max_end_ns t1 t2)
        intro ep ⟨hfl, _⟩
        apply (spec_ok _).mpr
        exact ⟨inv, rfl, Nat.le_refl _, fun _ _ => ⟨rfl, hfl⟩, fun h => (h h0).elim⟩
  · rename_i h0
    split
    · have hts0 : tlLogInst.timestamp s ⦃ p => p.2 = s ⦄ := by simp [tlLogInst]
      apply spec_bind hts0; rintro ⟨now0, s1⟩ hs1; dsimp only at hs1; subst hs1
      apply spec_bind (stale_anchor_spec self.epoch now0 timeline.REANCHOR_NS)
      intro stale _
      cases stale with
      | false =>
        apply (spec_ok _).mpr
        exact ⟨inv, rfl, Nat.le_refl _, fun h => (h0 h).elim, fun _ => ⟨rfl, rfl⟩⟩
      | true =>
        have hts1 : tlLogInst.timestamp s1 ⦃ p => p.2 = s1 ⦄ := by simp [tlLogInst]
        apply spec_bind hts1; rintro ⟨t1, s2⟩ hs2; dsimp only at hs2; subst hs2
        have hput : tlLogInst.put_event s2 self.anchor stream ⦃ p => p.2 = s2 ⦄ := by simp [tlLogInst]
        apply spec_bind hput; rintro ⟨okp, s3⟩ hs3; dsimp only at hs3; subst hs3
        cases okp with
        | false =>
          apply (spec_ok _).mpr
          exact ⟨inv, rfl, Nat.le_refl _, fun h => (h0 h).elim, fun _ => ⟨rfl, rfl⟩⟩
        | true =>
          have hts2 : tlLogInst.timestamp s3 ⦃ p => p.2 = s3 ⦄ := by simp [tlLogInst]
          apply spec_bind hts2; rintro ⟨t2, s4⟩ hs4; dsimp only at hs4; subst hs4
          apply spec_bind (reanchor_monotonic self.max_end_ns t1 t2)
          intro ep _
          have hbrk : self.q.break_chain ⦃ f => ActivityProof.invariant f ⦄ := by
            unfold timeline.Fifo.break_chain ActivityProof.invariant at *; simp [inv]
          apply spec_bind hbrk; intro f hf
          apply (spec_ok _).mpr
          exact ⟨hf, rfl, Nat.le_refl _, fun h => (h0 h).elim, fun _ => ⟨rfl, rfl⟩⟩
    · apply (spec_ok _).mpr
      exact ⟨inv, rfl, Nat.le_refl _, fun h => (h0 h).elim, fun _ => ⟨rfl, rfl⟩⟩

theorem timeline_stage_slot_ops_spec (s : TlLog) (slot : timeline.Slot)
    (stream : U64) (w : activity.Work) (chained : Bool) (prev : U64) :
    timeline.TimelineCore.stage_slot_ops tlLogInst s slot stream w chained prev ⦃ res =>
      s.drops ≤ res.2.1.drops ∧
      (chained = false → s.putOk = false → (slot.end ≠ 0#u64 ∨ s.nextEv ≠ none) →
        (slot.start ≠ 0#u64 ∨ s.nextEv ≠ none) →
        res.1 = false ∧ res.2.2.start = 0#u64 ∧ res.2.1.drops = s.drops + 1) ⦄ := by
  unfold timeline.TimelineCore.stage_slot_ops
  split
  · rename_i hend
    have hmk : tlLogInst.make_event s ⦃ p => p = (s.nextEv, s) ⦄ := by simp [tlLogInst]
    apply spec_bind hmk; rintro ⟨omk, s1⟩ h1; cases h1
    cases hmk' : s.nextEv with
    | none =>
      apply (spec_ok _).mpr
      refine ⟨Nat.le_refl _, fun _ _ he _ => ?_⟩
      rcases he with h | h
      · exact (h hend).elim
      · exact (h rfl).elim
    | some ev =>
      cases chained with
      | true =>
        simp only [↓reduceIte]
        apply spec_bind (insert { slot with «end» := ev } w true prev)
        rintro ⟨b, sl1⟩ _
        apply (spec_ok _).mpr; exact ⟨Nat.le_refl _, fun h => Bool.noConfusion h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · have hmk2 : tlLogInst.make_event s ⦃ p => p = (some ev, s) ⦄ := by simp [tlLogInst, hmk']
          apply spec_bind hmk2; rintro ⟨omk2, s2⟩ h2; cases h2
          have hput : tlLogInst.put_event s ev stream ⦃ p => p = (s.putOk, s) ⦄ := by simp [tlLogInst]
          apply spec_bind hput; rintro ⟨okp, s3⟩ h3; cases h3
          cases hput' : s.putOk with
          | true =>
            apply spec_bind (insert { slot with start := ev, «end» := ev } w false prev)
            rintro ⟨b, sl1⟩ _
            apply (spec_ok _).mpr; exact ⟨Nat.le_refl _, fun _ h => Bool.noConfusion h⟩
          | false =>
            dsimp only [tlLogInst]; simp only [bind_ok]
            apply (spec_ok _).mpr
            exact ⟨by dsimp only; omega, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩
        · have hput : tlLogInst.put_event s slot.start stream ⦃ p => p = (s.putOk, s) ⦄ := by simp [tlLogInst]
          apply spec_bind hput; rintro ⟨okp, s3⟩ h3; cases h3
          cases hput' : s.putOk with
          | true =>
            apply spec_bind (insert { slot with «end» := ev } w false prev)
            rintro ⟨b, sl1⟩ _
            apply (spec_ok _).mpr; exact ⟨Nat.le_refl _, fun _ h => Bool.noConfusion h⟩
          | false =>
            dsimp only [tlLogInst]; simp only [bind_ok]
            apply (spec_ok _).mpr
            exact ⟨by dsimp only; omega, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  · cases chained with
    | true =>
      simp only [↓reduceIte]
      apply spec_bind (insert slot w true prev)
      rintro ⟨b, sl1⟩ _
      apply (spec_ok _).mpr; exact ⟨Nat.le_refl _, fun h => Bool.noConfusion h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hst
        have hmk : tlLogInst.make_event s ⦃ p => p = (s.nextEv, s) ⦄ := by simp [tlLogInst]
        apply spec_bind hmk; rintro ⟨omk, s1⟩ h1; cases h1
        cases hmk' : s.nextEv with
        | none =>
          apply (spec_ok _).mpr
          refine ⟨Nat.le_refl _, fun _ _ _ hs => ?_⟩
          rcases hs with h | h
          · exact (h hst).elim
          · exact (h rfl).elim
        | some ev =>
          have hput : tlLogInst.put_event s ev stream ⦃ p => p = (s.putOk, s) ⦄ := by simp [tlLogInst]
          apply spec_bind hput; rintro ⟨okp, s3⟩ h3; cases h3
          cases hput' : s.putOk with
          | true =>
            apply spec_bind (insert { slot with start := ev } w false prev)
            rintro ⟨b, sl1⟩ _
            apply (spec_ok _).mpr; exact ⟨Nat.le_refl _, fun _ h => Bool.noConfusion h⟩
          | false =>
            dsimp only [tlLogInst]; simp only [bind_ok]
            apply (spec_ok _).mpr
            exact ⟨by dsimp only; omega, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩
      · have hput : tlLogInst.put_event s slot.start stream ⦃ p => p = (s.putOk, s) ⦄ := by simp [tlLogInst]
        apply spec_bind hput; rintro ⟨okp, s3⟩ h3; cases h3
        cases hput' : s.putOk with
        | true =>
          apply spec_bind (insert slot w false prev)
          rintro ⟨b, sl1⟩ _
          apply (spec_ok _).mpr; exact ⟨Nat.le_refl _, fun _ h => Bool.noConfusion h⟩
        | false =>
          dsimp only [tlLogInst]; simp only [bind_ok]
          apply (spec_ok _).mpr
          exact ⟨by dsimp only; omega, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem ite_spec {α : Type} {c : Prop} [Decidable c] {a b : RustM α} {P : α → Prop}
    (ha : a ⦃ P ⦄) (hb : b ⦃ P ⦄) : (if c then a else b) ⦃ P ⦄ := by
  by_cases h : c <;> simp only [h, ↓reduceIte]
  · exact ha
  · exact hb

private theorem fifo_prepare_invariant (f : timeline.Fifo) (stream : U64)
    (w : activity.Work) (last : core.option.Option activity.Work)
    (inv : ActivityProof.invariant f) :
    f.prepare stream w last ⦃ p => ActivityProof.invariant p.2 ⦄ := by
  unfold timeline.Fifo.prepare
  repeat (first | apply ite_spec | (cases last <;> dsimp only) | exact (spec_ok _).mpr inv)

theorem timeline_begin_ops_spec (self : timeline.TimelineCore) (s : TlLog)
    (slots : Slice timeline.Slot) (ctx : Usize) (stream : U64) (w : activity.Work)
    (inv : ActivityProof.invariant self.q) :
    self.begin_ops tlLogInst s slots ctx stream w ⦃ res =>
      ActivityProof.invariant res.2.1.q ∧ res.2.2.2.val.length = slots.val.length ∧
      (slots.val.length < 16384 → res = (false, self, s, slots)) ⦄ := by
  unfold timeline.TimelineCore.begin_ops
  simp only [CoreModels.core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  split
  · apply (spec_ok _).mpr; exact ⟨inv, rfl, fun _ => rfl⟩
  · rename_i hge'
    have hge : 16384 ≤ slots.val.length := by unfold timeline.N at hge'; scalar_tac
    apply spec_bind (timeline_calibrate_ops_spec self s ctx stream inv)
    rintro ⟨okc, self1, os1⟩ ⟨hinv1, _, _, _, _⟩
    dsimp only at hinv1
    cases okc with
    | false =>
      apply (spec_ok _).mpr; exact ⟨hinv1, rfl, fun h => by omega⟩
    | true =>
      have hsub4 : (timeline.N - 4#usize : RustM Usize) ⦃ _ => True ⦄ := by
        unfold timeline.N; step*
      apply spec_bind hsub4; intro lim _
      have hpoll : (if self1.q.len >= lim then
          self1.poll_ops tlLogInst os1 slots false false
        else ok (self1, os1, slots)) ⦃ p =>
          ActivityProof.invariant p.1.q ∧ p.2.2.val.length = slots.val.length ⦄ := by
        split
        · apply spec_mono (timeline_poll_ops_spec self1 os1 slots false false hinv1)
          intro p hp; exact ⟨hp.1, hp.2.1⟩
        · apply (spec_ok _).mpr; exact ⟨hinv1, rfl⟩
      apply spec_bind hpoll; rintro ⟨self2, os2, slots1⟩ ⟨hinv2, hlen1⟩
      dsimp only at hinv2 hlen1
      have hce0 : tlLogInst.chain_epoch os2 ⦃ _ => True ⦄ := by simp [tlLogInst]
      apply spec_bind hce0; intro ep _
      have hce : (if (self2.chain_epoch != ep) = true then do
          let f1 ← self2.q.break_chain
          ok (ep, f1)
        else ok (self2.chain_epoch, self2.q)) ⦃ p => ActivityProof.invariant p.2 ⦄ := by
        split
        · unfold timeline.Fifo.break_chain ActivityProof.invariant at *; simp [hinv2]
        · apply (spec_ok _).mpr; exact hinv2
      apply spec_bind hce; rintro ⟨ce2, f⟩ hinvf
      dsimp only at hinvf
      have hprev : timeline.previous f.tail ⦃ _ => True ⦄ := by
        unfold timeline.previous; step*
      apply spec_bind hprev; intro p1 _
      have hsub1 : (timeline.N - 1#usize : RustM Usize) ⦃ r => r = 16383#usize ⦄ := by
        unfold timeline.N; step*
      apply spec_bind hsub1; intro n1 hn1; subst hn1
      simp only [lift, bind_ok]
      have hpi : (p1 &&& 16383#usize).val < slots1.val.length := by
        have := mask_16383_lt p1; omega
      step as ⟨sp, _⟩
      have hbrk : (if f.chain = true then if sp.end = 0#u64 then f.break_chain else ok f else ok f) ⦃ f1 =>
          ActivityProof.invariant f1 ⦄ := by
        split
        · split
          · unfold timeline.Fifo.break_chain ActivityProof.invariant at *; simp [hinvf]
          · apply (spec_ok _).mpr; exact hinvf
        · apply (spec_ok _).mpr; exact hinvf
      apply spec_bind hbrk; intro f1 hinvf1
      apply spec_bind (fifo_prepare_invariant f1 stream w sp.work hinvf1)
      rintro ⟨optc, f2⟩ hinvf2
      dsimp only at hinvf2
      cases optc with
      | none =>
        apply (spec_ok _).mpr; exact ⟨hinvf2, hlen1, fun h => by omega⟩
      | some chained =>
        have hci : (f2.tail &&& 16383#usize).val < slots1.val.length := by
          have := mask_16383_lt f2.tail; omega
        step as ⟨sc, back, _, _, hback⟩
        apply spec_bind (timeline_stage_slot_ops_spec os2 sc stream w chained sp.end)
        rintro ⟨b1, os3, s2⟩ _
        have hblen : (back s2).val.length = slots1.val.length := by rw [hback]; simp [Slice.set]
        apply (spec_ok _).mpr
        exact ⟨hinvf2, hblen.trans hlen1, fun h => by omega⟩

theorem timeline_finish_ops_spec (self : timeline.TimelineCore) (s : TlLog)
    (slots : Slice timeline.Slot) (success : Bool)
    (inv : ActivityProof.invariant self.q) (room : self.q.len.val < 16383) :
    self.finish_ops tlLogInst s slots success ⦃ res =>
      ActivityProof.invariant res.1.q ∧ res.2.2.val.length = slots.val.length ∧
      (slots.val.length < 16384 → res = (self, s, slots)) ∧
      (16384 ≤ slots.val.length → success = true → s.putOk = false →
        res.2.1.drops = s.drops + 1 ∧ res.2.1.losts = s.losts + 1 ∧ res.1.q = self.q) ∧
      (16384 ≤ slots.val.length → success = false →
        res.2.1.drops = s.drops ∧ res.2.1.losts = s.losts ∧ res.1.q = self.q) ⦄ := by
  unfold timeline.TimelineCore.finish_ops
  simp only [CoreModels.core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  split
  · rename_i hlt
    have hl : slots.val.length < 16384 := by unfold timeline.N at hlt; scalar_tac
    apply (spec_ok _).mpr
    exact ⟨inv, rfl, fun _ => rfl, fun h => by omega, fun h => by omega⟩
  · rename_i hge'
    have hge : 16384 ≤ slots.val.length := by unfold timeline.N at hge'; scalar_tac
    have hsub1 : (timeline.N - 1#usize : RustM Usize) ⦃ r => r = 16383#usize ⦄ := by
      unfold timeline.N; step*
    apply spec_bind hsub1; intro n1 hn1; subst hn1
    simp only [lift, bind_ok]
    have hci : (self.q.tail &&& 16383#usize).val < slots.val.length := by
      have := mask_16383_lt self.q.tail; omega
    step as ⟨sp, _⟩
    have hrec : (if success = true then do
        let (recorded1, os2) ← tlLogInst.put_event s sp.end self.q.stream
        ok (os2, recorded1)
      else ok (s, false)) ⦃ p => p = (s, success && s.putOk) ⦄ := by
      cases success <;> simp [tlLogInst]
    apply spec_bind hrec; rintro ⟨os1, recorded⟩ hp; cases hp
    step as ⟨sc, back, _, _, hback⟩
    apply spec_bind (commit self.q sc success (success && s.putOk) inv room)
    rintro ⟨f, s2⟩ ⟨hinvf, hrest⟩
    dsimp only at hinvf hrest
    have hblen : (back s2).val.length = slots.val.length := by rw [hback]; simp [Slice.set]
    cases success with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      apply (spec_ok _).mpr
      exact ⟨hinvf, hblen, fun h => by omega, fun _ h => h.elim, fun _ _ => ⟨rfl, rfl, hrest.1⟩⟩
    | true =>
      cases hput : s.putOk with
      | true =>
        simp only [hput, Bool.true_and, ↓reduceIte] at hrest ⊢
        apply (spec_ok _).mpr
        exact ⟨hinvf, hblen, fun h => by omega, fun _ _ h => Bool.noConfusion h, fun _ h => Bool.noConfusion h⟩
      | false =>
        dsimp only [tlLogInst]; simp only [hput, Bool.true_and, Bool.false_eq_true, ↓reduceIte, bind_ok] at hrest ⊢
        apply (spec_ok _).mpr
        exact ⟨hinvf, hblen, fun h => by omega, fun _ _ _ => ⟨rfl, rfl, hrest.1⟩, fun _ h => Bool.noConfusion h⟩

theorem timeline_release_ops_loop_spec (s : TlLog) (slots : Slice timeline.Slot) (i : Usize)
    (hi : i.val ≤ slots.val.length) :
    timeline.TimelineCore.release_ops_loop tlLogInst s slots i ⦃ res =>
      res.2.val.length = slots.val.length ∧ s.drops ≤ res.1.drops ∧
      ∀ j (hj : j < res.2.val.length), i.val ≤ j →
        (res.2.val[j]'hj).work = none ∧ (res.2.val[j]'hj).start = 0#u64 ∧ (res.2.val[j]'hj).end = 0#u64 ⦄ := by
  unfold timeline.TimelineCore.release_ops_loop
  apply loop.spec_decr_nat
    (fun st => slots.val.length - st.2.2.val)
    (fun st => st.2.1.val.length = slots.val.length ∧ st.2.2.val ≤ slots.val.length ∧
      s.drops ≤ st.1.drops ∧
      ∀ j (hj : j < st.2.1.val.length), i.val ≤ j → j < st.2.2.val →
        (st.2.1.val[j]'hj).work = none ∧ (st.2.1.val[j]'hj).start = 0#u64 ∧ (st.2.1.val[j]'hj).end = 0#u64)
  · rintro ⟨os1, slots1, k⟩ ⟨hlen1, hkle, hd1, hpref⟩
    dsimp only at hlen1 hkle hd1 hpref ⊢
    unfold timeline.TimelineCore.release_ops_loop.body
    simp only [CoreModels.core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
    split
    · rename_i hlt
      have hklt : k.val < slots1.val.length := by scalar_tac
      step as ⟨sc, back, _, _, hback⟩
      subst hback
      have hrel : sc.release ⦃ p => p.2.work = none ∧ p.2.start = 0#u64 ∧ p.2.end = 0#u64 ⦄ := by
        unfold timeline.Slot.release timeline.Slot.empty; simp
      apply spec_bind hrel; rintro ⟨⟨a, b⟩, s1⟩ ⟨hs1w, hs1s, hs1e⟩
      dsimp only at hs1w hs1s hs1e
      have hda : (if (a != 0#u64) = true then tlLogInst.drop_event os1 a else ok os1) ⦃ o => os1.drops ≤ o.drops ⦄ := by
        split <;> simp [tlLogInst]
      apply spec_bind hda; intro os2 hd2
      have hdb : (if (b != 0#u64) = true then tlLogInst.drop_event os2 b else ok os2) ⦃ o => os2.drops ≤ o.drops ⦄ := by
        split <;> simp [tlLogInst]
      apply spec_bind hdb; intro os3 hd3
      have hkl_max : k.val + 1 ≤ Usize.max := by scalar_tac
      step as ⟨k1, hk1⟩
      have hblen : (slots1.set k s1).val.length = slots1.val.length := by simp [Slice.set]
      refine ⟨hblen.trans hlen1, by omega, by omega, ?_, by omega⟩
      intro j hj hji hjk1
      by_cases hjeq : j = k.val
      · subst hjeq
        have hget : (slots1.set k s1).val[k.val]'hj = s1 := by
          simp only [Slice.set]; exact Slice.getElem_Nat_setAtNat_eq _ _ _ hklt
        rw [hget]; exact ⟨hs1w, hs1s, hs1e⟩
      · have hj1 : j < slots1.val.length := by omega
        have hget : (slots1.set k s1).val[j]'hj = slots1.val[j]'hj1 := by
          simp only [Slice.set]; exact Slice.getElem_Nat_setAtNat_ne _ _ _ _ ⟨Ne.symm hjeq, hj1⟩
        rw [hget]
        exact hpref j hj1 hji (by omega)
    · rename_i hge
      have hkeq : k.val = slots1.val.length := by scalar_tac
      apply (spec_ok _).mpr
      dsimp only
      exact ⟨hlen1, hd1, fun j hj hji => hpref j hj hji (by omega)⟩
  · exact ⟨rfl, hi, Nat.le_refl _, fun _ _ h1 h2 => by dsimp only at h1 h2; omega⟩

theorem timeline_release_ops_spec (self : timeline.TimelineCore) (s : TlLog)
    (slots : Slice timeline.Slot) :
    self.release_ops tlLogInst s slots ⦃ res =>
      res.2.2.val.length = slots.val.length ∧
      (self.anchor = 0#u64 → res = (self, s, slots)) ∧
      (self.anchor ≠ 0#u64 →
        res.1.anchor = 0#u64 ∧ res.1.context = 0#usize ∧ res.1.epoch = 0#u64 ∧
        res.1.max_end_ns = 0#u64 ∧ res.1.last_end_ns = none ∧
        ActivityProof.invariant res.1.q ∧ s.drops + 1 ≤ res.2.1.drops ∧
        ∀ j (hj : j < res.2.2.val.length),
          (res.2.2.val[j]'hj).work = none ∧ (res.2.2.val[j]'hj).start = 0#u64 ∧ (res.2.2.val[j]'hj).end = 0#u64) ⦄ := by
  unfold timeline.TimelineCore.release_ops
  split
  · rename_i h0
    apply (spec_ok _).mpr
    exact ⟨rfl, fun _ => rfl, fun h => (h h0).elim⟩
  · rename_i h0
    have hdrop : tlLogInst.drop_event s self.anchor ⦃ o => o = { s with drops := s.drops + 1 } ⦄ := by
      simp [tlLogInst]
    apply spec_bind hdrop; intro s1 hs1; subst hs1
    apply spec_bind (timeline_release_ops_loop_spec { s with drops := s.drops + 1 } slots 0#usize (Nat.zero_le _))
    rintro ⟨os2, slots1⟩ ⟨hlen1, hd2, hall⟩
    dsimp only at hlen1 hd2 hall
    have hemp : timeline.Fifo.empty ⦃ f => ActivityProof.invariant f ⦄ := by
      unfold timeline.Fifo.empty ActivityProof.invariant; simp
    apply spec_bind hemp; intro f hf
    apply (spec_ok _).mpr
    exact ⟨hlen1, fun h => (h0 h).elim, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, hf, hd2, fun j hj => hall j hj (Nat.zero_le _)⟩⟩

end TimelineProof
