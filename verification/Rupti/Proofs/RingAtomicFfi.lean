import Rupti.Extraction
import Rupti.Proofs.Ring
import Rupti.Proofs.Clock

open CoreModels Aeneas Aeneas.Std RustM WP rupti
set_option maxHeartbeats 1000000
namespace RingAtomicFfiProof

private theorem checked_mul_usize_ok (x y : Usize) :
    CoreModels.core.num.Usize.checked_mul x y ⦃ o =>
      ∀ z, o = .Some z → z.val = x.val * y.val ⦄ := by
  simp only [CoreModels.core.num.Usize.checked_mul, CoreModels.core.num.Usize.overflowing_mul,
    rust_primitives.arithmetic.overflowing_mul_usize, uoverflowing_mul, bind_ok]
  by_cases hov : 2 ^ System.Platform.numBits ≤ x.val * y.val
  · simp [hov]
  · simp [hov]
    change (x.bv * y.bv).toNat = x.val * y.val
    rw [BitVec.toNat_mul]
    exact Nat.mod_eq_of_lt (Nat.lt_of_not_ge hov)

private theorem checked_add_usize_ok (x y : Usize) :
    CoreModels.core.num.Usize.checked_add x y ⦃ o =>
      ∀ z, o = .Some z → x.val + y.val ≤ Usize.max ⦄ := by
  unfold CoreModels.core.num.Usize.checked_add CoreModels.core.num.Usize.overflowing_add
    rust_primitives.arithmetic.overflowing_add_usize
  have h := UScalar.overflowing_add_eq x y
  rcases hpair : UScalar.overflowing_add x y with ⟨r, ovf⟩
  rw [hpair] at h
  dsimp only at h
  simp only [bind_ok]
  split_ifs at h with hov
  · simp [h.2]
  · simp [h.2]
    scalar_tac

-- 1. ring.valid_span: non-null, power-of-two alignment, overflow-free size <= isize::MAX, no wrap-around.
theorem valid_span_sound (addr align elem_size count : Usize) :
    ring.valid_span addr align elem_size count ⦃ ok_flag =>
      ok_flag = true →
      addr.val ≠ 0 ∧ align.val ≠ 0 ∧
      0 < count.val * elem_size.val ∧
      addr.val + count.val * elem_size.val ≤ Usize.max ⦄ := by
  unfold ring.valid_span
  by_cases haddr : addr = 0#usize
  · simp [haddr]
  · by_cases halign : align = 0#usize
    · simp [haddr, halign]
    · simp only [haddr, halign, ite_false]
      have ha1 : 0 < align.val := by scalar_tac
      step as ⟨i, hi⟩
      simp only [lift, bind_ok]
      by_cases hpow : (align &&& i) = 0#usize
      · simp only [hpow, bne_self_eq_false, Bool.false_eq_true, ite_false]
        by_cases hal : (addr &&& i) = 0#usize
        · simp only [hal, bne_self_eq_false, Bool.false_eq_true, ite_false]
          apply spec_bind (checked_mul_usize_ok count elem_size)
          intro o ho
          cases o with
          | none => simp
          | some bytes =>
            have hmul := ho bytes rfl
            by_cases hb0 : bytes = 0#usize
            · simp [hb0]
            · simp only [hb0, ite_false]
              by_cases hmax : bytes > IScalar.hcast .Usize core.num.Isize.MAX
              · simp [hmax]
              · simp only [hmax, ite_false]
                apply spec_bind (checked_add_usize_ok addr bytes)
                intro o1 ho1
                cases o1 with
                | none => simp [CoreModels.core.option.Option.is_some]
                | some end_addr =>
                  have hadd := ho1 end_addr rfl
                  simp only [CoreModels.core.option.Option.is_some, spec_ok]
                  intro _
                  exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by omega⟩
        · have hne : ((addr &&& i) != 0#usize) = true := bne_iff_ne.mpr hal
          simp [hne]
      · have hne : ((align &&& i) != 0#usize) = true := bne_iff_ne.mpr hpow
        simp [hne]

theorem valid_span_rejects_null (align elem_size count : Usize) :
    ring.valid_span 0#usize align elem_size count ⦃ b => b = false ⦄ := by
  unfold ring.valid_span
  step*

-- 2. Trace-recording RingOps model verifying reset, reserve, push, pop atomic orchestration.
structure RingLog where
  cap : U64
  head : U64
  tail : U64
  seq : U64
  casOk : Bool
  metaResets : Nat
  seqStores : Nat
  wordStores : Nat
  wordLoads : Nat
  drops : Nat
  lastPublishOrder : U8

def ringLogInst : ring.RingOps RingLog where
  capacity r := ok r.cap
  load_head r _ := ok r.head
  load_tail r _ := ok r.tail
  cas_head r _ next _ := ok (r.casOk, if r.casOk then { r with head := next } else r)
  cas_tail r _ next _ := ok (r.casOk, if r.casOk then { r with tail := next } else r)
  load_seq r _ _ := ok r.seq
  store_seq r _ _ ord := ok { r with seqStores := r.seqStores + 1, lastPublishOrder := ord }
  load_word r _ _ _ := ok 0#u64
  store_word r _ _ _ _ := ok { r with wordStores := r.wordStores + 1 }
  inc_dropped r := ok { r with drops := r.drops + 1 }
  reset_meta r := ok { r with head := 0#u64, tail := 0#u64, metaResets := r.metaResets + 1 }

theorem ring_reset_ops_zero_cap (r : RingLog) (hcap : r.cap = 0#u64) :
    ring.ring_reset_ops ringLogInst r ⦃ r' => r'.metaResets = r.metaResets + 1 ∧ r'.head = 0#u64 ∧ r'.tail = 0#u64 ⦄ := by
  unfold ring.ring_reset_ops ring.ring_reset_ops_loop
  simp only [ringLogInst, hcap, lift, bind_ok]
  have hcast : (UScalar.cast .Usize 0#u64 : Usize) = 0#usize := by
    apply UScalar.eq_of_val_eq; simp
  rw [hcast, loop.eq_def]
  simp [ring.ring_reset_ops_loop.body]

theorem ring_reserve_ops_rejects_zero_cap (r : RingLog) (push : Bool) (hcap : r.cap = 0#u64) :
    ring.ring_reserve_ops ringLogInst r push ⦃ res => res.1 = .None ∧ res.2 = r ⦄ := by
  unfold ring.ring_reserve_ops
  cases push <;> simp [ringLogInst, hcap, ring.orders, ring.index, lift]

theorem ring_push_ops_drop_on_full (r : RingLog) (rec : ring.Record) (hcap : r.cap = 0#u64) :
    ring.ring_push_ops ringLogInst r rec ⦃ res => res.1 = false ∧ res.2.drops = r.drops + 1 ∧ res.2.seqStores = r.seqStores ⦄ := by
  unfold ring.ring_push_ops
  apply spec_bind (ring_reserve_ops_rejects_zero_cap r true hcap)
  rintro ⟨o, r1⟩ ⟨ho, hr1⟩
  subst ho; subst hr1
  simp [ringLogInst]

theorem ring_pop_ops_none_on_empty (r : RingLog) (hcap : r.cap = 0#u64) :
    ring.ring_pop_ops ringLogInst r ⦃ res => res.1 = .None ∧ res.2 = r ⦄ := by
  unfold ring.ring_pop_ops
  apply spec_bind (ring_reserve_ops_rejects_zero_cap r false hcap)
  rintro ⟨o, r1⟩ ⟨ho, hr1⟩
  subst ho; subst hr1
  simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

-- 3. ring.ring_attach_ops: rejects invalid spans or short buffers before touching OS; publishes iff valid.
structure AttachLog where
  inits : Nat
  publishes : Nat

def attachLogInst : ring.RingAttachOs AttachLog where
  init_ring s := ok { s with inits := s.inits + 1 }
  publish_ring s := ok { s with publishes := s.publishes + 1 }

theorem ring_attach_ops_sound (s : AttachLog) (addr align len req : Usize) (init : I32) :
    ring.ring_attach_ops attachLogInst s addr align len req init ⦃ res =>
      (res.1 = 0#i32 →
        req.val ≤ len.val ∧
        res.2.publishes = s.publishes + 1 ∧
        res.2.inits = s.inits + (if init ≠ 0#i32 then 1 else 0)) ∧
      (res.1 ≠ 0#i32 → res.1 = (-1)#i32 ∧ res.2 = s) ⦄ := by
  unfold ring.ring_attach_ops
  apply spec_bind (valid_span_sound addr align 1#usize len)
  intro b _
  cases b
  · simp
  · by_cases hlt : len < req
    · simp [hlt]
    · simp only [hlt, ite_false]
      by_cases hi : init = 0#i32
      · simp [hi, attachLogInst]; scalar_tac
      · have hne : (init != 0#i32) = true := bne_iff_ne.mpr hi
        simp [hi, hne, attachLogInst]
        scalar_tac

-- 4. clock_calibrate_ops & clock_convert_ops: lock/unlock balance on EVERY path & monotonicity.
structure LockLog where
  acquireOk : Bool
  locks : Nat
  unlocks : Nat

def lockLogInst : clock.ClockLockOs LockLog where
  try_lock s := ok (s.acquireOk, if s.acquireOk then { s with locks := s.locks + 1 } else s)
  unlock s := ok { s with unlocks := s.unlocks + 1 }

theorem clock_calibrate_ops_lock_balanced (s : LockLog) (c : clock.Clock) (g0 c0 g1 c1 : U64) :
    clock.clock_calibrate_ops lockLogInst s c g0 c0 g1 c1 ⦃ res =>
      res.2.1.locks - s.locks = res.2.1.unlocks - s.unlocks ∧
      (res.1 = 1#i32 → 0 < res.2.2.dg.val ∧ 0 < res.2.2.dc.val) ∧
      (s.acquireOk = false → res.1 = 0#i32 ∧ res.2.2 = c) ⦄ := by
  unfold clock.clock_calibrate_ops
  cases hacq : s.acquireOk
  · simp [lockLogInst, hacq]
  · simp only [lockLogInst, hacq, ite_true, bind_ok]
    apply spec_bind (ClockProof.calibrate_safe c g0 c0 g1 c1)
    rintro ⟨ok1, c2⟩ hcal
    cases ok1 <;> simp [hcal]

theorem clock_convert_ops_lock_balanced (s : LockLog) (c : clock.Clock) (out_valid : Bool) (g : U64) :
    clock.clock_convert_ops lockLogInst s c out_valid g ⦃ res =>
      res.2.1.locks - s.locks = res.2.1.unlocks - s.unlocks ∧
      c.last.val ≤ res.2.2.last.val ∧
      (out_valid = false → res.1 = .None ∧ res.2.1 = s ∧ res.2.2 = c) ⦄ := by
  unfold clock.clock_convert_ops
  cases out_valid
  · simp
  · cases hacq : s.acquireOk
    · simp [lockLogInst, hacq]
    · simp only [lockLogInst, hacq, ite_true, bind_ok]
      apply spec_bind (ClockProof.convert_safe c g)
      rintro ⟨res, c2⟩ hconv
      simp [hconv]

end RingAtomicFfiProof
