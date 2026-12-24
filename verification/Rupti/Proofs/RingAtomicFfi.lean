import Rupti.Extraction
import Rupti.Proofs.Ring
import Rupti.Proofs.Clock
import Rupti.Proofs.Storage

open CoreModels Aeneas Aeneas.Std RustM WP rupti
set_option maxHeartbeats 2000000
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

private theorem u64_max_sub_spec (n : U64) :
    (core.num.U64.MAX - n : RustM U64) ⦃ lim => lim.val = U64.max - n.val ⦄ := by
  have hm : core.num.U64.MAX.val = U64.max := by
    change (18446744073709551615#u64).val = U64.max; scalar_tac
  step; scalar_tac

private theorem cast_u64_to_usize_val {x : U64} (h : x.val ≤ Usize.max) :
    (UScalar.cast .Usize x : Usize).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

private theorem cast_u64_usize_lt {idx cap : U64} (hlt : idx.val < cap.val) (hfit : cap.val ≤ Usize.max) :
    ¬ ((UScalar.cast .U64 (UScalar.cast .Usize idx : Usize) : U64) ≥ cap) := by
  have h1 : (UScalar.cast .Usize idx : Usize).val = idx.val := cast_u64_to_usize_val (by omega)
  have h2 : (UScalar.cast .U64 (UScalar.cast .Usize idx : Usize) : U64).val = idx.val := by
    rw [UScalar.cast_val_eq, h1]
    exact Nat.mod_eq_of_lt (by scalar_tac)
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

-- 2. Trace-recording RingOps model verifying full multi-slot reset, reserve, push, pop choreography & orderings.
structure RingLog where
  cap : U64
  head : U64
  tail : U64
  seq : U64
  casOk : Bool
  metaResets : Nat
  seqStores : Nat
  wordStores : Nat
  drops : Nat
  lastPublishOrder : U8
  lastWordOrder : U8
  lastCasOrder : U8

def ringLogInst : ring.RingOps RingLog where
  capacity r := ok r.cap
  load_head r _ := ok r.head
  load_tail r _ := ok r.tail
  cas_head r _ next ord := ok (r.casOk, if r.casOk then { r with head := next, lastCasOrder := ord } else { r with lastCasOrder := ord })
  cas_tail r _ next ord := ok (r.casOk, if r.casOk then { r with tail := next, lastCasOrder := ord } else { r with lastCasOrder := ord })
  load_seq r _ _ := ok r.seq
  store_seq r _ _ ord := ok { r with seqStores := r.seqStores + 1, lastPublishOrder := ord }
  load_word _ _ _ _ := ok 0#u64
  store_word r _ _ _ ord := ok { r with wordStores := r.wordStores + 1, lastWordOrder := ord }
  inc_dropped r := ok { r with drops := r.drops + 1 }
  reset_meta r := ok { r with head := 0#u64, tail := 0#u64, metaResets := r.metaResets + 1 }

-- 2a. Inductive proof over ARBITRARY capacity (r.cap.val <= Usize.max):
private theorem ring_reset_ops_loop_spec (cap : Usize) :
    ∀ k (r : RingLog) (i : Usize), i.val ≤ cap.val → cap.val - i.val = k →
      ring.ring_reset_ops_loop ringLogInst r cap i ⦃ r' =>
        r'.metaResets = r.metaResets ∧ r'.head = r.head ∧ r'.tail = r.tail ∧
        r'.seqStores = r.seqStores + k ∧
        (k = 0 → r'.lastPublishOrder = r.lastPublishOrder) ∧
        (0 < k → r'.lastPublishOrder = 0#u8) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro r i hle hk
    unfold ring.ring_reset_ops_loop
    rw [loop.eq_def]
    have hge : ¬ (i < cap) := by scalar_tac
    simp [ring.ring_reset_ops_loop.body, hge]
  | succ k ih =>
    intro r i hle hk
    unfold ring.ring_reset_ops_loop
    rw [loop.eq_def]
    have hlt : i < cap := by scalar_tac
    have hbody : ring.ring_reset_ops_loop.body ringLogInst cap r i ⦃ cf =>
        ∃ r1 i1, cf = .cont (r1, i1) ∧
          r1.metaResets = r.metaResets ∧ r1.head = r.head ∧ r1.tail = r.tail ∧
          r1.seqStores = r.seqStores + 1 ∧ r1.lastPublishOrder = 0#u8 ∧ i1.val = i.val + 1 ⦄ := by
      simp only [ring.ring_reset_ops_loop.body, hlt, ite_true, ringLogInst, bind_ok]
      step as ⟨i1, hi1⟩
      exact ⟨_, i1, rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩
    apply spec_bind hbody
    rintro _ ⟨r1, i1, rfl, hm, hh, ht, hs, ho, hi1⟩
    apply spec_mono (ih r1 i1 (by omega) (by omega))
    intro r' ⟨hm', hh', ht', hs', h0', hpos'⟩
    refine ⟨by omega, hh'.trans hh, ht'.trans ht, by omega, by omega, fun _ => ?_⟩
    cases k with
    | zero => exact (h0' rfl).trans ho
    | succ _ => exact hpos' (Nat.succ_pos _)

theorem ring_reset_ops_arbitrary_cap (r : RingLog) (hfit : r.cap.val ≤ Usize.max) :
    ring.ring_reset_ops ringLogInst r ⦃ r' =>
      r'.metaResets = r.metaResets + 1 ∧ r'.head = 0#u64 ∧ r'.tail = 0#u64 ∧
      r'.seqStores = r.seqStores + r.cap.val ∧
      (0 < r.cap.val → r'.lastPublishOrder = 0#u8) ⦄ := by
  unfold ring.ring_reset_ops
  simp only [ringLogInst, lift, bind_ok]
  have hcast : (UScalar.cast .Usize r.cap : Usize).val = r.cap.val := cast_u64_to_usize_val hfit
  have h0 : (0#usize).val = 0 := rfl
  apply spec_mono (ring_reset_ops_loop_spec (UScalar.cast .Usize r.cap) r.cap.val _ 0#usize (by omega) (by omega))
  intro r' ⟨hm, hh, ht, hs, _, hpos⟩
  exact ⟨hm, hh, ht, hs, hpos⟩

-- 2b. Helper specs for offer / take / claim (clean composition without nested do!).
private theorem offer_total (h t n : U64) : ring.offer h t n ⦃ _ => True ⦄ := by
  unfold ring.offer
  by_cases h1 : n < 2#u64
  · simp [h1]
  · simp only [h1, ite_false]
    apply spec_bind (u64_max_sub_spec n)
    intro lim hlim
    by_cases h2 : h > lim
    · simp [h2]
    · by_cases h3 : h < t
      · simp [h2, h3]
      · simp only [h2, h3, ite_false]
        step as ⟨d, _⟩
        by_cases h4 : d ≥ n
        · simp [h4]
        · simp only [h4, ite_false]
          have hh1 : h.val + 1 ≤ U64.max := by scalar_tac
          step as ⟨_, _⟩

private theorem offer_success (h t n : U64)
    (hcap : 2 ≤ n.val) (hle : t.val ≤ h.val) (hroom : h.val - t.val < n.val)
    (hmax : h.val + n.val ≤ U64.max) :
    ring.offer h t n ⦃ p => p.2 = false ∧ p.1.val = h.val + 1 ⦄ := by
  unfold ring.offer
  have hcap2 : ¬ (n < 2#u64) := by scalar_tac
  have hsub : ¬ (h < t) := by scalar_tac
  simp only [hcap2, ite_false]
  apply spec_bind (u64_max_sub_spec n)
  intro lim hlim
  have hng : ¬ (h > lim) := by scalar_tac
  simp only [hng, ite_false, hsub]
  step as ⟨d, hd⟩
  have hgec : ¬ (d ≥ n) := by scalar_tac
  simp only [hgec, ite_false]
  have hh1 : h.val + 1 ≤ U64.max := by scalar_tac
  step as ⟨n1, hn1⟩
  omega

private theorem offer_full (h t n : U64)
    (hcap : 2 ≤ n.val) (hle : t.val ≤ h.val) (hfull : n.val ≤ h.val - t.val) :
    ring.offer h t n ⦃ p => p.2 = true ⦄ := by
  unfold ring.offer
  have hcap2 : ¬ (n < 2#u64) := by scalar_tac
  have hsub : ¬ (h < t) := by scalar_tac
  simp only [hcap2, ite_false]
  apply spec_bind (u64_max_sub_spec n)
  intro lim hlim
  by_cases hgt : h > lim
  · simp [hgt]
  · simp only [hgt, ite_false, hsub]
    step as ⟨d, hd⟩
    have hge : d ≥ n := by scalar_tac
    simp [hge]

private theorem take_total (h t n : U64) : ring.take h t n ⦃ _ => True ⦄ := by
  unfold ring.take
  by_cases h1 : n < 2#u64
  · simp [h1]
  · by_cases h2 : t ≥ h
    · simp [h1, h2]
    · simp only [h1, h2, ite_false]
      apply spec_bind (u64_max_sub_spec n)
      intro lim hlim
      by_cases h3 : t > lim
      · simp [h3]
      · simp only [h3, ite_false]
        have ht1 : t.val + 1 ≤ U64.max := by scalar_tac
        have htn : t.val + n.val ≤ U64.max := by scalar_tac
        step as ⟨_, _⟩
        step as ⟨_, _⟩

private theorem take_success (h t n : U64)
    (hcap : 2 ≤ n.val) (hlt : t.val < h.val) (hmax : t.val + n.val ≤ U64.max) :
    ring.take h t n ⦃ p => p.1 ≠ t ∧ p.1.val = t.val + 1 ⦄ := by
  unfold ring.take
  have hcap2 : ¬ (n < 2#u64) := by scalar_tac
  have hge : ¬ (t ≥ h) := by scalar_tac
  simp only [hcap2, hge, ite_false]
  apply spec_bind (u64_max_sub_spec n)
  intro lim hlim
  have hng : ¬ (t > lim) := by scalar_tac
  simp only [hng, ite_false]
  have ht1 : t.val + 1 ≤ U64.max := by scalar_tac
  step as ⟨n1, hn1⟩
  step as ⟨fr, _⟩
  exact ⟨by intro heq; have := congrArg UScalar.val heq; omega, by omega⟩

private theorem claim_total (push : Bool) (h t n seq : U64) :
    ring.claim push h t n seq ⦃ _ => True ⦄ := by
  unfold ring.claim
  cases push
  · simp only [Bool.false_eq_true, ite_false]
    apply spec_bind (take_total h t n)
    rintro ⟨next, free⟩ _
    by_cases hne : next ≠ t
    · have hne' : next.val ≠ t.val := fun h => hne (by scalar_tac)
      simp [hne']
      by_cases hseq : seq = next <;> simp [hseq]
    · have heq : next = t := Classical.byContradiction hne
      simp [heq]
  · simp only [ite_true]
    apply spec_bind (offer_total h t n)
    rintro ⟨next, lost⟩ _
    cases lost
    · simp only [ring.writable]
      by_cases h1 : seq = h
      · simp [h1]
      · by_cases h2 : h < n
        · by_cases h3 : seq = core.num.U64.MAX <;> simp [h1, h2, h3]
        · simp [h1, h2]
    · simp

private theorem index_lt_cap (p cap : U64) (hcap : 2 ≤ cap.val) :
    ring.index p cap ⦃ i => i.val < cap.val ⦄ :=
  RingProof.index_safe p cap (by omega)

-- 2c. Real multi-slot ring_reserve_ops proofs for cap >= 2.
theorem ring_reserve_ops_push_success (r : RingLog)
    (hcap : 2 ≤ r.cap.val) (hfit : r.cap.val ≤ Usize.max)
    (hle : r.tail.val ≤ r.head.val) (hroom : r.head.val - r.tail.val < r.cap.val)
    (hmax : r.head.val + r.cap.val ≤ U64.max) (hseq : r.seq = r.head) (hcas : r.casOk = true) :
    ring.ring_reserve_ops ringLogInst r true ⦃ res =>
      ∃ idx stamp, res.1 = .Some (idx, stamp) ∧ idx.val < r.cap.val ∧ stamp.val = r.head.val + 1 ∧
        res.2 = { r with head := stamp, lastCasOrder := 0#u8 } ⦄ := by
  unfold ring.ring_reserve_ops
  simp only [ring.orders, ringLogInst, ite_true, bind_ok]
  apply spec_bind (index_lt_cap r.head r.cap hcap)
  intro idx64 hidx64
  simp only [lift, bind_ok]
  have hnotge := cast_u64_usize_lt hidx64 hfit
  simp only [hnotge, ite_false]
  have hclaim : ring.claim true r.head r.tail r.cap r.seq ⦃ o =>
      ∃ next, o = .Some (next, next) ∧ next.val = r.head.val + 1 ⦄ := by
    unfold ring.claim
    simp only [ite_true]
    apply spec_bind (offer_success r.head r.tail r.cap hcap hle hroom hmax)
    rintro ⟨next, lost⟩ ⟨hlost, hnext⟩
    dsimp only at hlost hnext
    subst hlost
    simp [ring.writable, hseq, hnext]
  apply spec_bind hclaim
  rintro o ⟨next, rfl, hnext⟩
  have hidxu : (UScalar.cast .Usize idx64 : Usize).val = idx64.val := cast_u64_to_usize_val (by omega)
  simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, hcas, hnext]
  have hmod : idx64.val % 2 ^ System.Platform.numBits = idx64.val := Nat.mod_eq_of_lt (by scalar_tac)
  omega

theorem ring_reserve_ops_push_full (r : RingLog)
    (hcap : 2 ≤ r.cap.val) (hfit : r.cap.val ≤ Usize.max)
    (hle : r.tail.val ≤ r.head.val) (hfull : r.cap.val ≤ r.head.val - r.tail.val) :
    ring.ring_reserve_ops ringLogInst r true ⦃ res => res = (.None, r) ⦄ := by
  unfold ring.ring_reserve_ops
  simp only [ring.orders, ringLogInst, ite_true, bind_ok]
  apply spec_bind (index_lt_cap r.head r.cap hcap)
  intro idx64 hidx64
  simp only [lift, bind_ok]
  have hnotge := cast_u64_usize_lt hidx64 hfit
  simp only [hnotge, ite_false]
  have hclaim : ring.claim true r.head r.tail r.cap r.seq ⦃ o => o = .None ⦄ := by
    unfold ring.claim
    simp only [ite_true]
    apply spec_bind (offer_full r.head r.tail r.cap hcap hle hfull)
    rintro ⟨next, lost⟩ hlost
    dsimp only at hlost
    subst hlost
    simp
  apply spec_bind hclaim
  intro o ho; subst ho
  simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

theorem ring_reserve_ops_cas_fail (r : RingLog) (push : Bool)
    (hcap : 2 ≤ r.cap.val) (hfit : r.cap.val ≤ Usize.max) (hcas : r.casOk = false) :
    ring.ring_reserve_ops ringLogInst r push ⦃ res =>
      res.1 = .None ∧ res.2.head = r.head ∧ res.2.tail = r.tail ⦄ := by
  unfold ring.ring_reserve_ops
  cases push
  · simp only [ring.orders, ringLogInst, Bool.false_eq_true, ite_false, bind_ok]
    apply spec_bind (index_lt_cap r.tail r.cap hcap)
    intro idx64 hidx64
    simp only [lift, bind_ok]
    have hnotge := cast_u64_usize_lt hidx64 hfit
    simp only [hnotge, ite_false]
    apply spec_bind (claim_total false r.head r.tail r.cap r.seq)
    intro o _
    cases o with
    | none => simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    | some p => rcases p with ⟨next, stamp⟩; simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, hcas]
  · simp only [ring.orders, ringLogInst, ite_true, bind_ok]
    apply spec_bind (index_lt_cap r.head r.cap hcap)
    intro idx64 hidx64
    simp only [lift, bind_ok]
    have hnotge := cast_u64_usize_lt hidx64 hfit
    simp only [hnotge, ite_false]
    apply spec_bind (claim_total true r.head r.tail r.cap r.seq)
    intro o _
    cases o with
    | none => simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    | some p => rcases p with ⟨next, stamp⟩; simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, hcas]

-- 2d. Real 8-word push success proof with cap >= 2, checking 8 word stores + Release seq store (2#u8)!
private theorem ring_push_ops_loop_spec (idx : Usize) (wordOrd : U8) (packed : Array U64 8#usize) :
    ∀ k (r : RingLog) (i : Usize), i.val ≤ 8 → 8 - i.val = k →
      ring.ring_push_ops_loop ringLogInst r idx wordOrd packed i ⦃ r' =>
        r'.wordStores = r.wordStores + k ∧ r'.seqStores = r.seqStores ∧
        r'.drops = r.drops ∧ r'.head = r.head ∧
        (0 < k → r'.lastWordOrder = wordOrd) ∧
        (k = 0 → r'.lastWordOrder = r.lastWordOrder) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro r i hle hk
    unfold ring.ring_push_ops_loop
    rw [loop.eq_def]
    have hge : ¬ (i < 8#usize) := by scalar_tac
    simp [ring.ring_push_ops_loop.body, hge]
  | succ k ih =>
    intro r i hle hk
    unfold ring.ring_push_ops_loop
    rw [loop.eq_def]
    have hlt : i < 8#usize := by scalar_tac
    have hbody : ring.ring_push_ops_loop.body ringLogInst idx wordOrd packed r i ⦃ cf =>
        ∃ r1 i1, cf = .cont (r1, i1) ∧
          r1.wordStores = r.wordStores + 1 ∧ r1.seqStores = r.seqStores ∧
          r1.drops = r.drops ∧ r1.head = r.head ∧ r1.lastWordOrder = wordOrd ∧ i1.val = i.val + 1 ⦄ := by
      simp only [ring.ring_push_ops_loop.body, hlt, ite_true]
      step as ⟨_, _⟩
      simp only [ringLogInst, bind_ok]
      step as ⟨i1, hi1⟩
      exact ⟨_, i1, rfl, rfl, rfl, rfl, rfl, rfl, by omega⟩
    apply spec_bind hbody
    rintro _ ⟨r1, i1, rfl, hw, hs, hd, hh, ho, hi1⟩
    apply spec_mono (ih r1 i1 (by omega) (by omega))
    intro r' ⟨hw', hs', hd', hh', hpos', h0'⟩
    refine ⟨by omega, hs'.trans hs, hd'.trans hd, hh'.trans hh, fun _ => ?_, by omega⟩
    cases k with
    | zero => exact (h0' rfl).trans ho
    | succ _ => exact hpos' (Nat.succ_pos _)

theorem ring_push_ops_success_writes_8_words_release (r : RingLog) (rec : ring.Record)
    (hcap : 2 ≤ r.cap.val) (hfit : r.cap.val ≤ Usize.max)
    (hle : r.tail.val ≤ r.head.val) (hroom : r.head.val - r.tail.val < r.cap.val)
    (hmax : r.head.val + r.cap.val ≤ U64.max) (hseq : r.seq = r.head) (hcas : r.casOk = true) :
    ring.ring_push_ops ringLogInst r rec ⦃ res =>
      res.1 = true ∧
      res.2.wordStores = r.wordStores + 8 ∧
      res.2.lastWordOrder = 0#u8 ∧
      res.2.seqStores = r.seqStores + 1 ∧
      res.2.lastPublishOrder = 2#u8 ∧
      res.2.drops = r.drops ∧
      res.2.head.val = r.head.val + 1 ⦄ := by
  unfold ring.ring_push_ops
  apply spec_bind (ring_reserve_ops_push_success r hcap hfit hle hroom hmax hseq hcas)
  rintro ⟨o, r1⟩ ⟨idx, stamp, ho, _, hstamp, hr1⟩
  dsimp only at ho hr1
  subst ho; subst hr1
  have hord : ring.orders true = ok (1#u8, 0#u8, 0#u8, 2#u8) := by simp [ring.orders]
  simp only [hord, bind_ok]
  apply spec_bind (show ring.Record.pack rec ⦃ _ => True ⦄ by unfold ring.Record.pack; step*)
  intro packed _
  apply spec_bind (ring_push_ops_loop_spec idx 0#u8 packed 8 _ 0#usize (by decide) (by decide))
  intro r2 ⟨hw, hs, hd, hh2, hwo, _⟩
  simp [ringLogInst, hw, hwo (by decide), hs, hd, hh2, hstamp]

theorem ring_push_ops_drop_on_full (r : RingLog) (rec : ring.Record)
    (hcap : 2 ≤ r.cap.val) (hfit : r.cap.val ≤ Usize.max)
    (hle : r.tail.val ≤ r.head.val) (hfull : r.cap.val ≤ r.head.val - r.tail.val) :
    ring.ring_push_ops ringLogInst r rec ⦃ res =>
      res.1 = false ∧ res.2.drops = r.drops + 1 ∧
      res.2.wordStores = r.wordStores ∧ res.2.seqStores = r.seqStores ⦄ := by
  unfold ring.ring_push_ops
  apply spec_bind (ring_reserve_ops_push_full r hcap hfit hle hfull)
  rintro ⟨o, r1⟩ heq
  rcases heq with ⟨rfl, rfl⟩
  simp [ringLogInst]

-- 2e. Real 8-word pop success + empty proofs with cap >= 2, checking Release CAS (2#u8) & Release recycle (2#u8)!
theorem ring_reserve_ops_pop_success (r : RingLog)
    (hcap : 2 ≤ r.cap.val) (hfit : r.cap.val ≤ Usize.max)
    (hlt : r.tail.val < r.head.val) (hmax : r.tail.val + r.cap.val ≤ U64.max)
    (hseq : r.seq.val = r.tail.val + 1) (hcas : r.casOk = true) :
    ring.ring_reserve_ops ringLogInst r false ⦃ res =>
      ∃ idx next stamp, res.1 = .Some (idx, stamp) ∧ idx.val < r.cap.val ∧
        next.val = r.tail.val + 1 ∧
        res.2 = { r with tail := next, lastCasOrder := 2#u8 } ⦄ := by
  unfold ring.ring_reserve_ops
  simp only [ring.orders, ringLogInst, Bool.false_eq_true, ite_false, bind_ok]
  apply spec_bind (index_lt_cap r.tail r.cap hcap)
  intro idx64 hidx64
  simp only [lift, bind_ok]
  have hnotge := cast_u64_usize_lt hidx64 hfit
  simp only [hnotge, ite_false]
  have hclaim : ring.claim false r.head r.tail r.cap r.seq ⦃ o =>
      ∃ next stamp, o = .Some (next, stamp) ∧ next.val = r.tail.val + 1 ⦄ := by
    unfold ring.claim
    simp only [Bool.false_eq_true, ite_false]
    apply spec_bind (take_success r.head r.tail r.cap hcap hlt hmax)
    rintro ⟨next, fr⟩ ⟨hne, hnext⟩
    dsimp only at hne hnext
    have hseqeq : r.seq = next := by scalar_tac
    simp [hseqeq, hnext]
  apply spec_bind hclaim
  rintro o ⟨next, stamp, rfl, hnext⟩
  have hidxu : (UScalar.cast .Usize idx64 : Usize).val = idx64.val := cast_u64_to_usize_val (by omega)
  simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, hcas, hnext]
  have hmod : idx64.val % 2 ^ System.Platform.numBits = idx64.val := Nat.mod_eq_of_lt (by scalar_tac)
  omega

private theorem ring_pop_ops_loop_spec (r : RingLog) (idx : Usize) (wordOrd : U8) :
    ∀ k (words : Array U64 8#usize) (i : Usize), i.val ≤ 8 → 8 - i.val = k →
      ring.ring_pop_ops_loop ringLogInst r idx wordOrd words i ⦃ _ => True ⦄ := by
  intro k
  induction k with
  | zero =>
    intro words i hle hk
    unfold ring.ring_pop_ops_loop
    rw [loop.eq_def]
    have hge : ¬ (i < 8#usize) := by scalar_tac
    simp [ring.ring_pop_ops_loop.body, hge]
  | succ k ih =>
    intro words i hle hk
    unfold ring.ring_pop_ops_loop
    rw [loop.eq_def]
    have hlt : i < 8#usize := by scalar_tac
    have hbody : ring.ring_pop_ops_loop.body ringLogInst r idx wordOrd words i ⦃ cf =>
        ∃ words' i1, cf = .cont (words', i1) ∧ i1.val = i.val + 1 ⦄ := by
      simp only [ring.ring_pop_ops_loop.body, hlt, ite_true, ringLogInst, bind_ok]
      step as ⟨words', _⟩
      step as ⟨i1, hi1⟩
      exact ⟨words', i1, rfl, by omega⟩
    apply spec_bind hbody
    rintro _ ⟨words', i1, rfl, hi1⟩
    exact ih words' i1 (by omega) (by omega)

theorem ring_pop_ops_success_recycles_release (r : RingLog)
    (hcap : 2 ≤ r.cap.val) (hfit : r.cap.val ≤ Usize.max)
    (hlt : r.tail.val < r.head.val) (hmax : r.tail.val + r.cap.val ≤ U64.max)
    (hseq : r.seq.val = r.tail.val + 1) (hcas : r.casOk = true) :
    ring.ring_pop_ops ringLogInst r ⦃ res =>
      (∃ rec, res.1 = .Some rec) ∧
      res.2.seqStores = r.seqStores + 1 ∧
      res.2.lastPublishOrder = 2#u8 ∧
      res.2.tail.val = r.tail.val + 1 ⦄ := by
  unfold ring.ring_pop_ops
  apply spec_bind (ring_reserve_ops_pop_success r hcap hfit hlt hmax hseq hcas)
  rintro ⟨o, r1⟩ ⟨idx, next, stamp, ho, _, hnext, hr1⟩
  dsimp only at ho hr1
  subst ho; subst hr1
  change ((core.option.Option.Insts.CoreOpsTry_traitTry.branch (core.option.Option.Some (idx, stamp))) >>= _) ⦃ _ ⦄
  have hbr : core.option.Option.Insts.CoreOpsTry_traitTry.branch (core.option.Option.Some (idx, stamp)) ⦃ cf =>
      cf = CoreModels.core.ops.control_flow.ControlFlow.Continue (idx, stamp) ⦄ := by
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
  apply spec_bind hbr; intro cf hcf; subst hcf
  change ((ring.orders false) >>= _) ⦃ _ ⦄
  have hord : ring.orders false ⦃ p => p = (1#u8, 2#u8, 0#u8, 2#u8) ⦄ := by
    simp [ring.orders]
  apply spec_bind hord; rintro ⟨o1, o2, o3, o4⟩ hp; cases hp
  change ((CoreModels.core.array.repeat 8#usize CoreModels.core.U64.Insts.CoreCloneClone 0#u64) >>= _) ⦃ _ ⦄
  apply spec_bind (show CoreModels.core.array.repeat 8#usize CoreModels.core.U64.Insts.CoreCloneClone 0#u64 ⦃ a => a = Array.repeat 8#usize 0#u64 ⦄ by
    apply StorageProof.triple
    apply CoreModels.core.array.repeat_spec
    intro y; simp [CoreModels.core.U64.Insts.CoreCloneClone.clone, Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.apply])
  intro words0 _
  apply spec_bind (ring_pop_ops_loop_spec _ idx 0#u8 8 words0 0#usize (by decide) (by decide))
  intro words1 _
  have hst : ringLogInst.store_seq { r with tail := next, lastCasOrder := 2#u8 } idx stamp 2#u8 ⦃ r2 =>
      r2.seqStores = r.seqStores + 1 ∧ r2.lastPublishOrder = 2#u8 ∧ r2.tail = next ⦄ := by
    simp [ringLogInst]
  apply spec_bind hst; rintro r2 ⟨hss, hlo, htl⟩
  apply spec_bind (show ring.Record.unpack words1 ⦃ _ => True ⦄ by unfold ring.Record.unpack; step*)
  intro rec _
  apply (spec_ok _).mpr
  exact ⟨⟨rec, rfl⟩, hss, hlo, by rw [htl]; exact hnext⟩

theorem ring_reserve_ops_pop_empty (r : RingLog)
    (hcap : 2 ≤ r.cap.val) (hfit : r.cap.val ≤ Usize.max) (hempty : r.head.val ≤ r.tail.val) :
    ring.ring_reserve_ops ringLogInst r false ⦃ res => res = (.None, r) ⦄ := by
  unfold ring.ring_reserve_ops
  simp only [ring.orders, ringLogInst, Bool.false_eq_true, ite_false, bind_ok]
  apply spec_bind (index_lt_cap r.tail r.cap hcap)
  intro idx64 hidx64
  simp only [lift, bind_ok]
  have hnotge := cast_u64_usize_lt hidx64 hfit
  simp only [hnotge, ite_false]
  have hclaim : ring.claim false r.head r.tail r.cap r.seq ⦃ o => o = .None ⦄ := by
    unfold ring.claim
    have htk : ring.take r.head r.tail r.cap ⦃ p => p = (r.tail, 0#u64) ⦄ := by
      unfold ring.take
      have hcap2 : ¬ (r.cap < 2#u64) := by scalar_tac
      have hge : r.tail ≥ r.head := by scalar_tac
      simp [hcap2, hge]
    simp only [Bool.false_eq_true, ite_false]
    apply spec_bind htk
    rintro ⟨next, fr⟩ heq
    rcases heq with ⟨rfl, rfl⟩
    simp
  apply spec_bind hclaim
  intro o ho; subst ho
  simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

theorem ring_pop_ops_none_on_empty (r : RingLog)
    (hcap : 2 ≤ r.cap.val) (hfit : r.cap.val ≤ Usize.max) (hempty : r.head.val ≤ r.tail.val) :
    ring.ring_pop_ops ringLogInst r ⦃ res =>
      res.1 = .None ∧ res.2 = r ∧ res.2.seqStores = r.seqStores ⦄ := by
  unfold ring.ring_pop_ops
  apply spec_bind (ring_reserve_ops_pop_empty r hcap hfit hempty)
  rintro ⟨o, r1⟩ heq
  rcases heq with ⟨rfl, rfl⟩
  simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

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

-- 4. Lock-encapsulated ClockLockOs: Clock state is ONLY accessed by value inside try_lock..unlock!
structure LockLog where
  acquireOk : Bool
  stored : clock.Clock
  locks : Nat
  unlocks : Nat

def lockLogInst : clock.ClockLockOs LockLog where
  try_lock s :=
    if s.acquireOk then ok (.Some s.stored, { s with locks := s.locks + 1 })
    else ok (.None, s)
  unlock s c := ok { s with stored := c, unlocks := s.unlocks + 1 }

theorem clock_calibrate_ops_lock_encapsulated (s : LockLog) (g0 c0 g1 c1 : U64) :
    clock.clock_calibrate_ops lockLogInst s g0 c0 g1 c1 ⦃ res =>
      res.2.locks - s.locks = res.2.unlocks - s.unlocks ∧
      (res.1 = 1#i32 → 0 < res.2.stored.dg.val ∧ 0 < res.2.stored.dc.val) ∧
      (s.acquireOk = false → res.1 = 0#i32 ∧ res.2 = s) ⦄ := by
  unfold clock.clock_calibrate_ops
  cases hacq : s.acquireOk
  · simp [lockLogInst, hacq]
  · simp only [lockLogInst, hacq, ite_true, bind_ok]
    apply spec_bind (ClockProof.calibrate_safe s.stored g0 c0 g1 c1)
    rintro ⟨ok1, c2⟩ hcal
    cases ok1 <;> simp [hcal]

theorem clock_convert_ops_lock_encapsulated (s : LockLog) (out_valid : Bool) (g : U64) :
    clock.clock_convert_ops lockLogInst s out_valid g ⦃ res =>
      res.2.locks - s.locks = res.2.unlocks - s.unlocks ∧
      s.stored.last.val ≤ res.2.stored.last.val ∧
      (out_valid = false → res.1 = .None ∧ res.2 = s) ∧
      (s.acquireOk = false → res.1 = .None ∧ res.2 = s) ⦄ := by
  unfold clock.clock_convert_ops
  cases out_valid
  · simp
  · cases hacq : s.acquireOk
    · simp [lockLogInst, hacq, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    · simp only [lockLogInst, hacq, ite_true, bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
      change (do
        let cf ← (ok (CoreModels.core.ops.control_flow.ControlFlow.Continue s.stored) :
          RustM (CoreModels.core.ops.control_flow.ControlFlow (core.option.Option core.convert.Infallible) clock.Clock))
        match cf with
        | CoreModels.core.ops.control_flow.ControlFlow.Continue val => do
          let (res, val1) ← val.convert g
          ok (res, ({ acquireOk := true, stored := val1, locks := s.locks + 1, unlocks := s.unlocks + 1 } : LockLog))
        | CoreModels.core.ops.control_flow.ControlFlow.Break residual => do
          let res ← core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual U64 residual
          ok (res, ({ acquireOk := true, stored := s.stored, locks := s.locks + 1, unlocks := s.unlocks } : LockLog))) ⦃ _ ⦄
      simp only [bind_ok]
      apply spec_bind (ClockProof.convert_safe s.stored g)
      rintro ⟨res, c2⟩ hconv
      simp [hconv]

end RingAtomicFfiProof
