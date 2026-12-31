import Rupti.Extraction
import Rupti.Proofs.Clock

open Aeneas Aeneas.Std RustM WP rupti
set_option maxHeartbeats 1000000
namespace HwStampProof
open hw_stamp clock

private lemma cast_u64_65536 :
    (UScalar.cast UScalarTy.U64 65536#usize).val = 65536 := by
  have h : (65536#usize).val = 65536 := by rfl
  scalar_tac

private lemma cast_usize_le (x : U64) (hx : x.val ≤ 65536) :
    (UScalar.cast UScalarTy.Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hbits : 32 ≤ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits]
  have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) hbits
  exact Nat.mod_eq_of_lt (by omega)

@[step] theorem slot_index_spec (seq : U64) :
    slot_index seq ⦃ i => i.val = seq.val % 65536 ∧ i.val < 65536 ⦄ := by
  unfold slot_index HW_RING_CAP
  step*
  have hi : i.val = 65536 := by rw [i_post]; exact cast_u64_65536
  have h1 : i1.val = seq.val % 65536 := by rw [i1_post, hi]
  have hlt : i1.val < 65536 := by rw [h1]; exact Nat.mod_lt _ (by decide)
  rw [cast_usize_le i1 (Nat.le_of_lt hlt)]
  exact ⟨h1, hlt⟩

@[step] theorem slot_va_spec (base_va : U64) (slot : Usize) (is_end : Bool) :
    slot_va base_va slot is_end ⦃ va =>
      va.val = (base_va.val + ((slot.val % 65536) * 32 + if is_end then 16 else 0)) % U64.size ⦄ := by
  unfold slot_va HW_RING_CAP HW_SLOT_BYTES HW_END_OFFSET
    CoreModels.core.num.U64.wrapping_add CoreModels.rust_primitives.arithmetic.wrapping_add_u64
  cases is_end <;> simp only [↓reduceIte, Bool.false_eq_true] <;> step* <;>
    simp_all [U64.size_eq]

theorem slot_va_distinct_halves (base_va : U64) (slot : Usize)
    (halign : base_va.val + 65536 * 32 ≤ U64.size) :
    (do let a ← slot_va base_va slot false
        let b ← slot_va base_va slot true
        ok (a, b)) ⦃ p => p.1.val + 16 = p.2.val ∧ p.1 ≠ p.2 ⦄ := by
  step*
  have hm : slot.val % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have ha : base_va.val + slot.val % 65536 * 32 < U64.size := by omega
  have hb : base_va.val + (slot.val % 65536 * 32 + 16) < U64.size := by omega
  have ha_eq : a.val = base_va.val + slot.val % 65536 * 32 := by
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at a_post
    rw [a_post, Nat.mod_eq_of_lt ha]
  have hb_eq : b.val = base_va.val + (slot.val % 65536 * 32 + 16) := by
    simp only [↓reduceIte] at b_post
    rw [b_post, Nat.mod_eq_of_lt hb]
  refine ⟨by omega, ?_⟩
  intro heq
  have : a.val = b.val := congrArg UScalar.val heq
  omega

theorem decode_pair_spec (bp : U32) (bt : U64) (ep : U32) (et : U64) :
    decode_pair bp bt ep et ⦃ r =>
      match r with
      | .None => bp = 0#u32 ∨ ep = 0#u32
      | .Some p => bp ≠ 0#u32 ∧ ep ≠ 0#u32 ∧ p.1 = bt ∧ p.1.val ≤ p.2.val ∧
          (bt.val ≤ et.val → p.2 = et) ⦄ := by
  unfold decode_pair
  step*
  · exact ⟨by assumption, by assumption, Nat.le_refl _, fun h => by scalar_tac⟩
  · exact ⟨by assumption, by assumption, by scalar_tac, fun _ => trivial⟩

theorem calibrate_pair_spec (c : Clock) (a b : U64) :
    calibrate_pair c a b ⦃ r =>
      match r with
      | .None => True
      | .Some p => p.1.val ≤ p.2.val ∧ p.1.val = ClockProof.affine c a ⦄ := by
  unfold calibrate_pair
  by_cases hba : b < a <;> simp only [hba, ↓reduceIte] <;> step* <;>
    simp_all [global_simps, U64.rMax] <;> scalar_tac

theorem cursor_new_spec :
    HwCursor.new ⦃ c => c.head = 0#u64 ∧ c.tail = 0#u64 ∧ c.dropped = 0#u64 ⦄ := by
  unfold HwCursor.new
  step*

@[step] theorem cursor_pending_spec (c : HwCursor) :
    c.pending ⦃ n => n.val = c.tail.val - c.head.val ⦄ := by
  have sat (x y : U64) : (UScalar.saturating_sub x y).val = x.val - y.val := by
    simp only [UScalar.saturating_sub]
    change (BitVec.ofNat 64 (x.val - y.val)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]
  unfold HwCursor.pending CoreModels.core.num.U64.saturating_sub
    CoreModels.rust_primitives.arithmetic.saturating_sub_u64
  simp [sat]

theorem cursor_reserve_spec (c : HwCursor) (h : c.head.val ≤ c.tail.val ∧ c.tail.val - c.head.val ≤ 65536) :
    c.reserve ⦃ r =>
      r.2.head.val ≤ r.2.tail.val ∧
      r.2.tail.val - r.2.head.val ≤ 65536 ∧
      match r.1 with
      | .None => r.2.tail = c.tail ∧ r.2.head = c.head
      | .Some s => s.val < 65536 ∧ r.2.tail.val = c.tail.val + 1 ∧ r.2.dropped = c.dropped ⦄ := by
  unfold HwCursor.reserve HW_RING_CAP CoreModels.core.num.U64.saturating_add
    CoreModels.rust_primitives.arithmetic.saturating_add_u64
  step*
  simp_all [global_simps, U64.rMax, U64.max_eq]
  scalar_tac

theorem cursor_retire_spec (c : HwCursor) (ready : Bool) (h : c.head.val ≤ c.tail.val ∧ c.tail.val - c.head.val ≤ 65536) :
    c.retire ready ⦃ r =>
      r.2.head.val ≤ r.2.tail.val ∧
      r.2.tail.val - r.2.head.val ≤ 65536 ∧
      match r.1 with
      | .None => r.2 = c ∧ (ready = false ∨ c.head = c.tail)
      | .Some s => ready = true ∧ s.val < 65536 ∧ r.2.head.val = c.head.val + 1 ∧ r.2.tail = c.tail ⦄ := by
  unfold HwCursor.retire
  step*

theorem cursor_scan_limit_spec (c : HwCursor) (flush : Bool) :
    c.scan_limit flush ⦃ n =>
      n.val ≤ c.tail.val - c.head.val ∧
      n.val ≤ (if flush then 65536 else 256) ⦄ := by
  unfold HwCursor.scan_limit HW_RING_CAP
  cases flush <;> simp only [↓reduceIte, Bool.false_eq_true] <;> step*
  · rw [cast_usize_le p (by scalar_tac)]; scalar_tac
  · rw [cast_usize_le 256#u64 (by decide)]; scalar_tac
  · have hcap : (UScalar.cast UScalarTy.U64 65536#usize).val = 65536 := cast_u64_65536
    rw [cast_usize_le p (by scalar_tac)]; scalar_tac
  · have hcap : (UScalar.cast UScalarTy.U64 65536#usize).val = 65536 := cast_u64_65536
    rw [cast_usize_le _ (by omega)]; scalar_tac

theorem normalize_runtime_cbid_spec (cbid : U32) :
    normalize_runtime_cbid cbid ⦃ r =>
      (cbid = 505#u32 → r = 211#u32) ∧
      (cbid = 506#u32 → r = 214#u32) ∧
      (cbid ≠ 505#u32 ∧ cbid ≠ 506#u32 → r = cbid) ∧
      r ≠ 505#u32 ∧ r ≠ 506#u32 ⦄ := by
  unfold normalize_runtime_cbid
  step*

theorem pushbuf_engine_valid (kind hint : U32) :
    pushbuf_engine kind hint ⦃ e =>
      (e = 0#u32 ∨ e = 2#u32 ∨ e = 3#u32 ∨ e = 6#u32) ∧
      (kind = 2#u32 ∧ hint = 0#u32 → e = 0#u32) ⦄ := by
  unfold pushbuf_engine
  step*

theorem map_driver_domain_spec (d : U32) :
    map_driver_domain d ⦃ r => r.val ≤ 4 ∧ (d = 6#u32 → r = 1#u32) ∧ (d = 7#u32 → r = 2#u32) ⦄ := by
  unfold map_driver_domain
  step*

private lemma or_cases_ite {α : Type} (p q : Prop) [Decidable p] [Decidable q] (x y : α) :
    (if p ∨ q then x else y) = if p then x else if q then x else y := by
  by_cases h : p <;> simp [h]

-- The same numeric ID may describe different operations in the two domains.
theorem sync_action_spec (d c : U32) :
    sync_action d c = ok (
      if d = 2#u32 then
        if c = 135#u32 ∨ c = 242#u32 ∨ c = 370#u32 ∨ c = 371#u32 then 5#u32
        else if c = 137#u32 then 1#u32
        else if c = 147#u32 ∨ c = 247#u32 then 2#u32
        else if c = 131#u32 ∨ c = 239#u32 then 3#u32
        else if c = 165#u32 ∨ c = 126#u32 then 4#u32 else 0#u32
      else if d = 1#u32 then
        if c = 119#u32 ∨ c = 441#u32 ∨ c = 587#u32 ∨ c = 588#u32 then 5#u32
        else if c = 121#u32 then 1#u32
        else if c = 295#u32 ∨ c = 436#u32 then 2#u32
        else if c = 126#u32 ∨ c = 440#u32 then 3#u32
        else if c = 17#u32 ∨ c = 800#u32 then 4#u32 else 0#u32
      else 0#u32) := by
  simp only [sync_action, runtime_sync_action, or_cases_ite, apply_ite ok]

theorem sync_action_bounded (domain cbid : U32) :
    sync_action domain cbid ⦃ a => a.val ≤ 5 ⦄ := by
  unfold sync_action runtime_sync_action
  step*

theorem graph_stamp_offset_spec (bank slot row_slots : Usize) :
    graph_stamp_offset bank slot row_slots ⦃ r =>
      match r with
      | .None => True
      | .Some off =>
          bank.val < 256 ∧ 0 < row_slots.val ∧ row_slots.val ≤ 32769 ∧
          slot.val < row_slots.val ∧ off.val = bank.val * row_slots.val + slot.val ∧
          off.val < 256 * row_slots.val ⦄ := by
  unfold graph_stamp_offset graph.STAMP_REPLAY_CAP graph.MAX_GRAPH_NODES
  step*
  have hb : bank.val < 256 := by scalar_tac
  have hr : row_slots.val ≤ 32769 := by scalar_tac
  have hs : slot.val < row_slots.val := by scalar_tac
  have h1 : bank.val * row_slots.val + slot.val < (bank.val + 1) * row_slots.val := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (bank.val + 1) * row_slots.val ≤ 256 * row_slots.val :=
    Nat.mul_le_mul_right _ (by omega)
  have hi : i3.val = bank.val * row_slots.val + slot.val := by scalar_tac
  omega


private lemma bv_mask_preserve {n : Nat} (a b m k : BitVec n) (hdisj : k &&& m = 0) :
    ((a &&& m) ||| (b &&& k)) &&& m = a &&& m := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h0 : (k &&& m)[i] = false := by rw [hdisj]; simp
  simp only [BitVec.getElem_and, BitVec.getElem_or] at h0 ⊢
  cases hmi : m[i] <;> simp_all

private lemma bv_bit_set {n : Nat} (x c : BitVec n) :
    (x ||| c) &&& c = c := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases c[i] <;> simp

private lemma bv_mask_preserve3 {n : Nat} (a b m m0 k c : BitVec n)
    (hmm : m0 &&& m = m) (hkm : k &&& m = 0) (hcm : c &&& m = 0) :
    (((a &&& m0) ||| (b &&& k)) ||| c) &&& m = a &&& m := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h1 : (m0 &&& m)[i] = m[i] := by rw [hmm]
  have h2 : (k &&& m)[i] = false := by rw [hkm]; simp
  have h3 : (c &&& m)[i] = false := by rw [hcm]; simp
  simp only [BitVec.getElem_and, BitVec.getElem_or] at h1 h2 h3 ⊢
  cases hmi : m[i] <;> simp_all

private lemma uscalar_eq_of_bv {ty : UScalarTy} {x y : UScalar ty} (h : x.bv = y.bv) :
    x = y := by
  cases x; cases y; exact congrArg UScalar.mk h

private lemma mask_eq_zero_of_not_bne (x : U64)
    (h : ¬(x &&& 15#u64 != 0#u64) = true) : x &&& 15#u64 = 0#u64 := by
  exact bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h)

theorem qmd_trampoline_arch_spec (major minor : U32) :
    qmd_trampoline_arch major minor = ok (
      if major = 12#u32 then 1#u32 else if major = 10#u32 then 2#u32
      else if major = 9#u32 then 3#u32 else if major = 8#u32 then
        if minor = 9#u32 then 4#u32 else 5#u32
      else 0#u32) := by
  by_cases h : major = 8#u32 <;> simp only [qmd_trampoline_arch, h, ↓reduceIte, apply_ite ok]

private lemma shl32 (x : U64) : x <<< 32#i32 = ok (⟨x.bv <<< 32⟩ : U64) := by rfl
private lemma shl6 (x : U64) : x <<< 6#i32 = ok (⟨x.bv <<< 6⟩ : U64) := by rfl
private lemma shr4 (x : U64) : x >>> 4#i32 = ok (⟨x.bv >>> 4⟩ : U64) := by rfl
private lemma shr32 (x : U64) : x >>> 32#i32 = ok (⟨x.bv >>> 32⟩ : U64) := by rfl
private lemma shr36 (x : U64) : x >>> 36#i32 = ok (⟨x.bv >>> 36⟩ : U64) := by rfl

private def cb0 (lo hi mask : U32) (shift : Nat) : CoreModels.core.option.Option U64 :=
  let raw := (((hi.bv &&& mask.bv).zeroExtend 64 <<< 32) ||| lo.bv.zeroExtend 64)
  let va : U64 := ⟨raw <<< shift⟩
  if va = 0#u64 then .None else .Some va

theorem qmd_cb0_va_spec (v : U16) (lo hi : U32) :
    qmd_cb0_va v lo hi = ok (
      if v = 5#u16 ∨ v = 260#u16 ∨ v = 4#u16 then cb0 lo hi 0x7ffff#u32 6
      else if v = 3#u16 ∨ v = 2#u16 ∨ v = 514#u16 ∨ v = 770#u16 then cb0 lo hi 0x1ffff#u32 0 else .None) := by
  simp only [qmd_cb0_va, or_cases_ite, cb0, apply_ite ok, BitVec.shiftLeft_zero,
    lift, bind_ok, shl32, shl6]
  rfl

theorem qmd_cb0_ts_offset_spec (v : U16) :
    qmd_cb0_ts_offset v = ok (
      if v = 5#u16 ∨ v = 260#u16 then .Some 0x170#u64
      else if v = 4#u16 then .Some 0x120#u64
      else if v = 3#u16 then .Some 0x1880#u64 else .None) := by
  simp only [qmd_cb0_ts_offset, or_cases_ite, apply_ite ok]

private def wordAt (va : U64) (shift : Nat) : U32 := ⟨(va.bv >>> shift).zeroExtend 32⟩

private def mergeHi (orig addr keep field : U32) := (orig &&& keep) ||| (addr &&& field)

private lemma merge_preserves (orig addr keep field : U32)
    (h : field.bv &&& keep.bv = 0) :
    mergeHi orig addr keep field &&& keep = orig &&& keep := by
  apply uscalar_eq_of_bv
  exact bv_mask_preserve orig.bv addr.bv keep.bv field.bv h

theorem qmd_patch_prog_spec (v : U16) (va : U64) (orig : U32) :
    qmd_patch_prog v va orig = ok (
      if va = 0#u64 ∨ va &&& 15#u64 ≠ 0#u64 then .None
      else if v = 5#u16 then
        .Some (wordAt va 4, mergeHi orig (wordAt va 36) 0xffe00000#u32 0x001fffff#u32)
      else if v = 260#u16 ∨ v = 4#u16 then
        .Some (wordAt va 0, mergeHi orig (wordAt va 32) 0xfe000000#u32 0x01ffffff#u32)
      else if v = 3#u16 ∨ v = 2#u16 ∨ v = 514#u16 ∨ v = 770#u16 then
        .Some (wordAt va 0, mergeHi orig (wordAt va 32) 0xfffe0000#u32 0x0001ffff#u32)
      else .None) := by
  simp only [qmd_patch_prog, or_cases_ite, lift, bind_ok, apply_ite ok, wordAt,
    BitVec.ushiftRight_zero, bne_iff_ne, shr32, shr4, shr36]
  rfl

theorem qmd_patch_rel_spec (v : U16) (va : U64) (orig ctrl : U32) :
    qmd_patch_rel v va orig ctrl = ok (
      if va = 0#u64 ∨ va &&& 15#u64 ≠ 0#u64 then .None
      else if v = 5#u16 ∨ v = 260#u16 ∨ v = 4#u16 then
        .Some (wordAt va 0, mergeHi orig (wordAt va 32) 0xfe000000#u32 0x01ffffff#u32,
          (ctrl &&& 0xeff9ffff#u32) ||| 0x10000#u32)
      else if v = 3#u16 then
        .Some (wordAt va 0, mergeHi orig (wordAt va 32) 0x1fffff00#u32 0xff#u32 |||
          0x800000#u32, ctrl)
      else if v = 2#u16 ∨ v = 514#u16 ∨ v = 770#u16 then
        .Some (wordAt va 0, mergeHi orig (wordAt va 32) 0x7bffff00#u32 0xff#u32,
          ctrl ||| 0x800#u32)
      else .None) := by
  simp only [qmd_patch_rel, or_cases_ite, lift, bind_ok, apply_ite ok, wordAt,
    BitVec.ushiftRight_zero, bne_iff_ne, shr32]
  rfl

theorem qmd_program_control (v : U16) (va : U64) (orig lo hi : U32)
    (h : qmd_patch_prog v va orig = ok (.Some (lo, hi))) :
    va ≠ 0#u64 ∧ va &&& 15#u64 = 0#u64 ∧
    (let mask := if v = 5#u16 then 0xffe00000#u32
                 else if v = 3#u16 ∨ v = 2#u16 ∨ v = 514#u16 ∨ v = 770#u16 then 0xfffe0000#u32 else 0xfe000000#u32
     hi &&& mask = orig &&& mask) := by
  rw [qmd_patch_prog_spec] at h
  split_ifs at h <;> cases RustM.ok_injective h
  all_goals refine ⟨by tauto, by tauto, ?_⟩
  all_goals split_ifs <;> first | exact merge_preserves _ _ _ _ (by decide) | scalar_tac

theorem qmd_release_control (v : U16) (va : U64) (orig ctrl lo hi out : U32)
    (h : qmd_patch_rel v va orig ctrl = ok (.Some (lo, hi, out))) :
    va ≠ 0#u64 ∧ va &&& 15#u64 = 0#u64 ∧
    (if v = 3#u16 then
       hi &&& 0x1f7fff00#u32 = orig &&& 0x1f7fff00#u32 ∧
       hi &&& 0x800000#u32 = 0x800000#u32 ∧ out = ctrl
     else if v = 2#u16 ∨ v = 514#u16 ∨ v = 770#u16 then
       hi &&& 0x7bffff00#u32 = orig &&& 0x7bffff00#u32 ∧ out = ctrl ||| 0x800#u32
     else
       hi &&& 0xfe000000#u32 = orig &&& 0xfe000000#u32 ∧
       out &&& 0x10000#u32 = 0x10000#u32) := by
  rw [qmd_patch_rel_spec] at h
  split_ifs at h <;> cases RustM.ok_injective h
  all_goals refine ⟨by scalar_tac, mask_eq_zero_of_not_bne va ?_, ?_⟩
  all_goals try (rw [bne_iff_ne]; tauto)
  · rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
    refine ⟨merge_preserves _ _ _ _ (by decide), ?_⟩
    apply uscalar_eq_of_bv
    exact bv_bit_set (ctrl &&& 0xeff9ffff#u32).bv (0x10000#u32).bv
  · rw [ite_eq_left (by assumption)]
    refine ⟨?_, ?_, rfl⟩
    · apply uscalar_eq_of_bv
      exact bv_mask_preserve3 orig.bv (wordAt va 32).bv (0x1f7fff00#u32).bv
        (0x1fffff00#u32).bv (0xff#u32).bv (0x800000#u32).bv (by decide) (by decide) (by decide)
    · apply uscalar_eq_of_bv
      exact bv_bit_set (mergeHi orig (wordAt va 32) 0x1fffff00#u32 0xff#u32).bv (0x800000#u32).bv

  · rw [ite_eq_right (by assumption), ite_eq_left (by assumption)]
    exact ⟨merge_preserves _ _ _ _ (by decide), rfl⟩

theorem driver_arch (a b : U32) :
    qmd.qmd_trampoline_arch a b =
      (if a = 7#u32 ∧ (b = 0#u32 ∨ b = 2#u32 ∨ b = 5#u32)
       then ok 6#u32 else qmd_trampoline_arch a b) := by
  unfold qmd.qmd_trampoline_arch
  split_ifs <;> first | rfl | tauto

theorem driver_offset (v : U16) :
    qmd.qmd_cb0_ts_offset v =
      (if v = 2#u16 ∨ v = 514#u16 ∨ v = 770#u16
       then ok (.Some 0x1880#u64) else qmd_cb0_ts_offset v) := by
  simp only [qmd.qmd_cb0_ts_offset, or_cases_ite]

private lemma bv_shl_low4 (a b : BitVec UScalarTy.U64.numBits) :
    ((a <<< 36) ||| (b <<< 4)) &&& (15#u64).bv = (0#u64).bv := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i := by omega
  rcases h with rfl | rfl | rfl | rfl | hge
  · simp
  · simp
  · simp
  · simp
  · simp only [BitVec.getElem_and]
    have h15 : (15#u64).bv[i] = false := by
      change Nat.testBit 15 i = false
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 16 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) hge
        omega
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    rw [h15]; simp

theorem driver_pc_offset (v : U16) :
    qmd.qmd_cb0_pc_offset v ⦃ r =>
      (∀ p, r = .Some p →
        ∃ t, qmd.qmd_cb0_ts_offset v = ok (.Some t) ∧
          (p.val + 8 ≤ t.val ∨ t.val + 8 ≤ p.val)) ∧
      (r = .None → qmd.qmd_cb0_ts_offset v = ok .None) ⦄ := by
  unfold qmd.qmd_cb0_pc_offset qmd.qmd_cb0_ts_offset qmd_cb0_ts_offset
  step*

theorem driver_decode_prog (v : U16) (lo hi : U32) :
    qmd.qmd_decode_prog v lo hi ⦃ r =>
      ∀ va, r = .Some va → va ≠ 0#u64 ∧ va &&& 15#u64 = 0#u64 ⦄ := by
  unfold qmd.qmd_decode_prog
  step*
  intro va hva; cases hva
  refine ⟨by scalar_tac, ?_⟩
  apply uscalar_eq_of_bv
  simpa [va_post1, i2_post1, i4_post1] using bv_shl_low4 i1.bv i3.bv

@[local step] theorem release_result (v : U16) (va : U64) (hi ctrl : U32) :
    qmd_patch_rel v va hi ctrl ⦃ r => qmd_patch_rel v va hi ctrl = ok r ⦄ := by
  rw [qmd_patch_rel_spec, spec_ok]

set_option maxHeartbeats 4000000 in
theorem prepare_slot (v : U16) (base : U64) (slot : Usize) (hi ctrl : U32) :
    qmd_prepare_slot v base slot hi ctrl ⦃ r => ∀ p lo h c, r = .Some (p,lo,h,c) →
      slot.val < 65536 ∧ base.val > 0 ∧ p.val = base.val + slot.val*32 + 8 ∧
      ∃ e : U64, e.val = p.val + 8 ∧ e.val < 2^57 ∧
        qmd_patch_rel v e hi ctrl = ok (.Some (lo,h,c)) ⦄ := by
  unfold qmd_prepare_slot HW_RING_CAP HW_SLOT_BYTES HW_END_OFFSET
  step*
  all_goals
    cases o with
    | none =>
      simp [CoreModels.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        CoreModels.core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
        CoreModels.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        CoreModels.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    | some t =>
      rcases t with ⟨lo,high,control⟩
      simp only [CoreModels.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        CoreModels.core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, bind_ok]
      step*
      rintro _ _ _ _ h
      cases h
      refine ⟨?_, ?_, ?_, «end», ?_, ?_, ?_⟩ <;> scalar_tac

theorem decode_qmd_pair_spec (bt et : U64) :
    decode_qmd_pair bt et ⦃ r =>
      match r with
      | .None => bt = 0#u64 ∨ et = 0#u64
      | .Some p => bt ≠ 0#u64 ∧ et ≠ 0#u64 ∧ p.1 = bt ∧ p.2.val = max bt.val et.val ⦄ := by
  unfold decode_qmd_pair
  step* <;> scalar_tac

private theorem cast_u32_val (x : U64) :
    (UScalar.cast UScalarTy.U32 x).val = x.val % 2 ^ 32 := by
  simp [UScalar.cast_val_eq]

private theorem hi32_lt (x : U64) : x.val >>> 32 < 2 ^ 32 := by
  have hx : x.val < 2 ^ 64 := x.hBounds
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem cast_u32_hi_val (x y : U64) (h : y.val = x.val >>> 32) :
    (UScalar.cast UScalarTy.U32 y).val = x.val >>> 32 := by
  rw [cast_u32_val, h]
  exact Nat.mod_eq_of_lt (hi32_lt x)

private theorem u64_shr32 (w : U64) :
    ∃ h : U64, (w >>> 32#i32) = ok h ∧ (UScalar.cast UScalarTy.U32 h).val = w.val >>> 32 := by
  refine ⟨⟨w.bv.ushiftRight 32⟩, ?_, ?_⟩
  · change UScalar.shiftRight_IScalar w 32#i32 = ok ⟨w.bv.ushiftRight 32⟩
    unfold UScalar.shiftRight_IScalar UScalar.shiftRight
    have h0 : (32#i32).val ≥ 0 := by decide
    have h1 : 32 < UScalarTy.U64.numBits := by decide
    have h2 : (32#i32).toNat = 32 := by decide
    simp only [h0, h2, h1, ↓reduceIte]
  · rw [cast_u32_val]
    have hbv : (UScalar.mk (ty := UScalarTy.U64) (w.bv.ushiftRight 32)).val = w.val >>> 32 := by
      change (w.bv.ushiftRight 32).toNat = w.bv.toNat >>> 32
      exact BitVec.toNat_ushiftRight w.bv 32
    rw [hbv]
    exact Nat.mod_eq_of_lt (hi32_lt w)

theorem dom3_decode_dims_spec (layout : U8) (w5 w6 w7 : U64) :
    dom3_decode_dims layout w5 w6 w7 ⦃ d =>
      (d.val[0]'(by simp [d.property])).val = w5.val % 2 ^ 32 ∧
      (d.val[1]'(by simp [d.property])).val = w5.val >>> 32 ∧
      (layout = 2#u8 →
        (d.val[2]'(by simp [d.property])).val = w6.val % 2 ^ 32 ∧
        (d.val[3]'(by simp [d.property])).val = w6.val >>> 32 ∧
        (d.val[4]'(by simp [d.property])).val = w7.val % 2 ^ 32 ∧
        (d.val[5]'(by simp [d.property])).val = w7.val >>> 32) ∧
      (layout ≠ 2#u8 →
        (d.val[2]'(by simp [d.property])).val = w7.val >>> 32 ∧
        (d.val[3]'(by simp [d.property])).val = w6.val % 2 ^ 32 ∧
        (d.val[4]'(by simp [d.property])).val = w6.val >>> 32 ∧
        (d.val[5]'(by simp [d.property])).val = w7.val % 2 ^ 32) ⦄ := by
  obtain ⟨h5, hh5, hc5⟩ := u64_shr32 w5
  obtain ⟨h6, hh6, hc6⟩ := u64_shr32 w6
  obtain ⟨h7, hh7, hc7⟩ := u64_shr32 w7
  unfold dom3_decode_dims
  simp only [hh5, hh6, hh7, lift, bind_ok]
  split_ifs <;> simp [spec_ok, cast_u32_val, *]

theorem dom3_calibrate_spec (w5 w6 w7 : U64) (grid block : Array U32 3#usize) :
    dom3_calibrate w5 w6 w7 grid block ⦃ r =>
      (r = 0#u8 ∨ r = 1#u8 ∨ r = 2#u8) ∧
      (r = 1#u8 →
        (grid.val[0]'(by simp [grid.property])).val = w5.val % 2 ^ 32 ∧
        (grid.val[1]'(by simp [grid.property])).val = w5.val >>> 32 ∧
        (grid.val[2]'(by simp [grid.property])).val = w7.val >>> 32 ∧
        (block.val[0]'(by simp [block.property])).val = w6.val % 2 ^ 32 ∧
        (block.val[1]'(by simp [block.property])).val = w6.val >>> 32 ∧
        (block.val[2]'(by simp [block.property])).val = w7.val % 2 ^ 32) ∧
      (r = 2#u8 →
        (grid.val[0]'(by simp [grid.property])).val = w5.val % 2 ^ 32 ∧
        (grid.val[1]'(by simp [grid.property])).val = w5.val >>> 32 ∧
        (grid.val[2]'(by simp [grid.property])).val = w6.val % 2 ^ 32 ∧
        (block.val[0]'(by simp [block.property])).val = w6.val >>> 32 ∧
        (block.val[1]'(by simp [block.property])).val = w7.val % 2 ^ 32 ∧
        (block.val[2]'(by simp [block.property])).val = w7.val >>> 32) ⦄ := by
  obtain ⟨h5, hh5, hc5⟩ := u64_shr32 w5
  obtain ⟨h6, hh6, hc6⟩ := u64_shr32 w6
  obtain ⟨h7, hh7, hc7⟩ := u64_shr32 w7
  unfold dom3_calibrate
  step; step; step; step; step; step
  simp only [hh5, hh6, hh7, lift, bind_ok]
  split_ifs <;> simp_all [spec_ok, UScalar.eq_equiv, cast_u32_val]
  all_goals split_ifs <;> simp_all [spec_ok]

theorem dom3_calibrate_decode_roundtrip (w5 w6 w7 : U64) (grid block : Array U32 3#usize) :
    (do
      let r ← dom3_calibrate w5 w6 w7 grid block
      let d ← dom3_decode_dims r w5 w6 w7
      ok (r, d)) ⦃ p =>
      p.1 ≠ 0#u8 →
        (p.2.val[0]'(by simp [p.2.property])) = grid.val[0]'(by simp [grid.property]) ∧
        (p.2.val[1]'(by simp [p.2.property])) = grid.val[1]'(by simp [grid.property]) ∧
        (p.2.val[2]'(by simp [p.2.property])) = grid.val[2]'(by simp [grid.property]) ∧
        (p.2.val[3]'(by simp [p.2.property])) = block.val[0]'(by simp [block.property]) ∧
        (p.2.val[4]'(by simp [p.2.property])) = block.val[1]'(by simp [block.property]) ∧
        (p.2.val[5]'(by simp [p.2.property])) = block.val[2]'(by simp [block.property]) ⦄ := by
  step with dom3_calibrate_spec as ⟨r, hr_cases, hr1, hr2⟩
  step with dom3_decode_dims_spec as ⟨d, hd0, hd1, hd_leg, hd_v13⟩
  intro hne
  rcases hr_cases with rfl | rfl | rfl
  · exact absurd rfl hne
  · have h1 := hr1 rfl
    have hv := hd_v13 (by decide)
    exact ⟨UScalar.eq_of_val_eq (hd0.trans h1.1.symm),
           UScalar.eq_of_val_eq (hd1.trans h1.2.1.symm),
           UScalar.eq_of_val_eq (hv.1.trans h1.2.2.1.symm),
           UScalar.eq_of_val_eq (hv.2.1.trans h1.2.2.2.1.symm),
           UScalar.eq_of_val_eq (hv.2.2.1.trans h1.2.2.2.2.1.symm),
           UScalar.eq_of_val_eq (hv.2.2.2.trans h1.2.2.2.2.2.symm)⟩
  · have h2 := hr2 rfl
    have hl := hd_leg rfl
    exact ⟨UScalar.eq_of_val_eq (hd0.trans h2.1.symm),
           UScalar.eq_of_val_eq (hd1.trans h2.2.1.symm),
           UScalar.eq_of_val_eq (hl.1.trans h2.2.2.1.symm),
           UScalar.eq_of_val_eq (hl.2.1.trans h2.2.2.2.1.symm),
           UScalar.eq_of_val_eq (hl.2.2.1.trans h2.2.2.2.2.1.symm),
           UScalar.eq_of_val_eq (hl.2.2.2.trans h2.2.2.2.2.2.symm)⟩


@[step] theorem qmd_is_legacy_spec (ver : U16) :
    qmd_is_legacy ver ⦃ b =>
      b = true ↔ ver = 2#u16 ∨ ver = 514#u16 ∨ ver = 770#u16 ∨ ver = 3#u16 ⦄ := by
  unfold qmd_is_legacy
  step*

@[step] theorem qmd_ver_supported_spec (ver : U16) :
    qmd_ver_supported ver ⦃ b =>
      b = true ↔
        ver = 2#u16 ∨ ver = 514#u16 ∨ ver = 770#u16 ∨ ver = 3#u16 ∨
        ver = 4#u16 ∨ ver = 260#u16 ∨ ver = 5#u16 ⦄ := by
  unfold qmd_ver_supported
  step*

@[step] theorem qmd_layout_offsets_spec (ver : U16) :
    qmd_layout_offsets ver ⦃ r =>
      (r ≠ .None ↔
        ver = 2#u16 ∨ ver = 514#u16 ∨ ver = 770#u16 ∨ ver = 3#u16 ∨
        ver = 4#u16 ∨ ver = 260#u16 ∨ ver = 5#u16) ∧
      (∀ arr, r = .Some arr →
        (arr.val[0]'(by simp)).val ≤ 192 ∧
        (arr.val[1]'(by simp)).val ≤ 156 ∧
        (arr.val[2]'(by simp)).val ≤ 144 ∧
        (arr.val[3]'(by simp)).val ≤ 192 ∧
        (arr.val[4]'(by simp)).val ≤ 112 ∧
        (arr.val[5]'(by simp)).val ≤ 40) ⦄ := by
  unfold qmd_layout_offsets
  step*
  all_goals exact ⟨by simp_all, fun arr h => by cases h; decide⟩

@[step] theorem qmd_clamp_spec (v hi : U32) (hhi : 1 ≤ hi.val) :
    qmd_clamp v hi ⦃ r =>
      1 ≤ r.val ∧ r.val ≤ hi.val ∧
      (v = 0#u32 → r = 1#u32) ∧
      (v ≠ 0#u32 ∧ v.val ≤ hi.val → r = v) ∧
      (v.val > hi.val → r = hi) ⦄ := by
  unfold qmd_clamp
  step*

@[step] theorem qmd_clamp_dims_spec (grid block : Array U32 3#usize) :
    qmd_clamp_dims grid block ⦃ r =>
      let gx := (r.1.val[0]'(by simp)).val
      let gy := (r.1.val[1]'(by simp)).val
      let gz := (r.1.val[2]'(by simp)).val
      let bx := (r.2.val[0]'(by simp)).val
      let by_ := (r.2.val[1]'(by simp)).val
      let bz := (r.2.val[2]'(by simp)).val
      1 ≤ gx ∧ gx ≤ 2147483647 ∧
      1 ≤ gy ∧ gy ≤ 65535 ∧
      1 ≤ gz ∧ gz ≤ 65535 ∧
      1 ≤ bx ∧ bx ≤ 1024 ∧
      1 ≤ by_ ∧ bx * by_ ≤ 1024 ∧
      1 ≤ bz ∧ bz ≤ 64 ∧ bx * by_ * bz ≤ 1024 ⦄ := by
  unfold qmd_clamp_dims
  step*
  · rw [i5_post]
    exact Nat.div_pos (by omega) (by omega)
  · have h1 : «by».val ≤ 1024 / bx.val := by omega
    have h2 := Nat.mul_le_mul_left bx.val h1
    have h3 := Nat.mul_div_le 1024 bx.val
    scalar_tac
  · have hpos : 0 < bx.val * «by».val := Nat.mul_pos (by omega) (by omega)
    scalar_tac
  · have h1 : «by».val ≤ 1024 / bx.val := by omega
    have hprod : bx.val * «by».val ≤ 1024 := by
      have h2 := Nat.mul_le_mul_left bx.val h1
      have h3 := Nat.mul_div_le 1024 bx.val
      omega
    have hmz : 1 ≤ max_z.val := by
      rw [max_z_post, i6_post]
      exact Nat.div_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    by_cases hlt : max_z < 64#u32
    · simp only [hlt, ↓reduceIte, bind_ok]
      step*
      have hbz_le_mz : bz.val ≤ 1024 / (bx.val * «by».val) := by
        rw [← i6_post, ← max_z_post]; omega
      have hvol : bx.val * «by».val * bz.val ≤ 1024 := by
        have h2 := Nat.mul_le_mul_left (bx.val * «by».val) hbz_le_mz
        have h3 := Nat.mul_div_le 1024 (bx.val * «by».val)
        omega
      simp [Array.make]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, hprod, by omega, by scalar_tac, hvol⟩
    · simp only [hlt, ↓reduceIte, bind_ok]
      step*
      have hbz_le_mz : bz.val ≤ 1024 / (bx.val * «by».val) := by
        rw [← i6_post, ← max_z_post]; scalar_tac
      have hvol : bx.val * «by».val * bz.val ≤ 1024 := by
        have h2 := Nat.mul_le_mul_left (bx.val * «by».val) hbz_le_mz
        have h3 := Nat.mul_div_le 1024 (bx.val * «by».val)
        omega
      simp [Array.make]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, hprod, by omega, by omega, hvol⟩

@[step] theorem qmd_ring_va_valid_spec (arch : U32) (gpu_va ring_bytes : U64) :
    qmd_ring_va_valid arch gpu_va ring_bytes ⦃ b =>
      b = true ↔
        arch.val ≠ 0 ∧ gpu_va.val ≠ 0 ∧ (gpu_va &&& 15#u64) = 0#u64 ∧
        (arch.val < 4 ∨ (ring_bytes.val ≤ 1099511627776 ∧ gpu_va.val + ring_bytes.val ≤ 1099511627776)) ⦄ := by
  unfold qmd_ring_va_valid
  step*
  · have hmask : (gpu_va &&& 15#u64) = 0#u64 := by
      apply UScalar.eq_of_val_eq; scalar_tac
    exact ⟨fun _ => ⟨by scalar_tac, by scalar_tac, hmask, Or.inl (by scalar_tac)⟩, fun _ => trivial⟩
  · have hlim : limit.val = 1099511627776 := by rw [limit_post, U64.size_eq]; decide
    have hmask : (gpu_va &&& 15#u64) = 0#u64 := by
      apply UScalar.eq_of_val_eq; scalar_tac
    constructor
    · intro h
      exact ⟨by scalar_tac, by scalar_tac, hmask, Or.inr ⟨by scalar_tac, by scalar_tac⟩⟩
    · intro h
      rcases h with ⟨_, _, _, hlt | ⟨_, hsum⟩⟩
      · exfalso; scalar_tac
      · scalar_tac

@[step] theorem qmd_tramp_va_valid_spec (arch : U32) (va : U64) :
    qmd_tramp_va_valid arch va ⦃ b =>
      b = true ↔
        va.val ≠ 0 ∧ (va &&& 15#u64) = 0#u64 ∧
        va.val < (if arch.val ≥ 4 then 562949953421312 else 144115188075855872) ⦄ := by
  unfold qmd_tramp_va_valid
  by_cases ha : arch ≥ 4#u32
  · simp only [ha, ↓reduceIte]
    have hge : arch.val ≥ 4 := by scalar_tac
    simp only [hge, ↓reduceIte]
    step*
  · simp only [ha, ↓reduceIte]
    have hlt : ¬(arch.val ≥ 4) := by scalar_tac
    simp only [hlt, ↓reduceIte]
    step*

@[step] theorem qmd_cubin_params_spec (arch : U32) :
    qmd_cubin_params arch ⦃ r =>
      (r ≠ .None ↔ 1 ≤ arch.val ∧ arch.val ≤ 6) ∧
      (∀ sm flags var, r = .Some (sm, flags, var) →
        sm.val > 0 ∧ flags.val > 0 ∧ var.val ≤ 3) ⦄ := by
  unfold qmd_cubin_params
  split
  · simp only [spec_ok]; exact ⟨by decide, fun _ _ _ h => by cases h; decide⟩
  · simp only [spec_ok]; exact ⟨by decide, fun _ _ _ h => by cases h; decide⟩
  · simp only [spec_ok]; exact ⟨by decide, fun _ _ _ h => by cases h; decide⟩
  · simp only [spec_ok]; exact ⟨by decide, fun _ _ _ h => by cases h; decide⟩
  · simp only [spec_ok]; exact ⟨by decide, fun _ _ _ h => by cases h; decide⟩
  · simp only [spec_ok]; exact ⟨by decide, fun _ _ _ h => by cases h; decide⟩
  · simp only [spec_ok]
    refine ⟨⟨fun h => (h rfl).elim, fun ⟨h1, h6⟩ => ?_⟩, fun _ _ _ h => by cases h⟩
    exfalso
    have hval : arch.val = 1 ∨ arch.val = 2 ∨ arch.val = 3 ∨ arch.val = 4 ∨ arch.val = 5 ∨ arch.val = 6 := by omega
    rcases hval with h | h | h | h | h | h
    · exact ‹arch ≠ 1#u32› (UScalar.eq_of_val_eq h)
    · exact ‹arch ≠ 2#u32› (UScalar.eq_of_val_eq h)
    · exact ‹arch ≠ 3#u32› (UScalar.eq_of_val_eq h)
    · exact ‹arch ≠ 4#u32› (UScalar.eq_of_val_eq h)
    · exact ‹arch ≠ 5#u32› (UScalar.eq_of_val_eq h)
    · exact ‹arch ≠ 6#u32› (UScalar.eq_of_val_eq h)

@[step] theorem qmd_hash_slot_spec (addr : Usize) (shift_hi : U32) (mask : Usize) :
    qmd_hash_slot addr shift_hi mask ⦃ slot =>
      slot.val ≤ mask.val ∧ (shift_hi.val ≥ 32 → slot = 0#usize) ⦄ := by
  unfold qmd_hash_slot
  step*
  · rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  · have hnb := System.Platform.numBits_eq
    scalar_tac
  · refine ⟨?_, fun h => by exfalso; scalar_tac⟩
    have hle : (i2.val &&& mask.val) ≤ mask.val := Nat.and_le_right
    simpa [UScalar.val_and] using hle

@[step] theorem qmd_orig_need_record_spec (prog_dirty : Bool) (orig_pc tramp_va : U64) :
    qmd_orig_need_record prog_dirty orig_pc tramp_va ⦃ b =>
      b = true ↔ prog_dirty = true ∧ orig_pc ≠ tramp_va ⦄ := by
  unfold qmd_orig_need_record
  step*


private theorem ok_eq_spec {α : Type} (v : α) : (ok v : RustM α) ⦃ r => r = v ⦄ := by
  simp only [spec_ok]

private theorem etbl_ite_spec {α : Type} (c : Bool) (a b : RustM α) (va vb : α)
    (ha : a ⦃ r => r = va ⦄) (hb : b ⦃ r => r = vb ⦄) :
    (if c then a else b) ⦃ r => r = if c then va else vb ⦄ := by
  cases c
  · exact hb
  · exact ha

theorem etbl_bit_pos_spec (pub_dom id : U32) :
    etbl_bit_pos pub_dom id ⦃ res =>
      match res with
      | .None => pub_dom.val < 1 ∨ pub_dom.val > 2 ∨ id.val ≥ 1024
      | .Some (d, w, m) =>
          (pub_dom = 1#u32 ∨ pub_dom = 2#u32) ∧
          id.val < 1024 ∧
          d.val = pub_dom.val - 1 ∧
          d.val < 2 ∧
          w.val = id.val / 64 ∧
          w.val < 16 ∧
          m.val = 2 ^ (id.val % 64) ∧
          m ≠ 0#u64 ⦄ := by
  unfold etbl_bit_pos
  by_cases h1 : pub_dom < 1#u32
  · simp only [h1, ↓reduceIte, spec_ok]; left; scalar_tac
  · by_cases h2 : pub_dom > 2#u32
    · simp only [h1, h2, ↓reduceIte, spec_ok]; right; left; scalar_tac
    · by_cases h3 : id >= 1024#u32
      · simp only [h1, h2, h3, ↓reduceIte, spec_ok]; right; right; scalar_tac
      · simp only [h1, h2, h3, ↓reduceIte]
        have hdom_lo : 1 ≤ pub_dom.val := by scalar_tac
        have hdom_hi : pub_dom.val ≤ 2 := by scalar_tac
        have hid_lt : id.val < 1024 := by scalar_tac
        step as ⟨i, hi⟩
        step as ⟨dom_idx, hdom⟩
        step as ⟨i1, hi1⟩
        step as ⟨word_idx, hword⟩
        step as ⟨i2, hi2⟩
        have hi2_val : i2.val = id.val % 64 := by
          have hand : (id &&& 63#u32).val = id.val &&& 63 :=
            BitVec.toNat_and (UScalar.bv id) (UScalar.bv 63#u32)
          rw [hi2, hand]
          exact Nat.and_two_pow_sub_one_eq_mod id.val 6
        have hi2_lt : i2.val < 64 := by omega
        step as ⟨mask, hmask⟩
        have hmask_val : mask.val = 2 ^ (id.val % 64) := by
          have hsh : mask.val = 2 ^ i2.val % U64.size := by
            simpa [Nat.shiftLeft_eq] using hmask
          have hpow_lt : 2 ^ i2.val < U64.size := by
            have hlt : 2 ^ i2.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hi2_lt
            scalar_tac
          rw [hsh, Nat.mod_eq_of_lt hpow_lt, hi2_val]
        refine ⟨?_, hid_lt, ?_, ?_, ?_, ?_, hmask_val, ?_⟩
        · have : pub_dom.val = 1 ∨ pub_dom.val = 2 := by omega
          rcases this with hv | hv
          · left; scalar_tac
          · right; scalar_tac
        · scalar_tac
        · scalar_tac
        · have : i1.val = id.val / 64 := by simpa [Nat.shiftRight_eq_div_pow] using hi1
          scalar_tac
        · have : i1.val = id.val / 64 := by simpa [Nat.shiftRight_eq_div_pow] using hi1
          scalar_tac
        · intro hm
          have hmv : mask.val = 0 := by rw [hm]; rfl
          have hpos : 0 < 2 ^ (id.val % 64) := Nat.pow_pos (by decide)
          omega

theorem etbl_cbid_alias_spec (pub_dom id : U32) :
    etbl_cbid_alias pub_dom id ⦃ res =>
      (res = .Some 505#u32 ↔ pub_dom = 2#u32 ∧ id = 211#u32) ∧
      (res = .Some 506#u32 ↔ pub_dom = 2#u32 ∧ id = 214#u32) ∧
      (res = .None ↔ ¬(pub_dom = 2#u32 ∧ (id = 211#u32 ∨ id = 214#u32))) ⦄ := by
  unfold etbl_cbid_alias
  by_cases hd : pub_dom = 2#u32
  · by_cases h1 : id = 211#u32
    · simp [hd, h1, spec_ok]
    · by_cases h2 : id = 214#u32
      · simp [hd, h2, spec_ok]
      · simp [hd, h1, h2, spec_ok]
  · simp [hd, spec_ok]

theorem etbl_is_runtime_memcpy_spec (cbid : U32) :
    etbl_is_runtime_memcpy cbid ⦃ b =>
      b = true ↔ cbid = 31#u32 ∨ cbid = 41#u32 ∨ cbid = 215#u32 ∨ cbid = 225#u32 ⦄ := by
  unfold etbl_is_runtime_memcpy
  by_cases h1 : cbid = 31#u32; · simp [h1, spec_ok]
  by_cases h2 : cbid = 41#u32; · simp [h2, spec_ok]
  by_cases h3 : cbid = 215#u32; · simp [h3, spec_ok]
  by_cases h4 : cbid = 225#u32
  · simp [h4, spec_ok]
  · simp [h1, h2, h3, h4, spec_ok]

theorem etbl_is_graph_inst_spec (cbid : U32) :
    etbl_is_graph_inst cbid ⦃ b =>
      b = true ↔
        cbid = 513#u32 ∨ cbid = 578#u32 ∨ cbid = 643#u32 ∨
        cbid = 656#u32 ∨ cbid = 657#u32 ⦄ := by
  unfold etbl_is_graph_inst
  by_cases h1 : cbid = 513#u32; · simp [h1, spec_ok]
  by_cases h2 : cbid = 578#u32; · simp [h2, spec_ok]
  by_cases h3 : cbid = 643#u32; · simp [h3, spec_ok]
  by_cases h4 : cbid = 656#u32; · simp [h4, spec_ok]
  by_cases h5 : cbid = 657#u32
  · simp [h5, spec_ok]
  · simp [h1, h2, h3, h4, h5, spec_ok]

theorem etbl_is_graph_update_spec (id : U32) :
    etbl_is_graph_update id ⦃ b =>
      b = true ↔
        id = 561#u32 ∨ id = 696#u32 ∨ id = 538#u32 ∨ id = 692#u32 ∨
        id = 562#u32 ∨ id = 563#u32 ∨ id = 586#u32 ∨ id = 714#u32 ⦄ := by
  unfold etbl_is_graph_update
  by_cases h1 : id = 561#u32; · simp [h1, spec_ok]
  by_cases h2 : id = 696#u32; · simp [h2, spec_ok]
  by_cases h3 : id = 538#u32; · simp [h3, spec_ok]
  by_cases h4 : id = 692#u32; · simp [h4, spec_ok]
  by_cases h5 : id = 562#u32; · simp [h5, spec_ok]
  by_cases h6 : id = 563#u32; · simp [h6, spec_ok]
  by_cases h7 : id = 586#u32; · simp [h7, spec_ok]
  by_cases h8 : id = 714#u32
  · simp [h8, spec_ok]
  · simp [h1, h2, h3, h4, h5, h6, h7, h8, spec_ok]

theorem etbl_runtime_graph_update_to_driver_spec (cbid : U32) :
    etbl_runtime_graph_update_to_driver cbid ⦃ r =>
      (r = .Some 538#u32 ↔ cbid = 326#u32) ∧
      (r = .Some 563#u32 ↔ cbid = 333#u32) ∧
      (r = .Some 696#u32 ↔ cbid = 335#u32) ∧
      (r = .Some 586#u32 ↔ cbid = 361#u32) ∧
      (r = .Some 714#u32 ↔ cbid = 447#u32) ∧
      (∀ d, r = .Some d → etbl_is_graph_update d = ok true) ⦄ := by
  unfold etbl_runtime_graph_update_to_driver
  split
  · simp [etbl_is_graph_update]; decide
  · simp [etbl_is_graph_update]; decide
  · simp [etbl_is_graph_update]; decide
  · simp [etbl_is_graph_update]; decide
  · simp [etbl_is_graph_update]; decide
  · rename_i h1 h2 h3 h4 h5
    simp only [spec_ok, reduceCtorEq, false_iff, false_implies, implies_true, and_true]
    exact ⟨fun h => h1 (by subst h; rfl), fun h => h2 (by subst h; rfl),
           fun h => h3 (by subst h; rfl), fun h => h4 (by subst h; rfl),
           fun h => h5 (by subst h; rfl)⟩

theorem etbl_is_ptsz_api_spec (domain id : U32) :
    etbl_is_ptsz_api domain id ⦃ b =>
      b = true ↔
        (domain = 7#u32 ∧
          (id = 214#u32 ∨ id = 225#u32 ∨ id = 228#u32 ∨ id = 235#u32 ∨
           id = 236#u32 ∨ id = 239#u32 ∨ id = 240#u32 ∨ id = 242#u32 ∨ id = 244#u32 ∨
           id = 246#u32 ∨ id = 247#u32 ∨ id = 250#u32 ∨ id = 270#u32 ∨
           id = 312#u32 ∨ id = 371#u32 ∨ id = 431#u32 ∨ id = 442#u32 ∨ id = 506#u32)) ∨
        (domain ≠ 7#u32 ∧
          ((418 ≤ id.val ∧ id.val ≤ 442) ∨
           id = 478#u32 ∨ id = 515#u32 ∨ id = 588#u32 ∨ id = 653#u32 ∨ id = 777#u32 ∨
           id = 779#u32 ∨ id = 797#u32 ∨ id = 799#u32)) ⦄ := by
  unfold etbl_is_ptsz_api runtime_ptsz
  by_cases hd : domain = 7#u32
  · simp only [hd, ↓reduceIte, ne_eq, not_true_eq_false, false_and, or_false, true_and]
    by_cases h1 : id = 214#u32; · simp [h1, spec_ok]
    by_cases h2 : id = 225#u32; · simp [h2, spec_ok]
    by_cases h3 : id = 228#u32; · simp [h3, spec_ok]
    by_cases h4 : id = 235#u32; · simp [h4, spec_ok]
    by_cases h5 : id = 236#u32; · simp [h5, spec_ok]
    by_cases h6 : id = 239#u32; · simp [h6, spec_ok]
    by_cases hq : id = 240#u32; · simp [hq, spec_ok]
    by_cases h7 : id = 242#u32; · simp [h7, spec_ok]
    by_cases h8 : id = 244#u32; · simp [h8, spec_ok]
    by_cases h9 : id = 246#u32; · simp [h9, spec_ok]
    by_cases h10 : id = 247#u32; · simp [h10, spec_ok]
    by_cases h11 : id = 250#u32; · simp [h11, spec_ok]
    by_cases h12 : id = 270#u32; · simp [h12, spec_ok]
    by_cases hg : id = 312#u32; · simp [hg, spec_ok]
    by_cases h13 : id = 371#u32; · simp [h13, spec_ok]
    by_cases h14 : id = 431#u32; · simp [h14, spec_ok]
    by_cases h15 : id = 442#u32; · simp [h15, spec_ok]
    by_cases h16 : id = 506#u32
    · simp [h16, spec_ok]
    · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hq, hg, spec_ok]
  · simp only [hd, ↓reduceIte, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    by_cases hr : id >= 418#u32 ∧ id <= 442#u32
    · have hlo : id >= 418#u32 := hr.1
      have hhi : id <= 442#u32 := hr.2
      have hv : 418 ≤ id.val ∧ id.val ≤ 442 := by scalar_tac
      simp [hlo, hhi, hv, spec_ok]
    · have hnv : ¬(418 ≤ id.val ∧ id.val ≤ 442) := by
        intro h; exact hr ⟨by scalar_tac, by scalar_tac⟩
      by_cases h1 : id = 478#u32; · simp [h1, spec_ok]
      by_cases hg : id = 515#u32; · simp [hg, spec_ok]
      by_cases h2 : id = 588#u32; · simp [h2, spec_ok]
      by_cases h3 : id = 653#u32; · simp [h3, spec_ok]
      by_cases h4 : id = 777#u32; · simp [h4, spec_ok]
      by_cases h5 : id = 779#u32; · simp [h5, spec_ok]
      by_cases h6 : id = 797#u32; · simp [h6, spec_ok]
      by_cases h7 : id = 799#u32; · simp [h7, spec_ok]
      by_cases hlo : id >= 418#u32
      · have hnhi : ¬(id <= 442#u32) := fun hh => hr ⟨hlo, hh⟩
        simp [hlo, hnhi, hnv, h1, hg, h2, h3, h4, h5, h6, h7, spec_ok]
      · simp [hlo, hnv, h1, hg, h2, h3, h4, h5, h6, h7, spec_ok]

theorem etbl_update_v2_dispatch_spec (node_type : I32) :
    etbl_update_v2_dispatch node_type ⦃ res =>
      (res = .Some (692#u32, 16#usize, false) ↔ node_type = 0#i32) ∧
      (res = .Some (562#u32, 32#usize, false) ↔ node_type = 1#i32) ∧
      (res = .Some (563#u32, 16#usize, false) ↔ node_type = 2#i32) ∧
      (res = .Some (586#u32, 16#usize, true) ↔ node_type = 4#i32) ∧
      (res = .None ↔
        node_type ≠ 0#i32 ∧ node_type ≠ 1#i32 ∧ node_type ≠ 2#i32 ∧ node_type ≠ 4#i32) ⦄ := by
  unfold etbl_update_v2_dispatch
  split
  · simp only [spec_ok]; decide
  · simp only [spec_ok]; decide
  · simp only [spec_ok]; decide
  · simp only [spec_ok]; decide
  · next h0 h1 h2 h4 =>
    have hn0 : node_type ≠ 0#i32 := fun h => h0 (by rw [h]; decide)
    have hn1 : node_type ≠ 1#i32 := fun h => h1 (by rw [h]; decide)
    have hn2 : node_type ≠ 2#i32 := fun h => h2 (by rw [h]; decide)
    have hn4 : node_type ≠ 4#i32 := fun h => h4 (by rw [h]; decide)
    simp only [spec_ok]
    exact ⟨⟨fun h => (nomatch h), fun h => absurd h hn0⟩,
           ⟨fun h => (nomatch h), fun h => absurd h hn1⟩,
           ⟨fun h => (nomatch h), fun h => absurd h hn2⟩,
           ⟨fun h => (nomatch h), fun h => absurd h hn4⟩,
           ⟨fun _ => ⟨hn0, hn1, hn2, hn4⟩, fun _ => trivial⟩⟩

theorem etbl_ring_next_state_spec (advancing : Bool) :
    etbl_ring_next_state advancing ⦃ st =>
      (advancing = true → st = 0#u8) ∧
      (advancing = false → st = 3#u8) ∧
      (st = 0#u8 ∨ st = 3#u8) ⦄ := by
  unfold etbl_ring_next_state
  cases advancing <;> simp [spec_ok]

private def fixedMask7 (b0 b1 b2 b3 b4 b5 b6 : Bool) : U32 :=
  let m0 : U32 := if b0 then 1#u32 else 0#u32
  let m1 : U32 := if b1 then m0 ||| 2#u32 else m0
  let m2 : U32 := if b2 then m1 ||| 4#u32 else m1
  let m3 : U32 := if b3 then m2 ||| 8#u32 else m2
  let m4 : U32 := if b4 then m3 ||| 16#u32 else m3
  let m5 : U32 := if b5 then m4 ||| 32#u32 else m4
  if b6 then m5 ||| 64#u32 else m5

private theorem fixedMask7_spec (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    (fixedMask7 b0 b1 b2 b3 b4 b5 b6).val < 128 ∧
    ((fixedMask7 b0 b1 b2 b3 b4 b5 b6 &&& 1#u32) ≠ 0#u32 ↔ b0 = true) ∧
    ((fixedMask7 b0 b1 b2 b3 b4 b5 b6 &&& 2#u32) ≠ 0#u32 ↔ b1 = true) ∧
    ((fixedMask7 b0 b1 b2 b3 b4 b5 b6 &&& 4#u32) ≠ 0#u32 ↔ b2 = true) ∧
    ((fixedMask7 b0 b1 b2 b3 b4 b5 b6 &&& 8#u32) ≠ 0#u32 ↔ b3 = true) ∧
    ((fixedMask7 b0 b1 b2 b3 b4 b5 b6 &&& 16#u32) ≠ 0#u32 ↔ b4 = true) ∧
    ((fixedMask7 b0 b1 b2 b3 b4 b5 b6 &&& 32#u32) ≠ 0#u32 ↔ b5 = true) ∧
    ((fixedMask7 b0 b1 b2 b3 b4 b5 b6 &&& 64#u32) ≠ 0#u32 ↔ b6 = true) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
  cases b4 <;> cases b5 <;> cases b6 <;> decide

private theorem fixed_mask_step (k_mc k_ms k_kn qmd_ready qmd_disarm force_all scope_res scope_sync : Bool) :
    let need_gpu := if k_mc then true else if k_ms then true else if k_kn then true else force_all
    let m0 : U32 := if qmd_ready then (if need_gpu then 0#u32 ||| 1#u32 else if qmd_disarm then 0#u32 ||| 1#u32 else 0#u32) else 0#u32
    let m1 : U32 := if k_mc then m0 ||| 2#u32 else if k_kn then m0 ||| 2#u32 else if force_all then m0 ||| 2#u32 else m0
    let m2 : U32 := if qmd_ready then (if k_kn then m1 ||| 4#u32 else if force_all then m1 ||| 4#u32 else if qmd_disarm then m1 ||| 4#u32 else m1) else m1
    let m3 : U32 := if k_mc then m2 ||| 8#u32 else if force_all then m2 ||| 8#u32 else m2
    let m4 : U32 := if k_ms then m3 ||| 16#u32 else if force_all then m3 ||| 16#u32 else m3
    let m5 : U32 := if scope_res then m4 ||| 32#u32 else m4
    let m6 : U32 := if scope_sync then m5 ||| 64#u32 else m5
    m6 = fixedMask7
      (qmd_ready && ((k_mc || k_ms || k_kn || force_all) || qmd_disarm))
      (k_mc || k_kn || force_all)
      (qmd_ready && (k_kn || force_all || qmd_disarm))
      (k_mc || force_all)
      (k_ms || force_all)
      scope_res
      scope_sync := by
  cases k_mc <;> cases k_ms <;> cases k_kn <;> cases qmd_ready <;>
  cases qmd_disarm <;> cases force_all <;> cases scope_res <;> cases scope_sync <;> rfl

private theorem or_shl_spec (m : U32) (s : I32) (v : U32)
    (hs : (1#u32 <<< s) ⦃ r => r = v ⦄) :
    (do let x ← 1#u32 <<< s; ok (m ||| x)) ⦃ r => r = (m ||| v) ⦄ := by
  exact spec_bind hs (fun x hx => by simp only [hx, spec_ok])

theorem etbl_want_fixed_mask_spec (kinds : U64)
    (qmd_ready qmd_disarm force_all scope_res scope_sync : Bool) :
    let k_mc := (kinds &&& (2#u64 ||| 4194304#u64)) != 0#u64
    let k_ms := (kinds &&& 4#u64) != 0#u64
    let k_kn := (kinds &&& (8#u64 ||| 1024#u64)) != 0#u64
    let need_gpu := k_mc || k_ms || k_kn || force_all
    etbl_want_fixed_mask kinds qmd_ready qmd_disarm force_all scope_res scope_sync ⦃ mask =>
      mask.val < 128 ∧
      ((mask &&& 1#u32) ≠ 0#u32 ↔ (qmd_ready && (need_gpu || qmd_disarm)) = true) ∧
      ((mask &&& 2#u32) ≠ 0#u32 ↔ (k_mc || k_kn || force_all) = true) ∧
      ((mask &&& 4#u32) ≠ 0#u32 ↔ (qmd_ready && (k_kn || force_all || qmd_disarm)) = true) ∧
      ((mask &&& 8#u32) ≠ 0#u32 ↔ (k_mc || force_all) = true) ∧
      ((mask &&& 16#u32) ≠ 0#u32 ↔ (k_ms || force_all) = true) ∧
      ((mask &&& 32#u32) ≠ 0#u32 ↔ scope_res = true) ∧
      ((mask &&& 64#u32) ≠ 0#u32 ↔ scope_sync = true) ⦄ := by
  unfold etbl_want_fixed_mask
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hi_eq : i = 2#u64 := by scalar_tac
  have hi1_eq : i1 = 4194304#u64 := by scalar_tac
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have hi4_eq : i4 = 4#u64 := by scalar_tac
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have hi6_eq : i6 = 8#u64 := by scalar_tac
  have hi7_eq : i7 = 1024#u64 := by scalar_tac
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  have h0 : (1#u32 <<< 0#i32) ⦃ r => r = 1#u32 ⦄ := by step; scalar_tac
  have h1 : (1#u32 <<< 1#i32) ⦃ r => r = 2#u32 ⦄ := by step; scalar_tac
  have h2 : (1#u32 <<< 2#i32) ⦃ r => r = 4#u32 ⦄ := by step; scalar_tac
  have h3 : (1#u32 <<< 3#i32) ⦃ r => r = 8#u32 ⦄ := by step; scalar_tac
  have h4 : (1#u32 <<< 4#i32) ⦃ r => r = 16#u32 ⦄ := by step; scalar_tac
  have h5 : (1#u32 <<< 5#i32) ⦃ r => r = 32#u32 ⦄ := by step; scalar_tac
  have h6 : (1#u32 <<< 6#i32) ⦃ r => r = 64#u32 ⦄ := by step; scalar_tac
  apply spec_bind
    (etbl_ite_spec _ _ _ _ _ (ok_eq_spec true)
      (etbl_ite_spec _ _ _ _ _ (ok_eq_spec true)
        (etbl_ite_spec _ _ _ _ _ (ok_eq_spec true) (ok_eq_spec force_all))))
  intro ng hng
  apply spec_bind
    (etbl_ite_spec _ _ _ _ _
      (etbl_ite_spec _ _ _ _ _ (or_shl_spec _ _ _ h0)
        (etbl_ite_spec _ _ _ _ _ (or_shl_spec _ _ _ h0) (ok_eq_spec _)))
      (ok_eq_spec _))
  intro m0 hm0
  apply spec_bind
    (etbl_ite_spec _ _ _ _ _
      (or_shl_spec _ _ _ h1)
      (etbl_ite_spec _ _ _ _ _ (or_shl_spec _ _ _ h1)
        (etbl_ite_spec _ _ _ _ _ (or_shl_spec _ _ _ h1) (ok_eq_spec _))))
  intro m1 hm1
  apply spec_bind
    (etbl_ite_spec _ _ _ _ _
      (etbl_ite_spec _ _ _ _ _ (or_shl_spec _ _ _ h2)
        (etbl_ite_spec _ _ _ _ _ (or_shl_spec _ _ _ h2)
          (etbl_ite_spec _ _ _ _ _ (or_shl_spec _ _ _ h2) (ok_eq_spec _))))
      (ok_eq_spec _))
  intro m2 hm2
  apply spec_bind
    (etbl_ite_spec _ _ _ _ _
      (or_shl_spec _ _ _ h3)
      (etbl_ite_spec _ _ _ _ _ (or_shl_spec _ _ _ h3) (ok_eq_spec _)))
  intro m3 hm3
  apply spec_bind
    (etbl_ite_spec _ _ _ _ _
      (or_shl_spec _ _ _ h4)
      (etbl_ite_spec _ _ _ _ _ (or_shl_spec _ _ _ h4) (ok_eq_spec _)))
  intro m4 hm4
  apply spec_bind
    (etbl_ite_spec _ _ _ _ _
      (or_shl_spec _ _ _ h5)
      (ok_eq_spec _))
  intro m5 hm5
  apply spec_mono
    (etbl_ite_spec _ _ _ _ _
      (or_shl_spec _ _ _ h6)
      (ok_eq_spec _))
  intro mask hmask
  have hi2_eq : i2 = (2#u64 ||| 4194304#u64) :=
    UScalar.eq_of_val_eq (by rw [hi2, hi_eq, hi1_eq])
  have hi3_eq : i3 = (kinds &&& (2#u64 ||| 4194304#u64)) :=
    UScalar.eq_of_val_eq (by rw [hi3, hi2_eq])
  have hi5_eq : i5 = (kinds &&& 4#u64) :=
    UScalar.eq_of_val_eq (by rw [hi5, hi4_eq])
  have hi8_eq : i8 = (8#u64 ||| 1024#u64) :=
    UScalar.eq_of_val_eq (by rw [hi8, hi6_eq, hi7_eq])
  have hi9_eq : i9 = (kinds &&& (8#u64 ||| 1024#u64)) :=
    UScalar.eq_of_val_eq (by rw [hi9, hi8_eq])
  have hfinal : mask = fixedMask7
      (qmd_ready && (((i3 != 0#u64) || (i5 != 0#u64) || (i9 != 0#u64) || force_all) || qmd_disarm))
      ((i3 != 0#u64) || (i9 != 0#u64) || force_all)
      (qmd_ready && ((i9 != 0#u64) || force_all || qmd_disarm))
      ((i3 != 0#u64) || force_all)
      ((i5 != 0#u64) || force_all)
      scope_res
      scope_sync := by
    rw [hmask, hm5, hm4, hm3, hm2, hm1, hm0, hng]
    exact fixed_mask_step (i3 != 0#u64) (i5 != 0#u64) (i9 != 0#u64)
      qmd_ready qmd_disarm force_all scope_res scope_sync
  rw [hfinal, hi3_eq, hi5_eq, hi9_eq]
  exact fixedMask7_spec _ _ _ _ _ _ _

end HwStampProof


namespace HwStampProof
open hw_stamp

private def axis (x : U32) : U32 := if x = 0#u32 then 1#u32 else x

theorem axis_spec (x : U32) : qmd_dim x = ok (axis x) ∧ axis x ≠ 0#u32 := by
  unfold qmd_dim axis
  split <;> simp_all

private def upper (x : U32) : U32 := ⟨x.bv >>> 16⟩

theorem dimensions (legacy : Bool) (x y z a b : U32) :
    qmd_extract_dims legacy x y z a b = ok (
      axis x, axis (y &&& 65535#u32), axis (z &&& 65535#u32),
      axis (if legacy then upper a else a &&& 65535#u32),
      axis (if legacy then b &&& 65535#u32 else upper a),
      axis (if legacy then upper b else b &&& 255#u32)) := by
  have shift (w : U32) : w >>> 16#i32 = ok (upper w) := by rfl
  have dim (w : U32) := (axis_spec w).1
  cases legacy <;> simp only [qmd_extract_dims, Bool.false_eq_true, ↓reduceIte,
    lift, bind_ok, shift, dim] <;> rfl

theorem cb_nonzero (v : U16) (lo hi : U32) (va : U64)
    (h : qmd_cb0_va v lo hi = ok (.Some va)) : va ≠ 0#u64 := by
  rw [qmd_cb0_va_spec] at h
  simp only [cb0] at h
  split_ifs at h <;> cases RustM.ok_injective h <;> assumption

end HwStampProof

namespace HwStampProof
open hw_stamp

private def rel0Armed (v : U16) (hi ctrl : U32) : Bool :=
  if v = 5#u16 ∨ v = 260#u16 ∨ v = 4#u16 then decide (ctrl.val &&& 65536 ≠ 0)
  else if v = 3#u16 then decide (hi.val &&& 8388608 ≠ 0)
  else if v = 2#u16 ∨ v = 514#u16 ∨ v = 770#u16 then decide (ctrl.val &&& 2048 ≠ 0)
  else true

private def decodeRelVaVal (v : U16) (lo hi : U32) : Nat :=
  if v = 5#u16 ∨ v = 260#u16 ∨ v = 4#u16 then
    ((((hi.val &&& 33554431) % 18446744073709551616) <<< 32) % 18446744073709551616 |||
      (lo.val % 18446744073709551616))
  else if v = 3#u16 ∨ v = 2#u16 ∨ v = 514#u16 ∨ v = 770#u16 then
    ((((hi.val &&& 255) % 18446744073709551616) <<< 32) % 18446744073709551616 |||
      (lo.val % 18446744073709551616))
  else 0

theorem qmd_rel0_armed_spec (v : U16) (hi ctrl : U32) :
    qmd_rel0_armed v hi ctrl ⦃ armed =>
      armed = rel0Armed v hi ctrl ∧
      ((v ≠ 5#u16 ∧ v ≠ 260#u16 ∧ v ≠ 4#u16 ∧ v ≠ 3#u16 ∧
        v ≠ 2#u16 ∧ v ≠ 514#u16 ∧ v ≠ 770#u16) → armed = true) ⦄ := by
  unfold qmd_rel0_armed rel0Armed
  step*

private lemma va_bound_57 (lo hi : U32) :
    ((((hi.val &&& 33554431) % 18446744073709551616) <<< 32) % 18446744073709551616 |||
      (lo.val % 18446744073709551616)) < 2 ^ 57 := by
  have h1 : hi.val &&& 33554431 ≤ 33554431 := Nat.and_le_right
  have h2 : (hi.val &&& 33554431) % 18446744073709551616 = hi.val &&& 33554431 :=
    Nat.mod_eq_of_lt (by omega)
  have hsh : (hi.val &&& 33554431) <<< 32 = (hi.val &&& 33554431) * 2 ^ 32 := Nat.shiftLeft_eq _ 32
  have h3 : ((hi.val &&& 33554431) * 2 ^ 32) % 18446744073709551616 = (hi.val &&& 33554431) * 2 ^ 32 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : lo.val % 18446744073709551616 = lo.val := Nat.mod_eq_of_lt (by scalar_tac)
  rw [h2, hsh, h3, hlo]
  exact Nat.or_lt_two_pow (by omega) (by scalar_tac)

private lemma va_bound_40 (lo hi : U32) :
    ((((hi.val &&& 255) % 18446744073709551616) <<< 32) % 18446744073709551616 |||
      (lo.val % 18446744073709551616)) < 2 ^ 40 := by
  have h1 : hi.val &&& 255 ≤ 255 := Nat.and_le_right
  have h2 : (hi.val &&& 255) % 18446744073709551616 = hi.val &&& 255 :=
    Nat.mod_eq_of_lt (by omega)
  have hsh : (hi.val &&& 255) <<< 32 = (hi.val &&& 255) * 2 ^ 32 := Nat.shiftLeft_eq _ 32
  have h3 : ((hi.val &&& 255) * 2 ^ 32) % 18446744073709551616 = (hi.val &&& 255) * 2 ^ 32 :=
    Nat.mod_eq_of_lt (by omega)
  have hlo : lo.val % 18446744073709551616 = lo.val := Nat.mod_eq_of_lt (by scalar_tac)
  rw [h2, hsh, h3, hlo]
  exact Nat.or_lt_two_pow (by omega) (by scalar_tac)

theorem qmd_decode_rel_va_spec (v : U16) (lo hi : U32) :
    qmd_decode_rel_va v lo hi ⦃ va =>
      va.val = decodeRelVaVal v lo hi ∧
      va.val < 2 ^ 57 ∧
      ((v = 3#u16 ∨ v = 2#u16 ∨ v = 514#u16 ∨ v = 770#u16) → va.val < 2 ^ 40) ∧
      ((v ≠ 5#u16 ∧ v ≠ 260#u16 ∧ v ≠ 4#u16 ∧ v ≠ 3#u16 ∧
        v ≠ 2#u16 ∧ v ≠ 514#u16 ∧ v ≠ 770#u16) → va = 0#u64) ⦄ := by
  unfold qmd_decode_rel_va decodeRelVaVal
  step*
  all_goals
    first
    | (have hval : (i2 ||| i3).val =
          ((((hi.val &&& 33554431) % 18446744073709551616) <<< 32) % 18446744073709551616 |||
            (lo.val % 18446744073709551616)) := by
        simp_all [UScalar.cast_val_eq, U64.size_eq]
       exact ⟨by simp_all, hval ▸ va_bound_57 lo hi, by scalar_tac, by scalar_tac⟩)
    | (have hval : (i2 ||| i3).val =
          ((((hi.val &&& 255) % 18446744073709551616) <<< 32) % 18446744073709551616 |||
            (lo.val % 18446744073709551616)) := by
        simp_all [UScalar.cast_val_eq, U64.size_eq]
       have h40 := hval ▸ va_bound_40 lo hi
       exact ⟨by simp_all, by omega, fun _ => h40, by scalar_tac⟩)

theorem qmd_va_in_ring_spec (va base bytes : U64) :
    qmd_va_in_ring va base bytes ⦃ ok_in =>
      ok_in = true ↔ base.val ≠ 0 ∧ bytes.val ≠ 0 ∧ base.val ≤ va.val ∧ va.val - base.val < bytes.val ⦄ := by
  unfold qmd_va_in_ring
  step*
  scalar_tac

theorem qmd_rel0_guard_safe (v : U16) (base bytes : U64) (lo hi ctrl : U32) :
    qmd_can_patch_rel0 v base bytes lo hi ctrl ⦃ ok_patch =>
      ok_patch = true →
        (rel0Armed v hi ctrl = false ∨
         (base.val ≠ 0 ∧ bytes.val ≠ 0 ∧
          base.val ≤ decodeRelVaVal v lo hi ∧
          decodeRelVaVal v lo hi - base.val < bytes.val)) ⦄ := by
  unfold qmd_can_patch_rel0
  apply spec_bind (qmd_rel0_armed_spec v hi ctrl)
  intro armed ⟨ha, _⟩
  cases armed
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    intro _
    exact Or.inl ha.symm
  · simp only [↓reduceIte]
    apply spec_bind (qmd_decode_rel_va_spec v lo hi)
    intro va ⟨hva, _, _, _⟩
    apply spec_mono (qmd_va_in_ring_spec va base bytes)
    intro ok_in hring htrue
    obtain ⟨hb, hlen, hle, hlt⟩ := hring.mp htrue
    exact Or.inr ⟨hb, hlen, hva ▸ hle, hva ▸ hlt⟩

theorem qmd_disarm_can_clear_spec (active : Bool) (seq_before seq_now : U32) (err : I32) :
    qmd_disarm_can_clear active seq_before seq_now err ⦃ ok_clear =>
      ok_clear = true ↔ (active = true ∧ err = 0#i32 ∧ seq_before = seq_now) ⦄ := by
  unfold qmd_disarm_can_clear
  cases active
  · simp [spec_ok]
  · by_cases he : err = 0#i32
    · by_cases hs : seq_before = seq_now <;> simp [he, hs, spec_ok]
    · simp [he, spec_ok]


theorem retire_wait_action_spec (active : U32) (elapsed_ns limit_ns : U64) :
    retire_wait_action active elapsed_ns limit_ns ⦃ act =>
      (act = 0#u32 ↔ active = 0#u32) ∧
      (act = 1#u32 ↔ active ≠ 0#u32 ∧ elapsed_ns.val < limit_ns.val) ∧
      (act = 2#u32 ↔ active ≠ 0#u32 ∧ limit_ns.val ≤ elapsed_ns.val) ⦄ := by
  unfold retire_wait_action
  by_cases ha : active = 0#u32
  · simp [ha, spec_ok]
  · by_cases he : elapsed_ns ≥ limit_ns
    · simp only [ha, he, ↓reduceIte, spec_ok]
      have hle : limit_ns.val ≤ elapsed_ns.val := by scalar_tac
      refine ⟨by simp, ?_, by simp [ha, hle]⟩
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega
    · simp only [ha, he, ↓reduceIte, spec_ok]
      have hlt : elapsed_ns.val < limit_ns.val := by scalar_tac
      refine ⟨by simp, by simp [ha, hlt], ?_⟩
      constructor
      · intro h; exact absurd h (by decide)
      · intro h; omega

end HwStampProof
