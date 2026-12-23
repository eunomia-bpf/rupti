import RuptiCore.Extraction
import RuptiCore.Proofs.Clock

open Aeneas Aeneas.Std RustM WP rupti_core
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
      e = 0#u32 ∨ e = 2#u32 ∨ e = 3#u32 ∨ e = 6#u32 ⦄ := by
  unfold pushbuf_engine
  step*

theorem map_driver_domain_spec (d : U32) :
    map_driver_domain d ⦃ r => r.val ≤ 4 ∧ (d = 6#u32 → r = 1#u32) ∧ (d = 7#u32 → r = 2#u32) ⦄ := by
  unfold map_driver_domain
  step*

theorem sync_action_bounded (domain cbid : U32) :
    sync_action domain cbid ⦃ a => a.val ≤ 5 ⦄ := by
  unfold sync_action
  step*

theorem graph_stamp_offset_spec (bank slot row_slots : Usize) :
    graph_stamp_offset bank slot row_slots ⦃ r =>
      match r with
      | .None => True
      | .Some off =>
          bank.val < 64 ∧ 0 < row_slots.val ∧ row_slots.val ≤ 4097 ∧
          slot.val < row_slots.val ∧ off.val = bank.val * row_slots.val + slot.val ∧
          off.val < 64 * row_slots.val ⦄ := by
  unfold graph_stamp_offset
  step*
  have hb : bank.val < 64 := by scalar_tac
  have hr : row_slots.val ≤ 4097 := by scalar_tac
  have hs : slot.val < row_slots.val := by scalar_tac
  have h1 : bank.val * row_slots.val + slot.val < (bank.val + 1) * row_slots.val := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (bank.val + 1) * row_slots.val ≤ 64 * row_slots.val :=
    Nat.mul_le_mul_right _ (by omega)
  have hi : i1.val = bank.val * row_slots.val + slot.val := by scalar_tac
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

private lemma mask_eq_zero_of_not_bne {x y : U64} (i : U64)
    (hi : i.bv = x.bv &&& y.bv) (h : ¬(i != 0#u64) = true) : x &&& y = 0#u64 := by
  have hieq : i = 0#u64 := by simpa [bne] using h
  apply UScalar.eq_of_bv_eq
  change x.bv &&& y.bv = (0#u64).bv
  rw [← hi, hieq]

theorem qmd_trampoline_arch_spec (major minor : U32) :
    qmd_trampoline_arch major minor ⦃ a =>
      a.val ≤ 5 ∧
      (major = 12#u32 → a = 1#u32) ∧
      (major = 10#u32 → a = 2#u32) ∧
      (major = 9#u32 → a = 3#u32) ∧
      (major = 8#u32 ∧ minor = 9#u32 → a = 4#u32) ∧
      (major = 8#u32 ∧ minor ≠ 9#u32 → a = 5#u32) ⦄ := by
  unfold qmd_trampoline_arch
  step*

theorem qmd_cb0_va_spec (ver : U16) (w_lo w_hi : U32) :
    qmd_cb0_va ver w_lo w_hi ⦃ r =>
      match r with
      | .None => True
      | .Some va =>
          va ≠ 0#u64 ∧
          (ver = 5#u16 ∨ ver = 260#u16 ∨ ver = 4#u16 ∨ ver = 3#u16) ⦄ := by
  unfold qmd_cb0_va
  step*

theorem qmd_cb0_ts_offset_spec (ver : U16) :
    qmd_cb0_ts_offset ver ⦃ r =>
      match r with
      | .None => ver ≠ 5#u16 ∧ ver ≠ 260#u16 ∧ ver ≠ 4#u16 ∧ ver ≠ 3#u16
      | .Some off =>
          off.val % 8 = 0 ∧
          ((ver = 5#u16 ∨ ver = 260#u16) → off = 0x170#u64) ∧
          (ver = 4#u16 → off = 0x120#u64) ∧
          (ver = 3#u16 → off = 0x1880#u64) ⦄ := by
  unfold qmd_cb0_ts_offset
  step*

theorem qmd_patch_prog_spec (ver : U16) (tramp_va : U64) (orig_hi : U32) :
    qmd_patch_prog ver tramp_va orig_hi ⦃ r =>
      match r with
      | .None => True
      | .Some p =>
          tramp_va ≠ 0#u64 ∧
          (ver = 5#u16 ∨ ver = 260#u16 ∨ ver = 4#u16 ∨ ver = 3#u16) ∧
          (ver = 5#u16 → (tramp_va &&& 0xf#u64) = 0#u64 ∧
            (p.2 &&& 0xffe00000#u32) = (orig_hi &&& 0xffe00000#u32)) ∧
          ((ver = 260#u16 ∨ ver = 4#u16) →
            (p.2 &&& 0xfe000000#u32) = (orig_hi &&& 0xfe000000#u32)) ∧
          (ver = 3#u16 →
            (p.2 &&& 0xfffe0000#u32) = (orig_hi &&& 0xfffe0000#u32)) ⦄ := by
  unfold qmd_patch_prog
  step*
  · exact mask_eq_zero_of_not_bne i i_post1 ‹_›
  · apply UScalar.eq_of_bv_eq
    change hi.bv &&& _ = _
    rw [hi_post1, i2_post1, i5_post1]
    exact bv_mask_preserve orig_hi.bv _ _ _ (by decide)
  · apply UScalar.eq_of_bv_eq
    change hi.bv &&& _ = _
    rw [hi_post1, i_post1, i3_post1]
    exact bv_mask_preserve orig_hi.bv _ _ _ (by decide)
  · apply UScalar.eq_of_bv_eq
    change hi.bv &&& _ = _
    rw [hi_post1, i_post1, i3_post1]
    exact bv_mask_preserve orig_hi.bv _ _ _ (by decide)
  · apply UScalar.eq_of_bv_eq
    change hi.bv &&& _ = _
    rw [hi_post1, i_post1, i3_post1]
    exact bv_mask_preserve orig_hi.bv _ _ _ (by decide)

theorem qmd_patch_rel_spec (ver : U16) (end_va : U64) (orig_hi orig_ctrl : U32) :
    qmd_patch_rel ver end_va orig_hi orig_ctrl ⦃ r =>
      match r with
      | .None => True
      | .Some p =>
          end_va ≠ 0#u64 ∧ (end_va &&& 0xf#u64) = 0#u64 ∧
          (ver = 5#u16 ∨ ver = 260#u16 ∨ ver = 4#u16 ∨ ver = 3#u16) ∧
          ((ver = 5#u16 ∨ ver = 260#u16 ∨ ver = 4#u16) →
            (p.2.1 &&& 0xfe000000#u32) = (orig_hi &&& 0xfe000000#u32) ∧
            (p.2.2 &&& 0x00010000#u32) = 0x00010000#u32) ∧
          (ver = 3#u16 →
            (p.2.1 &&& 0x1f7fff00#u32) = (orig_hi &&& 0x1f7fff00#u32) ∧
            (p.2.1 &&& 0x00800000#u32) = 0x00800000#u32 ∧
            p.2.2 = orig_ctrl) ⦄ := by
  unfold qmd_patch_rel
  step*
  all_goals refine ⟨by assumption, mask_eq_zero_of_not_bne i i_post1 ‹_›, ?_, ?_, ?_⟩
  · exact Or.inl rfl
  · intro _; constructor
    · apply UScalar.eq_of_bv_eq; change hi.bv &&& _ = _; rw [hi_post1, i1_post1, i4_post1]
      exact bv_mask_preserve orig_hi.bv _ _ _ (by decide)
    · apply UScalar.eq_of_bv_eq; change ctrl.bv &&& _ = _; rw [ctrl_post1]
      exact bv_bit_set _ _
  · intro h; cases h
  · exact Or.inr (Or.inl rfl)
  · intro _; constructor
    · apply UScalar.eq_of_bv_eq; change hi.bv &&& _ = _; rw [hi_post1, i1_post1, i4_post1]
      exact bv_mask_preserve orig_hi.bv _ _ _ (by decide)
    · apply UScalar.eq_of_bv_eq; change ctrl.bv &&& _ = _; rw [ctrl_post1]
      exact bv_bit_set _ _
  · intro h; cases h
  · exact Or.inr (Or.inr (Or.inl rfl))
  · intro _; constructor
    · apply UScalar.eq_of_bv_eq; change hi.bv &&& _ = _; rw [hi_post1, i1_post1, i4_post1]
      exact bv_mask_preserve orig_hi.bv _ _ _ (by decide)
    · apply UScalar.eq_of_bv_eq; change ctrl.bv &&& _ = _; rw [ctrl_post1]
      exact bv_bit_set _ _
  · intro h; cases h
  · exact Or.inr (Or.inr (Or.inr rfl))
  · intro h; rcases h with h | h | h <;> cases h
  · refine ⟨?_, ?_, rfl⟩
    · apply UScalar.eq_of_bv_eq; change hi.bv &&& _ = _; rw [hi_post1, i5_post1, i1_post1, i4_post1]
      exact bv_mask_preserve3 orig_hi.bv _ _ _ _ _ (by decide) (by decide) (by decide)
    · apply UScalar.eq_of_bv_eq; change hi.bv &&& _ = _; rw [hi_post1]
      exact bv_bit_set _ _

theorem decode_qmd_pair_spec (bt et : U64) :
    decode_qmd_pair bt et ⦃ r =>
      match r with
      | .None => bt = 0#u64 ∨ et = 0#u64
      | .Some p => bt ≠ 0#u64 ∧ et ≠ 0#u64 ∧ p.1 = bt ∧ p.1.val ≤ p.2.val ∧
          (bt.val ≤ et.val → p.2 = et) ⦄ := by
  unfold decode_qmd_pair
  step*
  · exact ⟨by assumption, by assumption, Nat.le_refl _, fun h => by scalar_tac⟩
  · exact ⟨by assumption, by assumption, by scalar_tac, fun _ => trivial⟩

end HwStampProof
