import Rupti.Proofs.PcSampling.Core
open Aeneas Aeneas.Std RustM WP rupti CoreModels List
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PcSamplingProof
open pc

def stallBit (x : Nat) : Nat :=
  if 1 ≤ x ∧ x ≤ 12 then 2 ^ (x - 1) else 0

def foldStall (xs : List U32) (a : Nat) : Nat :=
  xs.foldl (fun acc x => acc ||| stallBit x.val) a

theorem stallBit_bound (x : U32) : stallBit x.val < 2 ^ 13 := by
  unfold stallBit; split
  · rename_i h
    have : x.val - 1 ≤ 11 := by omega
    have h := Nat.pow_le_pow_right (by decide : 1 ≤ 2) this
    have e : 2 ^ 11 = 2048 := by decide
    rw [e] at h
    omega
  · decide

theorem foldStall_bound (xs : List U32) (a : Nat) (ha : a < 2 ^ 13) :
    foldStall xs a < 2 ^ 13 := by
  unfold foldStall; induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    simp only [List.foldl_cons]; apply ih
    exact Nat.or_lt_two_pow ha (stallBit_bound x)

theorem foldStall_append (xs ys : List U32) (a : Nat) :
    foldStall (xs ++ ys) a = foldStall ys (foldStall xs a) := by
  unfold foldStall
  exact List.foldl_append

theorem foldStall_single (x : U32) (a : Nat) :
    foldStall [x] a = a ||| stallBit x.val := by
  unfold foldStall; rfl

theorem mem_drop_of_lt (xs : List U32) (i0 j : Nat) (hj : j < xs.length) (hi0 : i0 ≤ j) :
    xs[j] ∈ xs.drop i0 := by
  rw [List.mem_drop_iff_getElem]
  refine ⟨j - i0, by omega, ?_⟩
  have h : i0 + (j - i0) = j := by omega
  simp only [h]

theorem take_prefix_eq (xs : List U32) (i0 i : Nat) (hi0 : i0 ≤ i) (hlt : i < xs.length) :
    (xs.drop i0).take (i - i0) ++ [xs[i]] = (xs.drop i0).take (i - i0 + 1) := by
  rw [List.take_add_one]
  have hlen : i - i0 < (xs.drop i0).length := by rw [List.length_drop]; omega
  have hidx : (xs.drop i0)[i - i0]? = some xs[i] := by
    rw [List.getElem?_eq_getElem hlen]
    rw [List.getElem_drop]
    have h : i0 + (i - i0) = i := by omega
    simp only [h]
  rw [hidx]; simp

theorem build_loop_spec (indices : Slice U32) (mask : U32) (i0 : Usize)
    (hi : i0.val ≤ indices.val.length) (hm : mask.val < 2 ^ 13) :
    pc_build_stall_mask_loop indices mask i0 ⦃ r =>
      (r = core.option.Option.None ↔ ∃ x ∈ indices.val.drop i0.val, ¬ (1 ≤ x.val ∧ x.val ≤ 12)) ∧
      (∀ m, r = core.option.Option.Some m → m.val = foldStall (indices.val.drop i0.val) mask.val ∧
        m.val < 2 ^ 13) ⦄ := by
  unfold pc_build_stall_mask_loop
  apply loop.spec_decr_nat (fun s => indices.val.length - s.2.val)
    (fun s => s.2.val ≤ indices.val.length ∧ s.2.val ≥ i0.val ∧ s.1.val < 2 ^ 13 ∧
      s.1.val = foldStall ((indices.val.drop i0.val).take (s.2.val - i0.val)) mask.val ∧
      ((indices.val.drop i0.val).take (s.2.val - i0.val)).all (fun x => decide (1 ≤ x.val ∧ x.val ≤ 12)) = true)
  · rintro ⟨m, i⟩ ⟨hbound, hge, hmb, hfold, hgood⟩
    dsimp only at hbound hge hmb hfold hgood
    unfold pc_build_stall_mask_loop.body
    have hlen : core.slice.Slice.len indices = ok indices.len := rfl
    simp only [hlen, bind_ok]
    by_cases hlt : i.val < indices.val.length
    · have hlt' : i < indices.len := (UScalar.lt_equiv _ _).mpr (by simpa using hlt)
      simp only [hlt', ite_true]
      step as ⟨i2, hi_lt, hi2⟩
      step as ⟨bit, hb1, hb2, hb3⟩
      by_cases hbz : bit = 0#u32
      · have hbit0 : bit.val = 0 := by rw [hbz]; rfl
        have hxinv : ¬ (1 ≤ i2.val ∧ i2.val ≤ 12) := by
          intro hxx
          have hv := hb1 hxx.1 hxx.2
          rw [hbit0] at hv
          have hpos : 0 < 2 ^ (i2.val - 1) := Nat.pow_pos (by decide)
          omega
        simp only [hbz, ite_true]
        refine (spec_ok (ControlFlow.done core.option.Option.None)).mpr ?_
        constructor
        · constructor
          · intro _
            refine ⟨i2, ?_, ?_⟩
            · rw [mem_drop_iff_getElem]
              refine ⟨i.val - i0.val, by omega, ?_⟩
              have h : i0.val + (i.val - i0.val) = i.val := by omega
              simp only [h]
              exact hi2.symm
            · exact hxinv
          · intro _; rfl
        · intro m2 hm2; cases hm2
      · have hxval : 1 ≤ i2.val ∧ i2.val ≤ 12 := by
          by_contra hc
          have hv := hb2 hc
          apply hbz
          apply UScalar.eq_of_val_eq
          rw [hv]; rfl
        have hbitval : bit.val = 2 ^ (i2.val - 1) := hb1 hxval.1 hxval.2
        simp only [hbz, ite_false]
        step as ⟨mask1, hmask1⟩
        step as ⟨i3, hi3⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · show i3.val ≤ indices.val.length
          rw [hi3]; omega
        · show i3.val ≥ i0.val
          rw [hi3]; omega
        · show mask1.val < 2 ^ 13
          rw [hmask1]
          have hbit' : (m ||| bit).val = m.val ||| bit.val := UScalar.val_or m bit
          rw [hbit', hbitval]
          have hs : stallBit i2.val = 2 ^ (i2.val - 1) := by unfold stallBit; simp [hxval]
          rw [← hs]
          exact Nat.or_lt_two_pow hmb (stallBit_bound i2)
        · show mask1.val = foldStall ((indices.val.drop i0.val).take (i3.val - i0.val)) mask.val
          rw [hi3]
          apply Eq.trans hmask1
          show (m ||| bit).val = _
          rw [UScalar.val_or, hbitval]
          have hs : stallBit i2.val = 2 ^ (i2.val - 1) := by unfold stallBit; simp [hxval]
          rw [← hs]
          have hstep : i.val + 1 - i0.val = (i.val - i0.val) + 1 := by omega
          rw [hstep, ← take_prefix_eq indices.val i0.val i.val hge hlt,
            foldStall_append, foldStall_single]
          rw [← hi2]
          rw [hfold]
        · show ((indices.val.drop i0.val).take (i3.val - i0.val)).all (fun x => decide (1 ≤ x.val ∧ x.val ≤ 12)) = true
          rw [hi3]
          have hstep : i.val + 1 - i0.val = (i.val - i0.val) + 1 := by omega
          rw [hstep, ← take_prefix_eq indices.val i0.val i.val hge hlt, List.all_append]
          simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hgood, ?_⟩
          rw [← hi2]
          exact hxval
        · show indices.val.length - i3.val < indices.val.length - i.val
          rw [hi3]; omega
    · have hge' : i.val = indices.val.length := by omega
      have hlt' : ¬ (i < indices.len) := fun hh => hlt (by
        have h2 : i.val < indices.val.length := (UScalar.lt_equiv _ _).mp hh
        simpa using h2)
      simp only [hlt', ite_false]
      have hdone : pc_build_stall_mask_loop.body indices m i =
          ok (ControlFlow.done (core.option.Option.Some m)) := by
        unfold pc_build_stall_mask_loop.body
        simp only [hlen, bind_ok, hlt', ite_false]
      simp only [hdone, spec_ok]
      constructor
      · constructor
        · intro hnone; cases hnone
        · intro hex
          obtain ⟨x, hxmem, hxbad⟩ := hex
          have hsub : (i.val - i0.val) = indices.val.length - i0.val := by omega
          have ht : ((indices.val.drop i0.val).take (indices.val.length - i0.val)) = indices.val.drop i0.val := by
            rw [List.take_of_length_le]
            simp
          have hall := hgood
          rw [hsub, ht] at hall
          rw [List.all_eq_true] at hall
          exact absurd (of_decide_eq_true (hall x hxmem)) hxbad
      · intro m' hm'
        cases hm'
        have hsub : (i.val - i0.val) = indices.val.length - i0.val := by omega
        have ht : ((indices.val.drop i0.val).take (indices.val.length - i0.val)) = indices.val.drop i0.val := by
          rw [List.take_of_length_le]
          simp
        constructor
        · rw [hfold, hsub, ht]
        · exact hmb
  · dsimp only
    exact ⟨hi, le_refl _, hm, by simp [foldStall], by simp⟩

end PcSamplingProof
