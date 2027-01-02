import Rupti.Extraction
open Aeneas Aeneas.Std RustM WP rupti CoreModels
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PcSamplingProof
open pc

def crcStep (h : Nat) (b : Nat) : Nat := ((h ^^^ b) * 1099511628211) % 2 ^ 64

def crcRef (bytes : List Nat) : Nat :=
  bytes.foldl crcStep 14695981039346656037

theorem crc_body_spec (bytes : Slice U8) (h : U64) (i : Usize) (hlt : i.val < bytes.val.length) :
    pc_cubin_crc_loop.body bytes h i ⦃ r =>
      ∃ h2 i2, r = .cont (h2, i2) ∧ h2.val < 2 ^ 64 ∧ i2.val = i.val + 1 ∧
        h2.val = crcStep h.val (bytes.val[i.val].val) ⦄ := by
  unfold pc_cubin_crc_loop.body
  have hlen : core.slice.Slice.len bytes = ok bytes.len := rfl
  have hlt' : i < bytes.len := (UScalar.lt_equiv _ _).mpr (by simpa using hlt)
  simp only [hlen, bind_ok, hlt', ite_true]
  step as ⟨b, hlt2, hb⟩
  step as ⟨b64, hb64⟩
  step as ⟨h1, hh1⟩
  rw [show (CoreModels.core.num.U64.wrapping_mul h1 1099511628211#u64) = ok (UScalar.wrapping_mul h1 1099511628211#u64) from rfl]
  rw [bind_ok]
  step as ⟨i4, hi4⟩
  refine ⟨UScalar.wrapping_mul h1 1099511628211#u64, i4, rfl, ?_, hi4, ?_⟩
  · rw [UScalar.wrapping_mul_val_eq]
    have hs : UScalar.size UScalarTy.U64 = 2 ^ 64 := by rw [UScalar.size_def]; decide
    rw [hs]; exact Nat.mod_lt _ (by decide)
  · rw [UScalar.wrapping_mul_val_eq, hh1]
    rw [UScalar.val_xor, hb64]
    have hcast : (UScalar.cast UScalarTy.U64 b).val = bytes.val[i.val].val := by
      rw [UScalar.cast_val_eq]
      have e : UScalarTy.U64.numBits = 64 := rfl
      rw [e]
      have hbnd := b.hBounds
      have e8 : UScalarTy.U8.numBits = 8 := rfl
      rw [e8] at hbnd
      rw [Nat.mod_eq_of_lt (by omega)]
      rw [hb]
    rw [hcast]
    have hs : UScalar.size UScalarTy.U64 = 2 ^ 64 := by rw [UScalar.size_def]; decide
    rw [hs]
    rfl

theorem crc_loop_spec (bytes : Slice U8) (h0 : U64) (i0 : Usize) (hi : i0.val ≤ bytes.val.length) :
    pc_cubin_crc_loop bytes h0 i0 ⦃ r =>
      r.val = List.foldl crcStep h0.val ((bytes.val.map UScalar.val).drop i0.val) ⦄ := by
  unfold pc_cubin_crc_loop
  apply loop.spec_decr_nat (fun s => bytes.val.length - s.2.val)
    (fun s => s.2.val ≤ bytes.val.length ∧
      List.foldl crcStep s.1.val ((bytes.val.map UScalar.val).drop s.2.val) =
        List.foldl crcStep h0.val ((bytes.val.map UScalar.val).drop i0.val))
  · rintro ⟨h, i⟩ ⟨hbound, hfold⟩
    dsimp only at hbound hfold
    unfold pc_cubin_crc_loop.body
    have hlen : core.slice.Slice.len bytes = ok bytes.len := rfl
    by_cases hlt : i.val < bytes.val.length
    · have hlt' : i < bytes.len := (UScalar.lt_equiv _ _).mpr (by simpa using hlt)
      simp only [hlen, bind_ok, hlt', ite_true]
      step as ⟨b, hltb, hb⟩
      step as ⟨b64, hb64⟩
      step as ⟨h1, hh1⟩
      rw [show (CoreModels.core.num.U64.wrapping_mul h1 1099511628211#u64) = ok (UScalar.wrapping_mul h1 1099511628211#u64) from rfl]
      rw [bind_ok]
      step as ⟨i4, hi4⟩
      refine ⟨?_, ?_, ?_⟩
      · show i4.val ≤ bytes.val.length
        rw [hi4]; omega
      · have hdrop : ((bytes.val.map UScalar.val).drop i.val) =
            bytes.val[i.val].val :: ((bytes.val.map UScalar.val).drop (i.val + 1)) := by
          rw [List.drop_eq_getElem_cons (l := bytes.val.map UScalar.val) (i := i.val)
            (by simpa using hlt), List.getElem_map]
        show List.foldl crcStep (UScalar.wrapping_mul h1 1099511628211#u64).val
            ((bytes.val.map UScalar.val).drop i4.val) =
          List.foldl crcStep h0.val ((bytes.val.map UScalar.val).drop i0.val)
        rw [hi4, ← hfold, hdrop, List.foldl_cons]
        have heq : (UScalar.wrapping_mul h1 1099511628211#u64).val =
            crcStep h.val bytes.val[i.val].val := by
          unfold crcStep
          rw [UScalar.wrapping_mul_val_eq, hh1]
          rw [UScalar.val_xor, hb64]
          have hcast : (UScalar.cast UScalarTy.U64 b).val = bytes.val[i.val].val := by
            rw [UScalar.cast_val_eq]
            have e : UScalarTy.U64.numBits = 64 := rfl
            rw [e]
            have hbnd := b.hBounds
            have e8 : UScalarTy.U8.numBits = 8 := rfl
            rw [e8] at hbnd
            rw [Nat.mod_eq_of_lt (by omega)]
            rw [hb]
          rw [hcast]
          have hs : UScalar.size UScalarTy.U64 = 2 ^ 64 := by rw [UScalar.size_def]; decide
          rw [hs]
          rfl
        rw [heq]

      · show bytes.val.length - i4.val < bytes.val.length - i.val
        rw [hi4]; omega
    · have hlt' : ¬ (i < bytes.len) := fun hh => hlt (by
        have := (UScalar.lt_equiv _ _).mp hh; simpa using this)
      simp only [hlen, bind_ok, hlt', ite_false, spec_ok]
      have hdrop : ((bytes.val.map UScalar.val).drop i.val) = [] :=
        List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hlt)
      rw [hdrop] at hfold
      simpa using hfold
  · exact ⟨hi, rfl⟩

theorem cubin_crc_spec (bytes : Slice U8) :
    pc_cubin_crc bytes ⦃ r => r.val = crcRef (bytes.val.map UScalar.val) ⦄ := by
  unfold pc_cubin_crc
  apply spec_mono (crc_loop_spec bytes 14695981039346656037#u64 0#usize (by simp)) ?_
  intro r hr
  unfold crcRef
  simpa using hr

end PcSamplingProof
