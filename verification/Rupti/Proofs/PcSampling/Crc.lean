import Rupti.Proofs.PcSampling.PcProofs
open Aeneas Aeneas.Std RustM WP rupti CoreModels PcSamplingProof List
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open pc

@[step] theorem cast_u8_u64_spec (b : U8) :
    lift (UScalar.cast .U64 b) ⦃ r => r.val = b.val ⦄ := by
  exact (spec_ok _).mpr (by
    rw [UScalar.cast_val_eq]
    have e : UScalarTy.U64.numBits = 64 := rfl
    rw [e]
    have hb := b.hBounds
    have e8 : UScalarTy.U8.numBits = 8 := rfl
    rw [e8] at hb
    exact Nat.mod_eq_of_lt (by omega))

@[step] theorem xor_u64_spec (a b : U64) :
    lift (a ^^^ b) ⦃ r => r.val = (a.val ^^^ b.val) ⦄ :=
  (spec_ok _).mpr (UScalar.val_xor a b)

@[step] theorem wrapping_mul_spec (x y : U64) :
    CoreModels.core.num.U64.wrapping_mul x y ⦃ r => r.val = (x.val * y.val) % 2 ^ 64 ⦄ := by
  unfold CoreModels.core.num.U64.wrapping_mul rust_primitives.arithmetic.wrapping_mul_u64
  rw [spec_ok]
  show (x.wrapping_mul y).val = (x.val * y.val) % 2 ^ 64
  rw [U64.wrapping_mul_val_eq]
  congr 1
  rw [UScalar.size_def]
  rfl

theorem crc_body_spec (bytes : Slice U8) (h : U64) (i : Usize) (hlt : i.val < bytes.val.length) :
    pc_cubin_crc_loop.body bytes h i ⦃ r =>
      ∃ h2 i2, r = .cont (h2, i2) ∧ h2.val < 2 ^ 64 ∧ i2.val = i.val + 1 ∧
        h2.val = ((h.val ^^^ bytes.val[i.val].val) * 1099511628211) % 2 ^ 64 ⦄ := by
  unfold pc_cubin_crc_loop.body
  have hlen : core.slice.Slice.len bytes = ok bytes.len := rfl
  have hlt' : i < bytes.len := (UScalar.lt_equiv _ _).mpr (by simpa using hlt)
  simp only [hlen, bind_ok, hlt', ite_true]
  step as ⟨b, hlt2, hb⟩
  step as ⟨b64, hb64⟩
  step as ⟨h1, hh1⟩
  step as ⟨h2, hh2⟩
  step as ⟨i4, hi4⟩
  exact ⟨h2, i4, rfl, by rw [hh2, hh1, hb64]; exact Nat.mod_lt _ (by decide), hi4, by
    rw [hh2, hh1, hb64]
    have hval : b.val = bytes.val[i.val].val := by rw [hb]
    rw [hval]⟩

theorem crc_loop_spec (bytes : Slice U8) (h0 : U64) (i0 : Usize) (hi : i0.val ≤ bytes.val.length) :
    pc_cubin_crc_loop bytes h0 i0 ⦃ r => r.val < 2 ^ 64 ⦄ := by
  unfold pc_cubin_crc_loop
  apply loop.spec_decr_nat (fun s => bytes.val.length - s.2.val)
    (fun s => s.2.val ≤ bytes.val.length ∧ s.1.val < 2 ^ 64)
  · rintro ⟨h, i⟩ ⟨hbound, hlt2⟩
    dsimp only at hbound hlt2
    unfold pc_cubin_crc_loop.body
    have hlen : core.slice.Slice.len bytes = ok bytes.len := rfl
    by_cases hlt : i.val < bytes.val.length
    · have hlt' : i < bytes.len := (UScalar.lt_equiv _ _).mpr (by simpa using hlt)
      simp only [hlen, bind_ok, hlt', ite_true]
      step as ⟨b, hltb, hb⟩
      step as ⟨b64, hb64⟩
      step as ⟨h1, hh1⟩
      step as ⟨h2, hh2⟩
      step as ⟨i4, hi4⟩
      refine ⟨?_, ?_, ?_⟩
      · show i4.val ≤ bytes.val.length
        rw [hi4]; omega
      · show h2.val < 2 ^ 64
        rw [hh2, hh1, hb64]; exact Nat.mod_lt _ (by decide)
      · show bytes.val.length - i4.val < bytes.val.length - i.val
        rw [hi4]; omega
    · have hlt' : ¬ (i < bytes.len) := fun hh => hlt (by
        have := (UScalar.lt_equiv _ _).mp hh; simpa using this)
      simp only [hlen, bind_ok, hlt', ite_false, spec_ok]
      exact hlt2
  · exact ⟨hi, by
      have := h0.hBounds
      have e : UScalarTy.U64.numBits = 64 := rfl
      rw [e] at this
      omega⟩

theorem cubin_crc_spec (bytes : Slice U8) :
    pc_cubin_crc bytes ⦃ r => r.val < 2 ^ 64 ⦄ := by
  unfold pc_cubin_crc
  exact spec_mono (crc_loop_spec bytes 14695981039346656037#u64 0#usize (by simp)) (fun r h => h)
