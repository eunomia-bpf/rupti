import Rupti.Proofs.Storage
import Rupti.Proofs.PcSampling.Core
import Rupti.Extraction
open Aeneas Aeneas.Std RustM WP rupti CoreModels
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
namespace PcSamplingProof
open pc

theorem pc_bucket_slot_spec (pc1 : U64) (step cap : Usize) :
    pc_bucket_slot pc1 step cap ⦃ idx => idx.val < cap.val ∨ cap.val = 0 ⦄ := by
  unfold pc_bucket_slot
  split
  · refine (spec_ok 0#usize).mpr (Or.inr (by have h := ‹cap = 0#usize›; rw [h]; rfl))
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨h, hh⟩
    rw [show (CoreModels.core.num.Usize.wrapping_add h step) = ok (UScalar.wrapping_add h step) from rfl]
    rw [bind_ok]
    step as ⟨idx, hidx⟩
    refine Or.inl ?_
    rw [hidx]
    have hcap : cap.val ≠ 0 := by
      intro hc; apply ‹¬cap = 0#usize›
      exact UScalar.eq_of_val_eq (by rw [hc]; rfl)
    exact Nat.mod_lt _ (by omega)


theorem repeat_u32 (n : Usize) (x : U32) :
    CoreModels.core.array.repeat n CoreModels.core.U32.Insts.CoreCloneClone x ⦃ a => a = Array.repeat n x ⦄ := by
  apply StorageProof.triple
  apply CoreModels.core.array.repeat_spec
  intro y
  simp [CoreModels.core.U32.Insts.CoreCloneClone.clone, Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.apply]

theorem pc_bucket_record_loop_body_spec
    (buckets : Slice pc.PcBucket) (pc1 : U64) (ridx cap limit : Usize)
    (hcap_len : cap.val = buckets.length)
    (hridx : ridx.val < 12)
    (step : Usize) (hstep : step.val ≤ limit.val) :
    pc.pc_bucket_record_loop.body buckets pc1 ridx cap limit step ⦃
      fun r => match r with
      | ControlFlow.done (code, buckets'') => code = pc.PC_RECORD_STORED ∨ code = pc.PC_RECORD_DROPPED
      | ControlFlow.cont step' => step'.val = step.val + 1 ∧ step'.val ≤ limit.val ⦄ := by
  unfold pc.pc_bucket_record_loop.body
  split
  · apply spec_bind (pc_bucket_slot_spec pc1 step cap) ?_
    intro idx hidx
    split
    · exact (spec_ok (ControlFlow.done (pc.PC_RECORD_DROPPED, buckets))).mpr (Or.inr rfl)
    · have hidxlt : idx.val < cap.val := by
        rcases hidx with hlt | h0
        · exact hlt
        · have h2 : idx.val < cap.val := by
            have h3 : ¬ (cap.val ≤ idx.val) := by
              intro hc; apply ‹¬idx ≥ cap›; exact hc
            omega
          omega
      have hlen : idx.val < buckets.length := by rw [← hcap_len]; exact hidxlt
      step as ⟨pb, hpb⟩ <;> first | exact hlen | skip
      split
      · rw [show (CoreModels.core.num.U32.saturating_add pb.total 1#u32) = ok (UScalar.saturating_add pb.total 1#u32) from rfl]
        rw [bind_ok]
        step as ⟨pb1, hb1⟩
        have hback : hb1 = buckets.set idx := by assumption
        have hlen2 : idx.val < (hb1 { pb1 with total := UScalar.saturating_add pb.total 1#u32 }).length := by
          rw [hback, Slice.set_length]; exact hlen
        step as ⟨pb2, hpb2⟩ <;> first | exact hlen2 | skip
        have hv : (12#usize : Usize).val = 12 := rfl
        have hstalls : ridx.val < pb2.stalls.length := by simp only [Array.length_eq, hv]; exact hridx
        step as ⟨i1, hi1⟩ <;> first | exact hstalls | skip
        rw [show (CoreModels.core.num.U32.saturating_add i1 1#u32) = ok (UScalar.saturating_add i1 1#u32) from rfl]
        rw [bind_ok]
        step as ⟨pb3, hb3⟩ <;> first | exact hlen2 | skip
        step as ⟨a, ha⟩ <;> first | exact hstalls | skip
        trivial
      · split
        · apply spec_bind (repeat_u32 12#usize 0#u32) ?_
          intro a ha
          step as ⟨buckets1, hb1⟩ <;> first | exact hlen | skip
          step as ⟨pb1, index_mut_back⟩ <;> first | exact hlen | skip
          have hv : (12#usize : Usize).val = 12 := rfl
          have hstalls1 : ridx.val < pb1.stalls.length := by simp only [Array.length_eq, hv]; exact hridx
          step as ⟨a1, ha1⟩ <;> first | exact hstalls1 | skip
          trivial
        · step as ⟨step1, hstep1⟩
          rw [hstep1]
          have h2 : step.val < limit.val := ‹step < limit›
          omega
  · exact (spec_ok (ControlFlow.done (pc.PC_RECORD_DROPPED, buckets))).mpr (Or.inr rfl)

theorem pc_bucket_record_loop_spec
    (buckets : Slice pc.PcBucket) (pc1 : U64) (ridx cap limit : Usize)
    (hcap_len : cap.val = buckets.length) (hridx : ridx.val < 12) :
    pc.pc_bucket_record_loop buckets pc1 ridx cap limit 0#usize ⦃
      r => r.1 = pc.PC_RECORD_STORED ∨ r.1 = pc.PC_RECORD_DROPPED ⦄ := by
  unfold pc.pc_bucket_record_loop
  apply loop.spec_decr_nat (fun step => limit.val - step.val) (fun step => step.val ≤ limit.val)
  · intro step hstep
    apply spec_mono (pc_bucket_record_loop_body_spec buckets pc1 ridx cap limit hcap_len hridx step hstep)
    intro r hr
    cases r with
    | done y => exact hr
    | cont step' => exact ⟨hr.2, by omega⟩
  · have hv : (0#usize : Usize).val = 0 := rfl; rw [hv]; omega


theorem pc_bucket_record_spec
    (buckets : Slice pc.PcBucket) (pc1 : U64) (reason : U8) (stall_mask : U32) :
    pc.pc_bucket_record buckets pc1 reason stall_mask ⦃
      r => r.1 = pc.PC_RECORD_FILTERED ∨ r.1 = pc.PC_RECORD_STORED ∨ r.1 = pc.PC_RECORD_DROPPED ⦄ := by
  unfold pc.pc_bucket_record
  step as ⟨i, hi⟩
  step as ⟨bit, hbit⟩
  split
  · exact (spec_ok (pc.PC_RECORD_FILTERED, buckets)).mpr (Or.inl rfl)
  split
  · exact (spec_ok (pc.PC_RECORD_FILTERED, buckets)).mpr (Or.inl rfl)
  · step as ⟨i1, hi1⟩
    split
    · exact (spec_ok (pc.PC_RECORD_FILTERED, buckets)).mpr (Or.inl rfl)
    · unfold CoreModels.core.slice.Slice.is_empty CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
      rw [bind_ok]
      rw [bind_ok]
      split
      · exact (spec_ok (pc.PC_RECORD_FILTERED, buckets)).mpr (Or.inl rfl)
      · step as ⟨i2, hi2⟩
        rw [show (CoreModels.core.num.Usize.wrapping_sub i2 1#usize) = ok (UScalar.wrapping_sub i2 1#usize) from rfl]
        rw [bind_ok]
        split
        · exact (spec_ok (pc.PC_RECORD_FILTERED, buckets)).mpr (Or.inl rfl)
        · split
          · exact (spec_ok (pc.PC_RECORD_FILTERED, buckets)).mpr (Or.inl rfl)
          · split
            · have hrc : (pc.PC_STALL_REASON_COUNT : Usize).val = 12 := by simp [pc.PC_STALL_REASON_COUNT]
              have hridx12 : (UScalar.wrapping_sub i2 1#usize).val < 12 := by
                have hlt : ¬ ((UScalar.wrapping_sub i2 1#usize).val ≥ (pc.PC_STALL_REASON_COUNT : Usize).val) := by
                  intro hc; apply ‹¬UScalar.wrapping_sub i2 1#usize ≥ pc.PC_STALL_REASON_COUNT›; exact hc
                rw [hrc] at hlt; omega
              have hcaplen : buckets.len.val = buckets.length := rfl
              rw [bind_ok]
              apply spec_mono (pc_bucket_record_loop_spec buckets pc1 (UScalar.wrapping_sub i2 1#usize) buckets.len buckets.len hcaplen hridx12) ?_
              intro r hr; rcases hr with h | h; exact Or.inr (Or.inl h) ; exact Or.inr (Or.inr h)
            · have hrc : (pc.PC_STALL_REASON_COUNT : Usize).val = 12 := by simp [pc.PC_STALL_REASON_COUNT]
              have hridx12 : (UScalar.wrapping_sub i2 1#usize).val < 12 := by
                have hlt : ¬ ((UScalar.wrapping_sub i2 1#usize).val ≥ (pc.PC_STALL_REASON_COUNT : Usize).val) := by
                  intro hc; apply ‹¬UScalar.wrapping_sub i2 1#usize ≥ pc.PC_STALL_REASON_COUNT›; exact hc
                rw [hrc] at hlt; omega
              have hcaplen : buckets.len.val = buckets.length := rfl
              rw [bind_ok]
              apply spec_mono (pc_bucket_record_loop_spec buckets pc1 (UScalar.wrapping_sub i2 1#usize) buckets.len pc.PC_PROBE_LIMIT hcaplen hridx12) ?_
              intro r hr; rcases hr with h | h; exact Or.inr (Or.inl h) ; exact Or.inr (Or.inr h)
end PcSamplingProof
