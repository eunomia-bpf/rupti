import RuptiCore.Proofs.Pc
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 2000000
namespace SamplingProof

def monotone (a b : Slice pc.Hot) : Prop :=
  a.val.length = b.val.length ∧ ∀ j (h : j < a.val.length) (k : j < b.val.length),
    a.val[j].samples.val ≤ b.val[j].samples.val

theorem hot (s : Slice pc.Hot) (p k n a i : U64) :
    pc.add s p k n a i ⦃ r => monotone s r ⦄ := by
  unfold monotone pc.add CoreModels.core.slice.Slice.is_empty CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  step*
  split <;> step* <;> (try split) <;> step*
  all_goals simp_all [List.getElem_set]
  all_goals intros; split_ifs <;> simp_all

@[step] theorem chunks (d : Array U8 32#usize) (b : Bool) (o : Array pc.Sample 4#usize)
    (l : U32) (s : pc.Partial) :
    pc.packet_loop d b o l s 0#u32 0#usize ⦃ r => r.2.2.val ≤ 4 ∧
      (s.used.val < (if b then 9 else 8) → r.2.1.used.val < (if b then 9 else 8)) ⦄ := by
  unfold pc.packet_loop
  apply loop.spec_decr_nat (fun r => 28 - r.2.2.1.val)
    (fun r => r.2.2.2.val ≤ 4 ∧
      (s.used.val < (if b then 9 else 8) → r.2.1.used.val < (if b then 9 else 8)))
  · rintro ⟨out,st,j,n⟩ h
    unfold pc.packet_loop.body
    step* <;> split <;> step*
  · simp

theorem packet (d : Array U8 32#usize) (b : Bool) (o : Array pc.Sample 4#usize) (s : Slice pc.Partial)
    (valid : ∀ j (hj : j < s.val.length), s.val[j].used.val < (if b then 9 else 8)) :
    pc.packet d s b o ⦃ r => r.2.1.val.length = s.val.length ∧
      (∀ j (hj : j < r.2.1.val.length), r.2.1.val[j].used.val < (if b then 9 else 8)) ∧
      ∀ h n, r.1 = .Some (h,n) → h.tpc.val < s.val.length ∧ n.val ≤ 4 ∧ h.len.val ≤ 28 ⦄ := by
  unfold pc.packet CoreModels.core.num.U32.from_le_bytes rust_primitives.arithmetic.from_le_bytes_u32
    CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  step*; simp_all [List.getElem_set]; grind

end SamplingProof

namespace SamplingProof
def decoded (s : pc.Sample) : Prop :=
  s.key.val < 64 ∧ s.wave.val < 64 ∧ s.reason.val ≤ 11 ∧ s.pc.val % 16 = 0

theorem aligned (n : Nat) : (n <<< 4 % U64.size) % 16 = 0 := by
  rw [Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (show 16 ∣ U64.size by
    rw [show U64.size = 18446744073709551616 by scalar_tac]; decide)]
  exact Nat.mul_mod_left _ _

@[step] theorem narrow (x : U64) : pc.ampere x ⦃ s => decoded s ⦄ := by
  obtain ⟨s,h,ha⟩ := spec_imp_exists (PcProof.ampere_fields x)
  have hb := PcProof.ampere x
  rw [h,spec_ok] at hb
  rw [h,spec_ok]
  exact ⟨lt_trans hb.1 (by decide),hb.2.1,hb.2.2,ha.1.symm ▸ aligned _⟩

@[step] theorem wide (x : U64) (y : U8) : pc.blackwell x y ⦃ s => decoded s ⦄ := by
  obtain ⟨s,h,ha⟩ := spec_imp_exists (PcProof.blackwell_fields x y)
  have hb := PcProof.blackwell x y
  rw [h,spec_ok] at hb
  rw [h,spec_ok]
  exact ⟨hb.1,hb.2.1,hb.2.2,ha.1.symm ▸ aligned _⟩

theorem byte (s : pc.Partial) (x : U8) (b : Bool) :
    s.feed x b ⦃ r => r.2.used.val < (if b then 9 else 8) ∧ ∀ v, r.1 = .Some v → decoded v ⦄ := by
  unfold pc.Partial.feed
  cases b <;> step* <;> split <;> step* <;> split <;> step* <;> split <;> step*
  all_goals simp_all
end SamplingProof
