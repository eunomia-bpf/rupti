import RuptiCore.Extraction

open Aeneas Aeneas.Std RustM WP rupti_core
set_option maxHeartbeats 1000000
namespace RmProof
open rm_proto CoreModels

theorem valid (c : Correlation) :
    c.valid ⦃ r => r = true ↔ c.clock = 3#u8 ∧ c.count = 2#u8 ⦄ := by
  unfold Correlation.valid
  split <;> simp_all

def allowed (cmd size : Nat) : Prop :=
  (cmd = 0x20800403 ∧ size = 8) ∨ (cmd = 0x20800406 ∧ size = 264)

theorem framing (r : Read) (c o : U32) (p : U64) (n : Usize) :
    r.frame c o p n ⦃ out => ∀ f, out = CoreModels.core.option.Option.Some f →
      f.client = c ∧ f.object = o ∧ f.params = p ∧ f.flags = 0#u32 ∧
      f.size.val = n.val ∧ allowed f.cmd.val n.val ∧
      p.val ≠ 0 ∧ p.val + n.val ≤ 2^64 ⦄ := by
  unfold Read.frame
  cases r <;> step* <;> simp_all [allowed, global_simps, U64.rMax]

theorem regops_mode (m : U32) :
    pma.valid_mode m ⦃ ok => ok = true ↔ m.val = 0 ∨ m.val = 1 ⦄ := by
  unfold pma.valid_mode
  step*

end RmProof

theorem RmProof.pool_budget (total members : U32) :
    rm_proto.credit_share total members ⦃ r =>
      r.val ≤ 40 ∧ r.val * members.val ≤ total.val ∧
      r.val = min 40 (total.val / members.val) ⦄ := by
  unfold rm_proto.credit_share
  have h := Nat.div_mul_le_self total.val members.val
  step* <;> simp_all [global_simps]
  have h40 : 40 ≤ total.val / members.val := by omega
  exact ⟨le_trans (Nat.mul_le_mul_right members.val h40) h, h40⟩
