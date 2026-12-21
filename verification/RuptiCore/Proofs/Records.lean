import RuptiCore.Proofs.Storage
import RuptiCore.Proofs.Activity
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
namespace RecordProof

theorem region (base n : Usize) :
    activity.region base n ⦃ b => b → base.val ≠ 0 ∧ base.val % 8 = 0 ∧ base.val+n.val < Usize.size ⦄ := by
  unfold activity.region
  step*
  simp_all [global_simps,show ∀ x : Nat, x &&& 7 = x % 8 from fun x => Nat.and_two_pow_sub_one_eq_mod x 3]
  scalar_tac

theorem identifier (x : U64) :
    activity.uid x ⦃ r => r.val = (x.val ^^^ x.val >>> 32) % 2^32 ⦄ := by
  unfold activity.uid
  step*

theorem metadata (n w : activity.Work) (id stream : U32) :
    activity.graph_work n w id stream ⦃ r => r.id = id ∧ r.stream = stream ∧ r.graph = w.graph ∧
      r.node = n.node ∧ r.name = n.name ∧ r.grid = n.grid ∧ r.block = n.block ⦄ := by
  simp [activity.graph_work]

theorem mask (k : U64) (d a c g : Bool) :
    activity.site_mask k d a c g ⦃ m => ¬a → ¬c → ¬g → m = k &&& (~~~48#u64) ⦄ := by
  unfold activity.site_mask
  cases a <;> cases c <;> cases g <;> cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> step*

theorem select (w : activity.Work) (m : U64) (id s : U32) (r t : Bool) :
    activity.select w m id r s t ⦃ out => out.2.id = id ∧ (out.1 → out.2.graph.val = 0) ⦄ := by
  unfold activity.select
  step*
  split_ifs <;> step*
  all_goals repeat
    split <;> step*

theorem copy (x : U32) :
    activity.copy_detail x ⦃ r => x = 1#u32 → r.val = 0x1030101 ⦄ := by
  unfold activity.copy_detail
  split <;> simp_all <;> step*
  intro hx; subst x; contradiction

@[step] theorem pair (lo hi : U32) :
    activity.pair lo hi ⦃ x => x.val % 4294967296 = lo.val ∧ (lo.val = 0 → x.val / 4294967296 = hi.val) ⦄ := by
  unfold activity.pair
  step*
  simp_all [global_simps,Nat.shiftLeft_eq]
  constructor
  · rw [show (4294967296 : Nat) = 2^32 from rfl,Nat.or_mod_two_pow]
    simp [Nat.mod_eq_of_lt (show hi.val * 4294967296 < U64.size by scalar_tac), Nat.mod_eq_of_lt (show lo.val < 4294967296 by scalar_tac)]
  · intro h; simp [Nat.mod_eq_of_lt (show hi.val * 4294967296 < U64.size by scalar_tac)]

theorem external (d id : U32) (v : U64) :
    activity.external d v id ⦃ r => r.val[1]? = some v ∧ (r.val[2]'(by simp)).val = id.val ⦄ := by
  unfold activity.external
  step*; simp_all [Array.make,global_simps]

theorem update (r : Array U64 28#usize) (i : Usize) (v : U64) (h : i.val < 28) :
    r.update i v = ok (r.set i v) := by
  have hs : r.update i v ⦃ t => t = r.set i v ⦄ := by
    step*
  obtain ⟨t,e,rfl⟩ := spec_imp_exists hs
  exact e

theorem first (r : Array U64 28#usize) :
    r.index_mut_usize 0#usize = ok (r.val[0]'(by simp),r.set 0#usize) := by
  have hs : r.index_mut_usize 0#usize ⦃ t => t = (r.val[0]'(by simp),r.set 0#usize) ⦄ := by
    unfold Array.index_mut_usize; step*
  obtain ⟨t,e,rfl⟩ := spec_imp_exists hs
  exact e

theorem encode (w : activity.Work) (a b : U64) (rc : I32) :
    activity.encode w a b rc ⦃ r => (r.val[0]'(by simp)).val % 4294967296 = w.kind.val ∧
      (w.kind.val = 3 ∨ w.kind.val = 10 → r.val[2]? = some a ∧
       (r.val[3]'(by simp)).val ≥ a.val ∧ (r.val[11]'(by simp)).val / 4294967296 = w.id.val) ⦄ := by
  unfold activity.encode
  apply spec_bind (StorageProof.words _ _)
  intro z _
  have he : (if b < a then ok a else ok b) ⦃ t => a.val ≤ t.val ⦄ := by split <;> simp; scalar_tac
  apply spec_bind he
  intro t ht
  simp only [first, lift, bind_ok]
  split <;> (try simp (disch := simp) only [update, bind_ok]) <;> step* <;> simp_all [global_simps]
  all_goals try split_ifs <;> step* <;> simp_all [global_simps]
  all_goals simp_all [show (1#32#uscalar : U32).val = 1 by rfl, show (2#32#uscalar : U32).val = 2 by rfl, show (3#32#uscalar : U32).val = 3 by rfl, show (10#32#uscalar : U32).val = 10 by rfl, show (36#32#uscalar : U32).val = 36 by rfl, show (38#32#uscalar : U32).val = 38 by rfl]
end RecordProof
