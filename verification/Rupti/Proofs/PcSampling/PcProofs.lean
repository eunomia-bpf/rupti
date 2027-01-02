import Rupti.Proofs.PcSampling.AttrSet
import Rupti.Proofs.PcSampling.Attr
import Rupti.Proofs.PcSampling.Pure
import Rupti.Proofs.PcSampling.Mask
open Aeneas Aeneas.Std RustM WP rupti CoreModels
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PcSamplingProof
open pc

def disarmRef : pma.Variant → U32
  | .Legacy => 4299740#u32 | .Volta => 4299740#u32 | .Turing => 4299740#u32
  | .Ampere => 4299740#u32 | .Ga10x => 4299740#u32 | .Ga10b => 4299740#u32
  | .Hopper => 4342748#u32 | .Ada => 4299740#u32 | .Gb202 => 4342748#u32
  | .Gb100 => 4342748#u32 | .Gb20b => 4342748#u32

theorem disarm_gr_offset_eq (v : pma.Variant) :
    pc_disarm_gr_offset v = ok (disarmRef v) := by
  cases v <;> rfl

@[step] theorem disarm_spec (v : pma.Variant) :
    pc_disarm_gr_offset v ⦃ r => r = disarmRef v ⦄ := by
  rw [disarm_gr_offset_eq]; exact (spec_ok _).mpr rfl

def blackwellRef : pma.Variant → Bool
  | .Gb202 => true | .Gb100 => true | .Gb20b => true | _ => false

theorem is_blackwell_eq (v : pma.Variant) :
    pc_is_blackwell v = ok (blackwellRef v) := by
  cases v <;> rfl

@[step] theorem is_blackwell_spec (v : pma.Variant) :
    pc_is_blackwell v ⦃ r => r = blackwellRef v ⦄ := by
  rw [is_blackwell_eq]; exact (spec_ok _).mpr rfl

def statusRef (rc : I32) : I32 :=
  if rc.val = 0 then 0#i32
  else if rc.val = -13 then 35#i32
  else if rc.val = -16 then 26#i32
  else if rc.val = -12 then 8#i32
  else if rc.val = -22 then 1#i32
  else if rc.val = -19 ∨ rc.val = -95 then 27#i32
  else 9#i32

theorem status_spec (rc : I32) :
    pc_status_from_errno rc ⦃ r => r = statusRef rc ⦄ := by
  unfold pc_status_from_errno
  step*
  all_goals
    simp only [statusRef, IScalar.eq_equiv]
    try simp_all

/-! ### Lifecycle op -/

def lifecycleRef (op : U32) (enabled start_stop running : Bool) : I32 :=
  match op with
  | 0#uscalar => if enabled then 7#i32 else 0#i32
  | 1#uscalar => if enabled then 0#i32 else 7#i32
  | 3#uscalar => if enabled then 0#i32 else 7#i32
  | 6#uscalar => if enabled then 0#i32 else 7#i32
  | 2#uscalar => if enabled then (if start_stop then if running then 7#i32 else 0#i32 else 0#i32) else 7#i32
  | 4#uscalar => if enabled then (if start_stop then if running then 7#i32 else 0#i32 else 7#i32) else 7#i32
  | 5#uscalar => if enabled then (if start_stop then if running then 0#i32 else 7#i32 else 7#i32) else 7#i32
  | _ => 1#i32

theorem lifecycle_op_spec (op : U32) (enabled start_stop running : Bool) :
    pc_lifecycle_op op enabled start_stop running ⦃ r => r = lifecycleRef op enabled start_stop running ⦄ := by
  unfold pc_lifecycle_op lifecycleRef
  split
  all_goals
    first
    | (cases enabled <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> exact (spec_ok _).mpr rfl)
    | (cases enabled <;> cases start_stop <;> cases running <;>
        simp only [Bool.false_eq_true, ite_false, ite_true] <;> exact (spec_ok _).mpr rfl)
    | (simp only [spec_ok]; rfl)


end PcSamplingProof
