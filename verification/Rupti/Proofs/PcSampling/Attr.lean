import Rupti.Proofs.PcSampling.Core
open Aeneas Aeneas.Std RustM WP rupti CoreModels
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PcSamplingProof
open pc

/-! ### Attribute get -/

def attrGetRef (attr : U32) : I32 :=
  match attr with
  | 1#uscalar => 0#i32
  | 3#uscalar => 0#i32
  | 4#uscalar => 0#i32
  | 5#uscalar => 0#i32
  | 6#uscalar => 0#i32
  | 9#uscalar => 0#i32
  | 2#uscalar => 7#i32
  | 7#uscalar => 7#i32
  | 8#uscalar => 7#i32
  | _ => 1#i32

theorem attr_get_spec (attr : U32) :
    pc_validate_attr_get attr ⦃ r => r = attrGetRef attr ⦄ := by
  unfold pc_validate_attr_get
  split
  all_goals
    simp only [spec_ok]
    try unfold attrGetRef
    try rfl
    try (split <;> first | rfl | (exfalso; simp_all))
  all_goals
    unfold attrGetRef
    split <;> simp_all

end PcSamplingProof
