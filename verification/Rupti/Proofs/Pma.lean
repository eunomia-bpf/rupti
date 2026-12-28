import Rupti.Extraction

open CoreModels Aeneas Aeneas.Std RustM WP rupti
namespace PmaProof

theorem is_discrete_dram_device_spec (v : core.option.Option pma.Variant)
    (integrated : core.option.Option U32) :
    pma.is_discrete_dram_device v integrated ⦃ b =>
      b = true ↔ match v with
        | .None => integrated = .Some 0#u32
        | .Some .Ga10b | .Some .Gb20b => False
        | .Some _ => integrated ≠ .Some 1#u32 ⦄ := by
  unfold pma.is_discrete_dram_device
  cases v <;> try rename_i v; cases v
  all_goals cases integrated <;> simp [global_simps]
  all_goals split <;>
    simp_all [global_simps, show (0#32#uscalar : U32).val = 0 by rfl,
      show (1#32#uscalar : U32).val = 1 by rfl]
  rfl

end PmaProof
