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

def broadcastSlots (i : U32) : U32 :=
  match i with
  | 0#uscalar => 4#u32
  | 1#uscalar => 511#u32
  | 2#uscalar => 3072#u32
  | 6#uscalar => 4096#u32
  | _ => if 3#u32 ≤ i then (if i ≤ 5#u32 then 512#u32 else 0#u32) else 0#u32

def tpcSlots (group : U32) : U32 :=
  match group with
  | 0#uscalar => 3#u32
  | 1#uscalar => 12#u32
  | 2#uscalar => 16#u32
  | 3#uscalar => 32#u32
  | 4#uscalar => 64#u32
  | 5#uscalar => 384#u32
  | _ => 0#u32

theorem pmm_unit_mux_slot_mask_exact (i : U32) :
    pma.pmm_unit_mux_slot_mask i = ok (broadcastSlots i) := by
  unfold pma.pmm_unit_mux_slot_mask broadcastSlots
  simp only [bind_ok,
    show 1#u32 <<< 10#i32 = ok 1024#u32 from rfl,
    show 1#u32 <<< 11#i32 = ok 2048#u32 from rfl]
  split <;> try rfl
  split_ifs <;> split <;> first | contradiction | rfl

theorem pmm_tpc_mux_slot_mask_exact (group : U32) :
    pma.pmm_tpc_mux_slot_mask group = ok (tpcSlots group) := by
  unfold pma.pmm_tpc_mux_slot_mask tpcSlots
  simp only [bind_ok,
    show 1#u32 <<< 0#i32 = ok 1#u32 from rfl,
    show 1#u32 <<< 1#i32 = ok 2#u32 from rfl,
    show 1#u32 <<< 2#i32 = ok 4#u32 from rfl,
    show 1#u32 <<< 3#i32 = ok 8#u32 from rfl,
    show 1#u32 <<< 7#i32 = ok 128#u32 from rfl,
    show 1#u32 <<< 8#i32 = ok 256#u32 from rfl]
  split <;> try rfl
  split <;> first | contradiction | rfl

-- Counter positions in a FullSnapshot, indexed by the physical stream units.
def armedCounters (u : U32) : U32 :=
  let sm := if u &&& 1#u32 != 0#u32 then 81#u32 else 0#u32
  let sm := if u &&& 2#u32 != 0#u32 then sm ||| 32#u32 else sm
  let sm := if u &&& 4#u32 != 0#u32 then sm ||| 128#u32 else sm
  let sm := if u &&& 8#u32 != 0#u32 then sm ||| 2#u32 else sm
  let stalls : U32 := ⟨(u.bv &&& 496#32) <<< 11⟩
  let c := sm ||| stalls
  let c := if u &&& 512#u32 != 0#u32 then c ||| 1544#u32 else c
  let c := if u &&& 1024#u32 != 0#u32 then
    let total := c ||| 4#u32
    if u &&& 2048#u32 != 0#u32 then total ||| 256#u32 else total
    else c
  if u &&& 4096#u32 != 0#u32 then c ||| 30720#u32 else c

private theorem select_ok (p : Prop) [Decidable p] (a b : U32) :
    (if p then ok a else ok b) = ok (if p then a else b) := by split <;> rfl

theorem pmm_armed_counter_mask_exact (u : U32) :
    pma.pmm_armed_counter_mask u = ok (armedCounters u) := by
  simp only [pma.pmm_armed_counter_mask, lift, bind_ok, select_ok,
    show ∀ x : U32, x <<< 11#i32 = ok (⟨x.bv <<< 11⟩ : U32) from fun _ => rfl,
    show 1#u32 <<< 0#i32 = ok 1#u32 from rfl,
    show 1#u32 <<< 1#i32 = ok 2#u32 from rfl,
    show 1#u32 <<< 2#i32 = ok 4#u32 from rfl,
    show 1#u32 <<< 3#i32 = ok 8#u32 from rfl,
    show 1#u32 <<< 4#i32 = ok 16#u32 from rfl,
    show 1#u32 <<< 5#i32 = ok 32#u32 from rfl,
    show 1#u32 <<< 6#i32 = ok 64#u32 from rfl,
    show 1#u32 <<< 7#i32 = ok 128#u32 from rfl,
    show 1#u32 <<< 8#i32 = ok 256#u32 from rfl,
    show 1#u32 <<< 9#i32 = ok 512#u32 from rfl,
    show 1#u32 <<< 10#i32 = ok 1024#u32 from rfl,
    show 1#u32 <<< 12#i32 = ok 4096#u32 from rfl,
    show 1#u32 <<< 13#i32 = ok 8192#u32 from rfl,
    show 1#u32 <<< 14#i32 = ok 16384#u32 from rfl]
  rfl

theorem all_metrics_exact : cupti_ops.PM_ALL_METRICS = ok 1048575#u32 := by
  have h : cupti_ops.PM_ALL_METRICS ⦃ r => r = 1048575#u32 ⦄ := by
    unfold cupti_ops.PM_ALL_METRICS cupti_ops.PM_COUNTER_SLOTS
    step*
  obtain ⟨_, he, rfl⟩ := spec_imp_exists h
  exact he

theorem pmm_armed_counter_mask_limits :
    pma.pmm_armed_counter_mask 0#u32 = ok 0#u32 ∧
    pma.pmm_armed_counter_mask 8191#u32 = cupti_ops.PM_ALL_METRICS := by
  rw [pmm_armed_counter_mask_exact, pmm_armed_counter_mask_exact, all_metrics_exact]
  constructor <;> rfl

end PmaProof
