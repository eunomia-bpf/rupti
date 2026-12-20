import Std
namespace Rupti
-- Mathematical specifications; these are not extracted Rust proofs.
def affine (cpu delta dc dg : Nat) : Nat := cpu + delta * dc / (dg + 1)
theorem affine_monotone (cpu dc dg a b : Nat) (h : a ≤ b) :
    affine cpu a dc dg ≤ affine cpu b dc dg := by
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right dc h)) cpu
theorem monotonic_clamp (last candidate : Nat) : last ≤ max last candidate := Nat.le_max_left _ _
theorem ring_wrap_bounds (position capacity : Nat) (h : 0 < capacity) : position % capacity < capacity := Nat.mod_lt _ h
inductive EventState | free | recording | pending | retired deriving DecidableEq
def recordEvent : EventState → EventState
 | .recording => .pending
 | s => s
def harvestEvent (ready : Bool) : EventState → EventState
 | .pending => if ready then .free else .pending
 | s => s
theorem no_double_record : recordEvent .pending = .pending := rfl
theorem no_early_recycle : harvestEvent false .pending = .pending := rfl
theorem retired_stays_retired (ready : Bool) : harvestEvent ready .retired = .retired := rfl
theorem allocation_accounting (live bytes : Nat) : live + bytes - bytes = live := by omega
theorem histogram_bounds (leading : Nat) (_h : leading ≤ 64) : 64 - leading ≤ 64 := Nat.sub_le _ _
end Rupti
