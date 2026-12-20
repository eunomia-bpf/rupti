import RuptiCore.Extraction

open Aeneas Aeneas.Std RustM WP rupti_core
set_option maxHeartbeats 1000000
namespace ClockProof
open clock

def affine (c : Clock) (t : U64) : Nat :=
  if c.dg = 0#u64 then 0 else if t < c.gpu then 0 else
    (t.val - c.gpu.val) * c.dc.val / c.dg.val + c.cpu.val

@[step] theorem exact_map (c : Clock) (t : U64) :
    c.map t ⦃ v => v.val = affine c t ⦄ := by
  have prod := Nat.mul_le_mul (show t.val - c.gpu.val ≤ 18446744073709551615 by scalar_tac)
    (show c.dc.val ≤ 18446744073709551615 by scalar_tac)
  have div := Nat.div_le_self ((t.val - c.gpu.val) * c.dc.val) c.dg.val
  unfold Clock.map affine
  step*

theorem monotone (c : Clock) (a b : U64) (h : a.val ≤ b.val) :
    (do let x ← c.map a; let y ← c.map b; ok (x,y)) ⦃ r => r.1.val ≤ r.2.val ⦄ := by
  have hm : affine c a ≤ affine c b := by
    unfold affine
    by_cases hd : c.dg = 0#u64
    · simp [hd]
    by_cases ha : a < c.gpu
    · simp [hd, ha]
    have hb : ¬ b < c.gpu := by scalar_tac
    simp only [hd, ha, hb, ite_false]
    exact Nat.add_le_add_right (Nat.div_le_div_right
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h _))) _
  step*

theorem convert_safe (c : Clock) (t : U64) :
    c.convert t ⦃ r => c.last.val ≤ r.2.last.val ⦄ := by
  unfold Clock.convert
  step*

theorem calibrate_safe (c : Clock) (a b d e : U64) :
    c.calibrate a b d e ⦃ r => r.1 = true → 0 < r.2.dg.val ∧ 0 < r.2.dc.val ⦄ := by
  unfold Clock.calibrate
  step*
  scalar_tac

end ClockProof
