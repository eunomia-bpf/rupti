import Rupti.Proofs.Storage
import Rupti.Extraction
import Rupti.Proofs.Blackwell
import Rupti.Proofs.Completeness

open Aeneas Aeneas.Std RustM WP rupti

namespace PmStreamProof
open pma

theorem max_warps_per_sm_spec (v : Variant) :
    max_warps_per_sm v ⦃ w =>
      w.val = match v with
        | .Legacy => 0
        | .Turing => 32
        | .Ga10x | .Ga10b | .Ada | .Gb202 | .Gb20b => 48
        | .Volta | .Ampere | .Hopper | .Gb100 => 64 ⦄ := by
  cases v <;> simp [max_warps_per_sm, global_simps]

private lemma u32_max_val : (CoreModels.core.num.U32.MAX).val = 4294967295 := by
  simp [CoreModels.core.num.U32.MAX, U32.rMax]

theorem peak_warps_spec (v : Variant) (sm_count : U32) :
    peak_warps v sm_count ⦃ p =>
      (v = .Legacy ∨ sm_count = 0#u32 → p = 0#u32) ∧
      (v ≠ .Legacy ∧ sm_count ≠ 0#u32 → 0 < p.val) ⦄ := by
  unfold peak_warps
  cases v <;> simp only [max_warps_per_sm, bind_ok] <;> step*
  all_goals
    have hi3 : i3.val = 4294967295 := by
      rw [i3_post, U32.cast_U64_val_eq, u32_max_val]
    constructor
    · intro h
      rcases h with h | h
      · cases h
      · subst h; scalar_tac
    · intro _ hnz
      first
      | (rw [u32_max_val]; omega)
      | (have hpow : 2 ^ UScalarTy.U32.numBits = 4294967296 := by decide
         have hlt : total.val < 2 ^ UScalarTy.U32.numBits := by scalar_tac
         have hpos : 0 < total.val := by scalar_tac
         rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt]
         exact hpos)

private lemma pmm_domains_bounds (v : Variant) :
    pmm_domains v ⦃ r =>
      (v = .Legacy ↔ r = .None) ∧
      ∀ a, r = .Some a →
        (a.val[0]'(by simp [a.property])).val % 4 = 0 ∧ (a.val[0]'(by simp [a.property])).val + 0x130 ≤ 0x2000000 ∧
        (a.val[1]'(by simp [a.property])).val % 4 = 0 ∧ (a.val[1]'(by simp [a.property])).val + 0x130 ≤ 0x2000000 ∧
        (a.val[2]'(by simp [a.property])).val % 4 = 0 ∧ (a.val[2]'(by simp [a.property])).val + 0x130 ≤ 0x2000000 ∧
        (a.val[3]'(by simp [a.property])).val % 4 = 0 ∧ (a.val[3]'(by simp [a.property])).val + 0x130 ≤ 0x2000000 ∧
        ¬ ((a.val[0]'(by simp [a.property])) ||| (a.val[1]'(by simp [a.property])) |||
           (a.val[2]'(by simp [a.property])) ||| (a.val[3]'(by simp [a.property]))) > 536870911#u32 ⦄ := by
  cases v <;> simp [pmm_domains, global_simps]

theorem pmm_extra_registers_spec (v : Variant) :
    pmm_extra_registers v ⦃ r =>
      (v = .Legacy ↔ r = .None) ∧
      ∀ a, r = .Some a → ∀ x ∈ a.val, x.val % 4 = 0 ∧ x.val + 4 ≤ 0x2000000 ⦄ := by
  unfold pmm_extra_registers
  apply spec_bind (pmm_domains_bounds v)
  intro doms ⟨hleg, hdoms⟩
  cases doms with
  | none =>
    simp [CoreModels.core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
      CoreModels.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
      global_simps, hleg]
  | some d =>
    obtain ⟨h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b, hbound⟩ := hdoms d rfl
    simp only [CoreModels.core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, bind_ok]
    unfold pmm_extra_registers_at
    step; step; step; step
    have hsm0b : sm0.val + 0x130 ≤ 0x2000000 := by rw [sm0_post1]; exact h0b
    have hsm1b : sm1.val + 0x130 ≤ 0x2000000 := by rw [sm1_post1]; exact h1b
    have hfbpb : fbp.val + 0x130 ≤ 0x2000000 := by rw [fbp_post1]; exact h2b
    have hsysb : sys.val + 0x130 ≤ 0x2000000 := by rw [sys_post1]; exact h3b
    have hsm0a : sm0.val % 4 = 0 := by rw [sm0_post1]; exact h0a
    have hsm1a : sm1.val % 4 = 0 := by rw [sm1_post1]; exact h1a
    have hfbpa : fbp.val % 4 = 0 := by rw [fbp_post1]; exact h2a
    have hsysa : sys.val % 4 = 0 := by rw [sys_post1]; exact h3a
    rw [← sm0_post1, ← sm1_post1, ← fbp_post1, ← sys_post1] at hbound
    simp only [lift, bind_ok, hbound, ↓reduceIte]
    step*
    refine ⟨by simp [hleg], ?_⟩
    intro a ha x hx
    cases ha
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals omega

theorem pm_periodic_ticks_spec (v : Variant) (interval_ns : U64) :
    pm_periodic_ticks v interval_ns ⦃ r =>
      ∀ t, r = .Some t →
        50000 ≤ interval_ns.val ∧ interval_ns.val ≤ 100000000 ∧
        t.val = interval_ns.val * 108 / 1000 ∧
        5400 ≤ t.val ∧ t.val ≤ 10800000 ∧ t.val < 2^32 ∧
        (v = .Hopper ∨ v = .Ada ∨ v = .Gb100 ∨ v = .Gb202 ∨ v = .Gb20b) ⦄ := by
  unfold pm_periodic_ticks pm_interval_valid
  by_cases hlo : interval_ns ≥ 50000#u64
  · by_cases hhi : interval_ns ≤ 100000000#u64
    · cases v <;> simp only [hlo, hhi, decide_true, ↓reduceIte, bind_ok]
      · simp [global_simps]
      · simp [global_simps]
      · simp [global_simps]
      · simp [global_simps]
      · simp [global_simps]
      · simp [global_simps]
      · step*; intro t ht; cases ht
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp⟩
      · step*; intro t ht; cases ht
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp⟩
      · step*; intro t ht; cases ht
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp⟩
      · step*; intro t ht; cases ht
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp⟩
      · step*; intro t ht; cases ht
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp⟩
    · cases v <;> simp [hlo, hhi, global_simps]
  · cases v <;> simp [hlo, global_simps]

/-- Every write emitted by `pm_periodic_setup_write` is aligned, in-bounds,
    properly masked, and strictly restricted to PMASYS register blocks
    (`0x24a620..=0x24a72c` on Ada, `0x24aa20..=0x24ab5c` on Hopper or `0x2b0a10..=0x2b117c` on Blackwell),
    covering the setup offsets only. -/
private def setupOk (i off val mask : U32) : Prop :=
  i.val < 27 ∧ off.val % 4 = 0 ∧ off.val + 4 ≤ 0x2000000 ∧
  ((0x24a620 ≤ off.val ∧ off.val ≤ 0x24a72c) ∨ (0x24aa20 ≤ off.val ∧ off.val ≤ 0x24ab5c) ∨ (0x2b0a10 ≤ off.val ∧ off.val ≤ 0x2b117c)) ∧
  mask ≠ 0#u32 ∧
  (mask = CoreModels.core.num.U32.MAX ∨
   (val = 0#u32 ∧ mask = 1#u32) ∨
   (val = 1#u32 ∧ mask = 1#u32) ∨
   (val = 0x00100000#u32 ∧ mask = 0x00100000#u32) ∨
   (val = 0x00001700#u32 ∧ mask = 0x00003f00#u32))

private lemma setupOk_max (i off val : U32)
    (hi : i.val < 27) (ha : off.val % 4 = 0) (hb : off.val + 4 ≤ 0x2000000)
    (hpma : (0x24a620 ≤ off.val ∧ off.val ≤ 0x24a72c) ∨ (0x24aa20 ≤ off.val ∧ off.val ≤ 0x24ab5c) ∨ (0x2b0a10 ≤ off.val ∧ off.val ≤ 0x2b117c)) :
    setupOk i off val CoreModels.core.num.U32.MAX :=
  ⟨hi, ha, hb, hpma, by decide, Or.inl rfl⟩

private lemma setup_ada_arm (t : U64) (i : U32) :
    (match i with
      | 0#uscalar => ok (CoreModels.core.option.Option.Some (2401940#u32, 0#u32, 1#u32))
      | 1#uscalar => ok (CoreModels.core.option.Option.Some (2401824#u32, 0#u32, 1#u32))
      | 2#uscalar => ok (CoreModels.core.option.Option.Some (2401852#u32, 5888#u32, 16128#u32))
      | 21#uscalar => do
        let i1 ← lift (UScalar.cast .U32 t)
        ok (CoreModels.core.option.Option.Some (2401944#u32, i1, CoreModels.core.num.U32.MAX))
      | 22#uscalar => ok (CoreModels.core.option.Option.Some (2401948#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 23#uscalar => ok (CoreModels.core.option.Option.Some (2402092#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 24#uscalar => ok (CoreModels.core.option.Option.Some (2401940#u32, 70#u32, CoreModels.core.num.U32.MAX))
      | 25#uscalar => ok (CoreModels.core.option.Option.Some (2401824#u32, 33554439#u32, CoreModels.core.num.U32.MAX))
      | 26#uscalar => ok (CoreModels.core.option.Option.Some (2401940#u32, 1#u32, 1#u32))
      | _ =>
        if 3#u32 <= i then
          if i <= 14#u32 then do
            let i1 ← i - 3#u32; let i2 ← i1 * 4#u32; let i3 ← 2401884#u32 + i2
            ok (CoreModels.core.option.Option.Some (i3, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
          else
            if 15#u32 <= i then
              if i <= 20#u32 then do
                let i1 ← i - 15#u32; let i2 ← i1 * 4#u32; let i3 ← 2401976#u32 + i2
                ok (CoreModels.core.option.Option.Some (i3, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
              else ok CoreModels.core.option.Option.None
            else ok CoreModels.core.option.Option.None
        else
          if 15#u32 <= i then
            if i <= 20#u32 then do
              let i1 ← i - 15#u32; let i2 ← i1 * 4#u32; let i3 ← 2401976#u32 + i2
              ok (CoreModels.core.option.Option.Some (i3, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
            else ok CoreModels.core.option.Option.None
          else ok CoreModels.core.option.Option.None)
    ⦃ r => ∀ off val mask, r = .Some (off, val, mask) → setupOk i off val mask ⦄ := by
  split
  · simp [global_simps, setupOk]; decide
  · simp [global_simps, setupOk]; decide
  · simp [global_simps, setupOk]; decide
  · step*; intro off val mask h; cases h; apply setupOk_max <;> decide
  · simp [global_simps, setupOk]; decide
  · simp [global_simps, setupOk]; decide
  · simp [global_simps, setupOk]; decide
  · simp [global_simps, setupOk]; decide
  · simp [global_simps, setupOk]; decide
  · have h3 : (3#u32).val = 3 := rfl
    have h14 : (14#u32).val = 14 := rfl
    have h15 : (15#u32).val = 15 := rfl
    have h20 : (20#u32).val = 20 := rfl
    split_ifs with c1 c2 c3 c4 c5 c6
    · have : 3 ≤ i.val := c1; have : i.val ≤ 14 := c2
      step*; intro off val mask h; cases h; apply setupOk_max <;> omega
    · have : 15 ≤ i.val := c3; have : i.val ≤ 20 := c4
      step*; intro off val mask h; cases h; apply setupOk_max <;> omega
    · simp [global_simps]
    · simp [global_simps]
    · have : 15 ≤ i.val := c5; have : ¬(3 ≤ i.val) := c1; omega
    · simp [global_simps]
    · simp [global_simps]

private lemma setup_blackwell_arm (t : U64) (i : U32) :
    (match i with
      | 0#uscalar => ok (CoreModels.core.option.Option.Some (2822428#u32, 0#u32, 1#u32))
      | 1#uscalar => ok (CoreModels.core.option.Option.Some (2820644#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 2#uscalar => ok (CoreModels.core.option.Option.Some (2820624#u32, 2147483650#u32, CoreModels.core.num.U32.MAX))
      | 3#uscalar => ok (CoreModels.core.option.Option.Some (2822428#u32, 1048576#u32, 1048576#u32))
      | 4#uscalar => ok (CoreModels.core.option.Option.Some (2822488#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 5#uscalar => ok (CoreModels.core.option.Option.Some (2822492#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 6#uscalar => ok (CoreModels.core.option.Option.Some (2822512#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 7#uscalar => ok (CoreModels.core.option.Option.Some (2822440#u32, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
      | 8#uscalar => ok (CoreModels.core.option.Option.Some (2822444#u32, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
      | 9#uscalar => ok (CoreModels.core.option.Option.Some (2822448#u32, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
      | 10#uscalar => ok (CoreModels.core.option.Option.Some (2822452#u32, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
      | 11#uscalar => ok (CoreModels.core.option.Option.Some (2822464#u32, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
      | 12#uscalar => ok (CoreModels.core.option.Option.Some (2822468#u32, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
      | 13#uscalar => ok (CoreModels.core.option.Option.Some (2822516#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 14#uscalar => ok (CoreModels.core.option.Option.Some (2822520#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 15#uscalar => ok (CoreModels.core.option.Option.Some (2822524#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 16#uscalar => do
        let i1 ← lift (UScalar.cast .U32 t)
        ok (CoreModels.core.option.Option.Some (2822432#u32, i1, CoreModels.core.num.U32.MAX))
      | 17#uscalar => do
        let i1 ← t >>> 32#i32
        let i2 ← lift (UScalar.cast .U32 i1)
        ok (CoreModels.core.option.Option.Some (2822436#u32, i2, CoreModels.core.num.U32.MAX))
      | 18#uscalar => ok (CoreModels.core.option.Option.Some (2822428#u32, 1048838#u32, CoreModels.core.num.U32.MAX))
      | 19#uscalar => ok (CoreModels.core.option.Option.Some (2820644#u32, 67108864#u32, CoreModels.core.num.U32.MAX))
      | 20#uscalar => ok (CoreModels.core.option.Option.Some (2820624#u32, 2147483650#u32, CoreModels.core.num.U32.MAX))
      | 21#uscalar => ok (CoreModels.core.option.Option.Some (2820644#u32, 1#u32, 1#u32))
      | 22#uscalar => ok (CoreModels.core.option.Option.Some (2822428#u32, 1#u32, 1#u32))
      | _ => ok CoreModels.core.option.Option.None)
    ⦃ r => ∀ off val mask, r = .Some (off, val, mask) → setupOk i off val mask ⦄ := by
  split
  all_goals
    first
    | (simp [global_simps]; done)
    | (simp [global_simps, setupOk]; decide)
    | (step*; intro off val mask h; cases h; apply setupOk_max <;> decide)

private lemma setup_hopper_arm (t : U64) (i : U32) :
    (match i with
      | 0#uscalar => ok (CoreModels.core.option.Option.Some (2403068#u32, 0#u32, 1#u32))
      | 1#uscalar => ok (CoreModels.core.option.Option.Some (2402884#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 2#uscalar => ok (CoreModels.core.option.Option.Some (2402848#u32, 2147483650#u32, CoreModels.core.num.U32.MAX))
      | 3#uscalar => ok (CoreModels.core.option.Option.Some (2403068#u32, 1048576#u32, 1048576#u32))
      | 4#uscalar => ok (CoreModels.core.option.Option.Some (2403128#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 5#uscalar => ok (CoreModels.core.option.Option.Some (2403132#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 6#uscalar => ok (CoreModels.core.option.Option.Some (2403152#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 7#uscalar => ok (CoreModels.core.option.Option.Some (2403080#u32, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
      | 8#uscalar => ok (CoreModels.core.option.Option.Some (2403084#u32, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
      | 9#uscalar => ok (CoreModels.core.option.Option.Some (2403088#u32, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
      | 10#uscalar => ok (CoreModels.core.option.Option.Some (2403092#u32, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
      | 11#uscalar => ok (CoreModels.core.option.Option.Some (2403104#u32, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
      | 12#uscalar => ok (CoreModels.core.option.Option.Some (2403108#u32, CoreModels.core.num.U32.MAX, CoreModels.core.num.U32.MAX))
      | 13#uscalar => ok (CoreModels.core.option.Option.Some (2403156#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 14#uscalar => ok (CoreModels.core.option.Option.Some (2403160#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 15#uscalar => ok (CoreModels.core.option.Option.Some (2403164#u32, 0#u32, CoreModels.core.num.U32.MAX))
      | 16#uscalar => do
        let i1 ← lift (UScalar.cast .U32 t)
        ok (CoreModels.core.option.Option.Some (2403072#u32, i1, CoreModels.core.num.U32.MAX))
      | 17#uscalar => do
        let i1 ← t >>> 32#i32
        let i2 ← lift (UScalar.cast .U32 i1)
        ok (CoreModels.core.option.Option.Some (2403076#u32, i2, CoreModels.core.num.U32.MAX))
      | 18#uscalar => ok (CoreModels.core.option.Option.Some (2403068#u32, 1048838#u32, CoreModels.core.num.U32.MAX))
      | 19#uscalar => ok (CoreModels.core.option.Option.Some (2402884#u32, 67108864#u32, CoreModels.core.num.U32.MAX))
      | 20#uscalar => ok (CoreModels.core.option.Option.Some (2402848#u32, 2147483650#u32, CoreModels.core.num.U32.MAX))
      | 21#uscalar => ok (CoreModels.core.option.Option.Some (2402884#u32, 1#u32, 1#u32))
      | 22#uscalar => ok (CoreModels.core.option.Option.Some (2403068#u32, 1#u32, 1#u32))
      | _ => ok CoreModels.core.option.Option.None)
    ⦃ r => ∀ off val mask, r = .Some (off, val, mask) → setupOk i off val mask ⦄ := by
  split
  all_goals
    first
    | (simp [global_simps]; done)
    | (simp [global_simps, setupOk]; decide)
    | (step*; intro off val mask h; cases h; apply setupOk_max <;> decide)

theorem pm_periodic_setup_write_spec (v : Variant) (interval_ns : U64) (i : U32) :
    pm_periodic_setup_write v interval_ns i ⦃ r =>
      ∀ off val mask, r = .Some (off, val, mask) → setupOk i off val mask ⦄ := by
  unfold pm_periodic_setup_write
  apply spec_bind (pm_periodic_ticks_spec v interval_ns)
  intro ticks _
  cases ticks with
  | none =>
    simp [CoreModels.core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
      CoreModels.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
      global_simps]
  | some t =>
    simp only [CoreModels.core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, bind_ok]
    cases v <;> dsimp only
    · simp [global_simps]
    · simp [global_simps]
    · simp [global_simps]
    · simp [global_simps]
    · simp [global_simps]
    · simp [global_simps]
    · exact setup_hopper_arm t i
    · exact setup_ada_arm t i
    · exact setup_blackwell_arm t i
    · exact setup_blackwell_arm t i
    · exact setup_blackwell_arm t i

theorem pm_periodic_start_index_spec (v : Variant) :
    pm_periodic_start_index v ⦃ r =>
      (r = .None ↔ v = .Legacy ∨ v = .Volta ∨ v = .Turing ∨ v = .Ampere ∨ v = .Ga10x ∨ v = .Ga10b) ∧
      ∀ idx, r = .Some idx →
        ((v = .Hopper ∨ v = .Gb100 ∨ v = .Gb202 ∨ v = .Gb20b) ∧ idx = 21#u32) ∨
        (v = .Ada ∧ idx = 26#u32) ⦄ := by
  cases v <;> simp [pm_periodic_start_index, global_simps]

theorem pm_periodic_stop_write_spec (v : Variant) (i : U32) :
    pm_periodic_stop_write v i ⦃ r =>
      ∀ off val mask, r = .Some (off, val, mask) →
        i.val < 2 ∧ off.val % 4 = 0 ∧ off.val + 4 ≤ 0x2000000 ∧
        val = 0#u32 ∧ mask = 1#u32 ∧
        (v = .Hopper ∨ v = .Ada ∨ v = .Gb100 ∨ v = .Gb202 ∨ v = .Gb20b) ⦄ := by
  unfold pm_periodic_stop_write
  cases v <;> dsimp only
  · simp [global_simps]
  · simp [global_simps]
  · simp [global_simps]
  · simp [global_simps]
  · simp [global_simps]
  · simp [global_simps]
  · split <;> simp [global_simps] <;> decide
  · split <;> simp [global_simps] <;> decide
  · split <;> simp [global_simps] <;> decide
  · split <;> simp [global_simps] <;> decide
  · split <;> simp [global_simps] <;> decide

def chipBounds (_v : Variant) (_off : U32) : ChipProfile := counter_ops.BOUNDS

theorem profile_for_exact (v : Variant) (off : U32) :
    counter_ops.profile_for v off = ok (chipBounds v off) := by rfl

theorem write_window (v : Variant) (off : U32) :
    ((chipBounds v off).first.val ≤ off.val ∧ off.val + 4 ≤ (chipBounds v off).write_end.val) ↔
    off.val + 4 ≤ 0x2000000 := by
  simp [chipBounds, counter_ops.BOUNDS,global_simps]

private abbrev muxOk (v : Variant) (i off val mask : U32) :=
  (off.val ≠ 0x424304 ∧ (v = .Ada → off.val ≠ 0x419b04)) ∧
  i.val < 10 ∧ off.val % 4 = 0 ∧
  (off.val + 4 ≤ 0x2000000) ∧
  mask ≠ 0#u32 ∧ (val.bv &&& ~~~mask.bv) = 0#32

theorem pmm_unit_mux_write_spec (v : Variant) (i : U32) :
    pmm_unit_mux_write v i ⦃ r =>
      ∀ off val mask, r = .Some (off, val, mask) → muxOk v i off val mask ⦄ := by
  cases v <;> simp only [pmm_unit_mux_write]
  all_goals first | (solve | simp [global_simps]) | (split <;> simp [muxOk,global_simps] <;> decide)

private def smMask : Variant → U32
  | .Gb100 | .Hopper => 0x80ffffff#u32
  | _ => 0x00ffffff#u32

private lemma tpc_values (v : Variant) (slot : U32) :
    (match slot with
     | 0#uscalar => do let a ← sm_mux v (0#32#uscalar : U32); let b ← sm_mux v (1#32#uscalar : U32); ok (a ||| b)
     | 1#uscalar => do let a ← sm_mux v (2#32#uscalar : U32); let b ← sm_mux v (3#32#uscalar : U32); ok (a ||| b)
     | 2#uscalar => sm_mux v (5#32#uscalar : U32)
     | 3#uscalar => sm_mux v (6#32#uscalar : U32)
     | 4#uscalar => sm_mux v (7#32#uscalar : U32)
     | 5#uscalar => sm_mux v (8#32#uscalar : U32)
     | 6#uscalar => do let a ← sm_mux v (0#32#uscalar : U32); let b ← sm_mux v (3#32#uscalar : U32); ok (a ||| b)
     | _ => do let a ← sm_mux v (2#32#uscalar : U32); let b ← sm_mux v (1#32#uscalar : U32); ok (a ||| b))
    ⦃ x => (x &&& ~~~(smMask v)) = 0#u32 ∧
      (v = .Hopper ∨ v = .Gb100 → x &&& 0x80000000#u32 = 0x80000000#u32) ⦄ := by
  split <;> cases v <;> simp [sm_mux, global_simps] <;> decide

theorem pmm_tpc_mux_write_spec (v : Variant) (gpc local_tpc slot : U32) :
    pmm_tpc_mux_write v gpc local_tpc slot ⦃ r =>
      ∀ off val mask, r = .Some (off, val, mask) →
        gpc.val < 63 ∧ local_tpc.val < 16 ∧ slot.val < 8 ∧
        off.val % 4 = 0 ∧ off.val + 4 ≤ 0x2000000 ∧
        mask = smMask v ∧ (val.bv &&& ~~~mask.bv) = 0#32 ∧
        ((v = .Gb100 ∨ v = .Hopper) → val &&& 0x80000000#u32 = 0x80000000#u32) ∧
        (v = .Ada → off.val = 0x504304 + gpc.val * 0x8000 + local_tpc.val * 0x800) ∧
        ((v = .Hopper ∨ v = .Gb100 ∨ v = .Gb202 ∨ v = .Gb20b) →
          off.val = 0x505304 + gpc.val * 0x10000 + local_tpc.val * 0x1000 ∧
          off.val ≠ 0x504304 + gpc.val * 0x10000) ⦄ := by
  unfold pmm_tpc_mux_write
  by_cases hg : gpc ≥ 63#u32
  · simp [hg, global_simps]
  · simp only [hg, ↓reduceIte]
    by_cases hp : local_tpc ≥ 16#u32
    · simp [hp, global_simps]
    · simp only [hp, ↓reduceIte]
      by_cases hs : slot ≥ 8#u32
      · simp [hs, global_simps]
      · simp only [hs, ↓reduceIte]
        have hglt : gpc.val < 63 := by scalar_tac
        have hplt : local_tpc.val < 16 := by scalar_tac
        have hslt : slot.val < 8 := by scalar_tac
        apply spec_bind (tpc_values v slot)
        intro val hv
        cases v <;> try (solve | simp [global_simps])
        all_goals
          step*
          intro off v' mask h
          cases h
          refine ⟨hglt, hplt, hslt, by scalar_tac, by scalar_tac, rfl, ?_, ?_, ?_, ?_⟩
          · exact congrArg UScalar.bv hv.1
          · first | (solve | simp) | exact fun _ => hv.2 (by simp)
          · first | (solve | simp) | scalar_tac
          · intro _; exact ⟨by scalar_tac, by scalar_tac⟩

-- Count only enabled selectors. This rank identifies the logical TPC
-- even when a whole GPC is missing.
def enabledBefore (masks : Array U32 32#usize) (g : Nat) : Nat → Nat
  | 0 => 0
  | p+1 => enabledBefore masks g p +
      if h : g < 32 then
        if (masks.val[g]'(by simp [masks.property]; exact h)).bv &&& (1#32 <<< p) ≠ 0#32 then 1 else 0
      else 0

def priorGpcs (masks : Array U32 32#usize) (m : Nat) : Nat → Nat
  | 0 => 0
  | g+1 => priorGpcs masks m g + enabledBefore masks g m

theorem pmm_stream_tpc_slot_loop_spec
    (gpcs max_tpc : U32) (masks : Array U32 32#usize) (target : U32)
    (hgpcs_hi : gpcs.val ≤ 32) (hmax_hi : max_tpc.val ≤ 16) (htgt : target.val < 192)
    (g phys loc seen : U32)
    (hg : g.val ≤ gpcs.val) (hp : phys.val ≤ max_tpc.val)
    (hl : loc.val ≤ phys.val) (hs : seen.val ≤ target.val)
    (localRank : loc.val = enabledBefore masks g.val phys.val)
    (rank : seen.val = priorGpcs masks max_tpc.val g.val + loc.val) :
    pmm_stream_tpc_slot_loop gpcs max_tpc masks target g phys loc seen ⦃ r =>
      ∀ g' phys' loc', r = .Some (g', phys', loc') →
        g'.val < gpcs.val ∧ g'.val < 32 ∧
        phys'.val < max_tpc.val ∧ phys'.val < 16 ∧
        loc'.val ≤ phys'.val ∧
        loc'.val = enabledBefore masks g'.val phys'.val ∧
        target.val = priorGpcs masks max_tpc.val g'.val + loc'.val ∧
        ∀ (hg' : g'.val < 32),
          ((masks.val[g'.val]'(by simp [masks.property]; exact hg')).bv &&& (1#32 <<< phys'.val)) ≠ 0#32 ⦄ := by
  unfold pmm_stream_tpc_slot_loop
  apply loop.spec_decr_nat
    (fun s => (gpcs.val - s.1.val) * (max_tpc.val + 1) + (max_tpc.val - s.2.1.val))
    (fun s => s.1.val ≤ gpcs.val ∧ s.2.1.val ≤ max_tpc.val ∧ s.2.2.1.val ≤ s.2.1.val ∧ s.2.2.2.val ≤ target.val ∧
      s.2.2.1.val = enabledBefore masks s.1.val s.2.1.val ∧
      s.2.2.2.val = priorGpcs masks max_tpc.val s.1.val + s.2.2.1.val)
  · rintro ⟨g0, p0, l0, s0⟩ ⟨hg0, hp0, hl0, hs0, lr, sr⟩
    dsimp only at hg0 hp0 hl0 hs0 lr sr
    unfold pmm_stream_tpc_slot_loop.body
    by_cases hc1 : g0 < gpcs
    · simp only [hc1, ↓reduceIte]
      have hg0lt : g0.val < gpcs.val := by scalar_tac
      have hc2 : g0 < 32#u32 := by scalar_tac
      simp only [hc2, ↓reduceIte]
      by_cases hc3 : p0 >= max_tpc
      · simp only [hc3, ↓reduceIte]
        have hp0eq : p0.val = max_tpc.val := by scalar_tac
        step*
        refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, hs0, rfl, ?_, ?_⟩
        · simp [priorGpcs, global_simps, *]
        have hstep : gpcs.val - (g0.val + 1) + 1 = gpcs.val - g0.val := by omega
        have hmul : (gpcs.val - g0.val) * (max_tpc.val + 1) =
            (gpcs.val - (g0.val + 1)) * (max_tpc.val + 1) + (max_tpc.val + 1) := by
          rw [← hstep, Nat.add_mul, Nat.one_mul]
        scalar_tac
      · simp only [hc3, ↓reduceIte]
        have hp0lt : p0.val < max_tpc.val := by scalar_tac
        have hc4 : ¬(p0 >= 16#u32) := by scalar_tac
        simp only [hc4, ↓reduceIte]
        step; step; step; step
        have hi : i.val = g0.val := by scalar_tac
        have hi1 : i1 = masks.val[g0.val]'(by simp [masks.property]; omega) := by
          simpa only [hi] using i1_post1
        have next : enabledBefore masks g0.val (p0.val+1) =
            l0.val + if i3 != 0#u32 then 1 else 0 := by
          have bit : (i3 != 0#u32) = true ↔ i3.bv ≠ 0#32 := by
            rw [bne_iff_ne]
            exact not_congr ⟨fun h => by rw [h]; rfl, fun h => by cases i3; congr⟩
          simp only [enabledBefore, ← lr, show g0.val < 32 by omega, ↓reduceDIte, bit,
            i3_post1, i2_post1, hi1]
          rfl
        by_cases hbit : (i3 != 0#u32) = true
        · simp only [hbit, ↓reduceIte]
          by_cases hseen : s0 = target
          · simp only [hseen, ↓reduceIte]
            step*
            intro g' phys' loc' he
            cases he
            refine ⟨hg0lt, by omega, hp0lt, by omega, hl0, lr, by rw [← hseen, sr], ?_⟩
            intro _
            rw [← hi1, ← show i2.bv = 1#32 <<< p0.val from i2_post1, ← i3_post1]
            intro hz
            apply bne_iff_ne.mp hbit
            cases i3
            congr
          · simp only [hseen, ↓reduceIte]
            have hs0lt : s0.val < target.val := by
              have : s0.val ≠ target.val := fun h => hseen (UScalar.eq_of_val_eq h)
              omega
            step*
            rw [phys1_post, next, ite_eq_left hbit]
            omega
        · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
          step*
          rw [phys1_post, next, ite_eq_right hbit]
          omega
    · simp [hc1, global_simps]
  · exact ⟨hg, hp, hl, hs, localRank, rank⟩

theorem pmm_stream_tpc_slot_spec
    (gpcs max_tpc : U32) (masks : Array U32 32#usize) (target : U32) :
    pmm_stream_tpc_slot gpcs max_tpc masks target ⦃ r =>
      ∀ g phys loc, r = .Some (g, phys, loc) →
        g.val < gpcs.val ∧ g.val < 32 ∧
        phys.val < max_tpc.val ∧ phys.val < 16 ∧
        loc.val ≤ phys.val ∧ target.val < 192 ∧
        loc.val = enabledBefore masks g.val phys.val ∧
        target.val = priorGpcs masks max_tpc.val g.val + loc.val ∧
        ∀ (hg' : g.val < 32),
          ((masks.val[g.val]'(by simp [masks.property]; exact hg')).bv &&& (1#32 <<< phys.val)) ≠ 0#32 ⦄ := by
  unfold pmm_stream_tpc_slot
  by_cases h1 : gpcs = 0#u32
  · simp [h1, global_simps]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : gpcs > 32#u32
    · simp [h2, global_simps]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : max_tpc = 0#u32
      · simp [h3, global_simps]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : max_tpc > 16#u32
        · simp [h4, global_simps]
        · simp only [h4, ↓reduceIte]
          by_cases h5 : target >= 192#u32
          · simp [h5, global_simps]
          · simp only [h5, ↓reduceIte]
            have hgpcs_hi : gpcs.val ≤ 32 := by scalar_tac
            have hmax_hi : max_tpc.val ≤ 16 := by scalar_tac
            have htgt : target.val < 192 := by scalar_tac
            apply spec_mono (pmm_stream_tpc_slot_loop_spec gpcs max_tpc masks target
              hgpcs_hi hmax_hi htgt 0#u32 0#u32 0#u32 0#u32
              (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac) rfl rfl)
            intro r hr g phys loc heq
            obtain ⟨a, b, c, d, e, f⟩ := hr g phys loc heq
            exact ⟨a, b, c, d, e, htgt, f⟩

-- Each SM bank has its own physical selector. A peripheral has a single
-- address independent of the selector passed to the slot decoder.
inductive UnitLocation where
  | sm0 (g t : Nat)
  | sm1 (g t : Nat)
  | dram | lts | sys

def location (g t : Nat) : Nat → UnitLocation
  | 0 | 2 | 5 | 6 | 7 => .sm0 g t
  | 1 | 3 | 4 | 8 => .sm1 g t
  | 9 => .dram
  | 10 => .lts
  | _ => .sys

def unitAddress (v : Variant) (loc : UnitLocation) : Nat :=
  let (a,b,stride,d,l,s) : Nat × Nat × Nat × Nat × Nat × Nat :=
    match v with
    | .Gb202 => (0x200800,0x201800,0x4000,0x180400,0x180800,0x263000)
    | .Gb100 => (0x180a00,0x181e00,0x8000,0x201800,0x201c00,0x24c000)
    | .Hopper => (0x180a00,0x181c00,0x8000,0x200800,0x200c00,0x260000)
    | _ => (0x180400,0x181000,0x4000,0x200200,0x200600,0x240000)
  match loc with
  | .sm0 g t => a + g * stride + t * 0x200
  | .sm1 g t => b + g * stride + t * 0x200
  | .dram => d
  | .lts => l
  | .sys => s

def inTopology (gpcs maxTpc : Nat) : UnitLocation → Prop
  | .sm0 g t | .sm1 g t => g < gpcs ∧ t < maxTpc
  | _ => True

set_option maxHeartbeats 2400000 in
theorem pairwise_disjoint (v : Variant) (g m : U32) (a b : UnitLocation)
    (ha : inTopology g.val m.val a) (hb : inTopology g.val m.val b) (hne : a ≠ b) :
    stream_topology_valid v g m ⦃ valid => valid = true →
      unitAddress v a + 0x130 ≤ unitAddress v b ∨
      unitAddress v b + 0x130 ≤ unitAddress v a ⦄ := by
  apply spec_mono (BlackwellProof.stream_capacity v g m)
  intro valid hv h
  have bounds := hv h
  clear hv
  cases v <;> simp [BlackwellProof.bankCapacity] at bounds <;>
    cases a <;> cases b <;> simp [inTopology, unitAddress] at ha hb hne ⊢ <;> omega

def groupFor : Nat → Nat
  | 0 | 1 => 0
  | 2 | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => 4
  | _ => 5

def slotFor (rank : Nat → Nat → Nat) : UnitLocation → Nat
  | .sm0 g t => match rank g t with
    | 0 => 0 | 1 => 2 | 3 => 5 | 4 => 6 | _ => 7
  | .sm1 g t => match rank g t with
    | 0 => 1 | 1 => 3 | 2 => 4 | _ => 8
  | .dram => 9
  | .lts => 10
  | .sys => 12

private def unitSpec (v : Variant) (gpc local_tpc slot : U32) : Prop :=
    pmm_stream_unit v gpc local_tpc slot ⦃ r =>
      ∀ base profile tag, r = .Some (base, profile, tag) →
        gpc.val < 63 ∧ local_tpc.val < 16 ∧ slot.val < 13 ∧
        base.val % 4 = 0 ∧ base.val + 0x130 ≤ 0x2000000 ∧
        profile.val < 12 ∧ tag.val ≤ 0x0fff ∧
        (tag.val % 512 = 0x1f3 ↔ slot.val = 12) ∧
        (v = .Gb202 → tag.val % 512 = 0x1f3 → base.val = 0x263000) ∧
        base.val = unitAddress v (location gpc.val local_tpc.val slot.val) ∧
        slot.val ≠ 11 ⦄

local macro "unit_bounds " gpc:ident local_tpc:ident : tactic => `(tactic| (
  unfold unitSpec
  unfold pmm_stream_unit
  by_cases hg : $gpc ≥ 63#u32
  · simp [hg, global_simps]
  · simp only [hg, ↓reduceIte]
    by_cases ht : $local_tpc ≥ 16#u32
    · simp [ht, global_simps]
    · simp only [ht, ↓reduceIte]
      have hglt : UScalar.val $gpc < 63 := by scalar_tac
      have htlt : UScalar.val $local_tpc < 16 := by scalar_tac
      step; step; step; step; step; step
      split <;> first
        | (simp [global_simps]; done)
        | (step*; intro b p t h; cases h
           refine ⟨hglt, htlt, by decide, by scalar_tac, by scalar_tac, by decide, by decide, by decide, ?_, ?_, by decide⟩
           · simp [global_simps]
           · simp [global_simps,location,unitAddress,
               show (0#32#uscalar : U32).val = 0 by rfl,
               show (1#32#uscalar : U32).val = 1 by rfl,
               show (2#32#uscalar : U32).val = 2 by rfl,
               show (3#32#uscalar : U32).val = 3 by rfl,
               show (4#32#uscalar : U32).val = 4 by rfl,
               show (5#32#uscalar : U32).val = 5 by rfl,
               show (6#32#uscalar : U32).val = 6 by rfl,
               show (7#32#uscalar : U32).val = 7 by rfl,
               show (8#32#uscalar : U32).val = 8 by rfl,
               show (9#32#uscalar : U32).val = 9 by rfl,
               show (10#32#uscalar : U32).val = 10 by rfl,
               show (12#32#uscalar : U32).val = 12 by rfl] <;> scalar_tac)))

private lemma unitsGb202 (gpc local_tpc slot : U32) : unitSpec .Gb202 gpc local_tpc slot := by
  unit_bounds gpc local_tpc

private lemma unitsGb100 (gpc local_tpc slot : U32) : unitSpec .Gb100 gpc local_tpc slot := by
  unit_bounds gpc local_tpc

private lemma unitsHopper (gpc local_tpc slot : U32) : unitSpec .Hopper gpc local_tpc slot := by
  unit_bounds gpc local_tpc

private lemma unitsGb20b (gpc local_tpc slot : U32) : unitSpec .Gb20b gpc local_tpc slot := by
  unit_bounds gpc local_tpc

private lemma unitsAda (gpc local_tpc slot : U32) : unitSpec .Ada gpc local_tpc slot := by
  unit_bounds gpc local_tpc

theorem pmm_stream_unit_spec (v : Variant) (gpc local_tpc slot : U32) :
    unitSpec v gpc local_tpc slot := by
  cases v
  case Hopper => exact unitsHopper gpc local_tpc slot
  case Ada => exact unitsAda gpc local_tpc slot
  case Gb202 => exact unitsGb202 gpc local_tpc slot
  case Gb100 => exact unitsGb100 gpc local_tpc slot
  case Gb20b => exact unitsGb20b gpc local_tpc slot
  all_goals simp only [unitSpec, pmm_stream_unit]; split_ifs <;> simp [global_simps]

theorem pmm_stream_slot_tpc_spec (slot : U32) :
    pmm_stream_slot_tpc slot ⦃ r =>
      (r = .None ↔ slot.val ≥ 9) ∧
      ∀ t, r = .Some t → slot.val < 9 ∧ t.val < 6 ∧ t.val = groupFor slot.val ⦄ := by
  unfold pmm_stream_slot_tpc
  split
  · simp [global_simps]; decide
  · simp [global_simps]; decide
  · simp [global_simps]; decide
  · simp [global_simps]; decide
  · simp [global_simps]; decide
  · simp [global_simps]; decide
  · simp [global_simps]; decide
  · simp [global_simps]; decide
  · simp [global_simps]; decide
  · rename_i _ h0 h1 h2 h3 h4 h5 h6 h7 h8
    simp [global_simps]
    by_contra hlt
    have hv : slot.val < 9 := by omega
    have hcases :
        slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 ∨ slot.val = 3 ∨ slot.val = 4 ∨
        slot.val = 5 ∨ slot.val = 6 ∨ slot.val = 7 ∨ slot.val = 8 := by omega
    rcases hcases with he | he | he | he | he | he | he | he | he
    · exact h0 (UScalar.eq_of_val_eq he)
    · exact h1 (UScalar.eq_of_val_eq he)
    · exact h2 (UScalar.eq_of_val_eq he)
    · exact h3 (UScalar.eq_of_val_eq he)
    · exact h4 (UScalar.eq_of_val_eq he)
    · exact h5 (UScalar.eq_of_val_eq he)
    · exact h6 (UScalar.eq_of_val_eq he)
    · exact h7 (UScalar.eq_of_val_eq he)
    · exact h8 (UScalar.eq_of_val_eq he)

-- These are the two successful selection paths in program_stream_units_ops.
-- Peripheral slots do not need a TPC. A selected SM uses the physical
-- index on Hopper and Blackwell and the compact local index on Ada.
def selectedSlot (v : Variant) (groups limit : U32) (masks : Array U32 32#usize)
    (slot base : U32) : Prop :=
  ∃ g t profile tag,
    pmm_stream_unit v g t slot = ok (.Some (base,profile,tag)) ∧
    (pmm_stream_slot_tpc slot = ok .None ∨
     ∃ target phys loc, pmm_stream_slot_tpc slot = ok (.Some target) ∧
       pmm_stream_tpc_slot groups limit masks target = ok (.Some (g,phys,loc)) ∧
       t = match v with
         | .Hopper | .Gb100 | .Gb202 | .Gb20b => phys
         | _ => loc)

def tpcRank (v : Variant) (limit : U32) (masks : Array U32 32#usize) (g t : Nat) :=
  priorGpcs masks limit.val g +
    match v with
    | .Hopper | .Gb100 | .Gb202 | .Gb20b => enabledBefore masks g t
    | _ => t

private theorem slotLocation (v : Variant) (groups limit : U32) (masks : Array U32 32#usize)
    (slot base : U32) (sel : selectedSlot v groups limit masks slot base) :
    ∃ l, inTopology groups.val limit.val l ∧ base.val = unitAddress v l ∧
      slotFor (tpcRank v limit masks) l = slot.val := by
  obtain ⟨g,t,profile,tag,unit,pick⟩ := sel
  have spec := pmm_stream_unit_spec v g t slot
  unfold unitSpec at spec
  obtain ⟨o, ret, facts⟩ := spec_imp_exists spec
  rw [ret] at unit
  simp at unit
  subst o
  ·
    obtain ⟨_,_,bound,_,_,_,_,_,_,addr,ne⟩ := facts _ _ _ rfl
    refine ⟨location g.val t.val slot.val, ?_⟩
    simp only [addr, true_and]
    obtain ⟨idx,hi,hs,hg⟩ := spec_imp_exists (pmm_stream_slot_tpc_spec slot)
    rcases pick with none | ⟨target,phys,loc,group,tpc,ht⟩
    · simp [none] at hi
      subst idx
      have h := hs.mp rfl
      have hslots : slot.val = 9 ∨ slot.val = 10 ∨ slot.val = 12 := by omega
      rcases hslots with h | h | h <;> simp [h,location,inTopology,slotFor]
    · obtain ⟨res,hr,hf⟩ := spec_imp_exists (pmm_stream_tpc_slot_spec groups limit masks target)
      simp [tpc] at hr
      subst res
      obtain ⟨gg,_,pp,_,ll,_,localRank,rank,_⟩ := hf _ _ _ rfl
      have tt : t.val < limit.val := by cases v <;> simp only at ht <;> subst t <;> omega
      constructor
      · unfold location
        split <;> simp [inTopology,gg,tt]
      ·  simp [group] at hi
         subst idx
         obtain ⟨small,_,which⟩ := hg _ rfl
         have key : tpcRank v limit masks g.val t.val = groupFor slot.val := by
           rw [← which,rank,ht]
           cases v <;> simp [tpcRank,← localRank]
         have hslots : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 ∨ slot.val = 3 ∨
             slot.val = 4 ∨ slot.val = 5 ∨ slot.val = 6 ∨ slot.val = 7 ∨ slot.val = 8 := by omega
         rcases hslots with h | h | h | h | h | h | h | h | h <;>
           simp [h,groupFor] at key <;> simp [h,location,slotFor,key]

theorem selected_slots_disjoint (v : Variant) (groups limit : U32)
    (masks : Array U32 32#usize) (i j a b : U32)
    (left : selectedSlot v groups limit masks i a)
    (right : selectedSlot v groups limit masks j b) (different : i ≠ j) :
    stream_topology_valid v groups limit ⦃ valid => valid = true →
      a.val + 0x130 ≤ b.val ∨ b.val + 0x130 ≤ a.val ⦄ := by
  obtain ⟨l,hl,al,sl⟩ := slotLocation _ _ _ _ _ _ left
  obtain ⟨r,hr,br,sr⟩ := slotLocation _ _ _ _ _ _ right
  have distinct : l ≠ r := by
    intro same
    subst r
    exact different (UScalar.eq_of_val_eq (sl.symm.trans sr))
  rw [al,br]
  exact pairwise_disjoint v groups limit l r hl hr distinct

private def fiveInput : Variant → Bool
  | .Hopper | .Gb100 => true
  | _ => false

private def matchesAda : Variant → Bool
  | .Ada => true
  | _ => false

/-- Watchbus signal bytes in register order +50, +40, +48, +58. -/
def signalWords (v : Variant) (p tag : U32) : U32 × U32 × U32 × U32 :=
  let dc := fiveInput v
  match p with
  | 0#uscalar => (0x1b1a1918#u32,0x171d1c#u32,0#u32,0#u32)
  | 1#uscalar => (match v with
      | .Ada => 0x72625242#u32
      | _ => if dc then 0x74645444#u32 else 0x84746454#u32, 0#u32, 0#u32, 0#u32)
  | 2#uscalar => if dc || matchesAda v then (0x79787776#u32,0x7d7c7b7a#u32,0x7f7e#u32,0#u32)
                 else (0x89888786#u32,0x9291908a#u32,0x9493#u32,0#u32)
  | 3#uscalar => (if dc || matchesAda v then 0x6f5f4f3f#u32 else 0x7f6f5f4f#u32, 0#u32, 0#u32, 0#u32)
  | 4#uscalar => (0x16#u32,0#u32,0#u32,0#u32)
  | 5#uscalar =>
    let normal := if dc then (0x3e3d3c3b#u32,0x4d4c4b3f#u32,0x5c5b4f4e#u32,0x5f5e5d#u32)
                  else (0x4e4d4c4b#u32,0x5e5d5c5b#u32,0x6e6d6c6b#u32,0x7e7d7c7b#u32)
    match v with
    | .Hopper => if tag = 0x3fa#u32 then (0x43424140#u32,0x52515044#u32,0x61605453#u32,0x646362#u32)
                 else normal
    | _ => normal
  | 6#uscalar => if dc then (0x43424140#u32,0x52515044#u32,0x61605453#u32,0x646362#u32)
                 else (0x53525150#u32,0x63626160#u32,0x73727170#u32,0x83828180#u32)
  | 7#uscalar => if dc then (0x39383736#u32,0x4847463a#u32,0x57564a49#u32,0x5a5958#u32)
                 else (0x49484746#u32,0x59585756#u32,0x69686766#u32,0x79787776#u32)
  | 8#uscalar => (0x1716#u32,0#u32,0#u32,0#u32)
  | 9#uscalar => if matchesAda v then (0x59585756#u32,0x17#u32,0#u32,0#u32)
                 else (0x19181716#u32,0x1c#u32,0#u32,0#u32)
  | 10#uscalar => (0x1c#u32,0#u32,0#u32,0#u32)
  | _ => (match v with
      | .Gb100 => 0x1617#u32
      | .Ada => 0x1a34#u32
      | .Hopper => 0x3938#u32
      | .Gb20b => 0#u32
      | _ => 0x5958#u32, 0#u32,0#u32,0#u32)

private lemma dc_exact (v : Variant) :
    (match v with
     | .Legacy | .Volta | .Turing | .Ampere | .Ga10x | .Ga10b => ok false
     | .Hopper => ok true
     | .Ada | .Gb202 => ok false
     | .Gb100 => ok true
     | .Gb20b => ok false : RustM Bool) ⦃ b => b = fiveInput v ⦄ := by
  cases v <;> simp [global_simps,fiveInput]

theorem signals_exact (v : Variant) (profile tag : U32) :
    watchbus v profile tag ⦃ r => r = signalWords v profile tag ⦄ := by
  cases v <;> simp only [watchbus,signalWords,fiveInput,matchesAda,bind_ok] <;>
    split <;> simp [global_simps]; split <;> simp_all [global_simps]

def controlWord (p : U32) (five : Bool) (i : U32) : U32 :=
  match i with
  | 13#uscalar => match p with
    | 0#uscalar => 0x0c10003f#u32
    | 1#uscalar | 3#uscalar | 4#uscalar | 8#uscalar | 10#uscalar | 11#uscalar => 0x80001#u32
    | 2#uscalar => 0x0c10001f#u32
    | _ => if 5#u32 ≤ p ∧ p ≤ 7#u32 then (if five then 0x0c10001f#u32 else 0x0c10000f#u32)
           else 0x10000f#u32
  | 14#uscalar => match p with
    | 0#uscalar | 1#uscalar | 3#uscalar | 8#uscalar | 11#uscalar => 0x02080001#u32
    | 2#uscalar => 0x0c38001f#u32
    | _ => if 5#u32 ≤ p ∧ p ≤ 7#u32 then (if five then 0x0c38001f#u32 else 0x0c30000f#u32)
           else 0#u32
  | 15#uscalar => match p with
    | 1#uscalar | 3#uscalar => 0x04080001#u32
    | _ => if 5#u32 ≤ p ∧ p ≤ 7#u32 then (if five then 0x0c60001f#u32 else 0x0c50000f#u32)
           else 0#u32
  | 16#uscalar => match p with
    | 1#uscalar | 3#uscalar => 0x06080001#u32
    | _ => if 5#u32 ≤ p ∧ p ≤ 7#u32 then (if five then 0#u32 else 0x0c70000f#u32)
           else 0#u32
  | _ => 0#u32

theorem control_exact (p i : U32) (five : Bool) :
    metric_control p five i ⦃ x => x = controlWord p five i ⦄ := by
  unfold metric_control controlWord
  split <;> first | (solve | simp [global_simps]) | (split <;> split_ifs <;> simp_all [global_simps])

private def registerWord (w : U32 × U32 × U32 × U32) (five : Bool) (p tag i : U32) : U32 :=
  match i with
  | 1#uscalar => 1#u32
  | 0#uscalar => 0#u32
  | 6#uscalar => 0x100#u32
  | 7#uscalar => 0x08000000#u32
  | 8#uscalar => 0x0a000000#u32
  | 9#uscalar => match p with
    | 1#uscalar | 3#uscalar | 4#uscalar | 8#uscalar | 10#uscalar | 11#uscalar => 0x02000000#u32
    | 9#uscalar => 0x06000000#u32
    | _ => 0#u32
  | 10#uscalar => match p with
    | 0#uscalar => 0x08000000#u32
    | 1#uscalar | 3#uscalar | 8#uscalar | 11#uscalar => 0x03000000#u32
    | _ => 0#u32
  | 11#uscalar => match p with
    | 1#uscalar | 3#uscalar => 0x04000000#u32
    | _ => 0#u32
  | 12#uscalar => match p with
    | 1#uscalar | 3#uscalar => 0x05000000#u32
    | _ => 0#u32
  | 17#uscalar => w.2.1
  | 18#uscalar => match p with
    | 0#uscalar | 1#uscalar | 3#uscalar | 8#uscalar | 11#uscalar => 0xff00#u32
    | _ => 0#u32
  | 19#uscalar => w.2.2.1
  | 20#uscalar => match p with
    | 1#uscalar | 3#uscalar => 0xff00#u32
    | _ => 0#u32
  | 21#uscalar => w.1
  | 22#uscalar => match p with
    | 1#uscalar | 3#uscalar | 4#uscalar | 8#uscalar | 9#uscalar | 10#uscalar | 11#uscalar => 0xff00#u32
    | _ => 0#u32
  | 23#uscalar => w.2.2.2
  | 24#uscalar => match p with
    | 1#uscalar | 3#uscalar => 0xff00#u32
    | _ => 0#u32
  | 25#uscalar => 2#u32
  | 26#uscalar => 0x04000000#u32
  | 27#uscalar => tag
  | _ => if 2#u32 ≤ i ∧ i ≤ 5#u32 then 0#u32
         else if 13#u32 ≤ i ∧ i ≤ 16#u32 then controlWord p five i else 5#u32

def programWord (v : Variant) (p tag i : U32) : U32 :=
  registerWord (signalWords v p tag) (fiveInput v) p tag i

set_option maxHeartbeats 1000000 in
theorem metric_value_exact (v : Variant) (profile tag i : U32) :
    metric_value v profile tag i ⦃ value => value = programWord v profile tag i ⦄ := by
  unfold metric_value
  apply spec_bind (signals_exact v profile tag)
  intro w hw
  apply spec_bind (dc_exact v)
  intro five hf
  unfold programWord
  simp only [← hw, ← hf]
  clear hw hf
  unfold registerWord
  rcases w with ⟨a,b,c,d⟩
  split
  all_goals try (solve | simp only [spec_ok])
  all_goals try (solve | split <;> simp only [spec_ok])
  all_goals try (solve | exact (spec_ok _).mpr rfl)
  split_ifs <;> simp_all only [spec_ok, not_true_eq_false, and_self, and_false, false_and] <;>
    apply control_exact

def programOffset (i : U32) : U32 :=
  match i with
  | 0#uscalar => 156#u32 | 1#uscalar => 236#u32 | 2#uscalar => 264#u32
  | 3#uscalar => 272#u32 | 4#uscalar => 256#u32 | 5#uscalar => 292#u32
  | 6#uscalar => 200#u32 | 7#uscalar => 48#u32 | 8#uscalar => 52#u32
  | 9#uscalar => 0#u32 | 10#uscalar => 4#u32 | 11#uscalar => 8#u32
  | 12#uscalar => 12#u32 | 13#uscalar => 32#u32 | 14#uscalar => 36#u32
  | 15#uscalar => 40#u32 | 16#uscalar => 44#u32 | 17#uscalar => 64#u32
  | 18#uscalar => 68#u32 | 19#uscalar => 72#u32 | 20#uscalar => 76#u32
  | 21#uscalar => 80#u32 | 22#uscalar => 84#u32 | 23#uscalar => 88#u32
  | 24#uscalar => 92#u32 | 25#uscalar => 108#u32 | 26#uscalar => 264#u32
  | 27#uscalar => 296#u32 | _ => 156#u32

private lemma metric_offset_bounds (i : U32) :
    (match i with
      | 0#uscalar => ok 156#u32 | 1#uscalar => ok 236#u32 | 2#uscalar => ok 264#u32
      | 3#uscalar => ok 272#u32 | 4#uscalar => ok 256#u32 | 5#uscalar => ok 292#u32
      | 6#uscalar => ok 200#u32 | 7#uscalar => ok 48#u32 | 8#uscalar => ok 52#u32
      | 9#uscalar => ok 0#u32 | 10#uscalar => ok 4#u32 | 11#uscalar => ok 8#u32
      | 12#uscalar => ok 12#u32 | 13#uscalar => ok 32#u32 | 14#uscalar => ok 36#u32
      | 15#uscalar => ok 40#u32 | 16#uscalar => ok 44#u32 | 17#uscalar => ok 64#u32
      | 18#uscalar => ok 68#u32 | 19#uscalar => ok 72#u32 | 20#uscalar => ok 76#u32
      | 21#uscalar => ok 80#u32 | 22#uscalar => ok 84#u32 | 23#uscalar => ok 88#u32
      | 24#uscalar => ok 92#u32 | 25#uscalar => ok 108#u32 | 26#uscalar => ok 264#u32
      | 27#uscalar => ok 296#u32 | _ => ok 156#u32)
    ⦃ o => o.val % 4 = 0 ∧ o.val + 4 ≤ 0x130 ∧ o = programOffset i ⦄ := by
  unfold programOffset
  split <;> simp [global_simps]

theorem pmm_metric_program_write_spec (v : Variant) (base profile tag i : U32) :
    pmm_metric_program_write_for v base profile tag i ⦃ r =>
      ∀ off val, r = .Some (off, val) →
        base.val % 4 = 0 ∧ base.val + 0x130 ≤ 4294967295 ∧
        profile.val < 12 ∧ tag.val ≤ 0x0fff ∧ i.val < 29 ∧
        off.val % 4 = 0 ∧ base.val ≤ off.val ∧ off.val + 4 ≤ base.val + 0x130 ∧
        off.val = base.val + (programOffset i).val ∧ val = programWord v profile tag i ⦄ := by
  unfold pmm_metric_program_write_for
  step
  by_cases ha : (i1 != 0#u32) = true
  · simp [ha, global_simps]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    have hmax : CoreModels.core.num.U32.MAX = 4294967295#u32 := by
      apply UScalar.eq_of_val_eq; exact u32_max_val
    rw [hmax]
    step
    by_cases hb : base > i2
    · simp [hb, global_simps]
    · simp only [hb, ↓reduceIte]
      by_cases hp : profile >= 12#u32
      · simp [hp, global_simps]
      · simp only [hp, ↓reduceIte]
        by_cases ht : tag > 4095#u32
        · simp [ht, global_simps]
        · simp only [ht, ↓reduceIte]
          by_cases hi : i >= 29#u32
          · simp [hi, global_simps]
          · simp only [hi, ↓reduceIte]
            have hbase_mod : base.val % 4 = 0 := by
              have hne : i1 = 0#u32 := by
                have hf : (i1 != 0#u32) = false := Bool.eq_false_iff.mpr ha
                simpa [bne_iff_ne] using hf
              have h1 : base.val &&& 3 = 0 := by
                have := i1_post
                rw [hne] at this
                exact this.symm
              have h2 : base.val &&& 3 = base.val % 4 := Nat.and_two_pow_sub_one_eq_mod base.val 2
              omega
            have hbase_hi : base.val + 0x130 ≤ 4294967295 := by scalar_tac
            have hprof : profile.val < 12 := by scalar_tac
            have htag : tag.val ≤ 0x0fff := by scalar_tac
            have hilt : i.val < 29 := by scalar_tac
            apply spec_bind (metric_value_exact v profile tag i)
            intro value exactValue
            apply spec_bind (metric_offset_bounds i)
            intro offset ⟨ho1, ho2, rfl⟩
            step*
            intro off val h; cases h
            exact ⟨hbase_mod, hbase_hi, hprof, htag, hilt, by omega, by omega, by omega, by omega, exactValue⟩

/-- Acceptance by the extracted validator for a 32-bit global register write. -/
def allows (p : ChipProfile) (off val mask : U32) : Prop :=
  valid p ⟨1#u8, 0#u8, 0#u8, 0#u8, 0#u32, 0#u32, off, 0#u32, val, 0#u32, mask⟩
    ⦃ accepted => accepted = true ⦄

private lemma accepts (v : Variant) (off val mask : U32)
    (aligned : off.val % 4 = 0) (bound : off.val + 4 ≤ 0x2000000)
    (nz : mask ≠ 0#u32) (masked : val.bv &&& ~~~mask.bv = 0#32) :
    allows (chipBounds v off) off val mask := by
  unfold allows
  apply spec_mono (Completeness.reg _ _)
  intro b h
  apply h.mpr
  obtain ⟨low, high⟩ := (write_window v off).mpr bound
  have ha : off &&& 3#u32 = 0#u32 := by
    apply UScalar.eq_of_val_eq
    change off.val &&& 3 = 0
    rw [Nat.and_two_pow_sub_one_eq_mod off.val 2]
    exact aligned
  have hn : mask.val ≠ 0 := fun h0 => nz (UScalar.eq_of_val_eq h0)
  refine ⟨⟨by change 1 ≤ 1; decide, by change 0 ≤ 1; decide, ha, ?_, hn, ?_⟩, rfl, rfl, Or.inr ?_⟩
  · exact low
  · exact high
  · exact UScalar.eq_of_val_eq (congrArg BitVec.toNat masked)

private lemma ordinary (v : Variant) (off val mask : U32)
    (aligned : off.val % 4 = 0) (bound : off.val + 4 ≤ 0x2000000)
    (nz : mask ≠ 0#u32) (masked : val.bv &&& ~~~mask.bv = 0#32) :
    allows (chipBounds v off) off val mask ∧ allows counter_ops.BOUNDS off val mask := by
  exact ⟨accepts v off val mask aligned bound nz masked,
    accepts .Gb202 off val mask aligned bound nz masked⟩

private lemma full_mask (val : U32) :
    val.bv &&& ~~~CoreModels.core.num.U32.MAX.bv = 0#32 := by
  change (val.bv : BitVec 32) &&& 0#32 = 0#32
  simp

theorem broadcast_allowed (v : Variant) (i : U32) :
    pmm_unit_mux_write v i ⦃ r => ∀ off val mask, r = .Some (off,val,mask) →
      allows (chipBounds v off) off val mask ⦄ := by
  apply spec_mono (pmm_unit_mux_write_spec v i)
  intro r h off val mask hr
  obtain ⟨_,_,a,b,n,m⟩ := h off val mask hr
  exact accepts v off val mask a b n m

theorem unicast_allowed (v : Variant) (g t group : U32) :
    pmm_tpc_mux_write v g t group ⦃ r => ∀ off val mask, r = .Some (off,val,mask) →
      allows (chipBounds v off) off val mask ∧ allows counter_ops.BOUNDS off val mask ⦄ := by
  apply spec_mono (pmm_tpc_mux_write_spec v g t group)
  intro r h off val mask hr
  obtain ⟨_,_,_,a,b,rfl,m,_⟩ := h off val mask hr
  exact ordinary v off val _ a b (by cases v <;> decide) m

theorem setup_allowed (v : Variant) (ns : U64) (i : U32) :
    pm_periodic_setup_write v ns i ⦃ r => ∀ off val mask, r = .Some (off,val,mask) →
      allows (chipBounds v off) off val mask ∧ allows counter_ops.BOUNDS off val mask ⦄ := by
  apply spec_mono (pm_periodic_setup_write_spec v ns i)
  intro r h off val mask hr
  obtain ⟨_,a,b,_,n,m⟩ := h off val mask hr
  apply ordinary v off val mask a b n
  rcases m with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact full_mask val
  all_goals decide

theorem stop_allowed (v : Variant) (i : U32) :
    pm_periodic_stop_write v i ⦃ r => ∀ off val mask, r = .Some (off,val,mask) →
      allows (chipBounds v off) off val mask ∧ allows counter_ops.BOUNDS off val mask ⦄ := by
  apply spec_mono (pm_periodic_stop_write_spec v i)
  intro r h off val mask hr
  obtain ⟨_,a,b,rfl,rfl,_⟩ := h off val mask hr
  exact ordinary v off _ _ a b (by decide) (by decide)

/-- Every unit, including the total-sector LTS unit, has room for the complete program. -/
theorem metric_program_allowed (v : Variant) (g t slot i : U32) :
    pmm_stream_unit v g t slot ⦃ r => ∀ base profile tag, r = .Some (base,profile,tag) →
      allows (chipBounds v base) base 0#u32 CoreModels.core.num.U32.MAX ∧
      (pmm_metric_program_write_for v base profile tag i ⦃ w => ∀ off val, w = .Some (off,val) →
        allows (chipBounds v off) off val CoreModels.core.num.U32.MAX ∧
        allows counter_ops.BOUNDS off val CoreModels.core.num.U32.MAX ⦄) ⦄ := by
  have units := pmm_stream_unit_spec v g t slot
  unfold unitSpec at units
  apply spec_mono units
  intro r h base profile tag hr
  obtain ⟨_,_,_,a,b,_⟩ := h base profile tag hr
  constructor
  · exact (ordinary v base 0#u32 _ a (by omega) (by decide) (full_mask _)).1
  apply spec_mono (pmm_metric_program_write_spec v base profile tag i)
  intro w hw off val he
  obtain ⟨_,_,_,_,_,align,_,bound,_⟩ := hw off val he
  exact ordinary v off val _ align (bound.trans b) (by decide) (full_mask val)

theorem gb202_unique_sys (g t slot : U32) :
    pmm_stream_unit .Gb202 g t slot ⦃ r => ∀ base profile tag, r = .Some (base,profile,tag) →
      (tag.val % 512 = PMA_TAG_PCIE.val ↔ slot.val = 12) ∧
      (slot.val = 12 → base.val = 0x263000 ∧ base.val ≠ 0x200000) ⦄ := by
  have units := unitsGb202 g t slot
  unfold unitSpec at units
  apply spec_mono units
  intro r h base profile tag hr
  obtain ⟨_,_,_,_,_,_,_,unique,addr,_⟩ := h base profile tag hr
  rw [PMA_TAG_PCIE]
  refine ⟨unique, fun hs => ?_⟩
  have hb := addr rfl (unique.mpr hs)
  omega

theorem decode_pma_packet_spec (w : Array U32 8#usize) :
    decode_pma_packet w ⦃ r =>
      (r.kind = 0#u8 ∨ r.kind = 1#u8 ∨ r.kind = 2#u8) ∧
      (r.kind = 1#u8 → r.tag = 255#u32) ∧
      (r.kind = 2#u8 → r.tag.val < 4096) ⦄ := by
  unfold decode_pma_packet
  step*

theorem pma_record_apply_spec (acc : Array U32 20#usize) (rec : PmaRecord) :
    pma_record_apply acc rec ⦃ p =>
      (p.1 = true ↔
        (rec.kind = 2#u8 ∧
         (rec.tag = PMA_TAG_SM0 ∨ rec.tag = PMA_TAG_SM1 ∨
          rec.tag = PMA_TAG_SM_L1 ∨ rec.tag = PMA_TAG_SM_TENSOR ∨
          rec.tag = PMA_TAG_SM_ACTIVE ∨ rec.tag = PMA_TAG_SM_STALL_LSB ∨
          rec.tag = PMA_TAG_SM_STALL_WAIT ∨ rec.tag = PMA_TAG_SM_STALL_BAR ∨
          rec.tag = PMA_TAG_SM_STALL_SSB ∨ rec.tag = PMA_TAG_SM_STALL_MATH ∨
          rec.tag = PMA_TAG_FBP ∨ rec.tag = PMA_TAG_FBP_LTS ∨
          rec.tag = PMA_TAG_FBP_LTS_HIT ∨ rec.tag = PMA_TAG_PCIE ∨ rec.tag = PMA_TAG_SYS))) ∧
      (rec.kind = 2#u8 → rec.tag = PMA_TAG_SM0 →
        (p.2.val[0]'(by simp [p.2.property])).val = ((acc.val[0]'(by simp [acc.property])).val + rec.ev1.val) % 2^32 ∧
        (p.2.val[4]'(by simp [p.2.property])).val = ((acc.val[4]'(by simp [acc.property])).val + rec.elapsed.val) % 2^32 ∧
        (p.2.val[6]'(by simp [p.2.property])).val = ((acc.val[6]'(by simp [acc.property])).val + rec.ev0.val) % 2^32) ⦄ := by
  unfold pma_record_apply CoreModels.core.num.U32.wrapping_add CoreModels.rust_primitives.arithmetic.wrapping_add_u32
  step*
  refine ⟨by simp_all [bne_iff_ne]; scalar_tac, fun _ => ?_⟩
  have hbits : 2 ^ U32.numBits = 4294967296 := by simp [U32.numBits]
  simp [acc3_post, acc2_post, acc1_post, i6_post1, i4_post1, i2_post1, Array.set_val_eq, U32.size, hbits]


/-- The fixed journal permits two distinct banks at every possible active
    TPC rank plus one DRAM, LTS and SYS bank. -/
theorem journal_capacity (v : Variant) (groups limit : U32) :
    stream_topology_valid v groups limit ⦃ valid => valid = true →
      groups.val * limit.val ≤ 192 ∧ 2 * (groups.val * limit.val) + 3 ≤ 387 ⦄ := by
  apply spec_mono (BlackwellProof.stream_capacity v groups limit)
  intro valid hv h
  have bounds := hv h
  have bound : groups.val * limit.val ≤ 192 := by
    rcases bounds with ⟨_,g,_,t,ga,gh⟩
    cases v <;> simp [BlackwellProof.bankCapacity] at t ga gh <;>
      first | exact Nat.mul_le_mul g t
            | exact (Nat.mul_le_mul gh t).trans (by decide)
            | exact Nat.mul_le_mul ga.2 ga.1
  omega

theorem ranked_bank (v : Variant) (groups limit rank g phys loc : U32)
    (masks : Array U32 32#usize)
    (selected : pmm_stream_tpc_slot groups limit masks rank = ok (.Some (g,phys,loc))) :
    let t := match v with
      | .Hopper | .Gb100 | .Gb202 | .Gb20b => phys
      | _ => loc
    g.val < groups.val ∧ t.val < limit.val ∧ rank.val < 192 ∧
      tpcRank v limit masks g.val t.val = rank.val := by
  have spec := pmm_stream_tpc_slot_spec groups limit masks rank
  rw [selected, spec_ok] at spec
  obtain ⟨hg,_,hp,_,hl,hr,hlocal,hrank,_⟩ := spec _ _ _ rfl
  cases v <;> simp [tpcRank,hrank,← hlocal] <;> omega

theorem tick_sum_exact (a b : U32) :
    tick_sum a b ⦃ r => match r with
      | .None => 2^32 ≤ a.val + b.val
      | .Some c => c.val = a.val + b.val ∧ a.val ≤ c.val ∧ c.val < 2^32 ⦄ := by
  unfold tick_sum
  rw [show CoreModels.core.num.U32.MAX = 4294967295#u32 from UScalar.eq_of_val_eq u32_max_val]
  step*

theorem wrong_sequence (tick : Tick) (rec : PmaRecord) (required : U32)
    (stale : rec.seq ≠ tick.seq) :
    accept_packet tick rec required = ok (false,tick) := by
  simp only [accept_packet, bne_iff_ne.mpr stale, ite_true]

private theorem tag_budget_step (tick : Tick) (i : Usize) (bound : i.val < 7) :
    (do
      let n ← Array.index_usize tick.remaining i
      if n = 0#u32 then ok (false, tick)
      else
        let m ← n - 1#u32
        let a ← Array.update tick.remaining i m
        ok (true, {tick with remaining := a})) ⦃ r =>
      (r.1 = true ↔ tick.remaining.val[i.val]! ≠ 0#u32) ∧
      r.2.words = tick.words ∧ r.2.seq = tick.seq ∧
      ∀ j : Nat, j < 7 → r.2.remaining.val[j]!.val =
        tick.remaining.val[j]!.val - (if i.val = j then 1 else 0) ⦄ := by
  step*
  all_goals simp_all [global_simps, Array.set_val_eq] ; grind

theorem consume_tag_exact (tick : Tick) (tag : U32) (i : Nat)
    (route : (tag,i) ∈ [(PMA_TAG_SM0,0), (PMA_TAG_SM1,1), (PMA_TAG_SM_L1,2),
      (PMA_TAG_SM_TENSOR,3), (PMA_TAG_FBP,4), (PMA_TAG_FBP_LTS,5), (PMA_TAG_PCIE,6)]) :
    consume_tag tick tag ⦃ r =>
      (r.1 = true ↔ tick.remaining.val[i]! ≠ 0#u32) ∧
      r.2.words = tick.words ∧ r.2.seq = tick.seq ∧
      ∀ j : Nat, j < 7 → r.2.remaining.val[j]!.val =
        tick.remaining.val[j]!.val - (if i = j then 1 else 0) ⦄ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at route
  rcases route with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · unfold PMA_TAG_SM0
    exact tag_budget_step tick 0#usize (by decide)
  · unfold PMA_TAG_SM1
    exact tag_budget_step tick 1#usize (by decide)
  · unfold PMA_TAG_SM_L1
    exact tag_budget_step tick 2#usize (by decide)
  · unfold PMA_TAG_SM_TENSOR
    exact tag_budget_step tick 3#usize (by decide)
  · unfold PMA_TAG_FBP
    exact tag_budget_step tick 4#usize (by decide)
  · unfold PMA_TAG_FBP_LTS
    exact tag_budget_step tick 5#usize (by decide)
  · unfold PMA_TAG_PCIE
    exact tag_budget_step tick 6#usize (by decide)

theorem complete_tick_exact (tick : Tick) :
    complete_tick tick ⦃ b => b = true ↔ ∀ j : Nat, j < 7 → tick.remaining.val[j]! = 0#u32 ⦄ := by
  unfold complete_tick complete_tick_loop
  apply loop.spec_decr_nat (fun i => 7 - i.val)
    (fun i => ∀ j : Nat, j < i.val → tick.remaining.val[j]! = 0#u32)
  · intro i inv
    unfold complete_tick_loop.body
    by_cases hi : i < 7#usize
    · simp only [hi, ite_true]
      step*
      all_goals simp_all [global_simps]; grind
    · simp [hi]
      intro j hj
      simpa using inv j (by scalar_tac)
  · simp

def selectedWord (required : U32) (j : Nat) : Bool :=
  required == 0#u32 || (required &&& (⟨1#32 <<< j⟩ : U32)) != 0#u32

def contribution (required : U32) (delta : Array U32 20#usize) (j : Nat) :=
  if selectedWord required j then delta.val[j]!.val else 0

theorem selective_delta (required x : U32) (i : Usize) (h : i.val < 20) :
    selected_delta required i x =
      ok (if selectedWord required i.val then x else 0#u32) := by
  have shift : 1#u32 <<< i = ok (⟨1#32 <<< i.val⟩ : U32) := by
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
    split
    · rfl
    · scalar_tac
  by_cases zero : required = 0#u32 <;> simp [selected_delta, selectedWord, zero, shift, lift]
  split <;> rfl

set_option maxHeartbeats 1000000 in
theorem partition_sum (tick : Tick) (required : U32) (delta : Array U32 20#usize) :
    accept_packet_loop0 tick required delta 0#usize ⦃ result =>
      result.2.remaining = tick.remaining ∧
      (result.1 = false → ∃ j < 20, 2^32 ≤ tick.words.val[j]!.val + contribution required delta j) ∧
      (result.1 = true → ∀ j < 20, result.2.words.val[j]!.val =
        tick.words.val[j]!.val + contribution required delta j) ⦄ := by
  unfold accept_packet_loop0
  apply loop.spec_decr_nat (fun s => 20 - s.2.val)
    (fun s => s.1.remaining = tick.remaining ∧ ∀ j : Nat, j < 20 → s.1.words.val[j]!.val =
      tick.words.val[j]!.val + (if j < s.2.val then contribution required delta j else 0))
  · rintro ⟨t,i⟩ ⟨same,inv⟩
    dsimp only at inv same
    unfold accept_packet_loop0.body
    by_cases hi : i < 20#usize
    · have bound : i.val < 20 := by scalar_tac
      simp only [hi, ite_true]
      step
      step
      rw [selective_delta _ _ _ bound, bind_ok]
      apply spec_bind (tick_sum_exact _ _)
      intro total ht
      cases total with
      | none =>
        simp only at ht
        simp [same]
        refine ⟨i.val,bound,?_⟩
        have old := inv i.val bound
        simp_all [global_simps, contribution]
        split_ifs at * <;> simp_all
      | some c =>
        simp only at ht
        step*
        simp_all [global_simps, Array.set_val_eq, contribution]
        split_ifs at ht <;> grind
    · simp [hi, same]
      intro j hj
      simpa [show j < i.val by scalar_tac] using inv j hj
  · simp

open CoreModels in
private theorem zero_words :
    core.array.repeat 20#usize core.U32.Insts.CoreCloneClone 0#u32 =
      ok (Array.repeat 20#usize 0#u32) := by
  have h : core.array.repeat 20#usize core.U32.Insts.CoreCloneClone 0#u32
      ⦃ a => a = Array.repeat 20#usize 0#u32 ⦄ := by
    apply StorageProof.triple
    apply core.array.repeat_spec
    intro y
    simp [core.U32.Insts.CoreCloneClone.clone, Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.apply]
  obtain ⟨_,h,rfl⟩ := spec_imp_exists h
  exact h

def budget (req tpcs : U32) : List U32 :=
  let active := fun (mask weight : U32) => if req &&& mask != 0#u32 then weight else 0#u32
  [active 81#u32 tpcs, active 32#u32 tpcs, active 128#u32 tpcs, active 2#u32 tpcs,
   active 1544#u32 1#u32, active 4#u32 1#u32, active 24576#u32 1#u32]

private theorem choose_budget (b : Bool) (x : U32) :
    (if b then ok x else ok 0#u32) = ok (if b then x else 0#u32) := by cases b <;> rfl

theorem initial_budget (seq req tpcs : U32) :
    begin_tick seq req tpcs ⦃ t => t.remaining.val = budget req tpcs ∧
      ∀ j < 20, t.words.val[j]!.val = 0 ⦄ := by
  simp only [begin_tick, lift, bind_ok, zero_words, CoreModels.core.U32.Insts.CoreConvertFromBool.from,
    choose_budget, spec_ok]
  constructor
  · rfl
  · intro j h
    rw [Array.repeat_val, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]; rfl

def tagIndex (tag : U32) (k : Nat) :=
  (tag,k) ∈ [(PMA_TAG_SM0,0), (PMA_TAG_SM1,1), (PMA_TAG_SM_L1,2),
      (PMA_TAG_SM_TENSOR,3), (PMA_TAG_FBP,4), (PMA_TAG_FBP_LTS,5), (PMA_TAG_PCIE,6)]

/-- A history contains one entry per accepted packet in reverse arrival
    order. Its delta is the extracted record decoder's actual output. -/
inductive Accepted (req tpcs seq : U32) : Tick → List (Nat × Array U32 20#usize) → Prop where
  | start {t} (init : begin_tick seq req tpcs = ok t) : Accepted req tpcs seq t []
  | packet {t u history} {rec : PmaRecord} {k d} (prev : Accepted req tpcs seq t history)
      (route : tagIndex rec.tag k)
      (decode : pma_record_apply (Array.repeat 20#usize 0#u32) rec = ok (true,d))
      (run : accept_packet t rec req = ok (true,u)) :
      Accepted req tpcs seq u ((k,d) :: history)

theorem tick_accounting {req tpcs seq : U32} {t history}
    (plan : req ≠ 0#u32) (h : Accepted req tpcs seq t history) :
    (∀ j < 7, t.remaining.val[j]!.val + (history.map Prod.fst).count j =
      (budget req tpcs)[j]!.val) ∧
    (∀ j < 20, t.words.val[j]!.val =
      (history.map fun x => contribution req x.2 j).sum) := by
  induction h with
  | start init =>
    have start := initial_budget seq req tpcs
    rw [init,spec_ok] at start
    exact ⟨fun j _ => by simp [start.1], fun j hj => by rw [start.2 j hj]; rfl⟩
  | @packet t u history rec k d _ route decode run ih =>
    have spend := consume_tag_exact t rec.tag k route
    obtain ⟨⟨b,v⟩,used,can,words,_,left⟩ := spec_imp_exists spend
    unfold accept_packet at run
    split at run
    · simp at run
    cases fits : packet_fits rec req with
    | div | vis => simp [fits] at run
    | ret okFit =>
      cases okFit <;> cases b <;>
        simp only [fits, bind_ok, Bool.false_eq_true, ite_false, bne_iff_ne.mpr plan, ite_true,
          used, zero_words, decode] at run <;> try solve | simp at run
      change accept_packet_loop0 v req d 0#usize = ok (true,u) at run
      have exactSum := partition_sum v req d
      rw [run, spec_ok] at exactSum
      dsimp only at can words left exactSum
      constructor
      · intro j hj
        have old := ih.1 j hj
        rw [exactSum.1, left j hj, List.map_cons, List.count_cons]
        by_cases eq : k = j
        · subst k
          have nz : 0 < t.remaining.val[j]!.val := by
            have ne := can.mp rfl
            scalar_tac
          simp at old nz ⊢; omega
        · simpa [eq] using old
      · intro j hj
        rw [exactSum.2.2 rfl j hj, words, ih.2 j hj]
        simp [Nat.add_comm]

theorem complete_tick_iff_counts {req tpcs seq : U32} {t history}
    (plan : req ≠ 0#u32) (h : Accepted req tpcs seq t history) :
    complete_tick t ⦃ b => b = true ↔ ∀ j < 7,
      (history.map Prod.fst).count j = (budget req tpcs)[j]!.val ⦄ := by
  apply spec_mono (complete_tick_exact t)
  intro b hb
  rw [hb]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have exactCount := (tick_accounting plan h).1 j hj
  constructor
  · intro zero
    simpa [zero] using exactCount
  · intro full
    apply UScalar.eq_of_val_eq
    change _ = 0
    omega

theorem ranked_windows_disjoint (v : Variant) (groups limit : U32)
    (masks : Array U32 32#usize) (r s g p a h q b : U32)
    (left : pmm_stream_tpc_slot groups limit masks r = ok (.Some (g,p,a)))
    (right : pmm_stream_tpc_slot groups limit masks s = ok (.Some (h,q,b)))
    (distinct : r ≠ s) (bank bank' : Bool) :
    let t := match v with | .Hopper | .Gb100 | .Gb202 | .Gb20b => p | _ => a
    let u := match v with | .Hopper | .Gb100 | .Gb202 | .Gb20b => q | _ => b
    let l := if bank then UnitLocation.sm0 g.val t.val else .sm1 g.val t.val
    let k := if bank' then UnitLocation.sm0 h.val u.val else .sm1 h.val u.val
    stream_topology_valid v groups limit ⦃ valid => valid = true →
      unitAddress v l + 0x130 ≤ unitAddress v k ∨ unitAddress v k + 0x130 ≤ unitAddress v l ⦄ := by
  obtain ⟨hg,ht,_,hr⟩ := ranked_bank v groups limit r g p a masks left
  obtain ⟨hh,hu,_,hs⟩ := ranked_bank v groups limit s h q b masks right
  have diff : r.val ≠ s.val := fun eq => distinct (UScalar.eq_of_val_eq eq)
  dsimp only
  apply pairwise_disjoint
  · cases v <;> cases bank <;> exact ⟨hg, ht⟩
  · cases v <;> cases bank' <;> exact ⟨hh, hu⟩
  · cases bank <;> cases bank' <;> simp <;> grind

theorem packet_four_lane_bound (rec : PmaRecord)
    (tag : rec.tag = PMA_TAG_SM1 ∨ rec.tag = PMA_TAG_SM_TENSOR) :
    packet_fits rec 0#u32 ⦃ valid => valid = true ↔
      rec.ev0.val + rec.ev1.val + rec.ev2.val + rec.ev3.val < 2^32 ⦄ := by
  have maxEq : CoreModels.core.num.U32.MAX = 4294967295#u32 := UScalar.eq_of_val_eq u32_max_val
  unfold PMA_TAG_SM1 PMA_TAG_SM_TENSOR at tag
  cases tag with
  | inl tag | inr tag =>
    simp only [packet_fits, tag, maxEq, lift, bind_ok,
      show (502#u32 : U32) = (502#32#uscalar : U32) by rfl,
      show (504#u32 : U32) = (504#32#uscalar : U32) by rfl, bne_self_eq_false, Bool.false_eq_true, ite_false]
    change (do
      let x ← UScalar.cast .U64 rec.ev0 + UScalar.cast .U64 rec.ev1
      let y ← x + UScalar.cast .U64 rec.ev2
      let z ← y + UScalar.cast .U64 rec.ev3
      ok (decide (z <= 4294967295#u64))) ⦃ valid => valid = true ↔
        rec.ev0.val + rec.ev1.val + rec.ev2.val + rec.ev3.val < 2^32 ⦄
    step*

theorem packet_pair_bound (rec : PmaRecord)
    (tag : rec.tag = PMA_TAG_FBP ∨ rec.tag = PMA_TAG_SM_L1) :
    packet_fits rec 0#u32 ⦃ valid => valid = true ↔ rec.ev0.val + rec.ev1.val < 2^32 ⦄ := by
  have maxEq : CoreModels.core.num.U32.MAX = 4294967295#u32 := UScalar.eq_of_val_eq u32_max_val
  unfold PMA_TAG_FBP PMA_TAG_SM_L1 at tag
  cases tag with
  | inl tag | inr tag =>
    simp only [packet_fits, tag, maxEq, lift, bind_ok]
    change (do
      let x ← UScalar.cast .U64 rec.ev0 + UScalar.cast .U64 rec.ev1
      ok (decide (x <= 4294967295#u64))) ⦃ valid => valid = true ↔ rec.ev0.val + rec.ev1.val < 2^32 ⦄
    step*

set_option maxHeartbeats 1500000 in
theorem fbp_directional_packet (rec : PmaRecord) (required : U32)
    (tag : rec.tag = PMA_TAG_FBP) (plan : required ≠ 0#u32)
    (single : required &&& 8#u32 = 0#u32) :
    packet_fits rec required ⦃ valid => valid = true ⦄ := by
  unfold PMA_TAG_FBP at tag
  simp only [packet_fits, tag, lift, bind_ok, bne_iff_ne.mpr plan, single, ite_true,
    show (335#u32 : U32) = (335#32#uscalar : U32) by rfl]
  step*

theorem selected_overflow_iff (tick : Tick) (required : U32) (delta : Array U32 20#usize) :
    accept_packet_loop0 tick required delta 0#usize ⦃ result =>
      result.1 = false ↔ ∃ j < 20, selectedWord required j = true ∧
        2^32 ≤ tick.words.val[j]!.val + delta.val[j]!.val ⦄ := by
  apply spec_mono (partition_sum tick required delta)
  rintro ⟨okBit,t⟩ ⟨_,bad,good⟩
  constructor
  · intro failed
    obtain ⟨j,h,overflow⟩ := bad failed
    have small : tick.words.val[j]!.val < 2^32 := by scalar_tac
    unfold contribution at overflow
    split at overflow
    · exact ⟨j,h,by assumption,overflow⟩
    · omega
  · rintro ⟨j,h,onBit,overflow⟩
    by_contra ne
    have exactSum := good (by simpa using ne) j h
    have small : t.words.val[j]!.val < 2^32 := by scalar_tac
    simp only [contribution,onBit,ite_true] at exactSum
    omega

theorem elapsed_only_fits (tick : Tick) (delta : Array U32 20#usize)
    (fits : tick.words.val[4]!.val + delta.val[4]!.val < 2^32) :
    accept_packet_loop0 tick 16#u32 delta 0#usize ⦃ result =>
      result.1 = true ∧ result.2.words.val[4]!.val =
        tick.words.val[4]!.val + delta.val[4]!.val ⦄ := by
  obtain ⟨r,run,h⟩ := spec_imp_exists (selected_overflow_iff tick 16#u32 delta)
  have totals := partition_sum tick 16#u32 delta
  rw [run,spec_ok] at totals ⊢
  have success : r.1 = true := by
    by_contra ne
    obtain ⟨j,hj,onBit,big⟩ := h.mp (by simpa using ne)
    have wanted : ∀ i : Fin 20, selectedWord 16#u32 i.val = true → i.val = 4 := by decide +kernel
    have eq : j = 4 := wanted ⟨j,hj⟩ onBit
    subst j; omega
  exact ⟨success,totals.2.2 success 4 (by decide)⟩

set_option maxHeartbeats 1500000 in
theorem sm0_independent_words (rec : PmaRecord) (required : U32)
    (tag : rec.tag = PMA_TAG_SM0) : packet_fits rec required ⦃ valid => valid = true ⦄ := by
  unfold PMA_TAG_SM0 at tag
  simp only [packet_fits, tag, lift, bind_ok]
  change (do
    let _ ← UScalar.cast .U64 rec.ev0 + UScalar.cast .U64 rec.ev1
    ok true) ⦃ valid => valid = true ⦄
  step*

end PmStreamProof
