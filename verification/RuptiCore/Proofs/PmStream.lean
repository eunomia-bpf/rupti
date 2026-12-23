import RuptiCore.Extraction

open Aeneas Aeneas.Std RustM WP rupti_core
set_option maxHeartbeats 2000000

namespace PmStreamProof
open pma

private lemma pmm_domains_bounds (v : Variant) :
    pmm_domains v ⦃ r =>
      (v = .Legacy ↔ r = .None) ∧
      ∀ a, r = .Some a →
        (a.val[0]'(by simp [a.property])).val % 4 = 0 ∧ (a.val[0]'(by simp [a.property])).val + 0x130 ≤ 0x2000000 ∧
        (a.val[1]'(by simp [a.property])).val % 4 = 0 ∧ (a.val[1]'(by simp [a.property])).val + 0x130 ≤ 0x2000000 ∧
        (a.val[2]'(by simp [a.property])).val % 4 = 0 ∧ (a.val[2]'(by simp [a.property])).val + 0x130 ≤ 0x2000000 ∧
        (a.val[3]'(by simp [a.property])).val % 4 = 0 ∧ (a.val[3]'(by simp [a.property])).val + 0x130 ≤ 0x2000000 ⦄ := by
  cases v <;> simp [pmm_domains, global_simps]

theorem max_warps_per_sm_spec (v : Variant) :
    max_warps_per_sm v ⦃ w =>
      (v = .Legacy → w = 0#u32) ∧ (v ≠ .Legacy → 32 ≤ w.val ∧ w.val ≤ 64) ⦄ := by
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
    obtain ⟨h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b⟩ := hdoms d rfl
    simp only [CoreModels.core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, bind_ok]
    step; step; step; step
    have hsm0b : sm0.val + 0x130 ≤ 0x2000000 := by rw [sm0_post1]; exact h0b
    have hsm1b : sm1.val + 0x130 ≤ 0x2000000 := by rw [sm1_post1]; exact h1b
    have hfbpb : fbp.val + 0x130 ≤ 0x2000000 := by rw [fbp_post1]; exact h2b
    have hsysb : sys.val + 0x130 ≤ 0x2000000 := by rw [sys_post1]; exact h3b
    have hsm0a : sm0.val % 4 = 0 := by rw [sm0_post1]; exact h0a
    have hsm1a : sm1.val % 4 = 0 := by rw [sm1_post1]; exact h1a
    have hfbpa : fbp.val % 4 = 0 := by rw [fbp_post1]; exact h2a
    have hsysa : sys.val % 4 = 0 := by rw [sys_post1]; exact h3a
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
        50000 ≤ interval_ns.val ∧ interval_ns.val ≤ 1000000 ∧
        t.val = interval_ns.val * 108 / 1000 ∧
        5400 ≤ t.val ∧ t.val ≤ 108000 ∧
        (v = .Hopper ∨ v = .Ada ∨ v = .Gb100 ∨ v = .Gb202 ∨ v = .Gb20b) ⦄ := by
  unfold pm_periodic_ticks pm_interval_valid
  by_cases hlo : interval_ns ≥ 50000#u64
  · by_cases hhi : interval_ns ≤ 1000000#u64
    · cases v <;> simp only [hlo, hhi, decide_true, ↓reduceIte, bind_ok]
      · simp [global_simps]
      · simp [global_simps]
      · simp [global_simps]
      · simp [global_simps]
      · step*; intro t ht; cases ht
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp⟩
      · step*; intro t ht; cases ht
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp⟩
      · step*; intro t ht; cases ht
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp⟩
      · step*; intro t ht; cases ht
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp⟩
      · step*; intro t ht; cases ht
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp⟩
    · cases v <;> simp [hlo, hhi, global_simps]
  · cases v <;> simp [hlo, global_simps]

private def setupOk (i off val mask : U32) : Prop :=
  i.val < 39 ∧ off.val % 4 = 0 ∧ off.val + 4 ≤ 0x2000000 ∧
  mask ≠ 0#u32 ∧
  (mask = CoreModels.core.num.U32.MAX ∨
   (val = 0#u32 ∧ mask = 1#u32) ∨
   (val = 1#u32 ∧ mask = 1#u32) ∨
   (val = 0x00100000#u32 ∧ mask = 0x00100000#u32) ∨
   (val = 0x00001700#u32 ∧ mask = 0x00003f00#u32))

private lemma setupOk_max (i off val : U32)
    (hi : i.val < 39) (ha : off.val % 4 = 0) (hb : off.val + 4 ≤ 0x2000000) :
    setupOk i off val CoreModels.core.num.U32.MAX :=
  ⟨hi, ha, hb, by decide, Or.inl rfl⟩

private lemma setup_hopper_arm (t : U64) (sm0 sm1 fbp sys i : U32)
    (hsm0a : sm0.val % 4 = 0) (hsm0b : sm0.val + 0x130 ≤ 0x2000000)
    (hsm1a : sm1.val % 4 = 0) (hsm1b : sm1.val + 0x130 ≤ 0x2000000)
    (hfbpa : fbp.val % 4 = 0) (hfbpb : fbp.val + 0x130 ≤ 0x2000000)
    (hsysa : sys.val % 4 = 0) (hsysb : sys.val + 0x130 ≤ 0x2000000) :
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
      | 26#uscalar => do let i1 ← sm0 + 264#u32; ok (CoreModels.core.option.Option.Some (i1, 67108864#u32, CoreModels.core.num.U32.MAX))
      | 27#uscalar => do let i1 ← sm0 + 296#u32; ok (CoreModels.core.option.Option.Some (i1, 1013#u32, CoreModels.core.num.U32.MAX))
      | 28#uscalar => do let i1 ← sm0 + 156#u32; ok (CoreModels.core.option.Option.Some (i1, 5#u32, CoreModels.core.num.U32.MAX))
      | 29#uscalar => do let i1 ← sm1 + 264#u32; ok (CoreModels.core.option.Option.Some (i1, 67108864#u32, CoreModels.core.num.U32.MAX))
      | 30#uscalar => do let i1 ← sm1 + 296#u32; ok (CoreModels.core.option.Option.Some (i1, 1014#u32, CoreModels.core.num.U32.MAX))
      | 31#uscalar => do let i1 ← sm1 + 156#u32; ok (CoreModels.core.option.Option.Some (i1, 5#u32, CoreModels.core.num.U32.MAX))
      | 32#uscalar => do let i1 ← fbp + 264#u32; ok (CoreModels.core.option.Option.Some (i1, 67108864#u32, CoreModels.core.num.U32.MAX))
      | 33#uscalar => do let i1 ← fbp + 296#u32; ok (CoreModels.core.option.Option.Some (i1, 1359#u32, CoreModels.core.num.U32.MAX))
      | 34#uscalar => do let i1 ← fbp + 156#u32; ok (CoreModels.core.option.Option.Some (i1, 5#u32, CoreModels.core.num.U32.MAX))
      | 35#uscalar => do let i1 ← sys + 264#u32; ok (CoreModels.core.option.Option.Some (i1, 67108864#u32, CoreModels.core.num.U32.MAX))
      | 36#uscalar => do let i1 ← sys + 296#u32; ok (CoreModels.core.option.Option.Some (i1, 1012#u32, CoreModels.core.num.U32.MAX))
      | 37#uscalar => do let i1 ← sys + 156#u32; ok (CoreModels.core.option.Option.Some (i1, 5#u32, CoreModels.core.num.U32.MAX))
      | 38#uscalar => ok (CoreModels.core.option.Option.Some (2401940#u32, 1#u32, 1#u32))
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
  · step*; intro off val mask h; cases h; apply setupOk_max <;> first | decide | omega
  · step*; intro off val mask h; cases h; apply setupOk_max <;> first | decide | omega
  · step*; intro off val mask h; cases h; apply setupOk_max <;> first | decide | omega
  · step*; intro off val mask h; cases h; apply setupOk_max <;> first | decide | omega
  · step*; intro off val mask h; cases h; apply setupOk_max <;> first | decide | omega
  · step*; intro off val mask h; cases h; apply setupOk_max <;> first | decide | omega
  · step*; intro off val mask h; cases h; apply setupOk_max <;> first | decide | omega
  · step*; intro off val mask h; cases h; apply setupOk_max <;> first | decide | omega
  · step*; intro off val mask h; cases h; apply setupOk_max <;> first | decide | omega
  · step*; intro off val mask h; cases h; apply setupOk_max <;> first | decide | omega
  · step*; intro off val mask h; cases h; apply setupOk_max <;> first | decide | omega
  · step*; intro off val mask h; cases h; apply setupOk_max <;> first | decide | omega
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

private lemma setup_blackwell_arm (t : U64) (sm0 sm1 fbp sys i : U32)
    (hsm0a : sm0.val % 4 = 0) (hsm0b : sm0.val + 0x130 ≤ 0x2000000)
    (hsm1a : sm1.val % 4 = 0) (hsm1b : sm1.val + 0x130 ≤ 0x2000000)
    (hfbpa : fbp.val % 4 = 0) (hfbpb : fbp.val + 0x130 ≤ 0x2000000)
    (hsysa : sys.val % 4 = 0) (hsysb : sys.val + 0x130 ≤ 0x2000000) :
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
      | 21#uscalar => do let i1 ← sm0 + 264#u32; ok (CoreModels.core.option.Option.Some (i1, 67108864#u32, CoreModels.core.num.U32.MAX))
      | 22#uscalar => do let i1 ← sm0 + 296#u32; ok (CoreModels.core.option.Option.Some (i1, 1013#u32, CoreModels.core.num.U32.MAX))
      | 23#uscalar => do let i1 ← sm0 + 156#u32; ok (CoreModels.core.option.Option.Some (i1, 5#u32, CoreModels.core.num.U32.MAX))
      | 24#uscalar => do let i1 ← sm1 + 264#u32; ok (CoreModels.core.option.Option.Some (i1, 67108864#u32, CoreModels.core.num.U32.MAX))
      | 25#uscalar => do let i1 ← sm1 + 296#u32; ok (CoreModels.core.option.Option.Some (i1, 1014#u32, CoreModels.core.num.U32.MAX))
      | 26#uscalar => do let i1 ← sm1 + 156#u32; ok (CoreModels.core.option.Option.Some (i1, 5#u32, CoreModels.core.num.U32.MAX))
      | 27#uscalar => do let i1 ← fbp + 264#u32; ok (CoreModels.core.option.Option.Some (i1, 67108864#u32, CoreModels.core.num.U32.MAX))
      | 28#uscalar => do let i1 ← fbp + 296#u32; ok (CoreModels.core.option.Option.Some (i1, 1359#u32, CoreModels.core.num.U32.MAX))
      | 29#uscalar => do let i1 ← fbp + 156#u32; ok (CoreModels.core.option.Option.Some (i1, 5#u32, CoreModels.core.num.U32.MAX))
      | 30#uscalar => do let i1 ← sys + 264#u32; ok (CoreModels.core.option.Option.Some (i1, 67108864#u32, CoreModels.core.num.U32.MAX))
      | 31#uscalar => do let i1 ← sys + 296#u32; ok (CoreModels.core.option.Option.Some (i1, 1012#u32, CoreModels.core.num.U32.MAX))
      | 32#uscalar => do let i1 ← sys + 156#u32; ok (CoreModels.core.option.Option.Some (i1, 5#u32, CoreModels.core.num.U32.MAX))
      | 33#uscalar => ok (CoreModels.core.option.Option.Some (2820644#u32, 1#u32, 1#u32))
      | 34#uscalar => ok (CoreModels.core.option.Option.Some (2822428#u32, 1#u32, 1#u32))
      | _ => ok CoreModels.core.option.Option.None)
    ⦃ r => ∀ off val mask, r = .Some (off, val, mask) → setupOk i off val mask ⦄ := by
  split
  all_goals
    first
    | (simp [global_simps]; done)
    | (simp [global_simps, setupOk]; decide)
    | (step*; intro off val mask h; cases h; apply setupOk_max <;> first | decide | omega)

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
    apply spec_bind (pmm_domains_bounds v)
    intro doms ⟨_, hdoms⟩
    cases doms with
    | none =>
      simp [CoreModels.core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
        CoreModels.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
        global_simps]
    | some d =>
      obtain ⟨h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b⟩ := hdoms d rfl
      simp only [CoreModels.core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, bind_ok]
      step; step; step; step
      have hsm0a : sm0.val % 4 = 0 := by rw [sm0_post1]; exact h0a
      have hsm0b : sm0.val + 0x130 ≤ 0x2000000 := by rw [sm0_post1]; exact h0b
      have hsm1a : sm1.val % 4 = 0 := by rw [sm1_post1]; exact h1a
      have hsm1b : sm1.val + 0x130 ≤ 0x2000000 := by rw [sm1_post1]; exact h1b
      have hfbpa : fbp.val % 4 = 0 := by rw [fbp_post1]; exact h2a
      have hfbpb : fbp.val + 0x130 ≤ 0x2000000 := by rw [fbp_post1]; exact h2b
      have hsysa : sys.val % 4 = 0 := by rw [sys_post1]; exact h3a
      have hsysb : sys.val + 0x130 ≤ 0x2000000 := by rw [sys_post1]; exact h3b
      cases v <;> dsimp only
      · simp [global_simps]
      · simp [global_simps]
      · simp [global_simps]
      · simp [global_simps]
      · exact setup_hopper_arm t sm0 sm1 fbp sys i hsm0a hsm0b hsm1a hsm1b hfbpa hfbpb hsysa hsysb
      · exact setup_hopper_arm t sm0 sm1 fbp sys i hsm0a hsm0b hsm1a hsm1b hfbpa hfbpb hsysa hsysb
      · exact setup_blackwell_arm t sm0 sm1 fbp sys i hsm0a hsm0b hsm1a hsm1b hfbpa hfbpb hsysa hsysb
      · exact setup_blackwell_arm t sm0 sm1 fbp sys i hsm0a hsm0b hsm1a hsm1b hfbpa hfbpb hsysa hsysb
      · exact setup_blackwell_arm t sm0 sm1 fbp sys i hsm0a hsm0b hsm1a hsm1b hfbpa hfbpb hsysa hsysb

theorem pm_periodic_start_index_spec (v : Variant) :
    pm_periodic_start_index v ⦃ r =>
      (r = .None ↔ v = .Legacy ∨ v = .Volta ∨ v = .Turing ∨ v = .Ampere) ∧
      ∀ idx, r = .Some idx →
        ((v = .Gb100 ∨ v = .Gb202 ∨ v = .Gb20b) ∧ idx = 33#u32) ∨
        ((v = .Hopper ∨ v = .Ada) ∧ idx = 38#u32) ⦄ := by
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
  · split <;> simp [global_simps] <;> decide
  · split <;> simp [global_simps] <;> decide
  · split <;> simp [global_simps] <;> decide
  · split <;> simp [global_simps] <;> decide
  · split <;> simp [global_simps] <;> decide

theorem pmm_unit_mux_write_spec (v : Variant) (i : U32) :
    pmm_unit_mux_write v i ⦃ r =>
      ∀ off val mask, r = .Some (off, val, mask) →
        i.val < 7 ∧ off.val % 4 = 0 ∧ off.val + 4 ≤ 0x2000000 ∧
        mask ≠ 0#u32 ∧ (val.bv &&& ~~~mask.bv) = 0#32 ⦄ := by
  unfold pmm_unit_mux_write
  cases v <;> dsimp only
  · simp [global_simps]
  · simp [global_simps]
  · simp [global_simps]
  · split <;> simp [global_simps]; decide
  · split <;> simp [global_simps]; decide
  · split <;> simp [global_simps]; decide
  · split <;> simp [global_simps] <;> decide
  · split <;> simp [global_simps] <;> decide
  · split <;> simp [global_simps] <;> decide

theorem pmm_tpc_mux_write_spec (v : Variant) (phys_tpc : U32) (slot : U32) :
    pmm_tpc_mux_write v phys_tpc slot ⦃ r =>
      ∀ off val mask, r = .Some (off, val, mask) →
        phys_tpc.val < 16 ∧ slot.val < 6 ∧
        off.val % 4 = 0 ∧ off.val + 4 ≤ 0x2000000 ∧
        mask = 0x00ffffff#u32 ∧ (val.bv &&& ~~~mask.bv) = 0#32 ⦄ := by
  unfold pmm_tpc_mux_write
  by_cases hp : phys_tpc ≥ 16#u32
  · simp [hp, global_simps]
  · simp only [hp, ↓reduceIte]
    by_cases hs : slot ≥ 6#u32
    · simp [hs, global_simps]
    · simp only [hs, ↓reduceIte]
      have hplt : phys_tpc.val < 16 := by scalar_tac
      have hslt : slot.val < 6 := by scalar_tac
      have hval :
          (match slot with
            | 0#uscalar => ok 11633281#u32
            | 1#uscalar => ok 11665025#u32
            | 2#uscalar => ok 11634305#u32
            | 3#uscalar => ok 11635329#u32
            | 4#uscalar => ok 11634049#u32
            | _ => ok 11635073#u32) ⦃ val => (val.bv &&& ~~~(16777215#u32).bv) = 0#32 ⦄ := by
        split <;> simp [global_simps]
      apply spec_bind hval
      intro val hval_ok
      cases v
      · simp [global_simps]
      · simp [global_simps]
      · simp [global_simps]
      · simp [global_simps]
      · step*; intro off v' mask h; cases h; exact ⟨hplt, hslt, by scalar_tac, by scalar_tac, rfl, hval_ok⟩
      · step*; intro off v' mask h; cases h; exact ⟨hplt, hslt, by scalar_tac, by scalar_tac, rfl, hval_ok⟩
      · step*; intro off v' mask h; cases h; exact ⟨hplt, hslt, by scalar_tac, by scalar_tac, rfl, hval_ok⟩
      · step*; intro off v' mask h; cases h; exact ⟨hplt, hslt, by scalar_tac, by scalar_tac, rfl, hval_ok⟩
      · step*; intro off v' mask h; cases h; exact ⟨hplt, hslt, by scalar_tac, by scalar_tac, rfl, hval_ok⟩

theorem pmm_stream_unit_spec (v : Variant) (slot : U32) :
    pmm_stream_unit v slot ⦃ r =>
      ∀ base profile tag, r = .Some (base, profile, tag) →
        slot.val < 14 ∧ base.val % 4 = 0 ∧ base.val + 0x130 ≤ 0x2000000 ∧
        profile.val < 12 ∧ tag.val ≤ 0x0fff ⦄ := by
  unfold pmm_stream_unit
  cases v <;> dsimp only
  · simp [global_simps]
  · simp [global_simps]
  · simp [global_simps]
  · simp [global_simps]
  · split <;> first | (simp [global_simps]; done) | (simp [global_simps]; decide) | (step*; intro b p t h; cases h; exact ⟨by decide, by omega, by omega, by decide, by decide⟩)
  · split <;> first | (simp [global_simps]; done) | (simp [global_simps]; decide) | (step*; intro b p t h; cases h; exact ⟨by decide, by omega, by omega, by decide, by decide⟩)
  · split <;> first | (simp [global_simps]; done) | (simp [global_simps]; decide) | (step*; intro b p t h; cases h; exact ⟨by decide, by omega, by omega, by decide, by decide⟩)
  · split <;> first | (simp [global_simps]; done) | (simp [global_simps]; decide) | (step*; intro b p t h; cases h; exact ⟨by decide, by omega, by omega, by decide, by decide⟩)
  · split <;> first | (simp [global_simps]; done) | (simp [global_simps]; decide) | (step*; intro b p t h; cases h; exact ⟨by decide, by omega, by omega, by decide, by decide⟩)

theorem pmm_stream_slot_tpc_spec (slot : U32) :
    pmm_stream_slot_tpc slot ⦃ r =>
      (r = .None ↔ slot.val ≥ 10) ∧
      ∀ t, r = .Some t → slot.val < 10 ∧ t.val < 6 ⦄ := by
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
  · simp [global_simps]; decide
  · rename_i _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp [global_simps]
    by_contra hlt
    have hv : slot.val < 10 := by omega
    have hcases :
        slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 ∨ slot.val = 3 ∨ slot.val = 4 ∨
        slot.val = 5 ∨ slot.val = 6 ∨ slot.val = 7 ∨ slot.val = 8 ∨ slot.val = 9 := by omega
    rcases hcases with he | he | he | he | he | he | he | he | he | he
    · exact h0 (UScalar.eq_of_val_eq he)
    · exact h1 (UScalar.eq_of_val_eq he)
    · exact h2 (UScalar.eq_of_val_eq he)
    · exact h3 (UScalar.eq_of_val_eq he)
    · exact h4 (UScalar.eq_of_val_eq he)
    · exact h5 (UScalar.eq_of_val_eq he)
    · exact h6 (UScalar.eq_of_val_eq he)
    · exact h7 (UScalar.eq_of_val_eq he)
    · exact h8 (UScalar.eq_of_val_eq he)
    · exact h9 (UScalar.eq_of_val_eq he)

private lemma metric_value_total (profile tag i : U32) :
    (match i with
      | 0#uscalar => ok 0#u32
      | 1#uscalar => ok 1#u32
      | 2#uscalar => ok 0#u32
      | 3#uscalar => ok 0#u32
      | 4#uscalar => ok 0#u32
      | 5#uscalar => ok 0#u32
      | 6#uscalar => ok 256#u32
      | 7#uscalar => ok 134217728#u32
      | 8#uscalar => ok 167772160#u32
      | 9#uscalar =>
        match profile with
        | 1#uscalar => ok 33554432#u32 | 3#uscalar => ok 33554432#u32
        | 4#uscalar => ok 33554432#u32 | 8#uscalar => ok 33554432#u32
        | 10#uscalar => ok 33554432#u32 | 11#uscalar => ok 33554432#u32
        | 9#uscalar => ok 100663296#u32 | _ => ok 0#u32
      | 10#uscalar =>
        match profile with
        | 1#uscalar => ok 50331648#u32 | 3#uscalar => ok 50331648#u32
        | 8#uscalar => ok 50331648#u32 | 11#uscalar => ok 50331648#u32
        | _ => ok 0#u32
      | 11#uscalar =>
        match profile with
        | 1#uscalar => ok 67108864#u32 | 3#uscalar => ok 67108864#u32 | _ => ok 0#u32
      | 12#uscalar =>
        match profile with
        | 1#uscalar => ok 83886080#u32 | 3#uscalar => ok 83886080#u32 | _ => ok 0#u32
      | 13#uscalar =>
        match profile with
        | 0#uscalar => ok 202375231#u32 | 1#uscalar => ok 524289#u32
        | 3#uscalar => ok 524289#u32 | 4#uscalar => ok 524289#u32
        | 8#uscalar => ok 524289#u32 | 10#uscalar => ok 524289#u32
        | 11#uscalar => ok 524289#u32 | 2#uscalar => ok 202375199#u32
        | _ =>
          if 5#u32 <= profile then
            if profile <= 7#u32 then ok 202375183#u32 else ok 1048591#u32
          else ok 1048591#u32
      | 14#uscalar =>
        match profile with
        | 1#uscalar => ok 34078721#u32 | 3#uscalar => ok 34078721#u32
        | 8#uscalar => ok 34078721#u32 | 11#uscalar => ok 34078721#u32
        | 2#uscalar => ok 204996639#u32
        | _ =>
          if 5#u32 <= profile then
            if profile <= 7#u32 then ok 204472335#u32 else ok 0#u32
          else ok 0#u32
      | 15#uscalar =>
        match profile with
        | 1#uscalar => ok 67633153#u32 | 3#uscalar => ok 67633153#u32
        | _ =>
          if 5#u32 <= profile then
            if profile <= 7#u32 then ok 206569487#u32 else ok 0#u32
          else ok 0#u32
      | 16#uscalar =>
        match profile with
        | 1#uscalar => ok 101187585#u32 | 3#uscalar => ok 101187585#u32
        | _ =>
          if 5#u32 <= profile then
            if profile <= 7#u32 then ok 208666639#u32 else ok 0#u32
          else ok 0#u32
      | 17#uscalar =>
        match profile with
        | 0#uscalar => ok 7452#u32 | 2#uscalar => ok 2459013258#u32
        | 5#uscalar => ok 1583176795#u32 | 6#uscalar => ok 1667391840#u32
        | 7#uscalar => ok 1498961750#u32 | 9#uscalar => ok 28#u32 | _ => ok 0#u32
      | 18#uscalar =>
        match profile with
        | 1#uscalar => ok 65280#u32 | 3#uscalar => ok 65280#u32
        | 8#uscalar => ok 65280#u32 | 11#uscalar => ok 65280#u32 | _ => ok 0#u32
      | 19#uscalar =>
        match profile with
        | 2#uscalar => ok 38035#u32 | 5#uscalar => ok 1852664939#u32
        | 6#uscalar => ok 1936879984#u32 | 7#uscalar => ok 1768449894#u32 | _ => ok 0#u32
      | 20#uscalar =>
        match profile with
        | 1#uscalar => ok 65280#u32 | 3#uscalar => ok 65280#u32 | _ => ok 0#u32
      | 21#uscalar =>
        match profile with
        | 0#uscalar => ok 454695192#u32 | 1#uscalar => ok 2222220372#u32
        | 2#uscalar => ok 2307426182#u32 | 3#uscalar => ok 2138005327#u32
        | 4#uscalar => ok 174#u32 | 5#uscalar => ok 1313688651#u32
        | 6#uscalar => ok 1397903696#u32 | 7#uscalar => ok 1229473606#u32
        | 8#uscalar => ok 5910#u32 | 9#uscalar => ok 421009174#u32
        | 10#uscalar => ok 28#u32 | _ => ok 22872#u32
      | 22#uscalar =>
        match profile with
        | 1#uscalar => ok 65280#u32 | 3#uscalar => ok 65280#u32
        | 4#uscalar => ok 65280#u32 | 8#uscalar => ok 65280#u32
        | 9#uscalar => ok 65280#u32 | 10#uscalar => ok 65280#u32
        | 11#uscalar => ok 65280#u32 | _ => ok 0#u32
      | 23#uscalar =>
        match profile with
        | 5#uscalar => ok 2122153083#u32 | 6#uscalar => ok 2206368128#u32
        | 7#uscalar => ok 2037938038#u32 | _ => ok 0#u32
      | 24#uscalar =>
        match profile with
        | 1#uscalar => ok 65280#u32 | 3#uscalar => ok 65280#u32 | _ => ok 0#u32
      | 25#uscalar => ok 2#u32
      | 26#uscalar => ok 67108864#u32
      | 27#uscalar => ok tag
      | _ => ok 5#u32) ⦃ _ => True ⦄ := by
  split <;> first
    | (split <;> first | (split_ifs <;> simp [global_simps]) | simp [global_simps])
    | simp [global_simps]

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
    ⦃ o => o.val % 4 = 0 ∧ o.val + 4 ≤ 0x130 ⦄ := by
  split <;> simp [global_simps]

theorem pmm_metric_program_write_spec (base profile tag i : U32) :
    pmm_metric_program_write base profile tag i ⦃ r =>
      ∀ off val, r = .Some (off, val) →
        base.val % 4 = 0 ∧ base.val + 0x130 ≤ 4294967295 ∧
        profile.val < 12 ∧ tag.val ≤ 0x0fff ∧ i.val < 29 ∧
        off.val % 4 = 0 ∧ base.val ≤ off.val ∧ off.val + 4 ≤ base.val + 0x130 ⦄ := by
  unfold pmm_metric_program_write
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
            apply spec_bind (metric_value_total profile tag i)
            intro value _
            apply spec_bind (metric_offset_bounds i)
            intro offset ⟨ho1, ho2⟩
            step*
            intro off val h; cases h
            exact ⟨hbase_mod, hbase_hi, hprof, htag, hilt, by omega, by omega, by omega⟩

theorem decode_pma_packet_spec (w : Array U32 8#usize) :
    decode_pma_packet w ⦃ r =>
      (r.kind = 0#u8 ∨ r.kind = 1#u8 ∨ r.kind = 2#u8) ∧
      (r.kind = 1#u8 → r.tag = 255#u32) ∧
      (r.kind = 2#u8 → r.tag.val < 4096) ⦄ := by
  unfold decode_pma_packet
  step*

theorem pma_record_apply_spec (acc : Array U32 20#usize) (rec : PmaRecord) :
    pma_record_apply acc rec ⦃ p =>
      p.1 = true ↔
        (rec.kind = 2#u8 ∧
         (rec.tag = PMA_TAG_SM0 ∨ rec.tag = PMA_TAG_SM1 ∨
          rec.tag = PMA_TAG_SM_L1 ∨ rec.tag = PMA_TAG_SM_TENSOR ∨
          rec.tag = PMA_TAG_SM_ACTIVE ∨ rec.tag = PMA_TAG_SM_STALL_LSB ∨
          rec.tag = PMA_TAG_SM_STALL_WAIT ∨ rec.tag = PMA_TAG_SM_STALL_BAR ∨
          rec.tag = PMA_TAG_SM_STALL_SSB ∨ rec.tag = PMA_TAG_SM_STALL_MATH ∨
          rec.tag = PMA_TAG_FBP ∨ rec.tag = PMA_TAG_FBP_LTS ∨
          rec.tag = PMA_TAG_FBP_LTS_HIT ∨ rec.tag = PMA_TAG_SYS)) ⦄ := by
  unfold pma_record_apply CoreModels.core.num.U32.wrapping_add CoreModels.rust_primitives.arithmetic.wrapping_add_u32
  step*

end PmStreamProof

