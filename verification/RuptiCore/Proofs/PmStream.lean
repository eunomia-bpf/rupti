import RuptiCore.Extraction

open Aeneas Aeneas.Std RustM WP rupti_core
set_option maxHeartbeats 1000000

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
        (v = .Gb100 ∨ v = .Gb202 ∨ v = .Gb20b) ⦄ := by
  unfold pm_periodic_ticks pm_interval_valid
  by_cases hlo : interval_ns ≥ 50000#u64
  · by_cases hhi : interval_ns ≤ 1000000#u64
    · cases v <;> simp only [hlo, hhi, decide_true, ↓reduceIte, bind_ok]
      · simp [global_simps]
      · simp [global_simps]
      · simp [global_simps]
      · simp [global_simps]
      · simp [global_simps]
      · simp [global_simps]
      · step*
        intro t ht; cases ht
        refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp⟩
      · step*
        intro t ht; cases ht
        refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp⟩
      · step*
        intro t ht; cases ht
        refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by simp⟩
    · cases v <;> simp [hlo, hhi, global_simps]
  · cases v <;> simp [hlo, global_simps]

private def setupOk (i off val mask : U32) : Prop :=
  i.val < 35 ∧ off.val % 4 = 0 ∧ off.val + 4 ≤ 0x2000000 ∧
  mask ≠ 0#u32 ∧
  (mask = CoreModels.core.num.U32.MAX ∨
   (val = 0#u32 ∧ mask = 1#u32) ∨
   (val = 1#u32 ∧ mask = 1#u32) ∨
   (val = 0x00100000#u32 ∧ mask = 0x00100000#u32))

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
      have hmax_ne : CoreModels.core.num.U32.MAX ≠ 0#u32 := by decide
      split
      all_goals
        first
        | (simp [setupOk]; decide)
        | simp [global_simps]
        | (step*; simp [setupOk]; decide)
        | (step*; intro off val mask h; cases h;
           exact ⟨by decide, by omega, by omega, hmax_ne, Or.inl rfl⟩)

theorem pm_periodic_stop_write_spec (v : Variant) (i : U32) :
    pm_periodic_stop_write v i ⦃ r =>
      ∀ off val mask, r = .Some (off, val, mask) →
        i.val < 2 ∧ off.val % 4 = 0 ∧ off.val + 4 ≤ 0x2000000 ∧
        val = 0#u32 ∧ mask = 1#u32 ∧
        (v = .Gb100 ∨ v = .Gb202 ∨ v = .Gb20b) ⦄ := by
  unfold pm_periodic_stop_write
  cases v
  · simp [global_simps]
  · simp [global_simps]
  · simp [global_simps]
  · simp [global_simps]
  · simp [global_simps]
  · simp [global_simps]
  · dsimp only; split <;> first | (simp [global_simps]; done) | (simp [global_simps]; decide)
  · dsimp only; split <;> first | (simp [global_simps]; done) | (simp [global_simps]; decide)
  · dsimp only; split <;> first | (simp [global_simps]; done) | (simp [global_simps]; decide)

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
          rec.tag = PMA_TAG_FBP ∨ rec.tag = PMA_TAG_SYS)) ⦄ := by
  unfold pma_record_apply
  step*

end PmStreamProof
