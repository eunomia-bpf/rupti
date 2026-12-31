import Rupti.Proofs.Rm
import Rupti.Extraction
import Rupti.Proofs.RingAtomicFfi
import Rupti.Proofs.RmGraphFfi
import Rupti.Proofs.Completeness

open CoreModels Aeneas Aeneas.Std RustM WP rupti
set_option maxHeartbeats 3000000
namespace ProfilerFfiProof

private theorem i32_val_ne_zero {x : I32} (h : x ≠ 0#i32) : x.val ≠ 0 :=
  fun h0 => h (by scalar_tac)

private theorem u32_val_ne_of_ne {x y : U32} (h : x ≠ y) : x.val ≠ y.val :=
  fun h0 => h (by scalar_tac)

structure ProfLog where
  freeRc : I32
  allocPmRc : I32
  permRc : I32
  permVals : Array U8 3#usize
  stopRc : I32
  startStepRc : U8 → I32
  startChan : U32
  updateRc : I32
  creditsRc : I32
  creditsStatus : U8
  batchRc : I32
  fecsEnRc : I32
  allocFecsRc : I32
  bindFecsRc : I32
  mapIoctlRc : I32
  mapLinear : U64
  unmapIoctlRc : I32
  mmapRc : I32
  mmapAddr : Usize
  munmapRc : I32
  archRc : I32
  archInfo : Array U32 4#usize
  grRc : I32
  maxTpc : U32
  smPerTpc : U32
  gpcMaskRc : I32
  gpcMask : U32
  tpcMaskRc : I32
  tpcMask : U32
  poolsRc : I32
  pools : rm_proto.CreditPools
  mapCreditRc : I32
  mapCredit : rm_proto.CreditMapping
  totalCreditsRc : I32
  totalCredits : U32
  frees : Nat
  fences : Nat
  munmaps : Nat
  unmapIoctls : Nat
  batches : Nat
  stops : Nat
  starts : Nat

def profLogInst : profiler_ops.ProfilerOs ProfLog where
  rm_free s _ := ok (s.freeRc, { s with frees := s.frees + 1 })
  rm_alloc_pm s _ _ _ _ := ok (s.allocPmRc, s)
  rm_cmd_perm s _ := ok ((s.permRc, s.permVals), s)
  rm_cmd_stop_step s _ _ _ _ := ok (s.stopRc, { s with stops := s.stops + 1 })
  rm_cmd_start_step s _ idx _ st _ := ok ((s.startStepRc idx, s.startChan), { s with starts := s.starts + 1 }, st)
  rm_cmd_update s _ c := ok (s.updateRc, s, c)
  rm_cmd_credits s _ cr := ok (s.creditsRc, s, { cr with status := s.creditsStatus })
  rm_cmd_batch s _ b := ok (s.batchRc, { s with batches := s.batches + 1 }, b)
  rm_cmd_fecs_enable s _ _ := ok (s.fecsEnRc, s)
  rm_alloc_fecs s _ b := ok (s.allocFecsRc, s, b)
  rm_bind_fecs s _ _ b := ok (s.bindFecsRc, s, b)
  rm_map_ioctl s _ m := ok (s.mapIoctlRc, s, { m with linear := s.mapLinear })
  rm_unmap_ioctl s _ u := ok (s.unmapIoctlRc, { s with unmapIoctls := s.unmapIoctls + 1 }, u)
  mmap_ro s _ _ := ok ((s.mmapRc, s.mmapAddr), s)
  munmap s _ _ := ok (s.munmapRc, { s with munmaps := s.munmaps + 1 })
  acquire_fence s := ok { s with fences := s.fences + 1 }
  rm_arch_info s _ := ok ((s.archRc, s.archInfo), s)
  rm_gr_info s _ := ok ((s.grRc, s.maxTpc, s.smPerTpc), s)
  rm_gpc_mask s _ := ok ((s.gpcMaskRc, s.gpcMask), s)
  rm_tpc_mask s _ _ := ok ((s.tpcMaskRc, s.tpcMask), s)
  rm_credit_pools s _ := ok ((s.poolsRc, s.pools), s)
  rm_credit_mapping s _ _ := ok (s.mapCreditRc, s, s.mapCredit)
  rm_total_credits s _ := ok ((s.totalCreditsRc, s.totalCredits), s)
  probe_batch s _ := ok s

-- 1. REAL inductive proof over ARBITRARY stage: pm_stop_stage_ops executes `stage.val` stop steps
--    in reverse order and preserves the first non-zero error code!
private theorem pm_stop_stage_ops_loop_spec (r : profiler_ops.RmIds) (ch : U32) (pc : Bool) :
    ∀ (k : Nat) (s : ProfLog) (rc : I32) (i : U8), i.val = k →
      profiler_ops.pm_stop_stage_ops_loop profLogInst s r ch pc rc i ⦃ res =>
        res.2 = { s with stops := s.stops + k } ∧
        (rc ≠ 0#i32 → res.1 = rc) ∧
        (rc = 0#i32 → k = 0 → res.1 = 0#i32) ∧
        (rc = 0#i32 → 0 < k → res.1 = s.stopRc) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro s rc i hi
    unfold profiler_ops.pm_stop_stage_ops_loop
    rw [loop.eq_def]
    have hge : ¬ (i ≥ 1#u8) := by scalar_tac
    simp [profiler_ops.pm_stop_stage_ops_loop.body, hge]
  | succ k ih =>
    intro s rc i hi
    unfold profiler_ops.pm_stop_stage_ops_loop
    rw [loop.eq_def]
    have hge : i ≥ 1#u8 := by scalar_tac
    have hbody : profiler_ops.pm_stop_stage_ops_loop.body profLogInst r ch pc s rc i ⦃ cf =>
        ∃ rc1 i1, cf = .cont ({ s with stops := s.stops + 1 }, rc1, i1) ∧
          i1.val = k ∧ rc1 = (if rc = 0#i32 then s.stopRc else rc) ⦄ := by
      simp only [profiler_ops.pm_stop_stage_ops_loop.body, hge, ite_true, profLogInst, bind_ok]
      have hi1 : (i - 1#u8 : RustM U8) ⦃ r => r.val = k ⦄ := by step; scalar_tac
      by_cases hrc : rc = 0#i32
      · simp only [hrc, ite_true, bind_ok]
        apply spec_bind hi1; intro i1 hi1v
        apply (spec_ok _).mpr; exact ⟨s.stopRc, i1, rfl, hi1v, rfl⟩
      · simp only [hrc, ite_false, bind_ok]
        apply spec_bind hi1; intro i1 hi1v
        apply (spec_ok _).mpr; exact ⟨rc, i1, rfl, hi1v, rfl⟩
    apply spec_bind hbody
    rintro _ ⟨rc1, i1, rfl, hi1v, hrc1⟩
    apply spec_mono (ih { s with stops := s.stops + 1 } rc1 i1 hi1v)
    intro res ⟨hs', hne', h0', hpos'⟩
    have hst : { s with stops := s.stops + 1 + k } = { s with stops := s.stops + (k + 1) } := by
      congr 1; omega
    refine ⟨hs'.trans hst, fun hrc => ?_, by omega, fun hrc _ => ?_⟩
    · have hrc1eq : rc1 = rc := by simp [hrc1, hrc]
      rw [hrc1eq] at hne'; exact hne' hrc
    · have hrc1eq : rc1 = s.stopRc := by simp [hrc1, hrc]
      rw [hrc1eq] at hne' h0' hpos'
      by_cases hs0 : s.stopRc = 0#i32
      · cases k with
        | zero => exact (h0' hs0 rfl).trans hs0.symm
        | succ _ => exact hpos' hs0 (Nat.succ_pos _)
      · exact hne' hs0

theorem pm_stop_stage_ops_arbitrary_stage (s : ProfLog) (r : profiler_ops.RmIds)
    (ch : U32) (pc : Bool) (stage : U8) :
    profiler_ops.pm_stop_stage_ops profLogInst s r ch pc stage ⦃ res =>
      res.2 = { s with stops := s.stops + stage.val } ∧
      (stage = 0#u8 → res.1 = 0#i32) ∧
      (stage ≠ 0#u8 → res.1 = s.stopRc) ⦄ := by
  unfold profiler_ops.pm_stop_stage_ops
  apply spec_mono (pm_stop_stage_ops_loop_spec r ch pc stage.val s 0#i32 stage rfl)
  intro res ⟨hs', _, h0', hpos'⟩
  refine ⟨hs', fun hz => h0' rfl (by rw [hz]; rfl), fun hnz => hpos' rfl (by
    have : stage.val ≠ 0 := fun h0 => hnz (by scalar_tac)
    omega)⟩

theorem pm_stop_ops_rejects_bad_flag {O : Type} (inst : profiler_ops.ProfilerOs O) (os : O)
    (r : profiler_ops.RmIds) (ch : U32) (flag : I32) (hbad : flag < 0#i32 ∨ flag > 1#i32) :
    profiler_ops.pm_stop_ops inst os r ch flag ⦃ res => res = ((-22)#i32, os) ⦄ := by
  unfold profiler_ops.pm_stop_ops
  rcases hbad with h1 | h2
  · simp [h1]
  · by_cases h1 : flag < 0#i32 <;> simp [h1, h2]

theorem pm_start_ops_rejects_bad_flag {O : Type} (inst : profiler_ops.ProfilerOs O) (os : O)
    (r : profiler_ops.RmIds) (s : rm_proto.Stream) (flag : I32)
    (hbad : rm_proto.Stream.valid s flag = ok false) :
    profiler_ops.pm_start_ops inst os r s flag ⦃ res => res = ((-22)#i32, os, s) ⦄ := by
  unfold profiler_ops.pm_start_ops
  simp [hbad]

-- 2. REAL multi-stage rollback proof for pm_start_ops:
--    If step 0 succeeds (power0=0), step 1 succeeds, and step 2 fails with rc != 0,
--    pm_start_ops rolls back stages 2..1 via pm_stop_stage_ops (stops += 2) and returns step 2's rc!
theorem pm_start_ops_stage_fail_rolls_back (s : ProfLog) (r : profiler_ops.RmIds)
    (st : rm_proto.Stream) (flag : I32)
    (hval : rm_proto.Stream.valid st flag = ok true)
    (hperm : rm_proto.permission s.permRc (st.ctx = 1#u8) (s.permVals.val[0]'(by scalar_tac)) (s.permVals.val[1]'(by scalar_tac)) = ok 0#i32)
    (hch0 : s.startChan = 0#u32)
    (h0 : s.startStepRc 0#u8 = 0#i32) (h1 : s.startStepRc 1#u8 = 0#i32) (h2 : s.startStepRc 2#u8 ≠ 0#i32) :
    profiler_ops.pm_start_ops profLogInst s r st flag ⦃ res =>
      res.1 = s.startStepRc 2#u8 ∧
      res.2.1.starts = s.starts + 3 ∧
      res.2.1.stops = s.stops + 2 ⦄ := by
  unfold profiler_ops.pm_start_ops
  rw [hval, bind_ok]
  change ((profLogInst.rm_cmd_perm s r) >>= _) ⦃ _ ⦄
  have hpm : profLogInst.rm_cmd_perm s r ⦃ p => p = ((s.permRc, s.permVals), s) ⦄ := (spec_ok _).mpr rfl
  apply spec_bind hpm; rintro ⟨⟨prc, pv⟩, os0⟩ hp; cases hp
  change ((Array.index_usize s.permVals 0#usize) >>= _) ⦃ _ ⦄
  have hp0s : Array.index_usize s.permVals 0#usize ⦃ p0 => p0 = s.permVals.val[0]'(by scalar_tac) ⦄ := by step; assumption
  apply spec_bind hp0s; intro p0 hp0; subst hp0
  have hp1s : Array.index_usize s.permVals 1#usize ⦃ p1 => p1 = s.permVals.val[1]'(by scalar_tac) ⦄ := by step; assumption
  apply spec_bind hp1s; intro p1 hp1; subst hp1
  rw [hperm, bind_ok]
  change (profiler_ops.pm_start_ops_loop _ _ _ _ _ _ _ _ _) ⦃ _ ⦄
  -- Step 0 (i = 0)
  unfold profiler_ops.pm_start_ops_loop
  rw [loop.eq_def]
  have hb0 : profiler_ops.pm_start_ops_loop.body profLogInst r st.ctx (decide (flag = 1#i32)) s st 0#u8 0#i32 false ⦃ cf =>
      cf = .cont ({ s with starts := s.starts + 1 }, st, 1#u8, 0#i32, false) ⦄ := by
    unfold profiler_ops.pm_start_ops_loop.body
    change ((profLogInst.rm_cmd_start_step s r 0#u8 (decide (flag = 1#i32)) st st.ctx) >>= _) ⦃ _ ⦄
    have hs0 : profLogInst.rm_cmd_start_step s r 0#u8 (decide (flag = 1#i32)) st st.ctx ⦃ p =>
        p = ((0#i32, 0#u32), { s with starts := s.starts + 1 }, st) ⦄ := by
      simp [profLogInst, h0, hch0]
    apply spec_bind hs0; rintro ⟨⟨rc0, pw0⟩, os1, s1⟩ hp; cases hp
    change ((0#u8 + 1#u8 : RustM U8) >>= _) ⦃ _ ⦄
    have ha0 : (0#u8 + 1#u8 : RustM U8) ⦃ x => x = 1#u8 ⦄ := by step; scalar_tac
    apply spec_bind ha0; intro x hx; subst hx
    exact (spec_ok _).mpr rfl
  apply spec_bind hb0; intro cf hcf; subst hcf
  change (loop _ _) ⦃ _ ⦄
  rw [loop.eq_def]
  -- Step 1 (i = 1)
  have hb1 : profiler_ops.pm_start_ops_loop.body profLogInst r st.ctx (decide (flag = 1#i32)) { s with starts := s.starts + 1 } st 1#u8 0#i32 false ⦃ cf =>
      cf = .cont ({ s with starts := s.starts + 1 + 1 }, st, 2#u8, 0#i32, false) ⦄ := by
    unfold profiler_ops.pm_start_ops_loop.body
    change ((profLogInst.rm_cmd_start_step { s with starts := s.starts + 1 } r 1#u8 (decide (flag = 1#i32)) st st.ctx) >>= _) ⦃ _ ⦄
    have hs1 : profLogInst.rm_cmd_start_step { s with starts := s.starts + 1 } r 1#u8 (decide (flag = 1#i32)) st st.ctx ⦃ p =>
        p = ((0#i32, s.startChan), { s with starts := s.starts + 1 + 1 }, st) ⦄ := by
      simp [profLogInst, h1]
    apply spec_bind hs1; rintro ⟨⟨rc1, pw1⟩, os1, s1⟩ hp; cases hp
    change ((1#u8 + 1#u8 : RustM U8) >>= _) ⦃ _ ⦄
    have ha1 : (1#u8 + 1#u8 : RustM U8) ⦃ x => x = 2#u8 ⦄ := by step; scalar_tac
    apply spec_bind ha1; intro x hx; subst hx
    exact (spec_ok _).mpr rfl
  apply spec_bind hb1; intro cf hcf; subst hcf
  change (loop _ _) ⦃ _ ⦄
  rw [loop.eq_def]
  -- Step 2 (i = 2) fails -> invokes pm_stop_stage_ops for stage 2!
  have hb2 : profiler_ops.pm_start_ops_loop.body profLogInst r st.ctx (decide (flag = 1#i32)) { s with starts := s.starts + 1 + 1 } st 2#u8 0#i32 false ⦃ cf =>
      cf = .cont ({ s with starts := s.starts + 1 + 1 + 1, stops := s.stops + 2 }, st, 2#u8, s.startStepRc 2#u8, true) ⦄ := by
    unfold profiler_ops.pm_start_ops_loop.body
    change ((profLogInst.rm_cmd_start_step { s with starts := s.starts + 1 + 1 } r 2#u8 (decide (flag = 1#i32)) st st.ctx) >>= _) ⦃ _ ⦄
    have hs2 : profLogInst.rm_cmd_start_step { s with starts := s.starts + 1 + 1 } r 2#u8 (decide (flag = 1#i32)) st st.ctx ⦃ p =>
        p = ((s.startStepRc 2#u8, s.startChan), { s with starts := s.starts + 1 + 1 + 1 }, st) ⦄ := (spec_ok _).mpr rfl
    apply spec_bind hs2; rintro ⟨⟨rc2, pw2⟩, os1, s1⟩ hp; cases hp
    change (if (s.startStepRc 2#u8 != 0#i32) = true then _ else _) ⦃ _ ⦄
    split
    · apply spec_bind (pm_stop_stage_ops_arbitrary_stage { s with starts := s.starts + 1 + 1 + 1 } r st.channel (decide (flag = 1#i32)) 2#u8)
      rintro ⟨_, os2⟩ ⟨hos2, _, _⟩
      dsimp only at hos2; subst hos2
      exact (spec_ok _).mpr rfl
    · rename_i hif; exfalso; exact hif (bne_iff_ne.mpr h2)
  apply spec_bind hb2; intro cf hcf; subst hcf
  change (loop _ _) ⦃ _ ⦄
  rw [loop.eq_def]
  have hb3 : profiler_ops.pm_start_ops_loop.body profLogInst r st.ctx (decide (flag = 1#i32))
      { s with starts := s.starts + 1 + 1 + 1, stops := s.stops + 2 } st 2#u8 (s.startStepRc 2#u8) true ⦃ cf =>
      cf = .done (s.startStepRc 2#u8, { s with starts := s.starts + 1 + 1 + 1, stops := s.stops + 2 }, st) ⦄ :=
    (spec_ok _).mpr rfl
  apply spec_bind hb3; intro cf hcf; subst hcf
  apply (spec_ok _).mpr
  exact ⟨rfl, rfl, rfl⟩

theorem pm_credits_ops_rejects_empty {O : Type} (inst : profiler_ops.ProfilerOs O) (os : O)
    (r : profiler_ops.RmIds) (ch : U32) (counts : Slice U16) (he : counts.length = 0) :
    profiler_ops.pm_credits_ops inst os r ch counts ⦃ res => res = ((-22)#i32, os) ⦄ := by
  unfold profiler_ops.pm_credits_ops
  have h0 : counts.len = 0#usize := by apply UScalar.eq_of_val_eq; simp [he]
  simp [CoreModels.core.slice.Slice.len, rust_primitives.slice.slice_length, h0]

-- 3. pm_exec_ops: rejects invalid mode OR failed pma.validate (0 ioctls), AND dispatches ioctl iff valid!
theorem pm_exec_ops_validates_before_ioctl (s : ProfLog) (r : profiler_ops.RmIds)
    (profile : pma.ChipProfile) (b : rm_proto.Batch) (hmode : b.mode ≠ 0#u32 ∧ b.mode ≠ 1#u32) :
    profiler_ops.pm_exec_ops profLogInst s r profile b ⦃ res =>
      res = ((-22)#i32, s, b) ∧ res.2.1.batches = s.batches ⦄ := by
  unfold profiler_ops.pm_exec_ops pma.valid_mode
  have h0 : b.mode.val ≠ 0 := u32_val_ne_of_ne hmode.1
  have h1 : b.mode.val ≠ 1 := u32_val_ne_of_ne hmode.2
  have hgt : ¬ b.mode.val ≤ 1 := by omega
  simp [hgt]

theorem pm_exec_ops_valid_dispatches_ioctl (s : ProfLog) (r : profiler_ops.RmIds)
    (profile : pma.ChipProfile) (b : rm_proto.Batch) (ops : Slice pma.RegOp)
    (hmode : b.mode = 0#u32 ∨ b.mode = 1#u32)
    (hget : core.slice.Slice.get (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice pma.RegOp)
        (Array.to_slice b.ops) { «end» := UScalar.cast .Usize b.count } = ok (.Some ops))
    (hval : pma.validate profile ops = ok true) :
    profiler_ops.pm_exec_ops profLogInst s r profile b ⦃ res =>
      res.1 = s.batchRc ∧ res.2.1.batches = s.batches + 1 ⦄ := by
  unfold profiler_ops.pm_exec_ops
  have hmv : pma.valid_mode b.mode = ok true := by
    unfold pma.valid_mode; rcases hmode with h | h <;> simp [h]
  rw [hmv, bind_ok]
  simp only [ite_true, lift, core.array.Array.as_slice, rust_primitives.slice.array_as_slice,
    bind_ok, hget, hval, profLogInst]
  apply (spec_ok _).mpr; exact ⟨rfl, rfl⟩

theorem pm_exec_ops_invalid_validate_no_ioctl (s : ProfLog) (r : profiler_ops.RmIds)
    (profile : pma.ChipProfile) (b : rm_proto.Batch) (ops : Slice pma.RegOp)
    (hmode : b.mode = 0#u32 ∨ b.mode = 1#u32)
    (hget : core.slice.Slice.get (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice pma.RegOp)
        (Array.to_slice b.ops) { «end» := UScalar.cast .Usize b.count } = ok (.Some ops))
    (hbad : pma.validate profile ops = ok false) :
    profiler_ops.pm_exec_ops profLogInst s r profile b ⦃ res =>
      res = ((-22)#i32, s, b) ∧ res.2.1.batches = s.batches ⦄ := by
  unfold profiler_ops.pm_exec_ops
  have hmv : pma.valid_mode b.mode = ok true := by
    unfold pma.valid_mode; rcases hmode with h | h <;> simp [h]
  rw [hmv, bind_ok]
  simp [lift, core.array.Array.as_slice, rust_primitives.slice.array_as_slice, hget, hbad]

-- 4. pm_span_ops: rejects oversize (0 fences) AND issues acquire_fence on valid span!
theorem pm_span_ops_rejects_oversize (s : ProfLog) (c : rm_proto.Cursor) (g n : U64)
    (hbig : n > 4292870144#u64) :
    profiler_ops.pm_span_ops profLogInst s c g n ⦃ res =>
      res = (.None, s) ∧ res.2.fences = s.fences ⦄ := by
  unfold profiler_ops.pm_span_ops
  simp [hbig]

theorem pm_span_ops_valid_calls_acquire_fence (s : ProfLog) (c : rm_proto.Cursor) (g n a b t : U64)
    (hle : ¬ (n > 4292870144#u64))
    (hsp : pma.span g c.available n (c.overflow != 0#u8) = ok (.Some (a, b, t))) :
    profiler_ops.pm_span_ops profLogInst s c g n ⦃ res =>
      res.1 = .Some (Array.make 3#usize [a, b, t]) ∧ res.2.fences = s.fences + 1 ⦄ := by
  unfold profiler_ops.pm_span_ops
  simp only [hle, ite_false, hsp, bind_ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, profLogInst]
  apply (spec_ok _).mpr; exact ⟨rfl, rfl⟩

theorem counter_deltas_ops_rejects_oversize (words : Slice U32) (prev offs : Array U32 4#usize)
    (hbig : U32.rMax < words.length) :
    profiler_ops.counter_deltas_ops words prev offs ⦃ res => res = (.None, prev) ⦄ := by
  unfold profiler_ops.counter_deltas_ops
  have hgt : U32.rMax < words.val.length := hbig
  simp [CoreModels.core.slice.Slice.len, rust_primitives.slice.slice_length, lift, hgt]

theorem pc_packet_ops_bad_bw (d : Array U8 32#usize) (st : Array pc.Partial 2048#usize)
    (bw : I32) (hbad : bw < 0#i32 ∨ bw > 1#i32) :
    profiler_ops.pc_packet_ops d st bw ⦃ res => res.1 = .None ∧ res.2 = st ⦄ := by
  unfold profiler_ops.pc_packet_ops
  rcases hbad with h1 | h2
  · simp [h1]
  · by_cases h1 : bw < 0#i32 <;> simp [h1, h2]

theorem pc_add_ops_empty_slice (sl : Slice pc.Hot) (p k n a i : U64) (he : sl.length = 0) :
    profiler_ops.pc_add_ops sl p k n a i ⦃ res => res.1 = 0#i32 ∧ res.2 = sl ⦄ := by
  unfold profiler_ops.pc_add_ops pc.add
  have h0 : sl.len = 0#usize := by apply UScalar.eq_of_val_eq; simp [he]
  simp [CoreModels.core.slice.Slice.is_empty, CoreModels.core.slice.Slice.len,
    rust_primitives.slice.slice_length, h0]

-- 5. Rollback proofs: fecs_open_ops & rm_map_ops & active rm_unmap_ops!
theorem fecs_open_ops_rollback_on_bind_fail (s : ProfLog) (r : profiler_ops.RmIds)
    (sub hdr recs cnt : U32) (buf : rm_proto.Buffer)
    (hbuf : rm_proto.Buffer.request sub hdr recs cnt = ok (.Some buf))
    (halloc : s.allocFecsRc = 0#i32) (hbind : s.bindFecsRc ≠ 0#i32) :
    profiler_ops.fecs_open_ops profLogInst s r sub hdr recs cnt ⦃ res =>
      res.1 = s.bindFecsRc ∧ res.2.frees = s.frees + 1 ⦄ := by
  unfold profiler_ops.fecs_open_ops
  rw [hbuf, bind_ok]
  dsimp only [profLogInst]
  have hne : s.bindFecsRc.val ≠ 0 := i32_val_ne_zero hbind
  simp [halloc, hbind, hne, rm_proto.Binding.request]

theorem fecs_open_ops_rollback_on_enable_fail (s : ProfLog) (r : profiler_ops.RmIds)
    (sub hdr recs cnt : U32) (buf : rm_proto.Buffer)
    (hbuf : rm_proto.Buffer.request sub hdr recs cnt = ok (.Some buf))
    (halloc : s.allocFecsRc = 0#i32) (hbind : s.bindFecsRc = 0#i32) (hen : s.fecsEnRc ≠ 0#i32) :
    profiler_ops.fecs_open_ops profLogInst s r sub hdr recs cnt ⦃ res =>
      res.1 = s.fecsEnRc ∧ res.2.frees = s.frees + 1 ⦄ := by
  unfold profiler_ops.fecs_open_ops
  rw [hbuf, bind_ok]
  dsimp only [profLogInst]
  have hne : s.fecsEnRc.val ≠ 0 := i32_val_ne_zero hen
  simp [halloc, hbind, hne, rm_proto.Binding.request]

theorem fecs_pop_precheck_sound (n : U32) (hv dv : Bool) :
    profiler_ops.fecs_pop_precheck n hv dv ⦃ rc =>
      (rc = 0#i32 → hv = true ∧ dv = true) ∧ (rc = 0#i32 ∨ rc = (-22)#i32) ⦄ := by
  unfold profiler_ops.fecs_pop_precheck
  apply spec_bind (show rm_proto.Buffer.request 0#u32 0#u32 0#u32 n ⦃ _ => True ⦄ by
    unfold rm_proto.Buffer.request; step*)
  intro o _
  cases o <;> cases hv <;> cases dv <;>
    simp [CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some]

theorem fecs_pop_bounds_check_sound (get put n : U32) (fd : I32) :
    profiler_ops.fecs_pop_bounds_check get put n fd ⦃ rc =>
      rc = 0#i32 ↔ get < n ∧ put < n ∧ ¬ fd < 3#i32 ⦄ := by
  unfold profiler_ops.fecs_pop_bounds_check
  step*

theorem report_pop_precheck_sound (dv : Bool) (n get put : U32) :
    profiler_ops.report_pop_precheck dv n get put ⦃ rc =>
      rc = 0#i32 → dv = true ∧ 2#u32 ≤ n ∧ get < n ∧ put < n ⦄ := by
  unfold profiler_ops.report_pop_precheck
  cases dv <;> step*

theorem rm_unmap_ops_rejects_std_fd {O : Type} (inst : profiler_ops.ProfilerOs O) (os : O)
    (r : profiler_ops.RmIds) (m : profiler_ops.MapState) (hfd : r.fd < 3#i32) :
    profiler_ops.rm_unmap_ops inst os r m ⦃ res => res = ((-9)#i32, os, m) ⦄ := by
  unfold profiler_ops.rm_unmap_ops
  simp [hfd]

-- Real active-mapping unmap proof: calls munmap, preserves m.address on munmap failure,
-- or invokes rm_unmap_ioctl and clears m.address := 0 on munmap success!
theorem rm_unmap_ops_active_unmaps_and_clears (s : ProfLog) (r : profiler_ops.RmIds)
    (m : profiler_ops.MapState)
    (hfd : 3 ≤ r.fd.val) (hsz0 : 0 < m.size.val)
    (hszmax : m.size.val ≤ (Isize.max % 2 ^ System.Platform.numBits).toNat)
    (haddr : m.address ≠ 0#usize)
    (hspan : ring.valid_span m.address 1#usize 1#usize m.size = ok true) :
    profiler_ops.rm_unmap_ops profLogInst s r m ⦃ res =>
      res.2.1.munmaps = s.munmaps + 1 ∧
      (s.munmapRc ≠ 0#i32 → res.1 = s.munmapRc ∧ res.2.1.unmapIoctls = s.unmapIoctls ∧ res.2.2 = m) ∧
      (s.munmapRc = 0#i32 → res.1 = s.unmapIoctlRc ∧ res.2.1.unmapIoctls = s.unmapIoctls + 1 ∧ res.2.2.address = 0#usize) ⦄ := by
  unfold profiler_ops.rm_unmap_ops
  have hf : ¬ (r.fd < 3#i32) := by scalar_tac
  have hsz : m.size ≠ 0#usize := by scalar_tac
  have hsm : ¬ (m.size > IScalar.hcast .Usize core.num.Isize.MAX) := by scalar_tac
  have hane : (m.address != 0#usize) = true := bne_iff_ne.mpr haddr
  simp only [hf, hsz, hsm, hane, lift, hspan, ite_true, ite_false, bind_ok]
  have hmu_step : profLogInst.munmap s m.address m.size ⦃ p =>
      p = (s.munmapRc, { s with munmaps := s.munmaps + 1 }) ⦄ := (spec_ok _).mpr rfl
  apply spec_bind hmu_step; rintro ⟨u_rc, os1⟩ hp; cases hp
  change (if (s.munmapRc != 0#i32) = true then _ else _) ⦃ _ ⦄
  by_cases hmu : s.munmapRc = 0#i32
  · split
    · rename_i hif; exfalso; rw [hmu] at hif; exact absurd hif (by decide)
    · simp only [rm_proto.Unmap.request, profLogInst, bind_ok]
      apply (spec_ok _).mpr
      exact ⟨rfl, fun h => absurd hmu h, fun _ => ⟨rfl, rfl, rfl⟩⟩
  · split
    · apply (spec_ok _).mpr
      exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h hmu⟩
    · rename_i hif; exfalso; exact hif (bne_iff_ne.mpr hmu)

theorem rm_map_ops_rollback_on_mmap_fail (s : ProfLog) (r : profiler_ops.RmIds)
    (fd : I32) (m : profiler_ops.MapState)
    (hrfd : 3 ≤ r.fd.val) (hfd : 3 ≤ fd.val)
    (hsz0 : 0 < m.size.val) (hszmax : m.size.val ≤ (Isize.max % 2 ^ System.Platform.numBits).toNat)
    (haddr : m.address = 0#usize) (hioctl : s.mapIoctlRc = 0#i32) (hmmap : s.mmapRc ≠ 0#i32) :
    profiler_ops.rm_map_ops profLogInst s r fd m ⦃ res =>
      res.1 = s.mmapRc ∧ res.2.1.unmapIoctls = s.unmapIoctls + 1 ∧ res.2.2.address = 0#usize ⦄ := by
  unfold profiler_ops.rm_map_ops
  have hne : s.mmapRc.val ≠ 0 := i32_val_ne_zero hmmap
  have hsz : m.size.val ≠ 0 := by omega
  have hf1 : ¬ fd.val < 3 := by omega
  have hf2 : ¬ r.fd.val < 3 := by omega
  have hsm : ¬ (Isize.max % 2 ^ System.Platform.numBits).toNat < m.size.val := by omega
  simp [hf1, hf2, hsz, hsm, haddr, lift, profLogInst, rm_proto.Map.request, hioctl, hne,
    profiler_ops.rm_unmap_ops, rm_proto.Unmap.request]

theorem profiler_trailing_zeros_zero :
    profiler_ops.trailing_zeros_u32 0#u32 ⦃ r => r = 32#u32 ⦄ := by
  unfold profiler_ops.trailing_zeros_u32
  simp

theorem rm_topology_ops_propagates_arch_err (s : ProfLog) (r : profiler_ops.RmIds)
    (herr : s.archRc ≠ 0#i32) :
    profiler_ops.rm_topology_ops profLogInst s r ⦃ res => res = ((s.archRc, .None), s) ⦄ := by
  unfold profiler_ops.rm_topology_ops
  have hne : s.archRc.val ≠ 0 := i32_val_ne_zero herr
  simp [profLogInst, hne]

private theorem pma_variant_total (arch impl : U32) :
    pma.variant arch impl ⦃ _ => True ⦄ := by
  unfold pma.variant
  split <;> (try split_ifs) <;> simp

theorem topology_variant_rejects_zero_gpcs (top : rm_proto.Topology)
    (h0 : top.gpcs = 0#u32) :
    profiler_ops.topology_variant top ⦃ res => res.1 ≠ 0#i32 ∧ res.2 = .None ⦄ := by
  unfold profiler_ops.topology_variant
  apply spec_bind (pma_variant_total top.architecture top.implementation)
  intro o _
  cases o with
  | none => simp
  | some v => cases v <;> simp [pma.stream_topology_valid, pma.bank_capacity, h0]

theorem pre_blackwell_sound (v : pma.Variant) :
    profiler_ops.pre_blackwell v ⦃ b =>
      b = true ↔ v ≠ .Gb202 ∧ v ≠ .Gb100 ∧ v ≠ .Gb20b ⦄ := by
  cases v <;> simp [profiler_ops.pre_blackwell]

theorem pc_program_legacy_ops_rejects_empty_tpcs {O : Type} (inst : profiler_ops.ProfilerOs O)
    (os : O) (r : profiler_ops.RmIds) (profile : pma.ChipProfile) (b : rm_proto.Batch)
    (c max : U32) (bw_flag : I32) (tpcs : Slice U16) (he : tpcs.length = 0) :
    profiler_ops.pc_program_legacy_ops inst os r profile b (c, bw_flag, max) tpcs ⦃ res =>
      res = ((-22)#i32, os, b) ⦄ := by
  unfold profiler_ops.pc_program_legacy_ops
  have hl : tpcs.val.length = 0 := he
  simp only [CoreModels.core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  apply spec_bind (show pma.valid_mode b.mode ⦃ _ => True ⦄ by unfold pma.valid_mode; step*)
  intro bv _
  cases bv <;> simp [hl]

theorem pc_program_topology_ops_rejects_zero_gpcs {O : Type} (inst : profiler_ops.ProfilerOs O)
    (os : O) (r : profiler_ops.RmIds) (profile : pma.ChipProfile) (top : rm_proto.Topology)
    (h0 : top.gpcs = 0#u32) :
    profiler_ops.pc_program_topology_ops inst os r profile top ⦃ res =>
      res.1 ≠ 0#i32 ∧ res.2 = os ⦄ := by
  unfold profiler_ops.pc_program_topology_ops
  apply spec_bind (topology_variant_rejects_zero_gpcs top h0)
  rintro ⟨rc, vo⟩ ⟨hrc, hvo⟩
  subst hvo; simp; exact i32_val_ne_zero hrc

theorem pm_program_ops_rejects_zero_gpcs {O : Type} (inst : profiler_ops.ProfilerOs O)
    (os : O) (r : profiler_ops.RmIds) (profile : pma.ChipProfile) (top : rm_proto.Topology)
    (h0 : top.gpcs = 0#u32) :
    profiler_ops.pm_program_ops inst os r profile top ⦃ res =>
      res.1.1 ≠ 0#i32 ∧ res.1.2 = .None ∧ res.2 = os ⦄ := by
  unfold profiler_ops.pm_program_ops
  apply spec_bind (topology_variant_rejects_zero_gpcs top h0)
  rintro ⟨rc, vo⟩ ⟨hrc, hvo⟩
  subst hvo; simp; exact i32_val_ne_zero hrc

theorem pm_stream_enable_ops_rejects_zero_gpcs {O : Type} (inst : profiler_ops.ProfilerOs O)
    (os : O) (r : profiler_ops.RmIds) (profile : pma.ChipProfile) (top : rm_proto.Topology)
    (h0 : top.gpcs = 0#u32) :
    profiler_ops.pm_stream_enable_ops inst os r profile top ⦃ res =>
      res.1 ≠ 0#i32 ∧ res.2 = os ⦄ := by
  unfold profiler_ops.pm_stream_enable_ops
  apply spec_bind (topology_variant_rejects_zero_gpcs top h0)
  rintro ⟨rc, vo⟩ ⟨hrc, hvo⟩
  subst hvo; simp; exact i32_val_ne_zero hrc

theorem unsupported_rc_sound (rc : I32) :
    profiler_ops.unsupported_rc rc ⦃ b =>
      b = true ↔ rc = (-95)#i32 ∨ rc = (-25)#i32 ∨ rc = 86#i32 ∨ rc = 36#i32 ⦄ := by
  unfold profiler_ops.unsupported_rc
  by_cases h1 : rc = (-95)#i32
  · simp [h1]
  · by_cases h2 : rc = (-25)#i32
    · simp [h2]
    · by_cases h3 : rc = 86#i32
      · simp [h3]
      · simp [h1, h2, h3]

theorem pool_shares_ops_rejects_nonzero_status (pools : rm_proto.CreditPools)
    (map : rm_proto.CreditMapping) (out : Slice U16) (hst : map.status ≠ 0#u8) :
    profiler_ops.pool_shares_ops pools map out ⦃ res => res = ((-71)#i32, out) ⦄ := by
  unfold profiler_ops.pool_shares_ops
  have hne : map.status.val ≠ 0 := fun h0 => hst (by scalar_tac)
  simp [hne]

theorem query_credits_ops_propagates_hard_error (s : ProfLog) (r : profiler_ops.RmIds)
    (out : Slice U16) (herr : s.poolsRc ≠ 0#i32)
    (hsup : s.poolsRc ≠ (-95)#i32 ∧ s.poolsRc ≠ (-25)#i32 ∧ s.poolsRc ≠ 86#i32 ∧ s.poolsRc ≠ 36#i32) :
    profiler_ops.query_credits_ops profLogInst s r out ⦃ res => res = (s.poolsRc, s, out) ⦄ := by
  unfold profiler_ops.query_credits_ops profiler_ops.mapped_credits_ops
  simp [profLogInst, i32_val_ne_zero herr]
  apply spec_bind (unsupported_rc_sound s.poolsRc)
  intro b hb
  have hbf : b = false := by
    cases b
    · rfl
    · exfalso; rcases hb.mp rfl with h | h | h | h <;> simp_all
  subst hbf; simp

theorem pm_topology_credits_ops_rejects_bad_channel {O : Type} (inst : profiler_ops.ProfilerOs O)
    (os : O) (r : profiler_ops.RmIds) (c : U32) (top : rm_proto.Topology) (hc : c > 255#u32) :
    profiler_ops.pm_topology_credits_ops inst os r c top ⦃ res => res = ((-22)#i32, os) ⦄ := by
  unfold profiler_ops.pm_topology_credits_ops
  simp [hc]

theorem extra_credit_sys_ops_propagates_err (s : ProfLog) (r : profiler_ops.RmIds)
    (herr : s.poolsRc ≠ 0#i32) :
    profiler_ops.extra_credit_sys_ops profLogInst s r ⦃ res => res = ((s.poolsRc, .None), s) ⦄ := by
  unfold profiler_ops.extra_credit_sys_ops
  have hne : s.poolsRc.val ≠ 0 := i32_val_ne_zero herr
  simp [profLogInst, hne]

theorem set_stream_credits_ops_rejects_bad_channel {O : Type} (inst : profiler_ops.ProfilerOs O)
    (os : O) (r : profiler_ops.RmIds) (c : U32) (top : rm_proto.Topology) (hc : c > 255#u32) :
    profiler_ops.set_stream_credits_ops inst os r c top ⦃ res => res = ((-22)#i32, os) ⦄ := by
  unfold profiler_ops.set_stream_credits_ops
  simp [hc]

theorem release_domains_ops_rejects_legacy {O : Type} (inst : profiler_ops.ProfilerOs O)
    (os : O) (r : profiler_ops.RmIds) (profile : pma.ChipProfile) :
    ∀ topo, profiler_ops.release_domains_ops inst os r .Legacy profile topo ⦃ res => res = ((-95)#i32, os) ⦄ := by
  rintro ⟨g,t,a⟩
  unfold profiler_ops.release_domains_ops pma.initial_domains pma.pmm_domains
  simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

theorem topology_rejects_overlapping_groups (top : rm_proto.Topology) (v : pma.Variant)
    (variant : pma.variant top.architecture top.implementation = ok (.Some v))
    (invalid : pma.stream_topology_valid v top.gpcs top.max_tpc = ok false) :
    profiler_ops.topology_variant top = ok ((-22)#i32, .None) := by
  simp [profiler_ops.topology_variant, variant, invalid]

theorem invalid_topology_no_io {O : Type} (inst : profiler_ops.ProfilerOs O)
    (os : O) (r : profiler_ops.RmIds) (profile : pma.ChipProfile)
    (top : rm_proto.Topology) (v : pma.Variant) (channel : U32)
    (variant : pma.variant top.architecture top.implementation = ok (.Some v))
    (invalid : pma.stream_topology_valid v top.gpcs top.max_tpc = ok false) :
    profiler_ops.pm_program_ops inst os r profile top = ok (((-22)#i32, .None), os) ∧
    profiler_ops.pm_topology_credits_ops inst os r channel top = ok ((-22)#i32, os) ∧
    profiler_ops.set_stream_credits_ops inst os r channel top = ok ((-22)#i32, os) := by
  have rejected := topology_rejects_overlapping_groups top v variant invalid
  simp [profiler_ops.pm_program_ops, profiler_ops.pm_topology_credits_ops,
    profiler_ops.set_stream_credits_ops, rejected, CoreModels.core.option.Option.is_none,
    CoreModels.core.option.Option.is_some]

theorem separate_pool_bound (cap : U16) :
    profiler_ops.extra_share cap ⦃ r => r.val = min 16 cap.val ⦄ := by
  unfold profiler_ops.extra_share
  step*

theorem shared_pool_includes_fbp_sys (total routers : U32) (n : Nat)
    (hr : routers.val = n + 2) :
    rm_proto.credit_share total routers ⦃ r =>
      ∀ f s : Nat, f ≤ r.val → s ≤ r.val → r.val * n + f + s ≤ total.val ⦄ := by
  apply spec_mono (RmProof.pool_budget total routers)
  rintro r ⟨_, bound, _⟩ f s hf hs
  rw [hr, Nat.mul_add, Nat.mul_two] at bound
  omega

end ProfilerFfiProof
