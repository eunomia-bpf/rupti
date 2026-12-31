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
    profiler_ops.pm_program_ops inst os r profile top 0x160f#u32 ⦃ res =>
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

theorem set_stream_credits_ops_rejects_bad_channel {O : Type} (inst : profiler_ops.ProfilerOs O)
    (os : O) (r : profiler_ops.RmIds) (c : U32) (top : rm_proto.Topology) (hc : c > 255#u32) :
    profiler_ops.set_stream_credits_ops inst os r c top ⦃ res => res = ((-22)#i32, os) ⦄ := by
  unfold profiler_ops.set_stream_credits_ops
  simp [hc]

theorem release_domains_ops_rejects_legacy {O : Type} (inst : profiler_ops.ProfilerOs O)
    (os : O) (r : profiler_ops.RmIds) (profile : pma.ChipProfile) :
    ∀ topo, profiler_ops.release_domains_ops inst os r .Legacy profile topo 0x160f#u32 ⦃ res => res = ((-95)#i32, os) ⦄ := by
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
    profiler_ops.pm_program_ops inst os r profile top 0x160f#u32 = ok (((-22)#i32, .None), os) ∧
    profiler_ops.pm_topology_credits_ops inst os r channel top = ok ((-22)#i32, os) ∧
    profiler_ops.set_stream_credits_ops inst os r channel top = ok ((-22)#i32, os) := by
  have rejected := topology_rejects_overlapping_groups top v variant invalid
  simp [profiler_ops.pm_program_ops, profiler_ops.pm_topology_credits_ops,
    profiler_ops.set_stream_credits_ops, rejected, CoreModels.core.option.Option.is_none,
    CoreModels.core.option.Option.is_some]

theorem shared_pool_includes_fbp_sys (total routers : U32) (n : Nat)
    (hr : routers.val = n + 2) :
    rm_proto.credit_share total routers ⦃ r =>
      ∀ f s : Nat, f ≤ r.val → s ≤ r.val → r.val * n + f + s ≤ total.val ⦄ := by
  apply spec_mono (RmProof.pool_budget total routers)
  rintro r ⟨_, bound, _⟩ f s hf hs
  rw [hr, Nat.mul_add, Nat.mul_two] at bound
  omega

open profiler_ops

/-- The remaining counter strictly decreases on a successful command.
    A failed command leaves that exact stage for the next invocation. -/
theorem release_stream_step {O : Type} (inst : ProfilerOs O)
    (s s' : O) (r : RmIds) (ch : U32) (n : U8) (rc : I32)
    (pending : n ≠ 0#u8) (cmd : inst.rm_cmd_stop_step s r ch false n = ok (rc,s')) :
    release_stream_ops inst s r ch n =
      if rc = 0#i32 then do
        let next ← n - 1#u8
        release_stream_ops inst s' r ch next
      else ok (rc,s',n) := by
  unfold release_stream_ops release_stream_ops_loop
  rw [loop.eq_def]
  have nz : n.val ≠ 0 := by scalar_tac
  have dec : (n - 1#u8) ⦃ j => j.val + 1 = n.val ⦄ := by step*
  obtain ⟨j,d,_⟩ := spec_imp_exists dec
  by_cases h : rc = 0#i32
  · simp [release_stream_ops_loop.body,nz,cmd,h,d]
  · simp [release_stream_ops_loop.body,nz,cmd,h,show rc.val ≠ 0 by scalar_tac]

theorem release_finished {O : Type} (inst : ProfilerOs O) (s : O) (r : RmIds) (ch : U32) :
    release_stream_ops inst s r ch 0#u8 = ok (0#i32,s,0#u8) := by
  unfold release_stream_ops release_stream_ops_loop
  rw [loop.eq_def]
  simp [release_stream_ops_loop.body]

/-- Inductive retry invariant. After success at stage n, every later
    command, including one after any number of failures, is below n. -/
theorem release_no_duplicate {O : Type} (inst : ProfilerOs O) (s t : O) (r : RmIds)
    (ch : U32) (n : U8) (pending : n ≠ 0#u8)
    (cmd : inst.rm_cmd_stop_step s r ch false n = ok (0#i32,t)) :
    ∃ next : U8, next.val + 1 = n.val ∧
      release_stream_ops inst s r ch n = release_stream_ops inst t r ch next := by
  have dec : (n - 1#u8) ⦃ j => j.val + 1 = n.val ⦄ := by step*
  obtain ⟨j,d,h⟩ := spec_imp_exists dec
  exact ⟨j,h, by rw [release_stream_step inst s t r ch n _ pending cmd]; simp [d]⟩

abbrev WireEntries := Array (Array U16 2#usize) 63#usize
abbrev Limits := Array U16 63#usize

def allocation (a : WireEntries) (k : Nat) : Nat := a.val[k]!.val[1]!.val

def allocated (a : WireEntries) : Nat → Nat
  | 0 => 0
  | k+1 => allocated a k + allocation a k

def withinBudget (a : WireEntries) (caps : Limits) (n total : Nat) : Prop :=
  allocated a n ≤ total ∧
    ∀ j < n, 0 < allocation a j ∧ allocation a j ≤ caps.val[j]!.val

private lemma no_fit (a : WireEntries) (caps : Limits) (left : U32) (i : Usize) :
    credits_fit_loop a caps left i false = ok false := by
  unfold credits_fit_loop
  rw [loop.eq_def]
  simp [credits_fit_loop.body]

private theorem fit_bound (a : WireEntries) (caps : Limits) (left : U32) (i : Usize)
    (small : i.val ≤ 63) (pass : credits_fit_loop a caps left i true = ok true) :
    withinBudget a caps i.val left.val := by
  unfold credits_fit_loop at pass
  rw [loop.eq_def] at pass
  by_cases z : i = 0#usize
  · subst i; simp [withinBudget,allocated]
  have dec : (i - 1#usize) ⦃ j => j.val + 1 = i.val ⦄ := by step*
  obtain ⟨j,d,hj⟩ := spec_imp_exists dec
  have entry : Array.index_usize a j ⦃ x => x = a.val[j.val]! ⦄ := by
    step*; simp_all [global_simps,show j.val < 63 by omega]
  have read : Array.index_usize a.val[j.val]! 1#usize ⦃ x => x = a.val[j.val]!.val[1]! ⦄ := by
    step*; simp_all [global_simps]
  have limit : Array.index_usize caps j ⦃ x => x = caps.val[j.val]! ⦄ := by
    step*; simp_all [global_simps,show j.val < 63 by omega]
  obtain ⟨_,e,rfl⟩ := spec_imp_exists entry
  obtain ⟨_,x,rfl⟩ := spec_imp_exists read
  obtain ⟨_,l,rfl⟩ := spec_imp_exists limit
  let cost := a.val[j.val]!.val[1]!
  let u := UScalar.cast .U32 cost
  have cast : u.val = allocation a j.val := by unfold u cost allocation; scalar_tac
  conv at pass => lhs; arg 1; unfold credits_fit_loop.body
  simp only [bne_iff_ne, ne_eq, z, not_false_eq_true, ite_true, d, bind_ok, e, x, l, lift] at pass
  have reject : credits_fit_loop a caps left j false ≠ ok true := by simp [no_fit]
  split at pass
  · simp only [bind_ok] at pass; exact False.elim (reject pass)
  split at pass
  · simp only [bind_ok] at pass; exact False.elim (reject pass)
  split at pass
  · simp only [bind_ok] at pass; exact False.elim (reject pass)
  have le : ¬ u > left := by assumption
  have sub : (left - u) ⦃ t => t.val + u.val = left.val ⦄ := by step*
  obtain ⟨t,sub,ht⟩ := spec_imp_exists sub
  simp only [show UScalar.cast .U32 a.val[j.val]!.val[1]! = u from rfl,sub,bind_ok] at pass
  obtain ⟨sum,each⟩ := fit_bound a caps t j (by omega) pass
  rw [←hj]
  constructor
  · rw [allocated]; omega
  · intro k hk
    by_cases same : k = j.val
    · subst k; unfold allocation; scalar_tac
    exact each k (by omega)
termination_by i.val
decreasing_by omega

theorem submitted_bound (p : rm_proto.Credits) (b : StreamBudget)
    (pass : credits_fit p b = ok true) :
    withinBudget p.entries b.limits p.count.val b.total.val := by
  unfold credits_fit at pass
  simp only [lift, bind_ok] at pass
  let i := UScalar.cast .Usize p.count
  have eq : i.val = p.count.val := by unfold i; scalar_tac
  rw [←eq]
  by_cases h : i ≤ 63#usize
  · apply fit_bound _ _ _ i (by scalar_tac)
    simpa [i,show (UScalar.cast .Usize p.count) ≤ 63#usize from h] using pass
  · have bad : ¬ p.count.val ≤ 63 := by scalar_tac
    simp [bad,no_fit] at pass

private theorem bind_result {α β : Type} {x : RustM α} {k : α → RustM β} {z : β}
    (h : (x >>= k) = ok z) : ∃ y, x = ok y ∧ k y = ok z := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- Even if every router consumes its full share, their total fits
    the capacity returned by the scan for this pool. -/
theorem pool_limit_capacity (pools : rm_proto.CreditPools) (kind id : U8)
    (mapped : Bool) (members : U32) (cap limit : U16) (hits : I32)
    (scan : pool_limit_loop pools kind id mapped core.num.U16.MAX 0#i32 0#usize = ok (cap,hits))
    (run : pool_limit pools kind id mapped members = ok (0#i32,limit)) :
    limit.val * members.val ≤ cap.val := by
  obtain ⟨x,read,small,bound,_⟩ := spec_imp_exists (RmProof.pool_budget (UScalar.cast .U32 cap) members)
  have narrow : (UScalar.cast .U16 x).val = x.val := by scalar_tac
  have wide : (UScalar.cast .U32 cap).val = cap.val := by scalar_tac
  rw [wide] at bound
  apply le_trans _ bound
  apply Nat.mul_le_mul_right
  unfold pool_limit at run
  rw [scan,bind_ok] at run
  simp only [lift,bind_ok] at run
  simp [read] at run
  split_ifs at run <;> simp_all <;> scalar_tac

private theorem count_bound (top : rm_proto.Topology) (n : Usize) (counts : Array U16 32#usize)
    (run : logical_counts top = ok (n,counts)) : n.val ≤ 32 := by
  unfold logical_counts at run
  obtain ⟨initial,_,run⟩ := bind_result run
  have spec : logical_counts_loop top initial 0#usize 0#usize ⦃ r => r.1.val ≤ 32 ⦄ := by
    unfold logical_counts_loop
    apply loop.spec_decr_nat (fun s => 32 - s.2.1.val)
      (fun ⟨_, i, k⟩ => k.val ≤ i.val ∧ i.val ≤ 32)
    · rintro ⟨a,i,k⟩ ⟨hk,hi⟩
      dsimp only [logical_counts_loop.body,core.array.Array.as_slice,core.slice.Slice.len,
        rust_primitives.slice.slice_length,rust_primitives.slice.array_as_slice,bind_ok]
      step*
      split_ifs <;> step*
    · simp
  rw [run,spec_ok] at spec
  exact spec

/-- SET_CREDITS packs kind in the low byte and index in the high byte. -/
def wireRouters (a : WireEntries) (n : Usize) (count : Nat) : Prop :=
  ∀ j : Usize, j.val < count → ∃ kind index, router j n = ok (kind,index) ∧
    a.val[j.val]!.val[0]!.val = kind.val ||| (index.val <<< 8)

abbrev Queries := Array (Array U8 3#usize) 63#usize

def queryRouters (a : Queries) (n : Usize) (count : Nat) : Prop :=
  ∀ j : Usize, j.val < count → ∃ kind index, router j n = ok (kind,index) ∧
    a.val[j.val]!.val[0]! = kind ∧ a.val[j.val]!.val[1]! = index

private theorem router_total (i n : Usize) : ∃ kind index, router i n = ok (kind,index) := by
  unfold router
  split_ifs <;> simp [lift]

private theorem wire_prefix (n : Usize) (b : StreamBudget) (a : WireEntries)
    (small : n.val ≤ 32) :
    stream_request_loop n b a 0#usize ⦃ out => wireRouters out n (n.val + 2) ⦄ := by
  unfold stream_request_loop
  apply loop.spec_decr_nat (fun s => 63 - s.2.val)
    (fun ⟨rows,i⟩ => wireRouters rows n i.val)
  · rintro ⟨rows,i⟩ prev
    dsimp only [stream_request_loop.body]
    obtain ⟨kind,index,route⟩ := router_total i n
    simp only [route,lift,bind_ok]
    step*
    · refine ⟨?_, by scalar_tac⟩
      intro j hj
      by_cases same : j = i
      · subst j
        refine ⟨kind,index,route,?_⟩
        have sh : i4.val = index.val <<< 8 := by
          rw [i4_post,show (UScalar.cast .U16 index).val = index.val by scalar_tac,
            Nat.mod_eq_of_lt]
          rw [Nat.shiftLeft_eq]
          scalar_tac
        have hi : i.val < 63 := by simpa using i6_post
        simp [a1_post,global_simps,sh,hi]
      have ne : j.val ≠ i.val := by scalar_tac
      rw [show a1.val[j.val]! = rows.val[j.val]! by simp [a1_post,global_simps,ne]]
      exact prev j (by scalar_tac)
    · intro j hj
      exact prev j (by scalar_tac)
  · simp [wireRouters]

private theorem query_prefix (n count : Usize) (a : Queries) (small : count.val ≤ 34) :
    stream_mapping_loop1 n a 0#usize count ⦃ out => queryRouters out n count.val ⦄ := by
  unfold stream_mapping_loop1
  apply loop.spec_decr_nat (fun s => 63 - s.2.val)
    (fun ⟨rows,i⟩ => queryRouters rows n i.val)
  · rintro ⟨rows,i⟩ prev
    dsimp only [stream_mapping_loop1.body]
    obtain ⟨kind,index,route⟩ := router_total i n
    simp only [route,bind_ok]
    step*
    · refine ⟨?_, by scalar_tac⟩
      intro j hj
      by_cases same : j = i
      · subst j
        refine ⟨kind,index,route,?_⟩
        simp [a1_post,global_simps,show i.val < 63 by scalar_tac]
      have ne : j.val ≠ i.val := by scalar_tac
      rw [show a1.val[j.val]! = rows.val[j.val]! by simp [a1_post,global_simps,ne]]
      exact prev j (by scalar_tac)
    · intro j hj
      exact prev j (by scalar_tac)
  · simp [queryRouters]

theorem request_layout (c : U32) (n : Usize) (b : StreamBudget) (p : rm_proto.Credits)
    (small : n.val ≤ 32) (run : stream_request c n b = ok p) :
    p.count.val = n.val + 2 ∧ wireRouters p.entries n (n.val + 2) := by
  unfold stream_request at run
  simp only [lift,bind_ok] at run
  obtain ⟨k,add,run⟩ := bind_result run
  have plus := @UScalar.add_equiv .Usize n 2#usize
  simp only [add,RustM.match.ok] at plus
  obtain ⟨_,_,run⟩ := bind_result run
  obtain ⟨initial,_,run⟩ := bind_result run
  obtain ⟨rows,build,run⟩ := bind_result run
  simp at run
  subst p
  have spec := wire_prefix n b initial small
  rw [build,spec_ok] at spec
  exact ⟨by scalar_tac,spec⟩

/-- A pool is a row in the returned prefix, including its actual capacity. -/
def present (pools : rm_proto.CreditPools) (pool : rm_proto.CreditPool) : Prop :=
  ∃ k : Usize, k.val < pools.count.val ∧ k.val < 30 ∧ Array.index_usize pools.pools k = ok pool

private theorem scanned_cap (pools : rm_proto.CreditPools) (pool : rm_proto.CreditPool)
    (mapped : Bool) (id : U8) (cap : U16) (hits : I32) (row : present pools pool)
    (key : mapped = true → id = pool.id)
    (scan : pool_limit_loop pools pool.kind id mapped core.num.U16.MAX 0#i32 0#usize = ok (cap,hits)) :
    cap.val ≤ pool.total.val := by
  obtain ⟨k,hk,ks,read⟩ := row
  have spec : pool_limit_loop pools pool.kind id mapped core.num.U16.MAX 0#i32 0#usize
      ⦃ r => r.1.val ≤ pool.total.val ⦄ := by
    unfold pool_limit_loop
    apply loop.spec_decr_nat (fun s => 30 - s.2.2.val)
      (fun ⟨v,h,i⟩ => h.val ≤ i.val ∧ i.val ≤ 30 ∧ (k.val < i.val → v.val ≤ pool.total.val))
    · rintro ⟨v,h,i⟩ ⟨hh,hi,prev⟩
      dsimp only [pool_limit_loop.body]
      by_cases same : i = k
      · subst i
        simp only [lift,bind_ok,read,show k < UScalar.cast .Usize pools.count by scalar_tac,
          show k < 30#usize by scalar_tac,ite_true]
        cases mapped
        · simp only [Bool.false_eq_true,ite_false]
          split <;> step* <;> scalar_tac
        · rw [key rfl]
          simp only [ite_true]
          split <;> step* <;> scalar_tac
      step*
      split_ifs <;> step* <;> scalar_tac
    · simp
  rw [scan,spec_ok] at spec
  exact spec

private theorem extra_covered (pools : rm_proto.CreditPools) (pool : rm_proto.CreditPool)
    (extras : Bool) (small : pools.count.val ≤ 30) (row : present pools pool)
    (kind : pool.kind = 1#u8 ∨ pool.kind = 3#u8)
    (scan : stream_mapping_loop0 pools.pools pools.count false 0#usize = ok extras) :
    extras = true := by
  obtain ⟨k,hk,_,read⟩ := row
  have spec : stream_mapping_loop0 pools.pools pools.count false 0#usize ⦃ x => x = true ⦄ := by
    unfold stream_mapping_loop0
    apply loop.spec_decr_nat (fun s => 30 - s.2.val)
      (fun ⟨x,i⟩ => k.val < i.val → x = true)
    · rintro ⟨x,i⟩ prev
      dsimp only [stream_mapping_loop0.body]
      change k.val < i.val → x = true at prev
      by_cases same : i = k
      · subst i
        simp only [lift,bind_ok,read]
        rcases kind with h | h <;> simp [h] <;> step*
      step*
      split_ifs <;> step*
      exact ⟨fun lt => prev (by scalar_tac),by scalar_tac⟩
    · simp
  rw [scan,spec_ok] at spec
  exact spec

def inPool (map : rm_proto.CreditMapping) (kind id : U8) (j : Nat) : Bool :=
  let q := map.queries.val[j]!
  q.val[0]! == kind && q.val[2]! == id

private theorem counted_members (map : rm_proto.CreditMapping) (kind id : U8)
    (q : Array U8 3#usize) (members : U32) (small : map.count.val ≤ 63)
    (key : Array.index_usize q 2#usize = ok id)
    (run : mapped_limit_loop map.count map.queries kind q 0#u32 0#usize = ok members) :
    ((List.range map.count.val).filter (inPool map kind id)).length = members.val := by
  let matching := inPool map kind id
  have spec : mapped_limit_loop map.count map.queries kind q 0#u32 0#usize
      ⦃ m => ((List.range map.count.val).filter matching).length = m.val ⦄ := by
    unfold mapped_limit_loop
    apply loop.spec_decr_nat (fun s => 63 - s.2.val)
      (fun ⟨m,i⟩ => i.val ≤ map.count.val ∧ ((List.range i.val).filter matching).length = m.val)
    · rintro ⟨m,i⟩ ⟨hi,prev⟩
      dsimp only [mapped_limit_loop.body]
      have bound := List.length_filter_le matching (List.range i.val)
      rw [List.length_range,prev] at bound
      have extend : ((List.range (i.val + 1)).filter matching).length =
          m.val + (if matching i.val then 1 else 0) := by
        simp [List.range_succ,List.filter_append,List.filter_cons,prev]
        split <;> simp
      simp only [lift,bind_ok,key]
      by_cases lt : i < UScalar.cast .Usize map.count
      · have is : i.val < 63 := by scalar_tac
        have read : Array.index_usize map.queries i ⦃ x => x = map.queries.val[i.val]! ⦄ := by
          step*; simp_all [global_simps]
        obtain ⟨_,eq,rfl⟩ := spec_imp_exists read
        simp only [lt,ite_true,eq,bind_ok,show i < 63#usize by scalar_tac]
        step*
        split <;> step*
        all_goals try (split <;> step*)
        all_goals simp_all [matching,inPool,global_simps]
        all_goals scalar_tac
      simp [lt,show i.val = map.count.val by scalar_tac] at prev ⊢
      exact prev
    · simp
  rw [run,spec_ok] at spec
  exact spec

/-- In the queried prefix the limit at j is the share selected for j's
    router, possibly reduced by the shared total. Later iterations leave
    the completed prefix unchanged. -/
private theorem limits_prefix (pools : rm_proto.CreditPools) (map : rm_proto.CreditMapping)
    (n : Usize) (mapped complete : Bool) (a out : Limits) (shared : U16) (i j : Usize)
    (small : j.val < 63) (active : j.val < n.val + 2) (covered : j.val < map.count.val)
    (run : stream_limits_loop pools map n mapped complete a shared i = ok (0#i32,out)) :
    (j.val < i.val → out.val[j.val]! = a.val[j.val]!) ∧
    (i.val ≤ j.val → ∃ kind index limit, router j n = ok (kind,index) ∧
      (if mapped then mapped_limit pools map j n
       else pool_limit pools kind 0#u8 false (if j < n then UScalar.cast .U32 n else 1#u32)) =
         ok (0#i32,limit) ∧
      out.val[j.val]!.val ≤ limit.val) := by
  unfold stream_limits_loop at run
  rw [loop.eq_def] at run
  obtain ⟨result,body,tail⟩ := bind_result run
  dsimp only [stream_limits_loop.body] at body
  obtain ⟨stop,inc,body⟩ := bind_result body
  have plus := @UScalar.add_equiv .Usize n 2#usize
  simp only [inc, RustM.match.ok] at plus
  split at body
  · split at body
    · obtain ⟨⟨kind,index⟩,route,body⟩ := bind_result body
      obtain ⟨⟨rc,limit⟩,chosen,body⟩ := bind_result body
      change (if rc != 0#i32 then _ else _) = _ at body
      split at body
      · rename_i bad
        simp only [RustM.ok.injEq] at body
        subst result
        simp at tail
        exact (bne_iff_ne.mp bad tail.1).elim
      rename_i good
      have zero : rc = 0#i32 := by simpa only [bne_iff_ne,ne_eq,not_not] using good
      subst rc
      obtain ⟨x,sel,body⟩ := bind_result body
      obtain ⟨a',upd,body⟩ := bind_result body
      obtain ⟨k,step,body⟩ := bind_result body
      have inc' := @UScalar.add_equiv .Usize i 1#usize
      simp only [step, RustM.match.ok] at inc'
      have decrease : 63 - k.val < 63 - i.val := by scalar_tac
      simp only [RustM.ok.injEq] at body
      subst result
      obtain ⟨prev,next⟩ := limits_prefix pools map n mapped complete a' out shared k j small active covered tail
      have write : Array.update a i x ⦃ b =>
          b.val[i.val]! = x ∧ ∀ z : Nat, z ≠ i.val → b.val[z]! = a.val[z]! ⦄ := by
        step*
        simp_all [global_simps]
      rw [upd,spec_ok] at write
      constructor
      · intro earlier
        exact (prev (by scalar_tac)).trans (write.2 _ (by omega))
      · intro later
        by_cases same : i = j
        · subst i
          refine ⟨kind,index,limit,route,?_,?_⟩
          · cases mapped <;> by_cases h : j < n <;> simpa [lift,covered,h] using chosen
          rw [prev (by scalar_tac),write.1]
          split_ifs at sel <;> simp at sel <;> subst x <;> scalar_tac
        exact next (by scalar_tac)
    · simp at body; subst result; simp at tail; rw [←tail]
      exact ⟨fun _ => rfl,fun h => False.elim (by scalar_tac)⟩
  · simp at body; subst result; simp at tail; rw [←tail]
    exact ⟨fun _ => rfl,fun h => False.elim (by scalar_tac)⟩
termination_by 63 - i.val
decreasing_by exact decrease

/-- The pool identity comes from column 2 of this router's reply.
    Multiplying its limit by the actual membership fits that pool. -/
def routerShare (pools : rm_proto.CreditPools) (map : rm_proto.CreditMapping)
    (j n : Usize) (limit : U16) : Prop :=
  ∃ kind index q id members cap hits,
    router j n = ok (kind,index) ∧ Array.index_usize map.queries j = ok q ∧
    Array.index_usize q 0#usize = ok kind ∧ Array.index_usize q 1#usize = ok index ∧
    Array.index_usize q 2#usize = ok id ∧
    mapped_limit_loop map.count map.queries kind q 0#u32 0#usize = ok members ∧
    pool_limit_loop pools kind id true core.num.U16.MAX 0#i32 0#usize = ok (cap,hits) ∧
    limit.val * members.val ≤ cap.val

private theorem mapped_share (pools : rm_proto.CreditPools) (map : rm_proto.CreditMapping)
    (j n : Usize) (limit : U16) (run : mapped_limit pools map j n = ok (0#i32,limit)) :
    routerShare pools map j n limit := by
  unfold mapped_limit at run
  obtain ⟨⟨kind,index⟩,route,run⟩ := bind_result run
  obtain ⟨q,query,run⟩ := bind_result run
  obtain ⟨a,ha,run⟩ := bind_result run
  split at run
  · simp at run
  rename_i good
  have h : a = kind := by simpa only [bne_iff_ne,ne_eq,not_not] using good
  subst a
  obtain ⟨b,hb,run⟩ := bind_result run
  split at run
  · simp at run
  rename_i right
  have h : b = index := by simpa only [bne_iff_ne,ne_eq,not_not] using right
  subst b
  obtain ⟨members,count,run⟩ := bind_result run
  obtain ⟨id,pool,run⟩ := bind_result run
  have read := run
  unfold pool_limit at read
  obtain ⟨⟨cap,hits⟩,scan,_⟩ := bind_result read
  exact ⟨kind,index,q,id,members,cap,hits,route,query,ha,hb,pool,count,scan,
    pool_limit_capacity _ _ _ _ _ _ _ _ scan run⟩

private theorem selected_limit (pools : rm_proto.CreditPools) (map : rm_proto.CreditMapping)
    (n : Usize) (mapped complete : Bool) (initial budget : StreamBudget)
    (run : stream_limits pools map n mapped complete initial = ok (0#i32,budget))
    (j : Usize) (small : j.val < 63) (active : j.val < n.val + 2) (covered : j.val < map.count.val) :
    ∃ kind index limit, router j n = ok (kind,index) ∧
      (if mapped then mapped_limit pools map j n
       else pool_limit pools kind 0#u8 false (if j < n then UScalar.cast .U32 n else 1#u32)) =
         ok (0#i32,limit) ∧ budget.limits.val[j.val]!.val ≤ limit.val := by
  unfold stream_limits at run
  obtain ⟨_,_,run⟩ := bind_result run
  obtain ⟨_,_,run⟩ := bind_result run
  obtain ⟨_,_,run⟩ := bind_result run
  obtain ⟨shared,_,run⟩ := bind_result run
  obtain ⟨⟨code,out⟩,scan,run⟩ := bind_result run
  simp at run
  obtain ⟨rfl,rfl⟩ := run
  exact (limits_prefix pools map n mapped complete _ out shared _ j
    small active covered scan).2 (Nat.zero_le _)

/-- GPC routers occupy the first n entries, followed by FBP and SYS.
    When mapping is unavailable, charge every router of the kind to
    each candidate pool, even when several pools share that kind. -/
def poolIndices (map : rm_proto.CreditMapping) (n : Usize) (mapped : Bool)
    (pool : rm_proto.CreditPool) : List Nat :=
  if mapped then (List.range map.count.val).filter (inPool map pool.kind pool.id)
  else if pool.kind = 2#u8 then List.range n.val
  else if pool.kind = 1#u8 then [n.val]
  else if pool.kind = 3#u8 then [n.val + 1]
  else []

def coversPools (pools : rm_proto.CreditPools) (map : rm_proto.CreditMapping) (n : Usize) : Prop :=
  map.count.val ≤ n.val + 2 ∧
  ∀ pool, present pools pool → n.val ≤ map.count.val ∧
    (pool.kind = 1#u8 ∨ pool.kind = 3#u8 → map.count.val = n.val + 2)

private theorem fallback_member (pools : rm_proto.CreditPools) (map : rm_proto.CreditMapping)
    (n : Usize) (pool : rm_proto.CreditPool) (j : Usize) (small : n.val ≤ 32)
    (cover : coversPools pools map n) (row : present pools pool)
    (mem : j.val ∈ poolIndices map n false pool) :
    j.val < map.count.val ∧ (∃ idx, router j n = ok (pool.kind,idx)) ∧
    (poolIndices map n false pool).length = (if j < n then UScalar.cast .U32 n else 1#u32).val := by
  obtain ⟨lo,extra⟩ := cover.2 pool row
  simp only [poolIndices,Bool.false_eq_true,ite_false] at mem ⊢
  split at mem
  · rename_i h
    simp at mem
    have lt : j < n := by scalar_tac
    simp [h,router,lt,lift]
    scalar_tac
  split at mem
  · rename_i h
    have eq := extra (Or.inl h)
    simp at mem
    have same : j = n := UScalar.eq_of_val_eq mem
    simp [h,router,same,eq]
  split at mem
  · rename_i h
    have eq := extra (Or.inr h)
    simp at mem
    have ne : j ≠ n := by scalar_tac
    have ge : ¬j < n := by scalar_tac
    simp [h,router,ne,ge,eq,mem]
  simp at mem

private theorem per_member (pools : rm_proto.CreditPools) (map : rm_proto.CreditMapping)
    (n : Usize) (mapped complete : Bool) (initial budget : StreamBudget)
    (limits : stream_limits pools map n mapped complete initial = ok (0#i32,budget))
    (small : n.val ≤ 32) (cover : coversPools pools map n)
    (pool : rm_proto.CreditPool) (row : present pools pool) (j : Usize)
    (mem : j.val ∈ poolIndices map n mapped pool) :
    j.val < n.val + 2 ∧
    budget.limits.val[j.val]!.val * (poolIndices map n mapped pool).length ≤ pool.total.val := by
  have maxCount := cover.1
  have lt : j.val < map.count.val := by
    cases mapped
    · exact (fallback_member pools map n pool j small cover row mem).1
    simp [poolIndices] at mem
    exact mem.1
  obtain ⟨kind,index,limit,route,chosen,bound⟩ :=
    selected_limit _ _ _ _ _ _ _ limits j (by omega) (by omega) lt
  refine ⟨by omega, le_trans (Nat.mul_le_mul_right _ bound) ?_⟩
  cases mapped
  · obtain ⟨_,⟨idx,r⟩,size⟩ := fallback_member pools map n pool j small cover row mem
    rw [route] at r
    simp only [RustM.ok.injEq,Prod.mk.injEq] at r
    have same := r.1
    subst kind
    simp only [Bool.false_eq_true,ite_false] at chosen
    have scan := chosen
    unfold pool_limit at scan
    obtain ⟨⟨cap,hits⟩,scan,_⟩ := bind_result scan
    rw [size]
    exact le_trans (pool_limit_capacity _ _ _ _ _ _ _ _ scan chosen)
      (scanned_cap _ _ _ _ _ _ row (by simp) scan)
  simp only [ite_true] at chosen
  obtain ⟨k,idx,q,id,m,cap,hits,_,read,hk,_,hid,count,scan,share⟩ :=
    mapped_share _ _ _ _ _ chosen
  have query : Array.index_usize map.queries j ⦃ x => x = map.queries.val[j.val]! ⦄ := by
    have js : j.val < 63 := by omega
    step*; simp_all [global_simps]
  have a : Array.index_usize q 0#usize ⦃ x => x = q.val[0]! ⦄ := by step*; simp_all [global_simps]
  have b : Array.index_usize q 2#usize ⦃ x => x = q.val[2]! ⦄ := by step*; simp_all [global_simps]
  rw [read,spec_ok] at query
  rw [hk,spec_ok] at a
  rw [hid,spec_ok] at b
  simp only [poolIndices,ite_true,List.mem_filter,inPool,←query,←a,←b,Bool.and_eq_true,
    beq_iff_eq] at mem
  obtain ⟨_,rfl,rfl⟩ := mem
  simp only [poolIndices,ite_true,counted_members map pool.kind pool.id q m (by omega) hid count]
  exact le_trans share (scanned_cap _ _ _ _ _ _ row (fun _ => rfl) scan)

/-- All submitted entries identify their router. Only the queried prefix
    has reply rows when RM reports GPC pools alone. -/
def routerIdentity (p : rm_proto.Credits) (map : rm_proto.CreditMapping)
    (n : Usize) (mapped : Bool) : Prop :=
  ∀ j : Usize, j.val < n.val + 2 → ∃ kind index,
    router j n = ok (kind,index) ∧
    p.entries.val[j.val]!.val[0]!.val = kind.val ||| (index.val <<< 8) ∧
    (mapped = true → j.val < map.count.val →
      map.queries.val[j.val]!.val[0]! = kind ∧ map.queries.val[j.val]!.val[1]! = index)

theorem submitted_pools (pools : rm_proto.CreditPools) (map : rm_proto.CreditMapping)
    (n : Usize) (mapped complete : Bool) (initial budget : StreamBudget) (p : rm_proto.Credits)
    (limits : stream_limits pools map n mapped complete initial = ok (0#i32,budget))
    (small : n.val ≤ 32) (cover : coversPools pools map n)
    (wire : wireRouters p.entries n (n.val + 2))
    (fit : withinBudget p.entries budget.limits (n.val + 2) budget.total.val) :
    routerIdentity p map n mapped ∧
    ∀ pool, present pools pool →
      ((poolIndices map n mapped pool).map (allocation p.entries)).sum ≤ pool.total.val := by
  constructor
  · intro j active
    obtain ⟨kind,index,route,word⟩ := wire j active
    refine ⟨kind,index,route,word,?_⟩
    intro enabled covered
    subst mapped
    have js : j.val < 63 := by omega
    obtain ⟨_,_,limit,_,chosen,_⟩ := selected_limit _ _ _ _ _ _ _ limits j js active covered
    simp only [ite_true] at chosen
    obtain ⟨k,idx,q,_,_,_,_,r,read,hk,hi,_⟩ := mapped_share _ _ _ _ limit chosen
    rw [route] at r
    simp only [RustM.ok.injEq,Prod.mk.injEq] at r
    obtain ⟨rfl,rfl⟩ := r
    have query : Array.index_usize map.queries j ⦃ x => x = map.queries.val[j.val]! ⦄ := by
      step*; simp_all [global_simps]
    have a : Array.index_usize q 0#usize ⦃ x => x = q.val[0]! ⦄ := by step*; simp_all [global_simps]
    have b : Array.index_usize q 1#usize ⦃ x => x = q.val[1]! ⦄ := by step*; simp_all [global_simps]
    rw [read,spec_ok] at query
    rw [hk,spec_ok] at a
    rw [hi,spec_ok] at b
    rw [←query]
    exact ⟨a.symm,b.symm⟩
  intro pool row
  let js := poolIndices map n mapped pool
  by_cases empty : js.length = 0
  · change (js.map _).sum ≤ _
    rw [List.length_eq_zero_iff.mp empty]
    simp
  have pos : 0 < js.length := by omega
  have bound : ∀ i ∈ js, allocation p.entries i ≤ pool.total.val / js.length := by
    intro i hi
    have si : i ≤ 34 := by
      have mc := cover.1
      unfold js poolIndices at hi
      split_ifs at hi <;> simp at hi <;> omega
    let j : Usize := UScalar.ofNat i (by scalar_tac)
    have eq : j.val = i := by unfold j; scalar_tac
    obtain ⟨lt,h⟩ := per_member _ _ _ _ _ _ _ limits small cover pool row j (by rwa [eq])
    rw [eq] at lt h
    exact (Nat.le_div_iff_mul_le pos).mpr (le_trans (Nat.mul_le_mul_right _ (fit.2 i lt).2) h)
  have sum : ∀ xs : List Nat, (∀ i ∈ xs, allocation p.entries i ≤ pool.total.val / js.length) →
      (xs.map (allocation p.entries)).sum ≤ pool.total.val / js.length * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      intro each
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      have first := each i (by simp)
      have rest := ih (fun k h => each k (List.mem_cons_of_mem i h))
      omega
  exact le_trans (sum js bound) (Nat.div_mul_le_self _ _)

/-- For a successful mapping the driver reply is used verbatim.
    On an unsupported query the collector restores the requested count
    and does not use any returned pool IDs. -/
def mappingReply {O : Type} (inst : ProfilerOs O) (os next : O) (r : RmIds)
    (pools : rm_proto.CreditPools) (n : Usize) (map : rm_proto.CreditMapping) (rc : I32) : Prop :=
  (pools.count = 0#u32 ∧ rc = (-95)#i32 ∧ next = os) ∨
  ∃ request response, inst.rm_credit_mapping os r request = ok (rc,next,response) ∧
    queryRouters request.queries n request.count.val ∧
    map.count = request.count ∧
    map = (if rc = 0#i32 then response else {response with count := request.count})

private theorem mapping_origin {O : Type} (inst : ProfilerOs O) (os next : O) (r : RmIds)
    (pools : rm_proto.CreditPools) (n : Usize) (empty map : rm_proto.CreditMapping) (rc : I32)
    (init : rm_proto.CreditMapping.empty = ok empty)
    (small : n.val ≤ 32) (accepted : rc ≠ (-71)#i32)
    (run : stream_mapping inst os r pools n empty = ok (rc,next,map)) :
    mappingReply inst os next r pools n map rc ∧ coversPools pools map n := by
  unfold stream_mapping at run
  split at run
  · rename_i none
    simp at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    unfold rm_proto.CreditMapping.empty at init
    obtain ⟨_,_,init⟩ := bind_result init
    obtain ⟨_,_,init⟩ := bind_result init
    simp at init
    subst empty
    exact ⟨Or.inl ⟨none,rfl,rfl⟩,by simp [coversPools,present,none]⟩
  split at run
  · simp at run
    exact (accepted run.1.symm).elim
  have size : pools.count.val ≤ 30 := by scalar_tac
  obtain ⟨extras,scan,run⟩ := bind_result run
  obtain ⟨count,choice,run⟩ := bind_result run
  have length : count.val = (if extras then n.val + 2 else n.val) := by
    cases extras
    · simp at choice; simp [←choice]
    simp only [ite_true] at choice
    have plus := @UScalar.add_equiv .Usize n 2#usize
    simp only [choice,RustM.match.ok] at plus
    scalar_tac
  have covered : ∀ m : rm_proto.CreditMapping, m.count.val = count.val → coversPools pools m n := by
    intro m eq
    refine ⟨by split_ifs at length <;> omega,?_⟩
    intro pool row
    refine ⟨by split_ifs at length <;> omega,?_⟩
    intro kind
    rw [eq,length,extra_covered _ _ _ size row kind scan,ite_eq_left rfl]
  simp only [lift,bind_ok] at run
  obtain ⟨a,build,run⟩ := bind_result run
  have bound : count.val ≤ 34 := by split_ifs at length <;> omega
  have keys := query_prefix n count empty.queries bound
  rw [build,spec_ok] at keys
  have narrow : (UScalar.cast .U16 count).val = count.val := by scalar_tac
  obtain ⟨⟨code,after,reply⟩,query,run⟩ := bind_result run
  change (if code != 0#i32 then _ else _) = _ at run
  split at run
  · rename_i bad
    simp at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    refine ⟨Or.inr ⟨_,_,query,?_,rfl,by rw [ite_eq_right (bne_iff_ne.mp bad)]⟩,covered _ narrow⟩
    exact narrow.symm ▸ keys
  rename_i good
  have hz : code = 0#i32 := by simpa only [bne_iff_ne,ne_eq,not_not] using good
  subst code
  split at run
  · simp at run; exact (accepted run.1.symm).elim
  split at run
  · simp at run; exact (accepted run.1.symm).elim
  rename_i goodCount
  simp at run
  obtain ⟨rfl,rfl,rfl⟩ := run
  simp at goodCount
  refine ⟨Or.inr ⟨_,_,query,?_,by scalar_tac,by simp⟩,covered _ (by scalar_tac)⟩
  exact narrow.symm ▸ keys

/-- A successful budget uses the returned total verbatim. Only an
    unsupported total query with complete mapping can omit this cap. -/
def discovered {O : Type} (inst : ProfilerOs O) (r : RmIds) (os ready : O)
    (n : Usize) (initial budget : StreamBudget) (p : rm_proto.Credits) : Prop :=
  ∃ rc pools next empty mrc before map complete,
    inst.rm_credit_pools os r = ok ((rc,pools),next) ∧
    rm_proto.CreditMapping.empty = ok empty ∧
    (if rc = 0#i32 then
       stream_mapping inst next r pools n empty = ok (mrc,before,map) ∧
       mappingReply inst next before r pools n map mrc ∧ coversPools pools map n ∧
       routerIdentity p map n (decide (mrc = 0#i32)) ∧
       ∀ pool, present pools pool →
         ((poolIndices map n (decide (mrc = 0#i32)) pool).map (allocation p.entries)).sum ≤ pool.total.val
     else mrc = rc ∧ before = next ∧ map = empty ∧ wireRouters p.entries n (n.val + 2)) ∧
    complete = (decide (mrc = 0#i32) && decide (map.count.val = n.val + 2)) ∧
    stream_limits pools map n (decide (mrc = 0#i32)) complete
      {initial with total := budget.total} = ok (0#i32,budget) ∧
    (inst.rm_total_credits before r = ok ((0#i32,budget.total),ready) ∨
      (complete = true ∧ budget.total = core.num.U32.MAX ∧
       ∃ code value, inst.rm_total_credits before r = ok ((code,value),ready) ∧
         unsupported_rc code = ok true))

private lemma limits_total (pools : rm_proto.CreditPools) (map : rm_proto.CreditMapping)
    (n : Usize) (mapped complete : Bool) (initial budget : StreamBudget)
    (run : stream_limits pools map n mapped complete initial = ok (0#i32,budget)) :
    initial.total = budget.total := by
  unfold stream_limits at run
  obtain ⟨_,_,run⟩ := bind_result run
  obtain ⟨_,_,run⟩ := bind_result run
  obtain ⟨_,_,run⟩ := bind_result run
  obtain ⟨_,_,run⟩ := bind_result run
  obtain ⟨⟨_,_⟩,_,run⟩ := bind_result run
  simp at run
  rw [←run.2]

theorem stream_budget_origin {O : Type} (inst : ProfilerOs O) (os ready : O)
    (r : RmIds) (n : Usize) (initial budget : StreamBudget)
    (p : rm_proto.Credits) (small : n.val ≤ 32)
    (wire : wireRouters p.entries n (n.val + 2))
    (fit : withinBudget p.entries budget.limits (n.val + 2) budget.total.val)
    (run : stream_budget inst os r n initial = ok (0#i32,ready,budget)) :
    discovered inst r os ready n initial budget p := by
  unfold stream_budget at run
  obtain ⟨⟨⟨rc,pools⟩,os1⟩,input,run⟩ := bind_result run
  change (if rc != 0#i32 then _ else _) = _ at run
  split at run
  case' isTrue bad =>
    obtain ⟨support,_,run⟩ := bind_result run
    cases support
    · simp at run; exact (bne_iff_ne.mp bad run.1).elim
    simp only [ite_true] at run
  all_goals
    obtain ⟨empty,init,run⟩ := bind_result run
    obtain ⟨⟨before,reply,mrc⟩,origin,run⟩ := bind_result run
    have source : if rc = 0#i32 then stream_mapping inst os1 r pools n empty = ok (mrc,before,reply)
        else mrc = rc ∧ before = os1 ∧ reply = empty := by
      split at origin
      · rename_i h
        obtain ⟨⟨a,b,d⟩,call,origin⟩ := bind_result origin
        simp at origin
        obtain ⟨rfl,rfl,rfl⟩ := origin
        rwa [ite_eq_left h]
      rename_i h
      rw [ite_eq_right h]
      simp at origin
      exact ⟨origin.2.2.symm,origin.1.symm,origin.2.1.symm⟩
    change (if mrc != 0#i32 then _ else _) = _ at run
    split at run
    case' isTrue bad =>
      obtain ⟨support,allowed,run⟩ := bind_result run
      cases support
      · simp at run; exact (bne_iff_ne.mp bad run.1).elim
      simp only [ite_true] at run
      have accepted : mrc ≠ (-71)#i32 := by
        intro e; rw [e] at allowed; simp [unsupported_rc] at allowed
    case' isFalse good =>
      have accepted : mrc ≠ (-71)#i32 := by scalar_tac
  all_goals
    obtain ⟨⟨⟨trc,total⟩,after⟩,query,run⟩ := bind_result run
    obtain ⟨⟨map,complete⟩,check,run⟩ := bind_result run
    have identity : map = reply ∧
        complete = (decide (mrc = 0#i32) && decide (map.count.val = n.val + 2)) := by
      split at check
      · rename_i h
        simp only [lift,bind_ok] at check
        obtain ⟨k,add,check⟩ := bind_result check
        have plus := @UScalar.add_equiv .Usize n 2#usize
        simp only [add,RustM.match.ok] at plus
        simp at check
        obtain ⟨rfl,rfl⟩ := check
        simp [h]; scalar_tac
      rename_i h
      simp at check
      obtain ⟨rfl,rfl⟩ := check
      simp [h]
    have exactCount := identity.2
    rw [←identity.1] at source
    change (if trc != 0#i32 then _ else _) = _ at run
    split at run
    case' isTrue bad =>
      cases complete
      · simp at run; exact (bne_iff_ne.mp bad run.1).elim
      simp only [ite_true] at run
      obtain ⟨support,unsupported,run⟩ := bind_result run
      cases support
      · simp at run; exact (bne_iff_ne.mp bad run.1).elim
      simp only [ite_true,ite_eq_right (bne_iff_ne.mp bad),bind_ok] at run
      obtain ⟨⟨code,b⟩,limits,run⟩ := bind_result run
      simp at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      have eq := limits_total _ _ _ _ _ _ _ limits
      refine ⟨rc,pools,os1,empty,mrc,before,map,true,input,init,?_,exactCount,?_,
        Or.inr ⟨rfl,eq.symm,trc,total,query,unsupported⟩⟩
      · split at source
        · rename_i h
          rw [ite_eq_left h]
          obtain ⟨reply,cover⟩ := mapping_origin _ _ _ _ _ _ _ _ _ init small accepted source
          exact ⟨source,reply,cover,submitted_pools _ _ _ _ _ _ _ _ limits small cover wire fit⟩
        · rename_i h; rw [ite_eq_right h]; exact ⟨source.1,source.2.1,source.2.2,wire⟩
      · rw [←eq]; exact limits
    · rename_i good
      have eq : trc = 0#i32 := by simpa only [bne_iff_ne,ne_eq,not_not] using good
      subst trc
      simp only [ite_true,bind_ok] at run
      obtain ⟨⟨code,b⟩,limits,run⟩ := bind_result run
      simp at run
      obtain ⟨rfl,rfl,rfl⟩ := run
      have eq := limits_total _ _ _ _ _ _ _ limits
      refine ⟨rc,pools,os1,empty,mrc,before,map,complete,input,init,?_,exactCount,?_,Or.inl ?_⟩
      · split at source
        · rename_i h
          rw [ite_eq_left h]
          obtain ⟨reply,cover⟩ := mapping_origin _ _ _ _ _ _ _ _ _ init small accepted source
          exact ⟨source,reply,cover,submitted_pools _ _ _ _ _ _ _ _ limits small cover wire fit⟩
        · rename_i h; rw [ite_eq_right h]; exact ⟨source.1,source.2.1,source.2.2,wire⟩
      · rw [←eq]; exact limits
      · rw [←eq]; exact query

/-- Every path from discovery to SET_CREDITS checks the entire request,
    including a submission that returns an ioctl or firmware error. -/
theorem set_stream_credits_ops_bounded {O : Type} (inst : ProfilerOs O) (os : O)
    (r : RmIds) (c : U32) (top : rm_proto.Topology) (rc : I32) (final : O)
    (run : set_stream_credits_ops inst os r c top = ok (rc, final)) :
    (rc = (-22)#i32 ∧ final = os) ∨
    ∃ n counts zero status ready budget,
      logical_counts top = ok (n,counts) ∧
      core.array.repeat 63#usize core.U16.Insts.CoreCloneClone 0#u16 = ok zero ∧
      stream_budget inst os r n ⟨zero,0#u32⟩ = ok (status,ready,budget) ∧
      ((status ≠ 0#i32 ∧ rc = status ∧ final = ready) ∨
       (status = 0#i32 ∧ ∃ p, stream_request c n budget = ok p ∧
        ((credits_fit p budget = ok false ∧ rc = (-28)#i32 ∧ final = ready) ∨
         (p.count.val = n.val + 2 ∧ wireRouters p.entries n (n.val + 2) ∧
          withinBudget p.entries budget.limits (n.val + 2) budget.total.val ∧
          discovered inst r os ready n ⟨zero,0#u32⟩ budget p ∧
          ∃ reply updated, inst.rm_cmd_credits ready r p = ok (reply,final,updated))))) := by
  unfold set_stream_credits_ops at run
  split at run
  · left; simpa [eq_comm] using run
  obtain ⟨⟨_,_⟩,_,run⟩ := bind_result run
  obtain ⟨b,_,run⟩ := bind_result run
  split at run
  · left; simpa [eq_comm] using run
  obtain ⟨⟨n,counts⟩,hc,run⟩ := bind_result run
  obtain ⟨zero,hz,run⟩ := bind_result run
  obtain ⟨⟨status,ready,budget⟩,hb,run⟩ := bind_result run
  right
  refine ⟨n,counts,zero,status,ready,budget,hc,hz,hb,?_⟩
  change (if status != 0#i32 then ok (status,ready) else _) = _ at run
  split at run
  · rename_i bad
    left
    exact ⟨bne_iff_ne.mp bad, by simpa [eq_comm] using run⟩
  rename_i good
  right
  have hzrc : status = 0#i32 := by simpa only [bne_iff_ne,ne_eq,not_not] using good
  subst status
  refine ⟨rfl,?_⟩
  obtain ⟨p,hp,run⟩ := bind_result run
  obtain ⟨pass,hf,run⟩ := bind_result run
  refine ⟨p,hp,?_⟩
  cases pass
  · left; exact ⟨hf, by simpa [eq_comm] using run⟩
  simp only [ite_true] at run
  obtain ⟨⟨reply,after,updated⟩,submit,run⟩ := bind_result run
  right
  have small := count_bound _ _ _ hc
  obtain ⟨count,wire⟩ := request_layout _ _ _ _ small hp
  have fit := submitted_bound _ _ hf
  rw [count] at fit
  refine ⟨count,wire,fit,stream_budget_origin _ _ _ _ _ _ _ _ small wire fit hb,reply,updated,?_⟩
  change (if reply = 0#i32 then (if updated.status != 0#u8 then ok ((-5)#i32, after) else ok (reply,after)) else ok (reply,after)) = _ at run
  split_ifs at run <;> simp at run <;> rw [←run.2] <;> exact submit

/-- After a power release failure the entire retry is one command. -/
theorem retry_power_only {O : Type} (inst : ProfilerOs O) (s t u : O) (r : RmIds)
    (ch : U32) (rc : I32) (bad : rc ≠ 0#i32)
    (failed : inst.rm_cmd_stop_step s r ch false 1#u8 = ok (rc,t))
    (retry : inst.rm_cmd_stop_step t r ch false 1#u8 = ok (0#i32,u)) :
    release_stream_ops inst s r ch 1#u8 = ok (rc,t,1#u8) ∧
    release_stream_ops inst t r ch 1#u8 = ok (0#i32,u,0#u8) := by
  obtain ⟨j,h,step⟩ := release_no_duplicate inst t u r ch _ (by decide) retry
  have hz : j = 0#u8 := by scalar_tac
  rw [release_stream_step inst s t r ch _ _ (by decide) failed, ite_eq_right bad,
    step,hz,release_finished]
  exact ⟨rfl,rfl⟩

/-- The saved cursor bounds every command of a retry. Changing the
    response to any completed command has no effect, even on errors.
    The next retry can only use a smaller or equal cursor. -/
theorem release_suffix {O : Type} (inst other : ProfilerOs O) (s : O) (r : RmIds)
    (ch : U32) (n : U8)
    (responds : ∀ t (j : U8), j.val ≤ n.val → ∃ rc u, inst.rm_cmd_stop_step t r ch false j = ok (rc,u))
    (agree : ∀ t (j : U8), j.val ≤ n.val →
      inst.rm_cmd_stop_step t r ch false j = other.rm_cmd_stop_step t r ch false j) :
    ∃ rc t k, release_stream_ops inst s r ch n = ok (rc,t,k) ∧
      release_stream_ops other s r ch n = ok (rc,t,k) ∧ k.val ≤ n.val := by
  by_cases z : n = 0#u8
  · subst n; exact ⟨_,_,_,release_finished ..,release_finished ..,le_rfl⟩
  obtain ⟨rc,u,cmd⟩ := responds s n le_rfl
  have same := (agree s n le_rfl).symm.trans cmd
  by_cases good : rc = 0#i32
  · subst rc
    obtain ⟨k,d,step⟩ := release_no_duplicate inst s u r ch n z cmd
    obtain ⟨j,e,next⟩ := release_no_duplicate other s u r ch n z same
    have eq : j = k := UScalar.eq_of_val_eq (by omega)
    subst j
    rw [step,next]
    obtain ⟨code,v,last,h1,h2,le⟩ := release_suffix inst other u r ch k
      (fun t i h => responds t i (by omega)) (fun t i h => agree t i (by omega))
    exact ⟨code,v,last,h1,h2,by omega⟩
  · rw [release_stream_step inst s u r ch n rc z cmd,
      release_stream_step other s u r ch n rc z same, ite_eq_right good, ite_eq_right good]
    exact ⟨rc,u,n,rfl,rfl,le_rfl⟩
termination_by n.val
decreasing_by omega

end ProfilerFfiProof
