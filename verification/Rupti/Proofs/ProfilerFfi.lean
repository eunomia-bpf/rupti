import Rupti.Extraction
import Rupti.Proofs.RmGraphFfi
import Rupti.Proofs.Completeness

open CoreModels Aeneas Aeneas.Std RustM WP rupti
set_option maxHeartbeats 2000000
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
  startRc : I32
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

def profLogInst : profiler_ops.ProfilerOs ProfLog where
  rm_free s _ := ok (s.freeRc, { s with frees := s.frees + 1 })
  rm_alloc_pm s _ _ _ _ := ok (s.allocPmRc, s)
  rm_cmd_perm s _ := ok ((s.permRc, s.permVals), s)
  rm_cmd_stop_step s _ _ _ _ := ok (s.stopRc, s)
  rm_cmd_start_step s _ _ _ st _ := ok ((s.startRc, s.startChan), s, st)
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

theorem pm_stop_stage_ops_zero {O : Type} (inst : profiler_ops.ProfilerOs O) (os : O)
    (r : profiler_ops.RmIds) (ch : U32) (pc : Bool) :
    profiler_ops.pm_stop_stage_ops inst os r ch pc 0#u8 ⦃ res => res = (0#i32, os) ⦄ := by
  unfold profiler_ops.pm_stop_stage_ops profiler_ops.pm_stop_stage_ops_loop
  rw [loop.eq_def]
  simp [profiler_ops.pm_stop_stage_ops_loop.body]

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

theorem pm_credits_ops_rejects_empty {O : Type} (inst : profiler_ops.ProfilerOs O) (os : O)
    (r : profiler_ops.RmIds) (ch : U32) (counts : Slice U16) (he : counts.length = 0) :
    profiler_ops.pm_credits_ops inst os r ch counts ⦃ res => res = ((-22)#i32, os) ⦄ := by
  unfold profiler_ops.pm_credits_ops
  have h0 : counts.len = 0#usize := by apply UScalar.eq_of_val_eq; simp [he]
  simp [CoreModels.core.slice.Slice.len, rust_primitives.slice.slice_length, h0]

theorem pm_exec_ops_validates_before_ioctl (s : ProfLog) (r : profiler_ops.RmIds)
    (profile : pma.ChipProfile) (b : rm_proto.Batch) (hmode : b.mode ≠ 0#u32 ∧ b.mode ≠ 1#u32) :
    profiler_ops.pm_exec_ops profLogInst s r profile b ⦃ res =>
      res = ((-22)#i32, s, b) ∧ res.2.1.batches = s.batches ⦄ := by
  unfold profiler_ops.pm_exec_ops pma.valid_mode
  have h0 : b.mode.val ≠ 0 := u32_val_ne_of_ne hmode.1
  have h1 : b.mode.val ≠ 1 := u32_val_ne_of_ne hmode.2
  have hgt : ¬ b.mode.val ≤ 1 := by omega
  simp [hgt]

theorem pm_span_ops_rejects_oversize (s : ProfLog) (c : rm_proto.Cursor) (g n : U64)
    (hbig : n > 4292870144#u64) :
    profiler_ops.pm_span_ops profLogInst s c g n ⦃ res =>
      res = (.None, s) ∧ res.2.fences = s.fences ⦄ := by
  unfold profiler_ops.pm_span_ops
  simp [hbig]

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

-- Rollback proof: if fecs_open_ops allocates FECS but bind or enable fails, rm_free ALWAYS runs!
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

-- Rollback proof: if rm_map_ioctl succeeds and mmap_ro fails, rm_map_ops calls rm_unmap_ops!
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
  split <;> first | simp | (split <;> simp)

theorem topology_variant_rejects_zero_gpcs (top : rm_proto.Topology)
    (h0 : top.gpcs = 0#u32) :
    profiler_ops.topology_variant top ⦃ res => res.1 ≠ 0#i32 ∧ res.2 = .None ⦄ := by
  unfold profiler_ops.topology_variant
  apply spec_bind (pma_variant_total top.architecture top.implementation)
  intro o _
  cases o <;> simp [h0]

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
  unfold profiler_ops.query_credits_ops
  simp only [profLogInst, bind_ok]
  have hne : s.poolsRc.val ≠ 0 := i32_val_ne_zero herr
  change (if s.poolsRc = 0#i32 then _ else _) ⦃ _ ⦄
  simp only [herr, ite_false]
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
    profiler_ops.extra_credit_sys_ops profLogInst s r ⦃ res => res = (.None, s) ⦄ := by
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
    profiler_ops.release_domains_ops inst os r .Legacy profile ⦃ res => res = ((-95)#i32, os) ⦄ := by
  unfold profiler_ops.release_domains_ops pma.pmm_domains
  simp

end ProfilerFfiProof
