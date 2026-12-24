import Rupti.Extraction
import Rupti.Proofs.ProfilerFfi
import Rupti.Proofs.Storage

open CoreModels Aeneas Aeneas.Std RustM WP rupti
set_option maxHeartbeats 2000000
namespace CountersFfiProof

private theorem i32_val_ne_zero {x : I32} (h : x ≠ 0#i32) : x.val ≠ 0 :=
  fun h0 => h (by scalar_tac)

structure CntLog where
  curPid : I32
  pageSz : I32
  ctlFd : I32
  gpuFd : I32
  allocRootRc : I32
  allocRootObj : U32
  gpuIdsRc : I32
  gpuIds : Array U32 32#usize
  gpuInfoRc : I32
  gpuInfo : Array U32 8#usize
  allocDevRc : I32
  allocSubRc : I32
  allocMemRc : I32
  topoRc : I32
  topoVal : rm_proto.Topology
  pmOpenRc : I32
  pmStartRc : I32
  pmStopRc : I32
  setCredRc : I32
  pmProgRc : I32
  pmProgRegs : Array U32 9#usize
  pmStreamEnRc : I32
  pmExecRc : I32
  pmUpdateRc : I32
  rmMapRc : I32
  rmUnmapRc : I32
  relDomRc : I32
  rmFreeRc : I32
  sampleGpuRc : I32
  sampleGpuVal : U64
  pmaPkt : Array U32 8#usize
  closes : Nat
  unmaps : Nat
  frees : Nat
  stops : Nat

def cntLogInst : counter_ops.CounterOs CntLog where
  getpid s := ok s.curPid
  getpagesize s := ok s.pageSz
  open_nvidiactl s := ok (s.ctlFd, s)
  open_nvidia_minor s _ := ok (s.gpuFd, s)
  close_fd s _ := ok { s with closes := s.closes + 1 }
  rm_alloc_root s _ _ := ok ((s.allocRootRc, s.allocRootObj), s)
  rm_gpu_ids s _ := ok ((s.gpuIdsRc, s.gpuIds), s)
  rm_gpu_info s _ _ := ok ((s.gpuInfoRc, s.gpuInfo), s)
  rm_alloc_dev s _ _ _ := ok (s.allocDevRc, s)
  rm_alloc_sub s _ _ _ _ := ok (s.allocSubRc, s)
  rm_alloc_mem s _ _ _ _ _ _ := ok (s.allocMemRc, s)
  rm_topology s _ := ok ((s.topoRc, s.topoVal), s)
  pm_open s _ := ok (s.pmOpenRc, s)
  pm_start s _ st := ok (s.pmStartRc, s, st)
  pm_stop s _ _ := ok (s.pmStopRc, { s with stops := s.stops + 1 })
  set_stream_credits s _ _ _ := ok (s.setCredRc, s)
  pm_program s _ _ _ := ok ((s.pmProgRc, s.pmProgRegs), s)
  pm_stream_enable s _ _ _ := ok (s.pmStreamEnRc, s)
  pm_exec s _ _ b := ok (s.pmExecRc, s, b)
  pm_update s _ c := ok (s.pmUpdateRc, s, c)
  rm_map s _ _ m := ok (s.rmMapRc, s, m)
  rm_unmap s _ m := ok (s.rmUnmapRc, { s with unmaps := s.unmaps + 1 }, { m with address := 0#usize })
  release_domains s _ _ _ := ok (s.relDomRc, s)
  rm_free s _ := ok (s.rmFreeRc, { s with frees := s.frees + 1 })
  rm_sample_gpu s _ _ _ := ok ((s.sampleGpuRc, s.sampleGpuVal), s)
  acquire_fence s := ok s
  read_pma_packet s _ _ := ok s.pmaPkt

theorem slot_pid_matches_sound (st : core.option.Option counter_ops.ActiveState) (pid : I32) :
    counter_ops.slot_pid_matches st pid ⦃ b =>
      b = true ↔ ∀ s, st = .Some s → s.pid = pid ⦄ := by
  cases st <;> simp [counter_ops.slot_pid_matches]

theorem validate_source_rejects_bad_header (src : counter_ops.Source) (extra : Array U32 15#usize)
    (hbad : src.profiler.fd < 3#i32 ∨ src.subdevice = 0#u32 ∨ src.read_end < 4#u32) :
    counter_ops.validate_source src extra ⦃ b => b = false ⦄ := by
  unfold counter_ops.validate_source
  rcases hbad with h1 | h2 | h3
  · simp [h1]
  · by_cases h1 : src.profiler.fd < 3#i32 <;> simp [h1, h2]
  · by_cases h1 : src.profiler.fd < 3#i32 <;> by_cases h2 : src.subdevice = 0#u32 <;> simp [h1, h2, h3]

theorem attach_slot_ops_sound (slot : core.option.Option counter_ops.ActiveState)
    (pid : I32) (src : counter_ops.Source) (extra : Array U32 15#usize) (peak : U32) :
    counter_ops.attach_slot_ops slot pid src extra peak ⦃ res =>
      (slot = .None → res.1 = 0#i32 ∧ res.2 = .Some { pid, source := src, extra, peak, owned := .None }) ∧
      (∀ s, slot = .Some s → res.1 = (-16)#i32 ∧ res.2 = .Some s) ⦄ := by
  cases slot <;> simp [counter_ops.attach_slot_ops, CoreModels.core.option.Option.is_some]

theorem detach_slot_ops_preserves_owned (slot : core.option.Option counter_ops.ActiveState) :
    counter_ops.detach_slot_ops slot ⦃ res =>
      res.1 = 0#i32 ∧
      (∀ s c, slot = .Some s → s.owned = .Some c → res.2 = .Some s) ∧
      (∀ s, slot = .Some s → s.owned = .None → res.2 = .None) ⦄ := by
  cases slot with
  | none => simp [counter_ops.detach_slot_ops]
  | some s =>
    cases ho : s.owned
    · simp [counter_ops.detach_slot_ops, CoreModels.core.option.Option.is_none,
        CoreModels.core.option.Option.is_some, ho]
      rintro _ c rfl hc; simp [ho] at hc
    · simp [counter_ops.detach_slot_ops, CoreModels.core.option.Option.is_none,
        CoreModels.core.option.Option.is_some, ho]
      rintro _ _ rfl _; rfl

theorem truncate_snapshot_preserves_header (full : counter_ops.FullSnapshot) :
    counter_ops.truncate_snapshot full ⦃ s => s.time = full.time ∧ s.reserved = 0#u32 ⦄ := by
  unfold counter_ops.truncate_snapshot
  step*

private theorem array_index_mut_ok {T : Type} {n : Usize} (a : Array T n) (i : Usize)
    (hi : i.val < n.val) :
    a.index_mut_usize i ⦃ _ => True ⦄ := by
  unfold Array.index_mut_usize
  step*

theorem read_snapshot_ops_propagates_pm_exec_err (s : CntLog) (active : counter_ops.ActiveState)
    (out : counter_ops.FullSnapshot) (hpeak : active.peak = 0#u32) (herr : s.pmExecRc ≠ 0#i32) :
    counter_ops.read_snapshot_ops cntLogInst s active out ⦃ res =>
      res.1 = s.pmExecRc ∧ res.2.2 = out ⦄ := by
  have hloop : ∀ (ops : Array pma.RegOp 124#usize) (i : Usize), i.val ≤ 5 →
      counter_ops.read_snapshot_ops_loop0 active.source.registers ops i ⦃ _ => True ⦄ := by
    intro ops i hi
    have hk : ∀ k (ops : Array pma.RegOp 124#usize) (i : Usize), 5 - i.val = k →
        counter_ops.read_snapshot_ops_loop0 active.source.registers ops i ⦃ _ => True ⦄ := by
      intro k
      induction k with
      | zero =>
        intro ops i hki
        unfold counter_ops.read_snapshot_ops_loop0
        rw [loop.eq_def]
        have hge : ¬ (i < 5#usize) := by scalar_tac
        simp [counter_ops.read_snapshot_ops_loop0.body, hge]
      | succ k ih =>
        intro ops i hki
        unfold counter_ops.read_snapshot_ops_loop0
        rw [loop.eq_def]
        have hlt : i < 5#usize := by scalar_tac
        have hbody : counter_ops.read_snapshot_ops_loop0.body active.source.registers ops i ⦃ cf =>
            ∃ ops' i2, cf = .cont (ops', i2) ∧ i2.val = i.val + 1 ⦄ := by
          simp only [counter_ops.read_snapshot_ops_loop0.body, hlt, ite_true]
          step as ⟨i1, _⟩
          apply spec_bind (array_index_mut_ok ops i (by scalar_tac))
          rintro ⟨ro, back⟩ _
          apply spec_bind (array_index_mut_ok (back { ro with offset := i1 }) i (by scalar_tac))
          rintro ⟨ro1, back1⟩ _
          step as ⟨i2, hi2⟩
          exact ⟨_, i2, rfl, by omega⟩
        apply spec_bind hbody
        rintro _ ⟨ops', i2, rfl, hi2⟩
        exact ih ops' i2 (by omega)
    exact hk (5 - i.val) ops i rfl
  unfold counter_ops.read_snapshot_ops
  apply spec_bind (RmGraphFfiProof.batch_empty_zero_count 1#u32)
  intro batch _
  simp only [hpeak, ite_true, bind_ok]
  apply spec_bind (hloop batch.ops 0#usize (by decide))
  intro ops1 _
  have hne : s.pmExecRc.val ≠ 0 := i32_val_ne_zero herr
  simp [cntLogInst, hne]

-- Zero FD leak: validate_opened_fd closes any stdio fd (0, 1, 2) and returns -EBADF (-9).
theorem validate_opened_fd_closes_stdio (s : CntLog) (fd : I32) :
    counter_ops.validate_opened_fd cntLogInst s fd ⦃ res =>
      (fd < 0#i32 → res = (fd, s)) ∧
      (¬ fd < 0#i32 → fd < 3#i32 → res.1 = (-9)#i32 ∧ res.2.closes = s.closes + 1) ∧
      (¬ fd < 3#i32 → res = (fd, s)) ⦄ := by
  unfold counter_ops.validate_opened_fd
  by_cases h0 : fd < 0#i32
  · have h3 : fd < 3#i32 := by scalar_tac
    simp [h0, h3]
  · by_cases h3 : fd < 3#i32
    · simp [h0, h3, cntLogInst]
    · simp [h0, h3]

theorem format_nvidia_path_rejects_overflow (minor : U32) (hbig : minor > 255#u32) :
    counter_ops.format_nvidia_path minor ⦃ res => res = .None ⦄ := by
  unfold counter_ops.format_nvidia_path
  simp [hbig]

theorem client_profiler_ids (root : profiler_ops.RmIds) :
    counter_ops.client_profiler root ⦃ p =>
      p.fd = root.fd ∧ p.client = root.client ∧ p.parent = counter_ops.SUB ∧ p.object = counter_ops.PROFILER_OBJ ⦄ := by
  unfold counter_ops.client_profiler
  simp

-- Zero FD leak: client_create_ops closes opened nvidiactl fd whenever rm_alloc_root fails!
theorem client_create_ops_closes_fd_on_alloc_fail (s : CntLog)
    (hfd : 3 ≤ s.ctlFd.val) (hrc : s.allocRootRc ≠ 0#i32) :
    counter_ops.client_create_ops cntLogInst s ⦃ res =>
      res.1 = (s.allocRootRc, .None) ∧ res.2.closes = s.closes + 1 ⦄ := by
  unfold counter_ops.client_create_ops counter_ops.validate_opened_fd
  have hneg : ¬ s.ctlFd.val < 0 := by omega
  have h3 : ¬ s.ctlFd.val < 3 := by omega
  have hne : s.allocRootRc.val ≠ 0 := i32_val_ne_zero hrc
  simp [cntLogInst, hneg, h3, hrc, hne]

theorem client_device_ops_propagates_ids_err (s : CntLog) (client : counter_ops.ClientState)
    (ord : U32) (herr : s.gpuIdsRc ≠ 0#i32) :
    counter_ops.client_device_ops cntLogInst s client ord ⦃ res =>
      res = ((s.gpuIdsRc, .None), s, client) ⦄ := by
  unfold counter_ops.client_device_ops
  have hne : s.gpuIdsRc.val ≠ 0 := i32_val_ne_zero herr
  simp [cntLogInst, hne]

theorem push_write_ops_rejects_full (b : rm_proto.Batch) (off val mask : U32)
    (hfull : 124 ≤ b.count.val) :
    counter_ops.push_write_ops b off val mask ⦃ res => res = (false, b) ⦄ := by
  unfold counter_ops.push_write_ops
  simp [lift, hfull]

theorem exec_batch_ops_empty_noop {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (p : profiler_ops.RmIds) (b : rm_proto.Batch) (strict : Bool) (h0 : b.count = 0#u32) :
    counter_ops.exec_batch_ops inst os p b strict ⦃ res => res = (0#i32, os, b) ⦄ := by
  unfold counter_ops.exec_batch_ops
  simp [h0]

theorem disarm_stream_units_ops_zero {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (p : profiler_ops.RmIds) (armed : Array U32 13#usize) :
    counter_ops.disarm_stream_units_ops inst os p armed 0#usize ⦃ os' => os' = os ⦄ := by
  unfold counter_ops.disarm_stream_units_ops
  apply spec_bind (RmGraphFfiProof.batch_empty_zero_count 1#u32)
  intro batch ⟨hcnt, _⟩
  unfold counter_ops.disarm_stream_units_ops_loop
  rw [loop.eq_def]
  simp only [counter_ops.disarm_stream_units_ops_loop.body, lt_self_iff_false, ite_false, bind_ok]
  apply spec_bind (exec_batch_ops_empty_noop inst os p batch false hcnt)
  rintro ⟨_, os1, _⟩ heq
  rcases heq with ⟨rfl, rfl, rfl⟩
  simp

theorem client_stop_periodic_ops_idle_noop {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (client : counter_ops.ClientState) (hidle : client.stream.streaming = false) :
    counter_ops.client_stop_periodic_ops inst os client ⦃ res => res = (0#i32, os, client) ⦄ := by
  unfold counter_ops.client_stop_periodic_ops
  simp [hidle]

theorem client_drop_ops_closes_all_fds (s : CntLog) (client : counter_ops.ClientState)
    (hidle : client.stream.streaming = false) (haddr : client.mapping.address = 0#usize)
    (hprog : client.programmed = .None) (hchan : client.channel = .None)
    (hroot : client.root.client = 0#u32)
    (hmapfd : 0 ≤ client.map_fd.val) (hgpu : 0 ≤ client.gpu.val) (hrfd : 0 ≤ client.root.fd.val) :
    counter_ops.client_drop_ops cntLogInst s client ⦃ res =>
      res.2.1.closes = s.closes + 3 ∧
      res.2.2.map_fd = (-1)#i32 ∧ res.2.2.gpu = (-1)#i32 ∧ res.2.2.root.fd = (-1)#i32 ⦄ := by
  unfold counter_ops.client_drop_ops counter_ops.client_release_ops
    counter_ops.client_stop_periodic_ops counter_ops.client_profiler
  unfold CoreModels.core.option.Option.take
  simp [hidle, haddr, hprog, hchan, hroot, hmapfd, hgpu, hrfd, cntLogInst]

private theorem repeat_u32 (n : Usize) (x : U32) :
    CoreModels.core.array.repeat n CoreModels.core.U32.Insts.CoreCloneClone x ⦃ a => a = Array.repeat n x ⦄ := by
  apply StorageProof.triple
  apply CoreModels.core.array.repeat_spec
  intro y
  simp [CoreModels.core.U32.Insts.CoreCloneClone.clone,
    Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.apply]

private theorem client_setup_inner_ops_propagates_ids_err (s : CntLog) (client : counter_ops.ClientState)
    (ord : U32) (herr : s.gpuIdsRc ≠ 0#i32) :
    counter_ops.client_setup_inner_ops cntLogInst s client ord ⦃ res =>
      res.1.1 = s.gpuIdsRc ∧ res.2.1 = s ∧ res.2.2 = client ⦄ := by
  unfold counter_ops.client_setup_inner_ops
  apply spec_bind (client_device_ops_propagates_ids_err s client ord herr)
  rintro ⟨⟨rc, top⟩, os1, c1⟩ heq
  rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  apply spec_bind (repeat_u32 5#usize 0#u32)
  intro _ _
  apply spec_bind (repeat_u32 15#usize 0#u32)
  intro _ _
  simp

-- Single-point rollback proof: whenever client_setup_inner_ops fails, client_setup_ops
-- invokes client_drop_ops and returns None!
theorem client_setup_ops_drops_on_ids_fail (s : CntLog) (client : counter_ops.ClientState)
    (ord : U32) (herr : s.gpuIdsRc ≠ 0#i32)
    (hidle : client.stream.streaming = false) (haddr : client.mapping.address = 0#usize)
    (hprog : client.programmed = .None) (hchan : client.channel = .None)
    (hroot : client.root.client = 0#u32)
    (hmapfd : 0 ≤ client.map_fd.val) (hgpu : 0 ≤ client.gpu.val) (hrfd : 0 ≤ client.root.fd.val) :
    counter_ops.client_setup_ops cntLogInst s client ord ⦃ res =>
      res.1 = (s.gpuIdsRc, .None) ∧ res.2.closes = s.closes + 3 ⦄ := by
  unfold counter_ops.client_setup_ops
  apply spec_bind (client_setup_inner_ops_propagates_ids_err s client ord herr)
  rintro ⟨⟨rc, _, _, _⟩, os1, c1⟩ ⟨hrc, hos, hc⟩
  dsimp only at hrc hos hc
  rw [hrc, hos, hc]
  have hne : s.gpuIdsRc.val ≠ 0 := i32_val_ne_zero herr
  simp [hne]
  apply spec_bind (client_drop_ops_closes_all_fds s client hidle haddr hprog hchan hroot hmapfd hgpu hrfd)
  rintro ⟨_, os2, _⟩ ⟨hcl, _, _, _⟩
  dsimp only at hcl
  simp [hcl]

theorem count_topology_sms_zero (top : rm_proto.Topology) (h0 : top.gpcs = 0#u32)
    (hsms : top.sms = 0#u32) :
    counter_ops.count_topology_sms top ⦃ n => n = 0#u32 ⦄ := by
  unfold counter_ops.count_topology_sms counter_ops.count_topology_sms_loop
  have hcast : (UScalar.cast .Usize 0#u32 : Usize) = 0#usize := by
    apply UScalar.eq_of_val_eq; simp
  simp only [h0, lift, bind_ok, hcast]
  rw [loop.eq_def]
  simp [counter_ops.count_topology_sms_loop.body, hsms]

theorem auto_open_slot_ops_idempotent {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (active : counter_ops.ActiveState) (ord : U32) :
    counter_ops.auto_open_slot_ops inst os (.Some active) ord ⦃ res =>
      res = (0#i32, os, .Some active) ⦄ := by
  unfold counter_ops.auto_open_slot_ops
  simp [CoreModels.core.option.Option.is_some]

theorem auto_close_slot_ops_empty_noop {O : Type} (inst : counter_ops.CounterOs O) (os : O) :
    counter_ops.auto_close_slot_ops inst os .None ⦃ res => res = (0#i32, os, .None) ⦄ := by
  unfold counter_ops.auto_close_slot_ops
  simp

theorem exec_periodic_setup_ops_rejects_bad_interval {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (p : profiler_ops.RmIds) (v : pma.Variant)
    (gpcs max_tpc : U32) (masks : Array U32 32#usize) (armed : Array U32 13#usize) :
    counter_ops.exec_periodic_setup_ops inst os p v (gpcs, max_tpc, masks) 0#u64 armed ⦃ res =>
      res.1 = ((-22)#i32, 0#usize) ∧ res.2.1 = os ∧ res.2.2 = armed ⦄ := by
  unfold counter_ops.exec_periodic_setup_ops pma.pm_periodic_ticks pma.pm_interval_valid
  simp [CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some]

theorem stream_start_slot_ops_requires_slot {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (interval_ns : U64) :
    counter_ops.stream_start_slot_ops inst os .None interval_ns ⦃ res =>
      res = ((-19)#i32, os, .None) ⦄ := by
  unfold counter_ops.stream_start_slot_ops
  simp [CoreModels.core.option.Option.as_mut]

theorem stream_stop_slot_ops_requires_slot {O : Type} (inst : counter_ops.CounterOs O) (os : O) :
    counter_ops.stream_stop_slot_ops inst os .None ⦃ res =>
      res = ((-19)#i32, os, .None) ⦄ := by
  unfold counter_ops.stream_stop_slot_ops
  simp [CoreModels.core.option.Option.as_mut]

theorem stream_drain_slot_ops_requires_slot {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (out : Slice counter_ops.FullSnapshot) :
    counter_ops.stream_drain_slot_ops inst os .None out ⦃ res =>
      res = (((-19)#i32, 0#usize, false), os, .None, out) ⦄ := by
  unfold counter_ops.stream_drain_slot_ops
  simp [CoreModels.core.option.Option.as_mut]

end CountersFfiProof
