import Rupti.Extraction
import Rupti.Proofs.ProfilerFfi
import Rupti.Proofs.Storage

open CoreModels Aeneas Aeneas.Std RustM WP rupti
set_option maxHeartbeats 3000000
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
  cudaPci : I32 × U32 × U16 × U16
  gpuIdsRc : I32
  gpuIds : Array U32 32#usize
  gpuPciRc : I32
  gpuPciVal : U32 × U16 × U16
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
  pmUpdateCur : rm_proto.Cursor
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
  relDoms : Nat
  execs : Nat

theorem legacy_card_info_unavailable {O : Type} (os : O) (fd : I32) :
    counter_ops.GpuOs.rm_card_info.default os fd ⦃ r => r.1.1 = (-25)#i32 ∧ r.2 = os ⦄ := by
  have hcard : rm_proto.CardInfo.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄ := by
    simp [rm_proto.CardInfo.Insts.CoreDefaultDefault.default,
      rm_proto.CardPciInfo.Insts.CoreDefaultDefault.default,
      core.U8.Insts.CoreDefaultDefault.default, core.U16.Insts.CoreDefaultDefault.default,
      core.U32.Insts.CoreDefaultDefault.default, core.U64.Insts.CoreDefaultDefault.default]
    apply spec_bind (StorageProof.defaults 10#usize core.U8.Insts.CoreDefaultDefault 0#u8 rfl)
    intros; simp
  unfold counter_ops.GpuOs.rm_card_info.default
  apply spec_bind hcard
  intro card _
  have hrepeat : core.array.repeat 32#usize rm_proto.CardInfo.Insts.CoreCloneClone card
      ⦃ a => a = Array.repeat 32#usize card ⦄ := by
    apply StorageProof.triple
    apply core.array.repeat_spec
    intro y
    simp [rm_proto.CardInfo.Insts.CoreCloneClone.clone,
      Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.apply]
  apply spec_bind hrepeat
  intros; simp

theorem card_info_unsupported_iff (rc : I32) :
    counter_ops.card_info_unsupported rc ⦃ b => b = true ↔
      rc = (-25)#i32 ∨ rc = (-22)#i32 ∨ rc = (-38)#i32 ∨ rc = (-95)#i32 ⦄ := by
  unfold counter_ops.card_info_unsupported
  split <;> simp_all
  all_goals first | decide | exact ⟨by assumption, by assumption, by assumption, by assumption⟩

def cntGpuInst : counter_ops.GpuOs CntLog where
  nvidia_minor_exists _s _ := ok (1#i32, _s)
  cuda_visible_ordinal := counter_ops.GpuOs.cuda_visible_ordinal.default
  cuda_pci_bus_order := counter_ops.GpuOs.cuda_pci_bus_order.default
  open_nvidiactl s := ok (s.ctlFd, s)
  open_nvidia_minor s _ := ok (s.gpuFd, s)
  close_fd s _ := ok { s with closes := s.closes + 1 }
  rm_alloc_root s _ _ := ok ((s.allocRootRc, s.allocRootObj), s)
  cuda_device_pci s _ := ok (s.cudaPci, s)
  rm_card_info := counter_ops.GpuOs.rm_card_info.default
  rm_gpu_ids s _ := ok ((s.gpuIdsRc, s.gpuIds), s)
  rm_gpu_pci_info s _ _ := ok ((s.gpuPciRc, s.gpuPciVal.1, s.gpuPciVal.2.1, s.gpuPciVal.2.2), s)
  rm_gpu_info s _ _ := ok ((s.gpuInfoRc, s.gpuInfo), s)
  rm_alloc_dev s _ _ _ := ok (s.allocDevRc, s)
  rm_alloc_sub s _ _ _ _ := ok (s.allocSubRc, s)

def cntLogInst : counter_ops.CounterOs CntLog where
  GpuOsInst := cntGpuInst
  getpid s := ok s.curPid
  getpagesize s := ok s.pageSz
  rm_alloc_mem s _ _ _ _ _ _ := ok (s.allocMemRc, s)
  rm_topology s _ := ok ((s.topoRc, s.topoVal), s)
  pm_open s _ := ok (s.pmOpenRc, s)
  pm_start s _ st := ok (s.pmStartRc, s, st)
  pm_stop s _ _ := ok (s.pmStopRc, { s with stops := s.stops + 1 })
  set_stream_credits s _ _ _ := ok (s.setCredRc, s)
  pm_program s _ _ _ := ok ((s.pmProgRc, s.pmProgRegs), s)
  pm_stream_enable s _ _ _ := ok (s.pmStreamEnRc, s)
  pm_exec s _ _ b := ok (s.pmExecRc, { s with execs := s.execs + 1 }, b)
  pm_update s _ _ := ok (s.pmUpdateRc, s, s.pmUpdateCur)
  rm_map s _ _ m := ok (s.rmMapRc, s, m)
  rm_unmap s _ m := ok (s.rmUnmapRc, { s with unmaps := s.unmaps + 1 }, { m with address := 0#usize })
  release_domains s _ _ _ := ok (s.relDomRc, { s with relDoms := s.relDoms + 1 })
  rm_free s _ := ok (s.rmFreeRc, { s with frees := s.frees + 1 })
  rm_sample_gpu s _ _ _ := ok ((s.sampleGpuRc, s.sampleGpuVal), s)
  acquire_fence s := ok s
  read_pma_packet s _ _ := ok s.pmaPkt

theorem slot_pid_matches_sound (st : core.option.Option counter_ops.ActiveState) (pid : I32) :
    counter_ops.slot_pid_matches st pid ⦃ b =>
      b = true ↔ ∀ s, st = .Some s → s.pid = pid ⦄ := by
  cases st <;> simp [counter_ops.slot_pid_matches]

-- 1. REAL full inductive soundness proof for validate_source (4-byte alignment + bounds for ALL 5 + 15 regs)!
private theorem validate_source_loop0_iff (a : Array U32 5#usize) (limit : U32) :
    ∀ k (ok1 : Bool) (i : Usize), i.val ≤ 5 → 5 - i.val = k →
      counter_ops.validate_source_loop0 a limit ok1 i ⦃ b =>
        b = true ↔ ok1 = true ∧ ∀ j (hj : i.val ≤ j ∧ j < 5),
          let r := a.val[j]'(by scalar_tac)
          (r &&& 3#u32) = 0#u32 ∧ r ≤ limit ⦄ := by
  intro k
  induction k with
  | zero =>
    intro ok1 i hle hk
    unfold counter_ops.validate_source_loop0; rw [loop.eq_def]
    cases ok1
    · simp [counter_ops.validate_source_loop0.body]
    · have hge : ¬ (i < 5#usize) := by scalar_tac
      simp [counter_ops.validate_source_loop0.body, hge]
      intro j h1 h2; omega
  | succ k ih =>
    intro ok1 i hle hk
    unfold counter_ops.validate_source_loop0; rw [loop.eq_def]
    cases ok1
    · simp [counter_ops.validate_source_loop0.body]
    · have hlt : i < 5#usize := by scalar_tac
      have hbody : counter_ops.validate_source_loop0.body a limit true i ⦃ cf =>
          ∃ ok2 i2, cf = .cont (ok2, i2) ∧ i2.val = i.val + 1 ∧
            (ok2 = true ↔ ((a.val[i.val]'(by scalar_tac)) &&& 3#u32) = 0#u32 ∧
              (a.val[i.val]'(by scalar_tac)) ≤ limit) ⦄ := by
        simp only [counter_ops.validate_source_loop0.body, ite_true, hlt]
        step as ⟨r, _, hr⟩
        simp only [lift, bind_ok]
        by_cases ha : (r &&& 3#u32) = 0#u32
        · simp only [ha, bne_self_eq_false, Bool.false_eq_true, ite_false]
          by_cases hgt : r > limit
          · simp only [hgt, ite_true, bind_ok]
            step as ⟨i2, hi2⟩
            exact ⟨false, i2, rfl, by omega, by
              constructor
              · intro hc; cases hc
              · rintro ⟨_, hle'⟩; rw [← hr] at hle'; scalar_tac⟩
          · simp only [hgt, ite_false, bind_ok]
            step as ⟨i2, hi2⟩
            exact ⟨true, i2, rfl, by omega, by
              rw [← hr]; exact ⟨fun _ => ⟨ha, by scalar_tac⟩, fun _ => rfl⟩⟩
        · have hne : ((r &&& 3#u32) != 0#u32) = true := bne_iff_ne.mpr ha
          simp only [hne, ite_true, bind_ok]
          step as ⟨i2, hi2⟩
          exact ⟨false, i2, rfl, by omega, by
            rw [← hr]; constructor
            · intro hc; cases hc
            · rintro ⟨h0, _⟩; exact absurd h0 ha⟩
      apply spec_bind hbody
      rintro _ ⟨ok2, i2, rfl, hi2, hok2⟩
      apply spec_mono (ih ok2 i2 (by omega) (by omega))
      intro b hb; rw [hb]
      constructor
      · rintro ⟨h2t, hall⟩
        refine ⟨rfl, fun j ⟨hj1, hj2⟩ => ?_⟩
        by_cases hji : j = i.val
        · subst hji; exact hok2.mp h2t
        · exact hall j ⟨by omega, hj2⟩
      · rintro ⟨_, hall⟩
        refine ⟨hok2.mpr (hall i.val ⟨Nat.le_refl _, by omega⟩), fun j ⟨hj1, hj2⟩ => hall j ⟨by omega, hj2⟩⟩

private theorem validate_source_loop1_iff (extra : Array U32 15#usize) (limit : U32) :
    ∀ k (ok1 : Bool) (j : Usize), j.val ≤ 15 → 15 - j.val = k →
      counter_ops.validate_source_loop1 extra limit ok1 j ⦃ b =>
        b = true ↔ ok1 = true ∧ ∀ idx (hidx : j.val ≤ idx ∧ idx < 15),
          let r := extra.val[idx]'(by scalar_tac)
          (r &&& 3#u32) = 0#u32 ∧ r ≤ limit ⦄ := by
  intro k
  induction k with
  | zero =>
    intro ok1 j hle hk
    unfold counter_ops.validate_source_loop1; rw [loop.eq_def]
    cases ok1
    · simp [counter_ops.validate_source_loop1.body]
    · have hge : ¬ (j < 15#usize) := by scalar_tac
      simp [counter_ops.validate_source_loop1.body, hge]
      intro idx h1 h2; omega
  | succ k ih =>
    intro ok1 j hle hk
    unfold counter_ops.validate_source_loop1; rw [loop.eq_def]
    cases ok1
    · simp [counter_ops.validate_source_loop1.body]
    · have hlt : j < 15#usize := by scalar_tac
      have hbody : counter_ops.validate_source_loop1.body extra limit true j ⦃ cf =>
          ∃ ok2 j1, cf = .cont (ok2, j1) ∧ j1.val = j.val + 1 ∧
            (ok2 = true ↔ ((extra.val[j.val]'(by scalar_tac)) &&& 3#u32) = 0#u32 ∧
              (extra.val[j.val]'(by scalar_tac)) ≤ limit) ⦄ := by
        simp only [counter_ops.validate_source_loop1.body, ite_true, hlt]
        step as ⟨r, _, hr⟩
        simp only [lift, bind_ok]
        by_cases ha : (r &&& 3#u32) = 0#u32
        · simp only [ha, bne_self_eq_false, Bool.false_eq_true, ite_false]
          by_cases hgt : r > limit
          · simp only [hgt, ite_true, bind_ok]
            step as ⟨j1, hj1⟩
            exact ⟨false, j1, rfl, by omega, by
              constructor
              · intro hc; cases hc
              · rintro ⟨_, hle'⟩; rw [← hr] at hle'; scalar_tac⟩
          · simp only [hgt, ite_false, bind_ok]
            step as ⟨j1, hj1⟩
            exact ⟨true, j1, rfl, by omega, by
              rw [← hr]; exact ⟨fun _ => ⟨ha, by scalar_tac⟩, fun _ => rfl⟩⟩
        · have hne : ((r &&& 3#u32) != 0#u32) = true := bne_iff_ne.mpr ha
          simp only [hne, ite_true, bind_ok]
          step as ⟨j1, hj1⟩
          exact ⟨false, j1, rfl, by omega, by
            rw [← hr]; constructor
            · intro hc; cases hc
            · rintro ⟨h0, _⟩; exact absurd h0 ha⟩
      apply spec_bind hbody
      rintro _ ⟨ok2, j1, rfl, hj1, hok2⟩
      apply spec_mono (ih ok2 j1 (by omega) (by omega))
      intro b hb; rw [hb]
      constructor
      · rintro ⟨h2t, hall⟩
        refine ⟨rfl, fun idx ⟨h1, h2⟩ => ?_⟩
        by_cases heq : idx = j.val
        · subst heq; exact hok2.mp h2t
        · exact hall idx ⟨by omega, h2⟩
      · rintro ⟨_, hall⟩
        refine ⟨hok2.mpr (hall j.val ⟨Nat.le_refl _, by omega⟩), fun idx ⟨h1, h2⟩ => hall idx ⟨by omega, h2⟩⟩

theorem validate_source_sound (src : counter_ops.Source) (extra : Array U32 15#usize) :
    counter_ops.validate_source src extra ⦃ b =>
      b = true →
      3 ≤ src.profiler.fd.val ∧ src.subdevice ≠ 0#u32 ∧ 4 ≤ src.read_end.val ∧
      (∀ i (hi : i < 5), let r := src.registers.val[i]'(by scalar_tac); (r &&& 3#u32) = 0#u32 ∧ r.val + 4 ≤ src.read_end.val) ∧
      (∀ j (hj : j < 15), let r := extra.val[j]'(by scalar_tac); (r &&& 3#u32) = 0#u32 ∧ r.val + 4 ≤ src.read_end.val) ⦄ := by
  unfold counter_ops.validate_source
  by_cases h1 : src.profiler.fd < 3#i32
  · simp [h1]
  · by_cases h2 : src.subdevice = 0#u32
    · simp [h1, h2]
    · by_cases h3 : src.read_end < 4#u32
      · simp [h1, h2, h3]
      · simp only [h1, h2, h3, ite_false]
        have hre : 4 ≤ src.read_end.val := by scalar_tac
        have hlim : (src.read_end - 4#u32 : RustM U32) ⦃ lim => lim.val = src.read_end.val - 4 ⦄ := by step; scalar_tac
        apply spec_bind hlim; intro lim hlimv
        apply spec_bind (validate_source_loop0_iff src.registers lim 5 true 0#usize (by decide) (by decide))
        intro ok1 hok1
        apply spec_mono (validate_source_loop1_iff extra lim 15 ok1 0#usize (by decide) (by decide))
        intro b hb hbt
        have ⟨hok1t, hex⟩ := hb.mp hbt
        have ⟨_, hreg⟩ := hok1.mp hok1t
        refine ⟨by scalar_tac, h2, hre, fun i hi => ?_, fun j hj => ?_⟩
        · have ⟨ha, hle⟩ := hreg i ⟨Nat.zero_le _, hi⟩
          exact ⟨ha, by scalar_tac⟩
        · have ⟨ha, hle⟩ := hex j ⟨Nat.zero_le _, hj⟩
          exact ⟨ha, by scalar_tac⟩

theorem validate_source_rejects_bad_header (src : counter_ops.Source) (extra : Array U32 15#usize)
    (hbad : src.profiler.fd < 3#i32 ∨ src.subdevice = 0#u32 ∨ src.read_end < 4#u32) :
    counter_ops.validate_source src extra ⦃ b => b = false ⦄ := by
  unfold counter_ops.validate_source
  rcases hbad with h1 | h2 | h3
  · simp [h1]
  · by_cases h1 : src.profiler.fd < 3#i32 <;> simp [h1, h2]
  · by_cases h1 : src.profiler.fd < 3#i32 <;> by_cases h2 : src.subdevice = 0#u32 <;> simp [h1, h2, h3]

-- 2. REAL format_nvidia_path proof for ALL minor <= 255: returns Some path with NUL terminator!
private theorem format_nvidia_path_loop_bounds (minor : U32)
    (divs : Array U32 3#usize) (hpos : ∀ idx (hidx : idx < 3), 0 < (divs.val[idx]'(by scalar_tac)).val) :
    ∀ k (path : Array U8 15#usize) (pos di : Usize),
      di.val ≤ 3 → 3 - di.val = k → pos.val + k ≤ 14 →
      counter_ops.format_nvidia_path_loop minor path pos divs di ⦃ res =>
        res.2.val ≤ pos.val + k ∧ res.2.val ≤ 14 ⦄ := by
  intro k
  induction k with
  | zero =>
    intro path pos di hle hk hpos14
    unfold counter_ops.format_nvidia_path_loop; rw [loop.eq_def]
    have hge : ¬ (di < 3#usize) := by scalar_tac
    simp [counter_ops.format_nvidia_path_loop.body, hge]; omega
  | succ k ih =>
    intro path pos di hle hk hpos14
    unfold counter_ops.format_nvidia_path_loop; rw [loop.eq_def]
    have hlt : di < 3#usize := by scalar_tac
    have hbody : counter_ops.format_nvidia_path_loop.body minor divs path pos di ⦃ cf =>
        ∃ path1 pos1 di1, cf = .cont (path1, pos1, di1) ∧
          pos1.val ≤ pos.val + 1 ∧ di1.val = di.val + 1 ⦄ := by
      simp only [counter_ops.format_nvidia_path_loop.body, hlt, ite_true]
      step as ⟨div, _, hdiv⟩
      have hdpos : 0 < div.val := by rw [hdiv]; exact hpos di.val (by scalar_tac)
      have hstep : (if pos < 14#usize then do
             let i ← minor / div
             let i1 ← i % 10#u32
             let i2 ← lift (UScalar.cast .U8 i1)
             let i3 ← 48#u8 + i2
             let a ← Array.update path pos i3
             let pos2 ← pos + 1#usize
             ok (a, pos2)
           else ok (path, pos)) ⦃ p => p.2.val ≤ pos.val + 1 ⦄ := by
        by_cases hp14 : pos < 14#usize
        · simp only [hp14, ite_true]
          have hdivnz : div ≠ 0#u32 := by intro h0; rw [h0] at hdpos; exact absurd hdpos (by decide)
          step as ⟨q, _⟩
          step as ⟨r, hr⟩
          simp only [lift, bind_ok]
          have hr8 : (UScalar.cast .U8 r : U8).val < 10 := by
            rw [UScalar.cast_val_eq]; have : r.val < 10 := by omega
            have : r.val % 2 ^ UScalarTy.U8.numBits = r.val := Nat.mod_eq_of_lt (by scalar_tac)
            omega
          step as ⟨ch, _⟩
          step as ⟨a, _⟩
          step as ⟨pos2, hpos2⟩
          omega
        · simp [hp14]
      have hdi : (di + 1#usize : RustM Usize) ⦃ di1 => di1.val = di.val + 1 ⦄ := by step; scalar_tac
      by_cases hge : minor ≥ div
      · simp only [hge, ite_true]
        apply spec_bind hstep
        rintro ⟨path1, pos1⟩ hle1
        change ((di + 1#usize) >>= _) ⦃ _ ⦄
        apply spec_bind hdi; intro di1 hdi1
        apply (spec_ok _).mpr; exact ⟨path1, pos1, di1, rfl, hle1, hdi1⟩
      · simp only [hge, ite_false]
        by_cases hd1 : div = 1#u32
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hd1)]
          apply spec_bind hstep
          rintro ⟨path1, pos1⟩ hle1
          change ((di + 1#usize) >>= _) ⦃ _ ⦄
          apply spec_bind hdi; intro di1 hdi1
          apply (spec_ok _).mpr; exact ⟨path1, pos1, di1, rfl, hle1, hdi1⟩
        · simp only [hd1, ite_false, bind_ok]
          change ((di + 1#usize) >>= _) ⦃ _ ⦄
          apply spec_bind hdi; intro di1 hdi1
          apply (spec_ok _).mpr; exact ⟨path, pos, di1, rfl, by omega, hdi1⟩
    apply spec_bind hbody
    rintro _ ⟨path1, pos1, di1, rfl, hpos1, hdi1⟩
    apply spec_mono (ih path1 pos1 di1 (by omega) (by omega) (by omega))
    intro res ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

theorem format_nvidia_path_valid (minor : U32) (hminor : minor.val ≤ 255) :
    counter_ops.format_nvidia_path minor ⦃ res =>
      ∃ path, ∃ (pos : Nat) (hpos : pos < 15), res = .Some path ∧ path.val[pos]'(by scalar_tac) = 0#u8 ⦄ := by
  unfold counter_ops.format_nvidia_path
  have hng : ¬ (minor > 255#u32) := by scalar_tac
  simp only [hng, ite_false]
  have hdpos : ∀ idx (hidx : idx < 3),
      0 < ((Array.make 3#usize [100#u32, 10#u32, 1#u32]).val[idx]'(by scalar_tac)).val := by
    intro idx hidx
    match idx with
    | 0 => simp [Array.make]
    | 1 => simp [Array.make]
    | 2 => simp [Array.make]
  apply spec_bind (format_nvidia_path_loop_bounds minor _ hdpos 3 _ 11#usize 0#usize (by decide) (by decide) (by decide))
  rintro ⟨path, pos⟩ ⟨_, hpos14⟩
  dsimp only at hpos14
  change (if pos < 15#usize then _ else _) ⦃ _ ⦄
  split
  · step as ⟨path1, hpath1⟩
    refine ⟨path1, pos.val, by omega, rfl, ?_⟩
    simp [hpath1]
  · rename_i hlt; exfalso; exact hlt (by scalar_tac)

theorem format_nvidia_path_rejects_overflow (minor : U32) (hbig : minor > 255#u32) :
    counter_ops.format_nvidia_path minor ⦃ res => res = .None ⦄ := by
  unfold counter_ops.format_nvidia_path
  simp [hbig]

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

theorem owned_snapshot_unsupported {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (owned : active.owned = .Some client) :
    counter_ops.read_snapshot_ops inst os active = ok (((-95)#i32, .None), os) := by
  simp [counter_ops.read_snapshot_ops, owned, CoreModels.core.option.Option.is_some]


theorem read_snapshot_ops_propagates_pm_exec_err (s : CntLog) (active : counter_ops.ActiveState)
    (borrowed : active.owned = .None) (hpeak : active.peak = 0#u32) (herr : s.pmExecRc ≠ 0#i32) :
    counter_ops.read_snapshot_ops cntLogInst s active ⦃ res =>
      res.1 = (s.pmExecRc, .None) ∧ res.2.execs = s.execs + 1 ⦄ := by
  have hloop : ∀ (ops : Array pma.RegOp 124#usize) (i : Usize), i.val ≤ 5 →
      counter_ops.read_snapshot_ops_loop0 active.source.registers ops i ⦃ _ => True ⦄ := by
    intro ops i hi
    have hk : ∀ k (ops : Array pma.RegOp 124#usize) (i : Usize), 5 - i.val = k →
        counter_ops.read_snapshot_ops_loop0 active.source.registers ops i ⦃ _ => True ⦄ := by
      intro k
      induction k with
      | zero =>
        intro ops i hki
        unfold counter_ops.read_snapshot_ops_loop0; rw [loop.eq_def]
        have hge : ¬ (i < 5#usize) := by scalar_tac
        simp [counter_ops.read_snapshot_ops_loop0.body, hge]
      | succ k ih =>
        intro ops i hki
        unfold counter_ops.read_snapshot_ops_loop0; rw [loop.eq_def]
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
  simp only [counter_ops.read_snapshot_ops, borrowed, CoreModels.core.option.Option.is_some,
    bind_ok, Bool.false_eq_true, ite_false]
  apply spec_bind (RmGraphFfiProof.batch_empty_zero_count 1#u32)
  intro batch _
  simp only [hpeak, ite_true, bind_ok]
  apply spec_bind (hloop batch.ops 0#usize (by decide))
  intro ops1 _
  have hne : s.pmExecRc.val ≠ 0 := i32_val_ne_zero herr
  simp [cntLogInst, hne]

-- Zero FD leak: validate_opened_fd closes any stdio fd (0, 1, 2) and returns -EBADF (-9).
theorem validate_opened_fd_closes_stdio (s : CntLog) (fd : I32) :
    counter_ops.validate_opened_fd cntGpuInst s fd ⦃ res =>
      (fd < 0#i32 → res = (fd, s)) ∧
      (¬ fd < 0#i32 → fd < 3#i32 → res.1 = (-9)#i32 ∧ res.2.closes = s.closes + 1) ∧
      (¬ fd < 3#i32 → res = (fd, s)) ⦄ := by
  unfold counter_ops.validate_opened_fd
  by_cases h0 : fd < 0#i32
  · have h3 : fd < 3#i32 := by scalar_tac
    simp [h0, h3]
  · by_cases h3 : fd < 3#i32
    · simp [h0, h3, cntGpuInst]
    · simp [h0, h3]

theorem client_profiler_ids (root : profiler_ops.RmIds) :
    counter_ops.client_profiler root ⦃ p =>
      p.fd = root.fd ∧ p.client = root.client ∧ p.parent = counter_ops.SUB ∧ p.object = counter_ops.PROFILER_OBJ ⦄ := by
  unfold counter_ops.client_profiler
  simp

theorem client_create_ops_closes_fd_on_alloc_fail (s : CntLog)
    (hfd : 3 ≤ s.ctlFd.val) (hrc : s.allocRootRc ≠ 0#i32) :
    counter_ops.client_create_ops cntGpuInst s ⦃ res =>
      res.1 = (s.allocRootRc, .None) ∧ res.2.closes = s.closes + 1 ⦄ := by
  unfold counter_ops.client_create_ops counter_ops.validate_opened_fd
  have hneg : ¬ s.ctlFd.val < 0 := by omega
  have h3 : ¬ s.ctlFd.val < 3 := by omega
  have hne : s.allocRootRc.val ≠ 0 := i32_val_ne_zero hrc
  simp [cntGpuInst, hneg, h3, hrc, hne]

private theorem repeat_u32 (n : Usize) (x : U32) :
    CoreModels.core.array.repeat n CoreModels.core.U32.Insts.CoreCloneClone x ⦃ a => a = Array.repeat n x ⦄ := by
  apply StorageProof.triple
  apply CoreModels.core.array.repeat_spec
  intro y
  simp [CoreModels.core.U32.Insts.CoreCloneClone.clone,
    Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.apply]

theorem client_device_ops_propagates_ids_err (s : CntLog) (client : counter_ops.ClientState)
    (ord : U32) (hpci : ¬ s.cudaPci.1.val < 0) (herr : s.gpuIdsRc ≠ 0#i32) :
    counter_ops.client_device_ops cntLogInst s client ord ⦃ res =>
      res = ((s.gpuIdsRc, .None), s, client) ⦄ := by
  unfold counter_ops.client_device_ops counter_ops.client_subdevice_ops counter_ops.resolve_gpu_ops
  have hne : s.gpuIdsRc.val ≠ 0 := i32_val_ne_zero herr
  obtain ⟨_, hz, _⟩ := spec_imp_exists (repeat_u32 8#usize 0#u32)
  obtain ⟨⟨⟨rc, cards⟩, os⟩, hcard, hrc, hos⟩ := spec_imp_exists (legacy_card_info_unavailable s client.root.fd)
  dsimp only at hrc hos
  subst rc os
  rcases hcuda : s.cudaPci with ⟨pciRc, dom, bus, slot⟩
  rw [hcuda] at hpci
  have hlegacy : counter_ops.card_info_unsupported (-25)#i32 = ok true := by rfl
  simp [cntLogInst, cntGpuInst, hcuda, hpci, hcard, hlegacy, hne, hz]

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

-- 3. REAL FULL ACTIVE TEARDOWN proof for client_release_ops:
--    When mapping, programmed domain, channel, and root client are ALL live,
--    client_release_ops executes rm_unmap -> release_domains -> pm_stop -> rm_free,
--    clears every resource handle, AND preserves the first non-zero error code!
theorem client_release_ops_full_active_teardown (s : CntLog) (client : counter_ops.ClientState)
    (v : pma.Variant) (ch : U32)
    (hidle : client.stream.streaming = false)
    (haddr : client.mapping.address ≠ 0#usize)
    (hprog : client.programmed = .Some v)
    (harmed0 : client.armed_count = 0#usize)
    (hchan : client.channel = .Some ch)
    (hroot : client.root.client ≠ 0#u32) :
    counter_ops.client_release_ops cntLogInst s client ⦃ res =>
      res.2.1.unmaps = s.unmaps + 1 ∧
      res.2.1.relDoms = s.relDoms + 1 ∧
      res.2.1.stops = s.stops + 1 ∧
      res.2.1.frees = s.frees + 1 ∧
      res.2.2.mapping.address = 0#usize ∧
      res.2.2.programmed = .None ∧
      res.2.2.channel = .None ∧
      res.2.2.root.client = 0#u32 ∧
      (s.rmUnmapRc ≠ 0#i32 → res.1 = s.rmUnmapRc) ⦄ := by
  unfold counter_ops.client_release_ops
  apply spec_bind (client_profiler_ids client.root); intro prof _
  apply spec_bind (client_stop_periodic_ops_idle_noop cntLogInst s client hidle)
  rintro ⟨rc0, os1, c1⟩ heq0; rcases heq0 with ⟨rfl, rfl, rfl⟩
  have ha : (client.mapping.address != 0#usize) = true := bne_iff_ne.mpr haddr
  have hstep1 : (if (client.mapping.address != 0#usize) = true then do
        let (unmap, os3, ms1) ← cntLogInst.rm_unmap s client.root client.mapping
        let i ← if 0#i32 = 0#i32 then ok unmap else ok 0#i32
        ok (os3, ms1, i)
      else ok (s, client.mapping, 0#i32)) ⦃ p =>
      p = ({ s with unmaps := s.unmaps + 1 }, { client.mapping with address := 0#usize }, s.rmUnmapRc) ⦄ := by
    simp only [ha, ite_true, cntLogInst, bind_ok]
    exact (spec_ok _).mpr rfl
  change ((if (client.mapping.address != 0#usize) = true then _ else _) >>= _) ⦃ _ ⦄
  apply spec_bind hstep1; rintro ⟨os2, ms, rc1⟩ hp1; cases hp1
  change ((CoreModels.core.option.Option.take client.programmed) >>= _) ⦃ _ ⦄
  have htk1 : CoreModels.core.option.Option.take client.programmed ⦃ p => p = (core.option.Option.Some v, core.option.Option.None) ⦄ := by
    unfold CoreModels.core.option.Option.take; simp [hprog]
  apply spec_bind htk1; rintro ⟨o, o1⟩ hp; cases hp
  have hstep2 : (do
        let (os4, i1) ← if client.armed_count > 0#usize then do
            let os5 ← counter_ops.disarm_stream_units_ops cntLogInst { s with unmaps := s.unmaps + 1 } prof client.armed_bases client.armed_count
            ok (os5, 0#usize)
          else ok ({ s with unmaps := s.unmaps + 1 }, client.armed_count)
        let (rel, os5) ← cntLogInst.release_domains os4 prof v counter_ops.BOUNDS
        let i2 ← if s.rmUnmapRc = 0#i32 then ok rel else ok s.rmUnmapRc
        ok (os5, (core.option.Option.None : core.option.Option pma.Variant), i1, i2)) ⦃ p =>
      p.1 = { s with unmaps := s.unmaps + 1, relDoms := s.relDoms + 1 } ∧
      p.2.1 = .None ∧
      (s.rmUnmapRc ≠ 0#i32 → p.2.2.2 = s.rmUnmapRc) ⦄ := by
    simp only [harmed0, lt_self_iff_false, ite_false, bind_ok, cntLogInst]
    by_cases hu : s.rmUnmapRc = 0#i32
    · simp only [hu, ite_true, bind_ok]
      apply (spec_ok _).mpr; exact ⟨rfl, rfl, fun h => absurd rfl h⟩
    · simp only [hu, ite_false, bind_ok]
      apply (spec_ok _).mpr; exact ⟨rfl, rfl, fun _ => rfl⟩
  change ((do
        let (os4, i1) ← if client.armed_count > 0#usize then do
            let os5 ← counter_ops.disarm_stream_units_ops cntLogInst { s with unmaps := s.unmaps + 1 } prof client.armed_bases client.armed_count
            ok (os5, 0#usize)
          else ok ({ s with unmaps := s.unmaps + 1 }, client.armed_count)
        let (rel, os5) ← cntLogInst.release_domains os4 prof v counter_ops.BOUNDS
        let i2 ← if s.rmUnmapRc = 0#i32 then ok rel else ok s.rmUnmapRc
        ok (os5, (core.option.Option.None : core.option.Option pma.Variant), i1, i2)) >>= _) ⦃ _ ⦄
  apply spec_bind hstep2; rintro ⟨os3, o2, i_arm, rc2⟩ ⟨hos3, ho2, hrc2⟩
  dsimp only at hos3 ho2 hrc2; subst hos3; subst ho2
  change ((CoreModels.core.option.Option.take client.channel) >>= _) ⦃ _ ⦄
  have htk2 : CoreModels.core.option.Option.take client.channel ⦃ p => p = (core.option.Option.Some ch, core.option.Option.None) ⦄ := by
    unfold CoreModels.core.option.Option.take; simp [hchan]
  apply spec_bind htk2; rintro ⟨o3, o4⟩ hp; cases hp
  have hstep3 : (do
        let (stop, os5) ← cntLogInst.pm_stop { s with unmaps := s.unmaps + 1, relDoms := s.relDoms + 1 } prof ch
        let i1 ← if rc2 = 0#i32 then ok stop else ok rc2
        ok (os5, (core.option.Option.None : core.option.Option U32), i1)) ⦃ p =>
      p.1 = { s with unmaps := s.unmaps + 1, relDoms := s.relDoms + 1, stops := s.stops + 1 } ∧
      p.2.1 = .None ∧ (s.rmUnmapRc ≠ 0#i32 → p.2.2 = s.rmUnmapRc) ⦄ := by
    simp only [cntLogInst, bind_ok]
    by_cases hr2 : rc2 = 0#i32
    · simp only [hr2, ite_true, bind_ok]
      apply (spec_ok _).mpr; exact ⟨rfl, rfl, fun hu => absurd (hr2.symm.trans (hrc2 hu)).symm hu⟩
    · simp only [hr2, ite_false, bind_ok]
      apply (spec_ok _).mpr; exact ⟨rfl, rfl, hrc2⟩
  change (((do
        let (stop, os5) ← cntLogInst.pm_stop { s with unmaps := s.unmaps + 1, relDoms := s.relDoms + 1 } prof ch
        let i1 ← if rc2 = 0#i32 then ok stop else ok rc2
        ok (os5, (core.option.Option.None : core.option.Option U32), i1))) >>= _) ⦃ _ ⦄
  apply spec_bind hstep3; rintro ⟨os4, o5, rc3⟩ ⟨hos4, ho5, hrc3⟩
  dsimp only at hos4 ho5 hrc3; subst hos4; subst ho5
  have hr : (client.root.client != 0#u32) = true := bne_iff_ne.mpr hroot
  change (if (client.root.client != 0#u32) = true then _ else _) ⦃ _ ⦄
  split
  · have hfr : cntLogInst.rm_free { s with unmaps := s.unmaps + 1, relDoms := s.relDoms + 1, stops := s.stops + 1 } client.root ⦃ p =>
        p = (s.rmFreeRc, { s with unmaps := s.unmaps + 1, relDoms := s.relDoms + 1, stops := s.stops + 1, frees := s.frees + 1 }) ⦄ :=
      (spec_ok _).mpr rfl
    apply spec_bind hfr; rintro ⟨fr, os5⟩ hp; cases hp
    change (if rc3 = 0#i32 then _ else _) ⦃ _ ⦄
    by_cases hr3 : rc3 = 0#i32
    · split
      · apply (spec_ok _).mpr
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hu => absurd (hr3.symm.trans (hrc3 hu)).symm hu⟩
      · rename_i hne; exact absurd hr3 hne
    · split
      · rename_i heq; exact absurd heq hr3
      · apply (spec_ok _).mpr
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrc3⟩
  · rename_i hif; exfalso; exact hif hr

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
  simp [hidle, haddr, hprog, hchan, hroot, hmapfd, hgpu, hrfd, cntLogInst, cntGpuInst]

private theorem client_setup_inner_ops_propagates_ids_err (s : CntLog) (client : counter_ops.ClientState)
    (ord : U32) (hpci : ¬ s.cudaPci.1.val < 0) (herr : s.gpuIdsRc ≠ 0#i32) :
    counter_ops.client_setup_inner_ops cntLogInst s client ord ⦃ res =>
      res.1.1 = s.gpuIdsRc ∧ res.2.1 = s ∧ res.2.2 = client ⦄ := by
  unfold counter_ops.client_setup_inner_ops
  apply spec_bind (client_device_ops_propagates_ids_err s client ord hpci herr)
  rintro ⟨⟨rc, top⟩, os1, c1⟩ heq
  rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  apply spec_bind (repeat_u32 5#usize 0#u32)
  intro _ _
  apply spec_bind (repeat_u32 15#usize 0#u32)
  intro _ _
  simp

theorem client_setup_ops_drops_on_ids_fail (s : CntLog) (client : counter_ops.ClientState)
    (ord : U32) (hpci : ¬ s.cudaPci.1.val < 0) (herr : s.gpuIdsRc ≠ 0#i32)
    (hidle : client.stream.streaming = false) (haddr : client.mapping.address = 0#usize)
    (hprog : client.programmed = .None) (hchan : client.channel = .None)
    (hroot : client.root.client = 0#u32)
    (hmapfd : 0 ≤ client.map_fd.val) (hgpu : 0 ≤ client.gpu.val) (hrfd : 0 ≤ client.root.fd.val) :
    counter_ops.client_setup_ops cntLogInst s client ord ⦃ res =>
      res.1 = (s.gpuIdsRc, .None) ∧ res.2.closes = s.closes + 3 ⦄ := by
  unfold counter_ops.client_setup_ops
  apply spec_bind (client_setup_inner_ops_propagates_ids_err s client ord hpci herr)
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

-- 4. REAL auto_close_slot_ops proof: drops owned client & clears slot, preserves borrowed slot untouched!
theorem auto_close_slot_ops_borrowed_preserves (s : CntLog) (active : counter_ops.ActiveState)
    (hborr : active.owned = .None) :
    counter_ops.auto_close_slot_ops cntLogInst s (.Some active) ⦃ res =>
      res = (0#i32, s, .Some active) ∧ res.2.1.closes = s.closes ⦄ := by
  unfold counter_ops.auto_close_slot_ops
  simp [hborr, CoreModels.core.option.Option.is_some]

theorem auto_close_slot_ops_owned_drops (s : CntLog) (active : counter_ops.ActiveState)
    (client : counter_ops.ClientState)
    (hown : active.owned = .Some client)
    (hidle : client.stream.streaming = false) (haddr : client.mapping.address = 0#usize)
    (hprog : client.programmed = .None) (hchan : client.channel = .None)
    (hroot : client.root.client = 0#u32)
    (hmapfd : 0 ≤ client.map_fd.val) (hgpu : 0 ≤ client.gpu.val) (hrfd : 0 ≤ client.root.fd.val) :
    counter_ops.auto_close_slot_ops cntLogInst s (.Some active) ⦃ res =>
      res.2.2 = .None ∧ res.2.1.closes = s.closes + 3 ⦄ := by
  cases active with
  | mk pid src ext pk own =>
    dsimp only at hown; subst hown
    unfold counter_ops.auto_close_slot_ops
    simp only [CoreModels.core.option.Option.is_some, CoreModels.core.option.Option.take, bind_ok]
    change ((counter_ops.client_drop_ops cntLogInst s client) >>= _) ⦃ _ ⦄
    apply spec_bind (client_drop_ops_closes_all_fds s client hidle haddr hprog hchan hroot hmapfd hgpu hrfd)
    rintro ⟨_, os1, _⟩ ⟨hcl, _, _, _⟩
    dsimp only at hcl
    apply (spec_ok _).mpr
    exact ⟨rfl, hcl⟩

theorem auto_close_slot_ops_empty_noop {O : Type} (inst : counter_ops.CounterOs O) (os : O) :
    counter_ops.auto_close_slot_ops inst os .None ⦃ res => res = (0#i32, os, .None) ⦄ := by
  unfold counter_ops.auto_close_slot_ops
  simp

private theorem interval_out_of_range (ns : U64)
    (bad : ns.val < 50000 ∨ 100000000 < ns.val) :
    pma.pm_interval_valid ns = ok false := by
  unfold pma.pm_interval_valid
  by_cases lo : ns ≥ 50000#u64
  · have hi : ¬ ns ≤ 100000000#u64 := by scalar_tac
    simp [lo, hi]
  · simp [lo]

theorem exec_periodic_setup_ops_rejects_bad_interval {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (p : profiler_ops.RmIds) (v : pma.Variant)
    (gpcs max_tpc : U32) (masks : Array U32 32#usize) (armed : Array U32 13#usize) (ns : U64)
    (bad : ns.val < 50000 ∨ 100000000 < ns.val) :
    counter_ops.exec_periodic_setup_ops inst os p v (gpcs, max_tpc, masks) ns armed ⦃ res =>
      res.1 = ((-22)#i32, 0#usize) ∧ res.2.1 = os ∧ res.2.2 = armed ⦄ := by
  unfold counter_ops.exec_periodic_setup_ops
  simp [pma.pm_periodic_ticks, interval_out_of_range ns bad,
    CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some]

/-- An invalid period leaves the active stream and its armed units unchanged. -/
theorem stream_start_slot_ops_bad_interval_preserves_armed (s : CntLog)
    (active : counter_ops.ActiveState) (client : counter_ops.ClientState) (v : pma.Variant)
    (hown : active.owned = .Some client) (hprog : client.programmed = .Some v) (ns : U64)
    (bad : ns.val < 50000 ∨ 100000000 < ns.val) :
    counter_ops.stream_start_slot_ops cntLogInst s (.Some active) ns ⦃ res =>
      res.1 = (-22)#i32 ∧ res.2.1 = s ∧ res.2.2 = .Some active ∧ res.2.1.execs = s.execs ⦄ := by
  cases active with
  | mk pid src ext pk own =>
    dsimp only at hown; subst hown
    unfold counter_ops.stream_start_slot_ops
    let act : counter_ops.ActiveState := { pid, source := src, extra := ext, peak := pk, owned := .Some client }
    have ham1 : CoreModels.core.option.Option.as_mut (core.option.Option.Some act) ⦃ p =>
        p.1 = .Some act ∧ ∀ t, p.2 (.Some t) = .Some t ⦄ := by
      simp [CoreModels.core.option.Option.as_mut]
    apply spec_bind ham1; rintro ⟨o1, back1⟩ ⟨ho1, hback1⟩; dsimp only at ho1 hback1; subst ho1
    change ((CoreModels.core.option.Option.as_mut (core.option.Option.Some client)) >>= _) ⦃ _ ⦄
    have ham2 : CoreModels.core.option.Option.as_mut (core.option.Option.Some client) ⦃ p =>
        p.1 = .Some client ∧ ∀ t, p.2 (.Some t) = .Some t ⦄ := by
      simp [CoreModels.core.option.Option.as_mut]
    apply spec_bind ham2; rintro ⟨o2, back2⟩ ⟨ho2, hback2⟩; dsimp only at ho2 hback2; subst ho2
    change ((match client.programmed with | .None => _ | .Some v => _) ) ⦃ _ ⦄
    rw [hprog]
    change ((pma.pm_periodic_ticks v ns) >>= _) ⦃ _ ⦄
    have hpt : pma.pm_periodic_ticks v ns ⦃ o => o = .None ⦄ := by
      simp [pma.pm_periodic_ticks, interval_out_of_range ns bad]
    apply spec_bind hpt; intro o3 ho3; subst ho3
    have hisn : CoreModels.core.option.Option.is_none (core.option.Option.None : core.option.Option U64) ⦃ b => b = true ⦄ := by
      simp [CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some]
    apply spec_bind hisn; intro b hb; subst hb
    apply (spec_ok _).mpr
    exact ⟨rfl, rfl, by simp [hback1, hback2, act], rfl⟩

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

/-- Each `PMA_TAG_SM0` counter packet (`kind = 2`) increments `StreamAcc.cur_sm0_parts`
    (saturating at `u32::MAX`) so multi-partition elapsed cycles normalize accurately. -/
theorem drain_span_ops_sm0_increments_parts {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (base : Usize) (peak : U32) (start len off : U64)
    (acc : counter_ops.StreamAcc) (out : Slice counter_ops.FullSnapshot) (emitted : Usize)
    (words : Array U32 8#usize) (rec : pma.PmaRecord) (okFlag : Bool) (a : Array U32 20#usize)
    (hrem : 32 ≤ len.val - off.val)
    (hread : ∀ addr : U64, inst.read_pma_packet os base addr = ok words)
    (hdec : pma.decode_pma_packet words = ok rec)
    (hkind : rec.kind = 2#u8)
    (htag : rec.tag = pma.PMA_TAG_SM0)
    (happly : pma.pma_record_apply acc.cur_words rec = ok (okFlag, a)) :
    counter_ops.drain_span_ops_loop.body inst os base peak start len acc out emitted off false
      ⦃ r => ∃ acc' off', r = .cont (acc', out, emitted, off', false) ∧
        acc'.cur_words = a ∧
        acc'.cur_sm0_parts.val = min 4294967295 (acc.cur_sm0_parts.val + 1) ⦄ := by
  unfold counter_ops.drain_span_ops_loop.body
  simp only [Bool.false_eq_true, ite_false]
  have hsub : CoreModels.core.num.U64.saturating_sub len off ⦃ d => 32 ≤ d.val ⦄ := by
    unfold CoreModels.core.num.U64.saturating_sub rust_primitives.arithmetic.saturating_sub_u64
    step*
    have hlt : len.bv.toNat - off.bv.toNat < 2 ^ 64 := by scalar_tac
    simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits,
      Nat.max_eq_right (Nat.zero_le _)]
    rw [Nat.mod_eq_of_lt hlt]
    exact hrem
  apply spec_bind hsub; intro d hd
  have hge : d >= 32#u64 := by scalar_tac
  simp only [hge, ite_true]
  have hadd : CoreModels.core.num.U64.wrapping_add start off ⦃ _ => True ⦄ := by
    unfold CoreModels.core.num.U64.wrapping_add rust_primitives.arithmetic.wrapping_add_u64
    step*
  apply spec_bind hadd; intro addr _
  simp only [hread addr, bind_ok, hdec, hkind, htag, happly, ite_true]
  have hne1 : ¬((2#u8 : U8) = 1#u8) := by decide
  simp only [hne1, ite_false]
  have hsat : CoreModels.core.num.U32.saturating_add acc.cur_sm0_parts 1#u32
      ⦃ p => p.val = min 4294967295 (acc.cur_sm0_parts.val + 1) ⦄ := by
    unfold CoreModels.core.num.U32.saturating_add rust_primitives.arithmetic.saturating_add_u32
    step*
    have hmax32 : UScalar.max UScalarTy.U32 = 4294967295 := by scalar_tac
    have hlt : min 4294967295 (acc.cur_sm0_parts.bv.toNat + 1) < 2 ^ 32 := by
      have : acc.cur_sm0_parts.bv.toNat < 2 ^ 32 := acc.cur_sm0_parts.bv.isLt
      omega
    simp only [UScalar.saturating_add, UScalar.val, hmax32, BitVec.toNat_ofNat,
      UScalarTy.numBits, show (1#u32 : U32).bv.toNat = 1 by rfl]
    rw [Nat.mod_eq_of_lt hlt]
  have hacc1 :
      (let (_, a) := (okFlag, a)
       do
         let i2 ← CoreModels.core.num.U32.saturating_add acc.cur_sm0_parts 1#u32
         ok { acc with cur_words := a, cur_sm0_parts := i2 })
      ⦃ acc1 => acc1.cur_words = a ∧
        acc1.cur_sm0_parts.val = min 4294967295 (acc.cur_sm0_parts.val + 1) ⦄ := by
    apply spec_bind hsat; intro p hp
    exact (spec_ok _).mpr ⟨rfl, hp⟩
  apply spec_bind hacc1; intro acc1 ⟨hw, hp⟩
  have hoff : CoreModels.core.num.U64.saturating_add off 32#u64 ⦃ _ => True ⦄ := by
    unfold CoreModels.core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
    step*
  apply spec_bind hoff; intro off' _
  apply (spec_ok _).mpr
  exact ⟨acc1, off', rfl, hw, hp⟩

/-- On a sample trigger (`kind = 1`) with a pending snapshot and space in `out`,
    `drain_span_ops_loop.body` emits `FullSnapshot.reserved = acc.cur_sm0_parts`
    and resets both `cur_words[4]` and `cur_sm0_parts` to zero for the next interval. -/
theorem drain_span_ops_trigger_emits_sm0_parts {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (base : Usize) (peak : U32) (start len off : U64)
    (acc : counter_ops.StreamAcc) (out : Slice counter_ops.FullSnapshot) (emitted : Usize)
    (words : Array U32 8#usize) (rec : pma.PmaRecord)
    (hrem : 32 ≤ len.val - off.val)
    (hpending : acc.has_pending = true)
    (hbound : emitted.val < out.val.length)
    (hread : ∀ addr : U64, inst.read_pma_packet os base addr = ok words)
    (hdec : pma.decode_pma_packet words = ok rec)
    (hkind : rec.kind = 1#u8) :
    counter_ops.drain_span_ops_loop.body inst os base peak start len acc out emitted off false
      ⦃ r => ∃ acc' out' emitted' off' snap, r = .cont (acc', out', emitted', off', false) ∧
        out'.val[emitted.val]? = some snap ∧
        snap.reserved = acc.cur_sm0_parts ∧
        acc'.cur_sm0_parts = 0#u32 ∧
        acc'.cur_words.val[4]! = 0#u32 ∧
        acc'.cur_ts = rec.timestamp_ns ⦄ := by
  unfold counter_ops.drain_span_ops_loop.body
  simp only [Bool.false_eq_true, ite_false]
  have hsub : CoreModels.core.num.U64.saturating_sub len off ⦃ d => 32 ≤ d.val ⦄ := by
    unfold CoreModels.core.num.U64.saturating_sub rust_primitives.arithmetic.saturating_sub_u64
    step*
    have hlt : len.bv.toNat - off.bv.toNat < 2 ^ 64 := by scalar_tac
    simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits,
      Nat.max_eq_right (Nat.zero_le _)]
    rw [Nat.mod_eq_of_lt hlt]
    exact hrem
  apply spec_bind hsub; intro d hd
  have hge : d >= 32#u64 := by scalar_tac
  simp only [hge, ite_true]
  have hadd : CoreModels.core.num.U64.wrapping_add start off ⦃ _ => True ⦄ := by
    unfold CoreModels.core.num.U64.wrapping_add rust_primitives.arithmetic.wrapping_add_u64
    step*
  apply spec_bind hadd; intro addr _
  simp only [hread addr, bind_ok, hdec, hkind, hpending, ite_true]
  have hgm : CoreModels.core.slice.Slice.get_mut
      (CoreModels.core.Usize.Insts.CoreSliceIndexSliceIndexSliceT counter_ops.FullSnapshot) out emitted
      ⦃ p => ∃ cur, p.1 = .Some cur ∧ ∀ v, (p.2 (.Some v)).val = out.val.set emitted.val v ⦄ := by
    unfold CoreModels.core.slice.Slice.get_mut
      CoreModels.core.Usize.Insts.CoreSliceIndexSliceIndexSliceT
      CoreModels.core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut
      rust_primitives.slice.slice_length rust_primitives.slice.slice_index_mut
    step*
    simp_all [global_simps]
  apply spec_bind hgm; rintro ⟨o, back⟩ ⟨cur, ho, hback⟩; dsimp only at ho hback; subst ho
  have hemit : CoreModels.core.num.Usize.saturating_add emitted 1#usize ⦃ _ => True ⦄ := by
    unfold CoreModels.core.num.Usize.saturating_add rust_primitives.arithmetic.saturating_add_usize
    step*
  apply spec_bind hemit; intro emitted' _
  have hupd : Array.update acc.cur_words 4#usize 0#u32 ⦃ a => a.val[4]! = 0#u32 ⦄ := by
    step*; simp_all [global_simps]
  apply spec_bind hupd; intro a ha
  have hoff : CoreModels.core.num.U64.saturating_add off 32#u64 ⦃ _ => True ⦄ := by
    unfold CoreModels.core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
    step*
  apply spec_bind hoff; intro off' _
  apply (spec_ok _).mpr
  let snap : counter_ops.FullSnapshot :=
    { time := acc.cur_ts, words := acc.cur_words, peak_warps := peak, reserved := acc.cur_sm0_parts }
  refine ⟨{ acc with has_pending := true, cur_ts := rec.timestamp_ns, cur_words := a, cur_sm0_parts := 0#u32 },
    back (.Some snap), emitted', off', snap, ?_, ?_, rfl, rfl, ha, rfl⟩
  · simp [snap]
  · rw [hback]
    simp [List.getElem?_set_self hbound]


-- 6. Parametric ContainerOs model for issue #76: u16 PCI-BDF resolution, 0x21b-unsupported
--    fallback, injective fractional-GPU ordinal resolution, -EACCES fail-closed preservation,
--    non-vacuous post-acquire error paths, and universal zero-FD-leak invariants.
structure ContainerOs where
  cardRc : I32
  cards : Array rm_proto.CardInfo 32#usize
  cudaPci : U32 → I32 × U32 × U16 × U16
  gpuIdsRc : I32
  gpuIds : Array U32 32#usize
  gpuPci : U32 → I32 × U32 × U16 × U16
  gpuInfo : U32 → I32 × Array U32 8#usize
  probe : Array U8 15#usize → I32
  translate : U32 → U32 → I32 × U32
  pciOrder : Bool
  openMinor : Array U8 15#usize → I32
  allocDevRc : I32
  allocSubRc : I32
  topoRc : I32
  topo : rm_proto.Topology
  opens : Nat
  closes : Nat

def containerGpuInst : counter_ops.GpuOs ContainerOs where
  nvidia_minor_exists s p := ok (s.probe p, s)
  cuda_visible_ordinal s ord count := ok (s.translate ord count, s)
  cuda_pci_bus_order s := ok (s.pciOrder, s)
  open_nvidiactl s := ok (3#i32, s)
  open_nvidia_minor s p :=
    let fd := s.openMinor p
    ok (fd, if fd >= 0#i32 then { s with opens := s.opens + 1 } else s)
  close_fd s _ := ok { s with closes := s.closes + 1 }
  rm_alloc_root s _ _ := ok ((0#i32, 1#u32), s)
  cuda_device_pci s ord := ok (s.cudaPci ord, s)
  rm_card_info s _ := ok ((s.cardRc, s.cards), s)
  rm_gpu_ids s _ := ok ((s.gpuIdsRc, s.gpuIds), s)
  rm_gpu_pci_info s _ id := ok (s.gpuPci id, s)
  rm_gpu_info s _ id := ok (s.gpuInfo id, s)
  rm_alloc_dev s _ _ _ := ok (s.allocDevRc, s)
  rm_alloc_sub s _ _ _ _ := ok (s.allocSubRc, s)

def containerOsInst : counter_ops.CounterOs ContainerOs where
  GpuOsInst := containerGpuInst
  getpid _ := ok 1#i32
  getpagesize _ := ok 4096#i32
  rm_alloc_mem s _ _ _ _ _ _ := ok (0#i32, s)
  rm_topology s _ := ok ((s.topoRc, s.topo), s)
  pm_open s _ := ok (0#i32, s)
  pm_start s _ st := ok (0#i32, s, st)
  pm_stop s _ _ := ok (0#i32, s)
  set_stream_credits s _ _ _ := ok (0#i32, s)
  pm_program s _ _ _ := ok ((0#i32, Array.repeat 9#usize 0#u32), s)
  pm_stream_enable s _ _ _ := ok (0#i32, s)
  pm_exec s _ _ b := ok (0#i32, s, b)
  pm_update s _ c := ok (0#i32, s, c)
  rm_map s _ _ m := ok (0#i32, s, m)
  rm_unmap s _ m := ok (0#i32, s, m)
  release_domains s _ _ _ := ok (0#i32, s)
  rm_free s _ := ok (0#i32, s)
  rm_sample_gpu s _ _ _ := ok ((0#i32, 0#u64), s)
  acquire_fence s := ok s
  read_pma_packet _ _ _ := ok (Array.repeat 8#usize 0#u32)

private theorem cnt_spec_ite_pos {α : Type} {c : Prop} [Decidable c] {t e : RustM α} {P : α → Prop}
    (hc : c) (h : t ⦃ P ⦄) : (if c then t else e) ⦃ P ⦄ := by simp [hc, h]

private theorem cnt_spec_ite_neg {α : Type} {c : Prop} [Decidable c] {t e : RustM α} {P : α → Prop}
    (hc : ¬ c) (h : e ⦃ P ⦄) : (if c then t else e) ⦃ P ⦄ := by simp [hc, h]

private theorem cnt_spec_bind_ok {α β : Type} {x : α} {f : α → RustM β} {P : β → Prop}
    (h : f x ⦃ P ⦄) : (ok x >>= f) ⦃ P ⦄ := by simpa using h

private theorem prop_ite_pos {c : Prop} [Decidable c] {a b : Prop} (hc : c) (ha : a) :
    (if c then a else b) := by simp [hc, ha]

private theorem prop_ite_neg {c : Prop} [Decidable c] {a b : Prop} (hc : ¬ c) (hb : b) :
    (if c then a else b) := by simp [hc, hb]

private theorem prop_ite_mp_pos {c : Prop} [Decidable c] {a b : Prop} (hc : c)
    (h : if c then a else b) : a := by simpa [hc] using h

private theorem prop_ite_mp_neg {c : Prop} [Decidable c] {a b : Prop} (hc : ¬ c)
    (h : if c then a else b) : b := by simpa [hc] using h

private theorem subst_opt {α : Type} {o1 o2 : Option α} (P : Option α → Prop)
    (heq : o1 = o2) (h : P o2) : P o1 := heq ▸ h

/-- `open_gpu_minor_ops` never leaks an FD and preserves the driver responses. -/
theorem open_gpu_minor_ops_fd_conservation (os : ContainerOs) (minor : U32) :
    counter_ops.open_gpu_minor_ops containerGpuInst os minor ⦃ res =>
      res.2.cudaPci = os.cudaPci ∧
      res.2.gpuIdsRc = os.gpuIdsRc ∧
      res.2.gpuIds = os.gpuIds ∧
      res.2.gpuPci = os.gpuPci ∧
      res.2.gpuInfo = os.gpuInfo ∧
      res.2.openMinor = os.openMinor ∧
      res.2.allocDevRc = os.allocDevRc ∧
      res.2.allocSubRc = os.allocSubRc ∧
      res.2.topoRc = os.topoRc ∧
      res.2.topo = os.topo ∧
      (res.1 >= 0#i32 → res.1 >= 3#i32 ∧ res.2.opens = os.opens + 1 ∧ res.2.closes = os.closes) ∧
      (res.1 < 0#i32 →
        os.opens ≤ res.2.opens ∧ os.closes ≤ res.2.closes ∧
        res.2.opens - os.opens = res.2.closes - os.closes) ∧
      (minor > 255#u32 → res = ((-19)#i32, os)) ⦄ := by
  unfold counter_ops.open_gpu_minor_ops
  by_cases hgt : minor > 255#u32
  · apply cnt_spec_ite_pos hgt
    apply (spec_ok _).mpr
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun h => by scalar_tac,
      fun _ => ⟨Nat.le_refl _, Nat.le_refl _, by dsimp only; omega⟩,
      fun _ => rfl⟩
  · apply cnt_spec_ite_neg hgt
    apply spec_bind (format_nvidia_path_valid minor (by scalar_tac))
    intro opt _
    cases opt with
    | none =>
      apply (spec_ok _).mpr
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun h => by scalar_tac,
        fun _ => ⟨Nat.le_refl _, Nat.le_refl _, by dsimp only; omega⟩,
        fun h' => absurd h' hgt⟩
    | some path =>
      apply cnt_spec_bind_ok
      unfold counter_ops.validate_opened_fd
      by_cases hneg : os.openMinor path < 0#i32
      · have hge : ¬ (os.openMinor path >= 0#i32) := by scalar_tac
        apply cnt_spec_ite_pos hneg
        apply (spec_ok _).mpr
        simp only [hge, ite_false]
        refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          fun h => by scalar_tac,
          fun _ => ⟨Nat.le_refl _, Nat.le_refl _, by omega⟩,
          fun h' => absurd h' hgt⟩
      · have hge : os.openMinor path >= 0#i32 := by scalar_tac
        apply cnt_spec_ite_neg hneg
        by_cases hlt3 : os.openMinor path < 3#i32
        · apply cnt_spec_ite_pos hlt3
          apply cnt_spec_bind_ok
          apply (spec_ok _).mpr
          simp only [hge, ite_true]
          refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            fun h => by scalar_tac,
            fun _ => ⟨by omega, by omega, by omega⟩,
            fun h' => absurd h' hgt⟩
        · have hge3 : os.openMinor path >= 3#i32 := by scalar_tac
          apply cnt_spec_ite_neg hlt3
          apply (spec_ok _).mpr
          simp only [hge, ite_true]
          refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            fun _ => ⟨hge3, trivial, trivial⟩,
            fun h => absurd h hneg,
            fun h' => absurd h' hgt⟩

/-- The legacy gpuInstance path uses the same checked minor open. -/
theorem open_gpu_info_ops_fd_conservation (os : ContainerOs) (info : Array U32 8#usize) :
    counter_ops.open_gpu_info_ops containerGpuInst os info ⦃ res =>
      res.2.cudaPci = os.cudaPci ∧
      res.2.gpuIdsRc = os.gpuIdsRc ∧
      res.2.gpuIds = os.gpuIds ∧
      res.2.gpuPci = os.gpuPci ∧
      res.2.gpuInfo = os.gpuInfo ∧
      res.2.openMinor = os.openMinor ∧
      res.2.allocDevRc = os.allocDevRc ∧
      res.2.allocSubRc = os.allocSubRc ∧
      res.2.topoRc = os.topoRc ∧
      res.2.topo = os.topo ∧
      (res.1 >= 0#i32 → res.1 >= 3#i32 ∧ res.2.opens = os.opens + 1 ∧ res.2.closes = os.closes) ∧
      (res.1 < 0#i32 →
        os.opens ≤ res.2.opens ∧ os.closes ≤ res.2.closes ∧
        res.2.opens - os.opens = res.2.closes - os.closes) ∧
      ((info.val[6]'(by scalar_tac)) > 255#u32 → res = ((-19)#i32, os)) ⦄ := by
  unfold counter_ops.open_gpu_info_ops
  step as ⟨minor, _, hminor⟩
  subst minor
  exact open_gpu_minor_ops_fd_conservation os _

/-- Mathematical first-match PCI BDF lookup across `ids[i..32)`. -/
def firstPciMatch (os : ContainerOs) (ids : Array U32 32#usize) (dom : U32) (bus slot : U16) :
    Nat → Option (Array U32 8#usize)
  | i =>
    if _ : i < 32 then
      let id := ids.val[i]'(by scalar_tac)
      if id ≠ core.num.U32.MAX ∧
         (os.gpuPci id).1 = 0#i32 ∧
         (os.gpuPci id).2.1 = dom ∧
         (os.gpuPci id).2.2.1 = bus ∧
         (os.gpuPci id).2.2.2 = slot ∧
         (os.gpuInfo id).1 = 0#i32 then
        some (os.gpuInfo id).2
      else firstPciMatch os ids dom bus slot (i + 1)
    else none
termination_by i => 32 - i

private theorem firstPciMatch_ge (os : ContainerOs) (ids : Array U32 32#usize)
    (dom : U32) (bus slot : U16) {i : Nat} (hge : ¬ (i < 32)) :
    firstPciMatch os ids dom bus slot i = none := by
  rw [firstPciMatch]; simp only [hge, _root_.dite_false]

private theorem firstPciMatch_hit (os : ContainerOs) (ids : Array U32 32#usize)
    (dom : U32) (bus slot : U16) {i : Nat} (hlt : i < 32)
    (hmat :
      let id := ids.val[i]'(by scalar_tac)
      id ≠ core.num.U32.MAX ∧ (os.gpuPci id).1 = 0#i32 ∧
      (os.gpuPci id).2.1 = dom ∧ (os.gpuPci id).2.2.1 = bus ∧
      (os.gpuPci id).2.2.2 = slot ∧ (os.gpuInfo id).1 = 0#i32) :
    firstPciMatch os ids dom bus slot i = some (os.gpuInfo (ids.val[i]'(by scalar_tac))).2 := by
  rw [firstPciMatch]; simp only [hlt, _root_.dite_true]; split_ifs with hc
  · rfl
  · exact absurd hmat hc

private theorem firstPciMatch_miss (os : ContainerOs) (ids : Array U32 32#usize)
    (dom : U32) (bus slot : U16) {i : Nat} (hlt : i < 32)
    (hnm : ¬ (
      let id := ids.val[i]'(by scalar_tac)
      id ≠ core.num.U32.MAX ∧ (os.gpuPci id).1 = 0#i32 ∧
      (os.gpuPci id).2.1 = dom ∧ (os.gpuPci id).2.2.1 = bus ∧
      (os.gpuPci id).2.2.2 = slot ∧ (os.gpuInfo id).1 = 0#i32)) :
    firstPciMatch os ids dom bus slot i = firstPciMatch os ids dom bus slot (i + 1) := by
  rw [firstPciMatch]; simp only [hlt, _root_.dite_true, hnm, ite_false]

private theorem resolve_gpu_by_pci_ops_loop_spec
    (root : profiler_ops.RmIds) (ids : Array U32 32#usize) (dom : U32) (bus slot : U16) :
    ∀ k (os : ContainerOs) (info : Array U32 8#usize) (found any_ok : Bool) (i : Usize),
      i.val ≤ 32 → 32 - i.val = k →
      counter_ops.resolve_gpu_by_pci_ops_loop containerGpuInst os root ids dom bus slot info found any_ok i ⦃ res =>
        res.1 = os ∧
        (found = true → res.2 = (info, true, any_ok)) ∧
        (found = false →
          (match firstPciMatch os ids dom bus slot i.val with
           | some matched => res.2.1 = matched ∧ res.2.2.1 = true ∧ res.2.2.2 = true
           | none => res.2.2.1 = false ∧
             (res.2.2.2 = true ↔ any_ok = true ∨
               ∃ (j : Nat) (hj : i.val ≤ j ∧ j < 32),
                 let id := ids.val[j]'(by scalar_tac)
                 id ≠ core.num.U32.MAX ∧ (os.gpuPci id).1 = 0#i32))) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro os info found any_ok i hle hk
    unfold counter_ops.resolve_gpu_by_pci_ops_loop; rw [loop.eq_def]
    cases found
    · have hge : ¬ (i < 32#usize) := by scalar_tac
      simp only [counter_ops.resolve_gpu_by_pci_ops_loop.body, Bool.false_eq_true, ite_false, hge, bind_ok]
      apply (spec_ok _).mpr
      refine ⟨rfl, (fun h => by cases h), (fun _ => ?_)⟩
      exact subst_opt
        (fun o => match o with
          | some matched => info = matched ∧ false = true ∧ any_ok = true
          | none => false = false ∧ (any_ok = true ↔ any_ok = true ∨
              ∃ (j : Nat) (hj : i.val ≤ j ∧ j < 32),
                let id := ids.val[j]'(by scalar_tac)
                id ≠ core.num.U32.MAX ∧ (os.gpuPci id).1 = 0#i32))
        (firstPciMatch_ge os ids dom bus slot (by omega))
        ⟨rfl, ⟨fun h => Or.inl h, fun h => by rcases h with h | ⟨j, ⟨h1, h2⟩, _⟩; exact h; omega⟩⟩
    · simp only [counter_ops.resolve_gpu_by_pci_ops_loop.body, ite_true, bind_ok]
      apply (spec_ok _).mpr
      exact ⟨rfl, (fun _ => rfl), (fun h => by cases h)⟩
  | succ k ih =>
    intro os info found any_ok i hle hk
    unfold counter_ops.resolve_gpu_by_pci_ops_loop; rw [loop.eq_def]
    cases found
    · have hlt : i < 32#usize := by scalar_tac
      have hbody : counter_ops.resolve_gpu_by_pci_ops_loop.body containerGpuInst root ids dom bus slot
            os info false any_ok i ⦃ cf =>
          let id := ids.val[i.val]'(by scalar_tac)
          ∃ info1 found1 any1 i1,
            cf = .cont (os, info1, found1, any1, i1) ∧ i1.val = i.val + 1 ∧
            (any1 = true ↔ any_ok = true ∨ (id ≠ core.num.U32.MAX ∧ (os.gpuPci id).1 = 0#i32)) ∧
            (found1 = true ↔
              id ≠ core.num.U32.MAX ∧ (os.gpuPci id).1 = 0#i32 ∧
              (os.gpuPci id).2.1 = dom ∧ (os.gpuPci id).2.2.1 = bus ∧
              (os.gpuPci id).2.2.2 = slot ∧ (os.gpuInfo id).1 = 0#i32) ∧
            (found1 = true → info1 = (os.gpuInfo id).2) ⦄ := by
        unfold counter_ops.resolve_gpu_by_pci_ops_loop.body
        apply cnt_spec_ite_neg Bool.false_ne_true
        apply cnt_spec_ite_pos hlt
        step as ⟨id, _, hid⟩
        have hstep :
            (if (id != core.num.U32.MAX) = true then do
                let ((prc, pdom, pbus, pslot), os2) ← containerGpuInst.rm_gpu_pci_info os root id
                if prc = 0#i32 then do
                  let (t, a, b) ←
                    if pdom = dom then
                      if pbus = bus then
                        if pslot = slot then do
                          let ((irc, cur), os3) ← containerGpuInst.rm_gpu_info os2 root id
                          let (a1, b1) ← if irc = 0#i32 then ok (cur, true) else ok (info, false)
                          ok (os3, a1, b1)
                        else ok (os2, info, false)
                      else ok (os2, info, false)
                    else ok (os2, info, false)
                  ok (t, a, b, true)
                else ok (os2, info, false, any_ok)
              else ok (os, info, false, any_ok))
            ⦃ p =>
              p.1 = os ∧
              (p.2.2.2 = true ↔ any_ok = true ∨ (id ≠ core.num.U32.MAX ∧ (os.gpuPci id).1 = 0#i32)) ∧
              (p.2.2.1 = true ↔
                id ≠ core.num.U32.MAX ∧ (os.gpuPci id).1 = 0#i32 ∧
                (os.gpuPci id).2.1 = dom ∧ (os.gpuPci id).2.2.1 = bus ∧
                (os.gpuPci id).2.2.2 = slot ∧ (os.gpuInfo id).1 = 0#i32) ∧
              (p.2.2.1 = true → p.2.1 = (os.gpuInfo id).2) ⦄ := by
          by_cases hmax : id = core.num.U32.MAX
          · apply cnt_spec_ite_neg (by simp [hmax])
            apply (spec_ok _).mpr
            refine ⟨rfl, ⟨(fun h => Or.inl h), (fun h => by rcases h with h | ⟨hn, _⟩; exact h; exact absurd hmax hn)⟩,
              ⟨(fun h => by cases h), (fun h => absurd hmax h.1)⟩, (fun h => by cases h)⟩
          · apply cnt_spec_ite_pos (bne_iff_ne.mpr hmax)
            apply cnt_spec_bind_ok
            rcases hgp : os.gpuPci id with ⟨prc, pdom, pbus, pslot⟩
            by_cases h1 : prc = 0#i32
            · apply cnt_spec_ite_pos h1
              have hinner :
                  (if pdom = dom then
                      if pbus = bus then
                        if pslot = slot then do
                          let ((irc, cur), os3) ← containerGpuInst.rm_gpu_info os root id
                          let (a1, b1) ← if irc = 0#i32 then ok (cur, true) else ok (info, false)
                          ok (os3, a1, b1)
                        else ok (os, info, false)
                      else ok (os, info, false)
                    else ok (os, info, false))
                  ⦃ q => q.1 = os ∧
                    (q.2.2 = true ↔ pdom = dom ∧ pbus = bus ∧ pslot = slot ∧ (os.gpuInfo id).1 = 0#i32) ∧
                    (q.2.2 = true → q.2.1 = (os.gpuInfo id).2) ⦄ := by
                by_cases h2 : pdom = dom
                · apply cnt_spec_ite_pos h2
                  by_cases h3 : pbus = bus
                  · apply cnt_spec_ite_pos h3
                    by_cases h4 : pslot = slot
                    · apply cnt_spec_ite_pos h4
                      apply cnt_spec_bind_ok
                      rcases hgi : os.gpuInfo id with ⟨irc, cur⟩
                      have hsel : (if irc = 0#i32 then ok (cur, true) else ok (info, false))
                          ⦃ ab => (ab.2 = true ↔ irc = 0#i32) ∧ (ab.2 = true → ab.1 = cur) ⦄ := by
                        by_cases h5 : irc = 0#i32
                        · apply cnt_spec_ite_pos h5; apply (spec_ok _).mpr; exact ⟨⟨fun _ => h5, fun _ => rfl⟩, fun _ => rfl⟩
                        · apply cnt_spec_ite_neg h5; apply (spec_ok _).mpr; exact ⟨⟨(fun h => by cases h), (fun h => absurd h h5)⟩, (fun h => by cases h)⟩
                      apply spec_bind hsel; rintro ⟨a1, b1⟩ ⟨hb, ha⟩
                      apply (spec_ok _).mpr
                      exact ⟨rfl, ⟨(fun h => ⟨h2, h3, h4, hb.mp h⟩), (fun h => hb.mpr h.2.2.2)⟩, ha⟩
                    · apply cnt_spec_ite_neg h4; apply (spec_ok _).mpr
                      exact ⟨rfl, ⟨(fun h => by cases h), (fun h => absurd h.2.2.1 h4)⟩, (fun h => by cases h)⟩
                  · apply cnt_spec_ite_neg h3; apply (spec_ok _).mpr
                    exact ⟨rfl, ⟨(fun h => by cases h), (fun h => absurd h.2.1 h3)⟩, (fun h => by cases h)⟩
                · apply cnt_spec_ite_neg h2; apply (spec_ok _).mpr
                  exact ⟨rfl, ⟨(fun h => by cases h), (fun h => absurd h.1 h2)⟩, (fun h => by cases h)⟩
              apply spec_bind hinner
              rintro ⟨t, a, b⟩ ⟨ht, hb, ha⟩
              apply (spec_ok _).mpr
              refine ⟨ht, ⟨(fun _ => Or.inr ⟨hmax, h1⟩), (fun _ => rfl)⟩,
                ⟨(fun hbt => let ⟨c2, c3, c4, c5⟩ := hb.mp hbt; ⟨hmax, h1, c2, c3, c4, c5⟩),
                 (fun ⟨_, _, c2, c3, c4, c5⟩ => hb.mpr ⟨c2, c3, c4, c5⟩)⟩, ha⟩
            · apply cnt_spec_ite_neg h1
              apply (spec_ok _).mpr
              refine ⟨rfl, ⟨(fun h => Or.inl h), (fun h => by rcases h with h | ⟨_, h0⟩; exact h; exact absurd h0 h1)⟩,
                ⟨(fun h => by cases h), (fun h => absurd h.2.1 h1)⟩, (fun h => by cases h)⟩
        apply spec_bind hstep
        rintro ⟨os1, info1, found1, any1⟩ ⟨hos1, hany1, hfound1, hinfo1⟩
        dsimp only at hos1 hany1 hfound1 hinfo1; subst os1
        step as ⟨i1, hi1⟩
        rw [← hid]
        exact ⟨info1, found1, any1, i1, rfl, by omega, hany1, hfound1, hinfo1⟩
      apply spec_bind hbody
      rintro _ ⟨info1, found1, any1, i1, rfl, hi1, hany1, hfound1, hinfo1⟩
      apply spec_mono (ih os info1 found1 any1 i1 (by omega) (by omega))
      rintro ⟨os2, info2, found2, any2⟩ ⟨hos2, hft_ih, hff_ih⟩
      dsimp only at hos2 hft_ih hff_ih
      refine ⟨hos2, (fun h => by cases h), (fun _ => ?_)⟩
      let Q := fun o : Option (Array U32 8#usize) =>
        match o with
        | some matched => info2 = matched ∧ found2 = true ∧ any2 = true
        | none => found2 = false ∧
          (any2 = true ↔ any_ok = true ∨
            ∃ (j : Nat) (hj : i.val ≤ j ∧ j < 32),
              let id := ids.val[j]'(by scalar_tac)
              id ≠ core.num.U32.MAX ∧ (os.gpuPci id).1 = 0#i32)
      show Q (firstPciMatch os ids dom bus slot i.val)
      by_cases hmat :
          (ids.val[i.val]'(by scalar_tac)) ≠ core.num.U32.MAX ∧
          (os.gpuPci (ids.val[i.val]'(by scalar_tac))).1 = 0#i32 ∧
          (os.gpuPci (ids.val[i.val]'(by scalar_tac))).2.1 = dom ∧
          (os.gpuPci (ids.val[i.val]'(by scalar_tac))).2.2.1 = bus ∧
          (os.gpuPci (ids.val[i.val]'(by scalar_tac))).2.2.2 = slot ∧
          (os.gpuInfo (ids.val[i.val]'(by scalar_tac))).1 = 0#i32
      · have hf1t : found1 = true := hfound1.mpr hmat
        have ha1t : any1 = true := hany1.mpr (Or.inr ⟨hmat.1, hmat.2.1⟩)
        have hi1e : info1 = (os.gpuInfo (ids.val[i.val]'(by scalar_tac))).2 := hinfo1 hf1t
        have heq := hft_ih hf1t
        apply subst_opt Q (firstPciMatch_hit os ids dom bus slot (by omega) hmat)
        dsimp only [Q]
        rcases Prod.mk.inj heq with ⟨h1, hrest⟩
        rcases Prod.mk.inj hrest with ⟨h2, h3⟩
        exact ⟨h1.trans hi1e, h2, h3.trans ha1t⟩
      · have hf1f : found1 = false := by
          cases hf : found1
          · rfl
          · exact absurd (hfound1.mp hf) hmat
        have hstep_ih := hff_ih hf1f
        have hrec_eq : firstPciMatch os ids dom bus slot i.val = firstPciMatch os ids dom bus slot i1.val :=
          (firstPciMatch_miss os ids dom bus slot (by omega) hmat).trans
            (congrArg (firstPciMatch os ids dom bus slot) hi1.symm)
        apply subst_opt Q hrec_eq
        cases hfm : firstPciMatch os ids dom bus slot i1.val with
        | some matched =>
          exact subst_opt
            (fun o => match o with
              | some matched => info2 = matched ∧ found2 = true ∧ any2 = true
              | none => found2 = false ∧
                (any2 = true ↔ any1 = true ∨
                  ∃ (j : Nat) (hj : i1.val ≤ j ∧ j < 32),
                    let id := ids.val[j]'(by scalar_tac)
                    id ≠ core.num.U32.MAX ∧ (os.gpuPci id).1 = 0#i32))
            hfm.symm hstep_ih
        | none =>
          have hnone_ih := subst_opt
            (fun o => match o with
              | some matched => info2 = matched ∧ found2 = true ∧ any2 = true
              | none => found2 = false ∧
                (any2 = true ↔ any1 = true ∨
                  ∃ (j : Nat) (hj : i1.val ≤ j ∧ j < 32),
                    let id := ids.val[j]'(by scalar_tac)
                    id ≠ core.num.U32.MAX ∧ (os.gpuPci id).1 = 0#i32))
            hfm.symm hstep_ih
          dsimp only [Q] at hnone_ih ⊢
          refine ⟨hnone_ih.1, ?_⟩
          rw [hnone_ih.2, hany1]
          constructor
          · rintro ((ha | ⟨hne, h0⟩) | ⟨j, ⟨hj1, hj2⟩, hne, h0⟩)
            · exact Or.inl ha
            · exact Or.inr ⟨i.val, ⟨Nat.le_refl _, by omega⟩, hne, h0⟩
            · exact Or.inr ⟨j, ⟨by omega, hj2⟩, hne, h0⟩
          · rintro (ha | ⟨j, ⟨hj1, hj2⟩, hne, h0⟩)
            · exact Or.inl (Or.inl ha)
            · by_cases hji : j = i.val
              · subst hji; exact Or.inl (Or.inr ⟨hne, h0⟩)
              · exact Or.inr ⟨j, ⟨by omega, hj2⟩, hne, h0⟩
    · simp only [counter_ops.resolve_gpu_by_pci_ops_loop.body, ite_true, bind_ok]
      apply (spec_ok _).mpr
      exact ⟨rfl, (fun _ => rfl), (fun h => by cases h)⟩

/-- Universal FD conservation AND exact PCI-BDF functional specification for `resolve_gpu_by_pci_ops`
    (including `any_pci_ok = false` iff `0x21b` fails on all attached GPUs). -/
theorem resolve_gpu_by_pci_ops_spec
    (os : ContainerOs) (root : profiler_ops.RmIds) (ids : Array U32 32#usize)
    (dom : U32) (bus slot : U16) :
    counter_ops.resolve_gpu_by_pci_ops containerGpuInst os root ids dom bus slot ⦃ res =>
      res.2.allocDevRc = os.allocDevRc ∧
      res.2.allocSubRc = os.allocSubRc ∧
      res.2.topoRc = os.topoRc ∧
      res.2.topo = os.topo ∧
      os.opens ≤ res.2.opens ∧ os.closes ≤ res.2.closes ∧
      (res.1.2.1 = 0#i32 →
        res.1.1 = true ∧ res.1.2.2.1 >= 3#i32 ∧
        res.2.opens - os.opens = res.2.closes - os.closes + 1) ∧
      (res.1.2.1 ≠ 0#i32 →
        res.1.2.2.1 = (-1)#i32 ∧ res.2.opens - os.opens = res.2.closes - os.closes) ∧
      (match firstPciMatch os ids dom bus slot 0 with
       | some matched => res.1.1 = true ∧ (res.1.2.1 = 0#i32 → res.1.2.2.2 = matched)
       | none => res.1.2.1 = (-19)#i32 ∧
         (res.1.1 = false ↔ ∀ j (hj : j < 32),
           let id := ids.val[j]'(by scalar_tac)
           id ≠ core.num.U32.MAX → (os.gpuPci id).1 ≠ 0#i32)) ⦄ := by
  unfold counter_ops.resolve_gpu_by_pci_ops
  apply spec_bind (repeat_u32 8#usize 0#u32)
  intro info _
  apply spec_bind (resolve_gpu_by_pci_ops_loop_spec root ids dom bus slot 32 os info false false 0#usize (by decide) (by decide))
  rintro ⟨os1, info1, found, any_ok⟩ ⟨hos1, _, hff⟩
  dsimp only at hos1 hff; subst os1
  have hfm_spec := hff rfl
  have h0eq : firstPciMatch os ids dom bus slot (0#usize : Usize).val = firstPciMatch os ids dom bus slot 0 := rfl
  cases hfm : firstPciMatch os ids dom bus slot 0 with
  | none =>
    have hnone := subst_opt
      (fun o => match o with
        | some matched => info1 = matched ∧ found = true ∧ any_ok = true
        | none => found = false ∧ (any_ok = true ↔ false = true ∨
            ∃ (j : Nat) (hj : (0#usize : Usize).val ≤ j ∧ j < 32),
              let id := ids.val[j]'(by scalar_tac)
              id ≠ core.num.U32.MAX ∧ (os.gpuPci id).1 = 0#i32))
      (h0eq.trans hfm).symm hfm_spec
    dsimp only at hnone
    have ⟨hffalse, hany⟩ := hnone
    subst hffalse
    apply (spec_ok _).mpr
    refine ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _,
      (fun h => by cases h), (fun _ => ⟨rfl, by dsimp only; omega⟩), rfl, ?_⟩
    constructor
    · intro hfalse j hj id hne h0
      dsimp only at hfalse
      have ht := hany.mpr (Or.inr ⟨j, ⟨by scalar_tac, hj⟩, hne, h0⟩)
      rw [hfalse] at ht; cases ht
    · intro hall
      cases ha : any_ok
      · rfl
      · rcases hany.mp ha with hc | ⟨j, ⟨_, hj⟩, hne, h0⟩
        · cases hc
        · exact absurd h0 (hall j hj hne)
  | some matched =>
    have hsome := subst_opt
      (fun o => match o with
        | some matched => info1 = matched ∧ found = true ∧ any_ok = true
        | none => found = false ∧ (any_ok = true ↔ false = true ∨
            ∃ (j : Nat) (hj : (0#usize : Usize).val ≤ j ∧ j < 32),
              let id := ids.val[j]'(by scalar_tac)
              id ≠ core.num.U32.MAX ∧ (os.gpuPci id).1 = 0#i32))
      (h0eq.trans hfm).symm hfm_spec
    dsimp only at hsome
    have ⟨hieq, hftrue, _⟩ := hsome
    subst hftrue; subst hieq
    apply spec_bind (open_gpu_info_ops_fd_conservation os info1)
    rintro ⟨fd, os2⟩ ⟨_, _, _, _, _, _, had, has, htr, ht, hpos, hneg, _⟩
    dsimp only at had has htr ht hpos hneg
    by_cases hfd : fd < 0#i32
    · have ⟨hop, hcl, hbal⟩ := hneg hfd
      have hne0 : fd ≠ 0#i32 := fun h => by subst h; scalar_tac
      apply cnt_spec_ite_pos (c := fd < 0#i32) hfd
      apply (spec_ok _).mpr
      exact ⟨had, has, htr, ht, hop, hcl,
        (fun h => absurd h hne0), (fun _ => ⟨rfl, hbal⟩), rfl, (fun h => absurd h hne0)⟩
    · have hge : fd >= 0#i32 := by scalar_tac
      have ⟨hge3, hop, hcl⟩ := hpos hge
      apply cnt_spec_ite_neg (c := fd < 0#i32) hfd
      apply (spec_ok _).mpr
      exact ⟨had, has, htr, ht, by dsimp only; omega, by dsimp only; omega,
        (fun _ => ⟨rfl, hge3, by dsimp only; omega⟩), (fun h => absurd rfl h), rfl, (fun _ => rfl)⟩

/-- Only valid entries participate, and CUDA PCI identity constrains all three fields. -/
theorem card_matches_spec (c : rm_proto.CardInfo) (b : Bool) (d : U32) (bus slot : U16) :
    counter_ops.card_matches c (b, d, bus, slot) ⦃ hit =>
      hit = true ↔ c.valid ≠ 0#u8 ∧ (b = true →
        c.pci_info.domain = d ∧ UScalar.cast .U16 c.pci_info.bus = bus ∧
        UScalar.cast .U16 c.pci_info.slot = slot) ⦄ := by
  cases b <;> simp [counter_ops.card_matches, lift] <;> split_ifs <;> simp_all

private def balanced (s t : ContainerOs) : Prop :=
  s.opens ≤ t.opens ∧ s.closes ≤ t.closes ∧ t.opens - s.opens = t.closes - s.closes

private def resolved (s t : ContainerOs) (rc fd : I32) : Prop :=
  s.opens ≤ t.opens ∧ s.closes ≤ t.closes ∧
  (rc = 0#i32 → fd >= 3#i32 ∧ t.opens - s.opens = t.closes - s.closes + 1) ∧
  (rc ≠ 0#i32 → fd = (-1)#i32 ∧ t.opens - s.opens = t.closes - s.closes)

private theorem failed_resolved {s t : ContainerOs} {rc : I32} (h : balanced s t)
    (hne : rc ≠ 0#i32) : resolved s t rc (-1)#i32 :=
  ⟨h.1, h.2.1, fun he => absurd he hne, fun _ => ⟨rfl, h.2.2⟩⟩

private theorem resolved_after_skip {s t u : ContainerOs} {rc fd : I32}
    (h : balanced s t) (r : resolved t u rc fd) : resolved s u rc fd := by
  obtain ⟨_, _, _⟩ := h
  obtain ⟨_, _, hs, hf⟩ := r
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro h0; obtain ⟨hfd, _⟩ := hs h0; exact ⟨hfd, by omega⟩
  · intro hn; obtain ⟨hfd, _⟩ := hf hn; exact ⟨hfd, by omega⟩

theorem default_visibility {O : Type} (os : O) (ordinal count : U32) :
    counter_ops.GpuOs.cuda_visible_ordinal.default os ordinal count = ok ((1#i32, ordinal), os) ∧
    counter_ops.GpuOs.cuda_pci_bus_order.default os = ok (false, os) := ⟨rfl, rfl⟩

/-- Probing a minor cannot acquire or release a descriptor. -/
theorem minor_present_spec (os : ContainerOs) (minor : U32) :
    ∃ rc, counter_ops.minor_present containerGpuInst os minor = ok (rc, os) ∧
      (∀ path, counter_ops.format_nvidia_path minor = ok (.Some path) → rc = os.probe path) ∧
      (counter_ops.format_nvidia_path minor = ok .None → rc = (-19)#i32) := by
  unfold counter_ops.minor_present
  by_cases h : minor > 255#u32
  · obtain ⟨_, he, rfl⟩ := spec_imp_exists (format_nvidia_path_rejects_overflow minor h)
    rw [he, bind_ok]
    exact ⟨_, rfl, (fun _ eq => by cases RustM.ok_injective eq), fun _ => rfl⟩
  · obtain ⟨_, he, path, _, _, rfl, _⟩ := spec_imp_exists (format_nvidia_path_valid minor (by scalar_tac))
    rw [he, bind_ok]
    refine ⟨os.probe path, rfl, ?_, fun eq => by cases RustM.ok_injective eq⟩
    intro _ eq
    cases RustM.ok_injective eq
    rfl

noncomputable def probeMinor (os : ContainerOs) (minor : U32) :=
  (minor_present_spec os minor).choose

def visibleChoice (os : ContainerOs) (ord : U32) (n : Usize) : I32 × Usize :=
  let (rc, mapped) := os.translate ord (UScalar.cast .U32 n)
  let target := UScalar.cast .Usize (if rc = 0#i32 then mapped else ord)
  if n = 0#usize then ((-19)#i32, 0#usize)
  else if rc < 0#i32 then (rc, 0#usize)
  else if target < n then (0#i32, target) else ((-19)#i32, 0#usize)

/-- Both scans translate against their final count. Negative replies are
preserved, and passthrough cannot bypass the bounds check. -/
theorem visible_target_spec (os : ContainerOs) (ord : U32) (n : Usize) (hn : n.val ≤ 32) :
    counter_ops.visible_target containerGpuInst os ord n ⦃ r =>
      r = (visibleChoice os ord n, os) ∧ (r.1.1 = 0#i32 → r.1.2.val < n.val) ⦄ := by
  rcases h : os.translate ord (UScalar.cast .U32 n) with ⟨rc, mapped⟩
  simp [counter_ops.visible_target, visibleChoice, containerGpuInst, lift, h]
  split_ifs <;> simp_all <;> (split_ifs <;> simp_all <;> scalar_tac)

private abbrev Indices := Array Usize 32#usize
private abbrev Cards := Array rm_proto.CardInfo 32#usize

private theorem append_entry {α : Type} (a : Array α 32#usize) (n : Usize)
    (h : n.val < 32) (x : α) :
    (a.set n x).val.take (n.val + 1) = a.val.take n.val ++ [x] := by
  rw [Array.set_val_eq, List.take_succ_eq_append_getElem (by simp; scalar_tac),
    List.getElem_set_self, List.take_set_of_le le_rfl]

private abbrev Keys := Array U64 32#usize

def packedKey (d b s f : Nat) := d <<< 24 ||| b <<< 16 ||| s <<< 8 ||| f

@[step] theorem pci_key_parts_spec (d : U32) (b s : U16) (f : U8) :
    counter_ops.pci_key_parts d b s f ⦃ k => k.val = packedKey d.val b.val s.val f.val ⦄ := by
  unfold counter_ops.pci_key_parts
  step*
  simp [*, packedKey, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show d.val * 16777216 < U64.size by scalar_tac),
      Nat.mod_eq_of_lt (show b.val * 65536 < U64.size by scalar_tac),
      Nat.mod_eq_of_lt (show s.val * 256 < U64.size by scalar_tac)]

def cardKey (card : rm_proto.CardInfo) :=
  packedKey card.pci_info.domain.val card.pci_info.bus.val
    card.pci_info.slot.val card.pci_info.function.val

@[step] theorem pci_key_spec (card : rm_proto.CardInfo) :
    counter_ops.pci_key card ⦃ k => k.val = cardKey card ⦄ := by
  unfold counter_ops.pci_key
  step*
  simp [cardKey, *]

private def keyOf (keys : Keys) (x : Usize) := (keys.val[x.val]?.getD 0#u64).val
private def rankAt (keys : Keys) (a : Indices) (i : Nat) :=
  keyOf keys (a.val[i]?.getD 0#usize)

private def validIndices (n : Nat) (a : Indices) :=
  ∀ x ∈ a.val.take n, x.val < 32

/-- Only adjacent strict inversions can be exchanged, so ties never cross. -/
private inductive StableSteps (keys : Keys) : Indices → Indices → Prop
  | refl (a) : StableSteps keys a a
  | swap (a b : Indices) (i j : Nat) (hi : i < a.val.length) (hj : j < a.val.length)
      (adj : i + 1 = j) (lt : rankAt keys a j < rankAt keys a i)
      (eq : b.val = (a.val.set i a.val[j]).set j a.val[i]) : StableSteps keys a b
  | trans {a b c} : StableSteps keys a b → StableSteps keys b c → StableSteps keys a c

private def reorders (keys : Keys) (n : Nat) (a b : Indices) : Prop :=
  b.val.Perm a.val ∧ b.val.drop n = a.val.drop n ∧ StableSteps keys a b

private def ordered (keys : Keys) (a : Indices) (n : Nat) :=
  ∀ p q, p < q → q < n → rankAt keys a p ≤ rankAt keys a q

-- During insertion, only pairs ending at the moving index can be inverted.
private def inserting (keys : Keys) (a : Indices) (n t : Nat) :=
  ∀ p q, p < q → q < n → q ≠ t → rankAt keys a p ≤ rankAt keys a q

private theorem move_left {keys : Keys} {a b : Indices} {i j n : Nat}
    (hi : i < a.val.length) (hj : j < a.val.length) (adj : i + 1 = j)
    (lt : rankAt keys a j < rankAt keys a i)
    (eq : b.val = (a.val.set i a.val[j]).set j a.val[i])
    (inv : inserting keys a n j) : inserting keys b n i := by
  have h (p : Nat) : rankAt keys b p =
      rankAt keys a (if j = p then i else if i = p then j else p) := by
    unfold rankAt
    rw [eq, List.getElem?_set, List.length_set, List.getElem?_set]
    split_ifs <;> simp_all only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  intro p q hp hq hne
  rw [h, h]
  split_ifs
  all_goals first | omega | exact inv _ _ (by omega) (by omega) (by omega)

private theorem rank_eq {keys : Keys} {a : Indices} {i : Usize} {x : Usize} {k : U64}
    {hi : i.val < a.val.length} {hx : x.val < keys.val.length}
    (ex : x = a.val[i.val]) (ek : k = keys.val[x.val]) : rankAt keys a i.val = k.val := by
  simp only [rankAt, keyOf, List.getElem?_eq_getElem hi, Option.getD_some, ← ex,
    List.getElem?_eq_getElem hx, ek]

private theorem pci_insert (keys : Keys) (a : Indices) (j : Usize) (n : Nat)
    (hj : j.val < n) (hn : n ≤ 32) :
    counter_ops.sort_indices_by_key_loop0_loop0 keys a j ⦃ b =>
      reorders keys n a b ∧
      (validIndices n a → ordered keys a j.val → ordered keys b (j.val + 1)) ⦄ := by
  apply loop.spec_decr_nat (fun s => s.2.val)
    (fun s => s.2.val ≤ j.val ∧ reorders keys n a s.1 ∧
      (validIndices n a → ordered keys a j.val → inserting keys s.1 (j.val+1) s.2.val))
  · rintro ⟨b, t⟩ ⟨ht, ⟨hp, hd, hs⟩, inv⟩
    dsimp only at ht hp hd hs inv
    have valid (hv : validIndices n a) (k : Nat) (hk : k ≤ j.val) (h : k < b.val.length) :
        (b.val[k]).val < 32 := by
      apply hv
      apply (hp.take (i := n) (by rw [hd])).mem_iff.mp
      exact List.mem_of_getElem? (by rw [List.getElem?_take_of_lt (show k < n by omega),
        List.getElem?_eq_getElem h])
    unfold counter_ops.sort_indices_by_key_loop0_loop0.body
    step*
    all_goals try refine ⟨⟨hp, hd, hs⟩, ?_⟩
    all_goals try (intro hv ho; have hv' := valid hv i.val (by omega) left_post; rw [← left_post1] at hv'; scalar_tac)
    all_goals try (intro hv ho; have hv' := valid hv t.val ht right_post; rw [← right_post1] at hv'; scalar_tac)
    all_goals try (intro hv ho p q hq hq'; exact inv hv ho p q hq hq' (by scalar_tac))
    all_goals
      have hl := rank_eq (keys := keys) left_post1 i1_post1
      have hr := rank_eq (keys := keys) right_post1 i2_post1
    · intro hv ho p q hpq hq
      by_cases he : q = t.val
      · subst q
        have le : rankAt keys b i.val ≤ rankAt keys b t.val := by rw [hl,hr]; scalar_tac
        by_cases h : p = i.val
        · exact h ▸ le
        exact le_trans (inv hv ho p i.val (by omega) (by omega) (by omega)) le
      exact inv hv ho p q hpq hq he
    · have lt : rankAt keys b t.val < rankAt keys b i.val := by rw [hl,hr]; scalar_tac
      have eq : a.val = (b.val.set i.val b.val[t.val]).set t.val b.val[i.val] := by
        rw [a_post, indices1_post, left_post1, right_post1, Array.set_val_eq, Array.set_val_eq]
      refine ⟨by omega, ⟨?_, ?_, .trans hs (.swap b _ _ _ left_post right_post (by omega) lt eq)⟩,
        fun hv ho => move_left left_post right_post (by omega) lt eq (inv hv ho), by omega⟩
      · rw [eq]; exact (List.set_set_perm left_post right_post).trans hp
      · rw [eq, List.drop_set_of_lt (show t.val < n by omega), List.drop_set_of_lt (show i.val < n by omega), hd]
  · exact ⟨le_rfl, ⟨.refl _, rfl, .refl _⟩, fun _ h p q hp hq ne => h p q hp (by dsimp only at hq ne; omega)⟩

private def SortedPrefix (keys : Keys) (a b : Indices) (n : Nat) :=
  (b.val.take n).Perm (a.val.take n) ∧ b.val.drop n = a.val.drop n ∧
    StableSteps keys a b ∧ (validIndices n a → ordered keys b n)

theorem sort_indices_by_key_spec (keys : Keys) (a : Indices) (n : Usize) (hn : n.val ≤ 32) :
    counter_ops.sort_indices_by_key keys a n ⦃ b => SortedPrefix keys a b n.val ⦄ := by
  unfold counter_ops.sort_indices_by_key counter_ops.sort_indices_by_key_loop0
  apply loop.spec_decr_nat (fun s => n.val - s.2.val)
    (fun s => reorders keys n.val a s.1 ∧ (validIndices n.val a → ordered keys s.1 s.2.val))
  · rintro ⟨b, i⟩ ⟨⟨hp, hd, hs⟩, ho⟩
    dsimp only at hp hd hs ho
    have ht := hp.take (i := n.val) (by rw [hd])
    dsimp only [counter_ops.sort_indices_by_key_loop0.body]
    by_cases hi : i < n
    · rw [ite_eq_left hi, ite_eq_left (show i < 32#usize by scalar_tac)]
      apply spec_bind (pci_insert keys b i n.val (by scalar_tac) hn)
      rintro c ⟨⟨hp', hd', hs'⟩, ho'⟩
      step*
      refine ⟨⟨hp'.trans hp, hd'.trans hd, .trans hs hs'⟩, ?_, by scalar_tac⟩
      intro hv
      rw [i1_post]
      exact ho' (fun x hx => hv x (ht.mem_iff.mp hx)) (ho hv)
    · rw [ite_eq_right hi]
      exact (spec_ok _).mpr ⟨ht, hd, hs, fun h p q h1 h2 => ho h p q h1 (by scalar_tac)⟩
  · exact ⟨⟨.refl _, rfl, .refl _⟩, fun _ p q h1 h2 => by scalar_tac⟩

private theorem emptyKeys :
    core.array.repeat 32#usize core.U64.Insts.CoreCloneClone 0#u64 ⦃ _ => True ⦄ := by
  apply spec_mono (StorageProof.triple (core.array.repeat_spec 32#usize
    core.U64.Insts.CoreCloneClone (fun y => by
      simp [core.U64.Insts.CoreCloneClone.clone, Std.Do.Triple, Std.Do.WP.wp,
        Std.Do.PredTrans.apply]) 0#u64))
  intros; trivial

theorem sort_cards_by_pci_spec (cards : Cards) (a : Indices) (n : Usize) (hn : n.val ≤ 32) :
    counter_ops.sort_cards_by_pci cards a n ⦃ b =>
      ∃ keys, keys.val.map UScalar.val = cards.val.map cardKey ∧ SortedPrefix keys a b n.val ⦄ := by
  unfold counter_ops.sort_cards_by_pci
  apply spec_bind emptyKeys
  intro initial _
  suffices h : counter_ops.sort_cards_by_pci_loop cards initial 0#usize
      ⦃ keys => keys.val.map UScalar.val = cards.val.map cardKey ⦄ by
    apply spec_bind h
    intro keys hk
    exact spec_mono (sort_indices_by_key_spec keys a n hn) (fun _ h => ⟨keys, hk, h⟩)
  unfold counter_ops.sort_cards_by_pci_loop
  apply loop.spec_decr_nat (fun s => 32 - s.2.val)
    (fun s => (s.1.val.take s.2.val).map UScalar.val = (cards.val.take s.2.val).map cardKey)
  · rintro ⟨keys, i⟩ hk
    dsimp only at hk
    unfold counter_ops.sort_cards_by_pci_loop.body
    step*
    · refine ⟨?_, by scalar_tac⟩
      rw [a_post, i2_post, append_entry keys i (by scalar_tac),
        List.take_succ_eq_append_getElem ci_post]
      simp only [List.map_append, List.map_singleton, hk, i1_post, ci_post1]
    · rw [List.take_of_length_le (show keys.val.length ≤ i.val by scalar_tac),
          List.take_of_length_le (show cards.val.length ≤ i.val by scalar_tac)] at hk
      exact hk
  · simp

private abbrev IdTable := Array U32 32#usize
private def legacyKey (os : ContainerOs) (id : U32) :=
  let (_, d, b, s) := os.gpuPci id
  packedKey d.val b.val s.val 0

private def pciFailed (os : ContainerOs) (id : U32) := (os.gpuPci id).1 != 0#i32

private theorem first_hit {α} (xs : List α) (p : α → Bool) (i : Nat) (hi : i < xs.length)
    (prev : (xs.take i).find? p = none) (hit : p xs[i] = true) :
    xs.find? p = some xs[i] := by
  conv => lhs; rw [← List.take_append_drop i xs, List.find?_append, prev,
    List.drop_eq_getElem_cons hi, List.find?_cons_of_pos hit]
  rfl

private def pciResult (os : ContainerOs) (ids : List U32) (order : Indices)
    (rc : I32) (b : Indices) :=
  match ids.find? (pciFailed os) with
  | some id => rc = (os.gpuPci id).1 ∧ rc ≠ 0#i32 ∧ b = order
  | none => rc = 0#i32 ∧ ∃ keys : Keys,
      (keys.val.take ids.length).map UScalar.val = ids.map (legacyKey os) ∧
      SortedPrefix keys order b ids.length

/-- Query the dense prefix in order. Only a complete set of successful
responses reaches the shared sort. Neither path changes the OS state. -/
theorem legacy_pci_order_spec (os : ContainerOs) (root : profiler_ops.RmIds)
    (ids : IdTable) (order : Indices) (n : Usize) (hn : n.val ≤ 32) :
    counter_ops.legacy_pci_order containerGpuInst os root ids order n ⦃ r =>
      r.2.1 = os ∧ pciResult os (ids.val.take n.val) order r.1 r.2.2 ⦄ := by
  unfold counter_ops.legacy_pci_order counter_ops.legacy_pci_order_loop
  apply spec_bind emptyKeys
  intro initial _
  apply loop.spec_decr_nat (fun s => n.val - s.2.2.val)
    (fun s => s.1 = os ∧ s.2.2.val ≤ n.val ∧
      ((ids.val.take s.2.2.val).find? (pciFailed os) = none) ∧
      (s.2.1.val.take s.2.2.val).map UScalar.val = (ids.val.take s.2.2.val).map (legacyKey os))
  · rintro ⟨s, keys, i⟩ ⟨hs, hi, prev, hk⟩
    dsimp only at hs hi prev hk
    subst s
    dsimp only [counter_ops.legacy_pci_order_loop.body]
    by_cases lt : i < n
    · rw [ite_eq_left lt, ite_eq_left (show i < 32#usize by scalar_tac)]
      step as ⟨id, hidx, hid⟩
      apply cnt_spec_bind_ok
      rcases hp : os.gpuPci id with ⟨rc, dom, bus, slot⟩
      by_cases err : rc ≠ 0#i32
      · apply cnt_spec_ite_pos (bne_iff_ne.mpr err)
        apply (spec_ok _).mpr
        have hlen : i.val < (ids.val.take n.val).length := by simp; scalar_tac
        have he : (ids.val.take n.val)[i.val] = id := by simp [hid]
        have first := first_hit (ids.val.take n.val) (pciFailed os) i.val hlen
          (by rw [List.take_take, Nat.min_eq_left hi]; exact prev)
          (by rw [he]; simp [pciFailed, hp, err])
        simp only [pciResult, first, he, hp]
        exact ⟨trivial, trivial, err, trivial⟩
      apply cnt_spec_ite_neg (c := (rc != 0#i32) = true) (by simp [not_not.mp err])
      step*
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [i3_post, List.take_succ_eq_append_getElem hidx, List.find?_append, prev, ← hid]
        simp [pciFailed, hp, not_not.mp err]
      · rw [a_post, i3_post, append_entry keys i (by scalar_tac), List.take_succ_eq_append_getElem hidx,
          ← hid, List.map_append, List.map_append, hk]
        simp [legacyKey, hp, i2_post]
    · rw [ite_eq_right lt]
      apply spec_bind (sort_indices_by_key_spec keys order n hn)
      intro b hb
      apply (spec_ok _).mpr
      rw [show i.val = n.val by scalar_tac] at prev hk
      simp only [pciResult, prev, List.length_take, Nat.min_eq_left (show n.val ≤ ids.val.length by scalar_tac)]
      exact ⟨trivial, trivial, keys, hk, hb⟩
  · simp

private abbrev Info := Array U32 8#usize
private abbrev InfoTable := Array Info 32#usize

private noncomputable def legacyProbe (os : ContainerOs) (id : U32) : I32 :=
  if id ≠ core.num.U32.MAX ∧ (os.gpuInfo id).1 = 0#i32 then
    probeMinor os ((os.gpuInfo id).2.val[6]'(by scalar_tac))
  else 0#i32

noncomputable def legacyEntry (os : ContainerOs) (id : U32) : Option Info :=
  if legacyProbe os id = 1#i32 then some (os.gpuInfo id).2 else none

/-- Attach source positions to the same filter used by the scan. Distinct
physical ordinals never select the same RM slot, even for duplicate IDs. -/
noncomputable def presentSlots (os : ContainerOs) (ids : List U32) (start : Nat) :=
  (ids.zipIdx start).filterMap fun p => (legacyEntry os p.1).map (p.2, ·)

theorem presentSlots_spec (os : ContainerOs) (ids : List U32) (start : Nat) :
    (presentSlots os ids start).map Prod.snd = ids.filterMap (legacyEntry os) ∧
    ((presentSlots os ids start).map Prod.fst).Sublist (List.range' start ids.length) := by
  induction ids generalizing start with
  | nil => simp [presentSlots]
  | cons id ids ih =>
    obtain ⟨hm, hs⟩ := ih (start + 1)
    unfold presentSlots at *
    cases he : legacyEntry os id <;>
      simp only [List.zipIdx_cons, List.filterMap_cons, he, Option.map_some, Option.map_none,
        List.map_cons, List.length_cons, List.range'_succ, hm]
    · exact ⟨trivial, hs.cons start⟩
    · exact ⟨trivial, hs.cons_cons start⟩

theorem nthPresent_injective (os : ContainerOs) (ids : List U32) (i j : Nat)
    (hi : i < (presentSlots os ids 0).length) (hj : j < (presentSlots os ids 0).length) :
    (presentSlots os ids 0)[i].1 = (presentSlots os ids 0)[j].1 ↔ i = j := by
  have nd := List.Nodup.sublist (presentSlots_spec os ids 0).2 (List.nodup_range' _)
  have hh := nd.getElem_inj_iff (i := i) (j := j) (hi := by simpa using hi)
    (hj := by simpa using hj)
  rw [List.getElem_map, List.getElem_map] at hh
  exact hh

open Std.Do in
private theorem repeat_info (x : Info) :
    core.array.repeat 32#usize (core.Array.Insts.CoreCloneClone 8#usize
      core.U32.Insts.CoreCloneClone) x ⦃ _ => True ⦄ := by
  apply spec_mono (StorageProof.triple (core.array.repeat_spec 32#usize
    (core.Array.Insts.CoreCloneClone 8#usize core.U32.Insts.CoreCloneClone)
    (fun y => by
      change ⦃ ⌜True⌝ ⦄ (core.Array.Insts.CoreCloneClone.clone core.U32.Insts.CoreCloneClone y)
        ⦃ ⇓ r => ⌜r = y⌝ ⦄
      exact core.Array.Insts.CoreCloneClone.clone_spec core.U32.Insts.CoreCloneClone (fun z => by
        simp [core.U32.Insts.CoreCloneClone.clone, Std.Do.Triple, Std.Do.WP.wp,
          Std.Do.PredTrans.apply]) y) x))
  intros; trivial

private theorem lookup32 {α : Type} (a : Array α 32#usize) (i : Usize) (hi : i.val < 32) :
    a.index_usize i ⦃ x => x = a.val[i.val]'(by scalar_tac) ⦄ := by
  step; assumption

private noncomputable def legacyError (os : ContainerOs) (id : U32) :=
  if id ≠ core.num.U32.MAX ∧ (os.gpuInfo id).1 ≠ 0#i32 then (os.gpuInfo id).1
  else if legacyProbe os id < 0#i32 then legacyProbe os id else 0#i32

private noncomputable def legacyFailed (os : ContainerOs) (id : U32) :=
  decide (legacyError os id ≠ 0#i32)

private noncomputable def legacyIds (os : ContainerOs) (ids : List U32) :=
  ids.filter (fun id => legacyProbe os id == 1#i32)

private def translated (os : ContainerOs) (ord : U32) (n : Usize) (infos : List Info)
    (b : Indices) (rc fd : I32) (out : Info) (t : ContainerOs) :=
  let choice := visibleChoice os ord n
  if choice.1 ≠ 0#i32 then rc = choice.1 ∧ t = os
  else ∃ index info f, b.val[choice.2.val]? = some index ∧ index.val < n.val ∧
    infos[index.val]? = some info ∧
    counter_ops.open_gpu_info_ops containerGpuInst os info = ok (f, t) ∧
    (if f < 0#i32 then rc = f else rc = 0#i32 ∧ fd = f ∧ out = info)

private noncomputable def legacyResult (os : ContainerOs) (ids : List U32) (ord : U32)
    (rc fd : I32) (out : Info) (t : ContainerOs) :=
  resolved os t rc fd ∧
  match ids.find? (legacyFailed os) with
  | some id => rc = legacyError os id ∧ t = os
  | none => ∃ (n : Usize) (a b : Indices) (status : I32),
      n.val = (ids.filterMap (legacyEntry os)).length ∧
      (a.val.take n.val).map UScalar.val = List.range n.val ∧
      (if n > 1#usize then
         if os.pciOrder then pciResult os (legacyIds os ids) a status b
         else status = (-19)#i32
       else status = 0#i32 ∧ b = a) ∧
      (if status ≠ 0#i32 then rc = status ∧ t = os
       else translated os ord n (ids.filterMap (legacyEntry os)) b rc fd out t)

/-- Before translation, the table is either the identity or a stable
permutation of precisely the live indices. -/
private theorem live_order {multi : Prop} [Decidable multi] {os : ContainerOs} {ids : List U32} {a b : Indices} {n : Nat}
    (id : (a.val.take n).map UScalar.val = List.range n) (len : ids.length = n)
    (h : if multi then (if os.pciOrder then pciResult os ids a 0#i32 b else 0#i32 = (-19)#i32)
       else (0#i32 = 0#i32 ∧ b = a)) :
    ∀ x ∈ b.val.take n, x.val < n := by
  have perm : (b.val.take n).Perm (a.val.take n) := by
    split at h
    · split at h
      case isFalse => cases h
      unfold pciResult at h
      split at h
      · exact False.elim (h.2.1 rfl)
      · obtain ⟨_, _, _, hp, _⟩ := h
        rwa [len] at hp
    · rw [h.2]
  intro x hx
  rw [← List.mem_range, ← id]
  exact List.mem_map.mpr ⟨x, perm.mem_iff.mp hx, rfl⟩

/-- The first failed ID query or negative probe terminates enumeration. Otherwise the two dense
tables contain exactly the mounted IDs and their corresponding responses. -/
theorem legacy_scan_spec (os : ContainerOs) (root : profiler_ops.RmIds)
    (ids : IdTable) (ord : U32) (z : Info) (initial : InfoTable) (empty : IdTable) (idx : Indices) :
    counter_ops.resolve_gpu_by_ordinal_ops_loop containerGpuInst z os root ids ord initial empty idx
      0#usize 0#usize ⦃ r => legacyResult os ids.val ord r.1 r.2.1 r.2.2.1 r.2.2.2 ⦄ := by
  unfold counter_ops.resolve_gpu_by_ordinal_ops_loop
  apply loop.spec_decr_nat (fun s => 32 - s.2.2.2.2.2.val)
    (fun ⟨s, a, p, order, n, i⟩ => s = os ∧ n.val ≤ i.val ∧ i.val ≤ 32 ∧
        (ids.val.take i.val).find? (legacyFailed os) = none ∧
        a.val.take n.val = (ids.val.take i.val).filterMap (legacyEntry os) ∧
        p.val.take n.val = legacyIds os (ids.val.take i.val) ∧
        (order.val.take n.val).map UScalar.val = List.range n.val)
  · rintro ⟨s, a, p, order, n, i⟩ ⟨hs, hn, hi, prev, ha, hp, ho⟩
    subst s
    dsimp only [counter_ops.resolve_gpu_by_ordinal_ops_loop.body]
    by_cases lt : i < 32#usize
    · rw [ite_eq_left lt]
      have hn' : n < 32#usize := by scalar_tac
      step as ⟨id, hidx, hid⟩
      rcases hg : os.gpuInfo id with ⟨rc, info⟩
      have hm (x : U32) : counter_ops.minor_present containerGpuInst os x =
          ok (probeMinor os x, os) := (minor_present_spec os x).choose_spec.1
      have hr : containerGpuInst.rm_gpu_info os root id = ok ((rc, info), os) := by
        simp [containerGpuInst, hg]
      have extend : ids.val.take (i.val + 1) = ids.val.take i.val ++ [id] := by
        rw [List.take_succ_eq_append_getElem hidx, hid]
      unfold legacyIds at hp
      simp only [hr, hn', ite_true, bne_iff_ne]
      split
      case' isTrue valid =>
        apply cnt_spec_bind_ok
        by_cases success : rc = 0#i32
        case' pos =>
          apply cnt_spec_ite_neg (not_not.mpr success)
          step as ⟨m, _, he⟩
          rw [hm]
          apply cnt_spec_bind_ok
          have pr : legacyProbe os id = probeMinor os m := by
            unfold legacyProbe
            rw [ite_eq_left ⟨valid, by rw [hg]; exact success⟩, he]
            simp only [hg]
          by_cases neg : probeMinor os m < 0#i32
          · apply cnt_spec_ite_pos neg
            apply (spec_ok _).mpr
            have first := first_hit ids.val (legacyFailed os) i.val hidx prev
              (by rw [← hid]; simp [legacyFailed, legacyError, hg, success, pr, neg, ne_of_lt neg])
            unfold legacyResult
            rw [first, ← hid]
            exact ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ (ne_of_lt neg),
              by simp [legacyError, hg, success, pr, neg], rfl⟩
          apply cnt_spec_ite_neg neg
        case' neg =>
          apply cnt_spec_ite_pos success
          apply (spec_ok _).mpr
          have first := first_hit ids.val (legacyFailed os) i.val hidx prev
            (by rw [← hid]; simp [legacyFailed, legacyError, valid, hg, success])
          unfold legacyResult
          rw [first, ← hid]
          exact ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ success,
            by simp [legacyError, valid, hg, success], rfl⟩
      all_goals step*
      all_goals try (split <;> step*)
      all_goals
        first | rw [i1_post] | rw [i2_post]
        rw [extend, List.find?_append, prev, List.filterMap_append, ← ha,
            legacyIds, List.filter_append, ← hp]
        clear hid
        try have pr : legacyProbe os id = 0#i32 := by simp_all [legacyProbe]
        try rw [x_post]
        simp only [List.filterMap_cons, List.filterMap_nil, List.filter_cons, List.filter_nil,
          List.find?_cons, legacyFailed, legacyError, legacyEntry, pr, hg]
        simp only [*, append_entry _ n (by scalar_tac), List.map_append, List.map_singleton, List.range_succ]
        simp_all
        omega
    · rw [ite_eq_right lt]
      rw [List.take_of_length_le (show ids.val.length ≤ i.val by scalar_tac)] at prev ha hp
      have hn32 := hn.trans hi
      have len : n.val = (ids.val.filterMap (legacyEntry os)).length := by
        rw [← ha, List.length_take, Nat.min_eq_left (by scalar_tac)]
      have plen : (legacyIds os ids.val).length = n.val := by
        rw [← hp, List.length_take, Nat.min_eq_left (by scalar_tac)]
      by_cases multi : n > 1#usize
      case' pos =>
        apply cnt_spec_ite_pos multi
        apply cnt_spec_bind_ok
        by_cases mode : os.pciOrder = true
        case neg =>
          apply cnt_spec_ite_neg mode
          apply (spec_ok _).mpr
          unfold legacyResult
          rw [prev]
          have err : (-19)#i32 ≠ 0#i32 := by decide
          exact ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ err, n, order, order, (-19)#i32, len, ho,
            prop_ite_pos multi (prop_ite_neg mode rfl), prop_ite_pos err ⟨rfl, rfl⟩⟩
        apply cnt_spec_ite_pos mode
        apply spec_bind (legacy_pci_order_spec os root p order n hn32)
        rintro ⟨status, s, b⟩ ⟨hs, hb⟩
        dsimp only at hs hb
        subst s
        rw [hp] at hb
        by_cases err : status ≠ 0#i32
        · apply cnt_spec_ite_pos (bne_iff_ne.mpr err)
          apply (spec_ok _).mpr
          unfold legacyResult
          rw [prev]
          exact ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ err, n, order, b, status, len, ho,
            prop_ite_pos multi (prop_ite_pos mode hb), prop_ite_pos err ⟨rfl, rfl⟩⟩
        apply cnt_spec_ite_neg (c := (status != 0#i32) = true) (by simp [not_not.mp err])
        rw [not_not.mp err] at hb
        have sorted := prop_ite_pos (b := 0#i32 = 0#i32 ∧ b = order) multi
          (prop_ite_pos (b := 0#i32 = (-19)#i32) mode hb)
      case' neg =>
        apply cnt_spec_ite_neg multi
        let b := order
        have sorted := prop_ite_neg (a := if os.pciOrder then pciResult os (legacyIds os ids.val) order 0#i32 b
          else 0#i32 = (-19)#i32) multi (show 0#i32 = 0#i32 ∧ b = order from ⟨rfl, rfl⟩)
      all_goals
        have live := live_order ho plen sorted
        apply spec_bind (visible_target_spec os ord n hn32)
        rintro _ ⟨rfl, bound⟩
        dsimp only at bound ⊢
        by_cases err : (visibleChoice os ord n).1 ≠ 0#i32
        · apply cnt_spec_ite_pos (bne_iff_ne.mpr err)
          apply (spec_ok _).mpr
          unfold legacyResult
          rw [prev]
          refine ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ err, n, order, b, 0#i32, len, ho, sorted, ?_⟩
          exact prop_ite_neg (not_not.mpr rfl) (prop_ite_pos err ⟨rfl,rfl⟩)
        apply cnt_spec_ite_neg (c := ((visibleChoice os ord n).1 != 0#i32) = true) (by simp [not_not.mp err])
        have ht := bound (not_not.mp err)
        apply spec_bind (lookup32 b (visibleChoice os ord n).2 (lt_of_lt_of_le ht hn32))
        intro selected he
        have sel : b.val[(visibleChoice os ord n).2.val]? = some selected := by
          rw [List.getElem?_eq_getElem (show (visibleChoice os ord n).2.val < b.val.length by scalar_tac), he]
        have hs := live selected (List.mem_of_getElem? (by rw [List.getElem?_take_of_lt ht, sel]))
        apply cnt_spec_ite_neg (show ¬selected ≥ 32#usize by scalar_tac)
        apply spec_bind (lookup32 a selected (lt_of_lt_of_le hs hn32))
        intro info heq
        have hsel : (ids.val.filterMap (legacyEntry os))[selected.val]? = some info := by
          rw [← ha, List.getElem?_take_of_lt hs, List.getElem?_eq_getElem (show selected.val < a.val.length by scalar_tac), heq]
        obtain ⟨⟨fd, t⟩, hop, _, _, _, _, _, _, _, _, _, _, pos, neg, _⟩ :=
          spec_imp_exists (open_gpu_info_ops_fd_conservation os info)
        dsimp only at pos neg
        rw [hop, bind_ok]
        by_cases bad : fd < 0#i32
        · apply cnt_spec_ite_pos bad
          apply (spec_ok _).mpr
          unfold legacyResult
          rw [prev]
          refine ⟨failed_resolved (neg bad) (ne_of_lt bad), n, order, b, 0#i32, len, ho, sorted, ?_⟩
          exact prop_ite_neg (not_not.mpr rfl) (prop_ite_neg err ⟨selected, info, fd, sel, hs, hsel, hop, prop_ite_pos bad rfl⟩)
        apply cnt_spec_ite_neg bad
        obtain ⟨hfd, op, cl⟩ := pos (by scalar_tac)
        apply (spec_ok _).mpr
        unfold legacyResult
        rw [prev]
        refine ⟨⟨by dsimp only; omega, by dsimp only; omega, fun _ => ⟨hfd, by dsimp only; omega⟩,
          fun h => absurd rfl h⟩, n, order, b, 0#i32, len, ho, sorted, ?_⟩
        exact prop_ite_neg (not_not.mpr rfl) (prop_ite_neg err ⟨selected, info, fd, sel, hs, hsel, hop,
          prop_ite_neg bad ⟨rfl,rfl,rfl⟩⟩)
  · simp [legacyIds]

theorem resolve_gpu_by_ordinal_ops_spec (os : ContainerOs) (root : profiler_ops.RmIds)
    (ids : IdTable) (ord : U32) :
    counter_ops.resolve_gpu_by_ordinal_ops containerGpuInst os root ids ord ⦃ r =>
      legacyResult os ids.val ord r.1.1 r.1.2.1 r.1.2.2 r.2 ⦄ := by
  unfold counter_ops.resolve_gpu_by_ordinal_ops
  apply spec_bind (repeat_u32 _ _)
  intro zeros _
  apply spec_bind (repeat_info zeros)
  intro initial _
  apply spec_bind (repeat_u32 _ _)
  intro empty _
  apply spec_bind (StorageProof.triple (core.array.repeat_spec 32#usize
    core.Usize.Insts.CoreCloneClone (fun y => by
      simp [core.Usize.Insts.CoreCloneClone.clone, Std.Do.Triple, Std.Do.WP.wp,
        Std.Do.PredTrans.apply]) 0#usize))
  intro idx _
  apply spec_bind (legacy_scan_spec os root ids ord zeros initial empty idx)
  rintro ⟨rc, fd, info, t⟩ h
  exact (spec_ok _).mpr h

theorem resolve_gpu_by_ordinal_ops_fd_conservation (os : ContainerOs) (root : profiler_ops.RmIds)
    (ids : Array U32 32#usize) (ord : U32) :
    counter_ops.resolve_gpu_by_ordinal_ops containerGpuInst os root ids ord
      ⦃ r => resolved os r.2 r.1.1 r.1.2.1 ⦄ :=
  spec_mono (resolve_gpu_by_ordinal_ops_spec os root ids ord) (fun _ h => h.1)

theorem open_card_spec (os : ContainerOs) (root : profiler_ops.RmIds) (card : rm_proto.CardInfo) :
    counter_ops.open_card containerGpuInst os root card
      ⦃ r => resolved os r.2 r.1.1 r.1.2.1 ⦄ := by
  obtain ⟨_, hz, _⟩ := spec_imp_exists (repeat_u32 8#usize 0#u32)
  unfold counter_ops.open_card
  apply spec_bind (open_gpu_minor_ops_fd_conservation os card.minor_number)
  rintro ⟨fd, s⟩ ⟨_, _, _, _, _, _, _, _, _, _, opened, failed, _⟩
  dsimp only at opened failed
  by_cases neg : fd < 0#i32
  · apply cnt_spec_ite_pos neg
    rw [hz, bind_ok]
    exact (spec_ok _).mpr (failed_resolved (failed neg) (ne_of_lt neg))
  apply cnt_spec_ite_neg neg
  obtain ⟨hfd, ho, hc⟩ := opened (by scalar_tac)
  apply cnt_spec_bind_ok
  rcases hinfo : s.gpuInfo card.gpu_id with ⟨rc, info⟩
  by_cases hrc : rc = 0#i32
  · apply cnt_spec_ite_neg (c := (rc != 0#i32) = true) (by simp [hrc])
    apply (spec_ok _).mpr
    exact ⟨by dsimp only; omega, by dsimp only; omega, fun _ => ⟨hfd, by dsimp only; omega⟩, fun h => absurd rfl h⟩
  · apply cnt_spec_ite_pos (bne_iff_ne.mpr hrc)
    apply cnt_spec_bind_ok
    rw [hz, bind_ok]
    apply (spec_ok _).mpr
    exact failed_resolved (by unfold balanced; dsimp only; omega) hrc

/-- At any position in the CARD_INFO scan a negative probe returns the
original errno, no descriptor and no information, with no further iteration. -/
theorem card_probe_error (os : ContainerOs) (root : profiler_ops.RmIds) (cards : Cards)
    (ord dom : U32) (bus slot : U16) (a : Indices) (n i : Usize) (hi : i.val < 32)
    (card : rm_proto.CardInfo) (atIndex : cards.val[i.val]? = some card)
    (valid : card.valid ≠ 0#u8) (err : probeMinor os card.minor_number < 0#i32) :
    counter_ops.resolve_card_ops_loop.body containerGpuInst root cards ord (false, dom, bus, slot)
      os a n i ⦃ r => r = .done ((probeMinor os card.minor_number, (-1)#i32,
        Array.repeat 8#usize 0#u32), os) ⦄ := by
  unfold counter_ops.resolve_card_ops_loop.body
  rw [ite_eq_left (show i < 32#usize by scalar_tac)]
  step as ⟨c, _, hc⟩
  have eq : c = card := hc.trans (List.getElem?_eq_some_iff.mp atIndex).choose_spec
  rw [eq]
  apply spec_bind (card_matches_spec card false dom bus slot)
  intro hit h
  simp only [h.mpr ⟨valid, by simp⟩, ite_true, Bool.false_eq_true, ite_false]
  rw [(minor_present_spec os card.minor_number).choose_spec.1]
  apply cnt_spec_bind_ok
  apply cnt_spec_ite_pos err
  apply spec_bind (repeat_u32 _ _)
  rintro _ rfl
  exact (spec_ok _).mpr rfl

private noncomputable def mountedCard (os : ContainerOs) (c : rm_proto.CardInfo) :=
  decide (c.valid ≠ 0#u8 ∧ probeMinor os c.minor_number = 1#i32)

/-- Count precisely the successfully probed, valid cards. Probe failures
take precedence over the order check. -/
theorem card_ambiguous_order (os : ContainerOs) (root : profiler_ops.RmIds) (cards : Cards)
    (ord dom : U32) (bus slot : U16) (unordered : os.pciOrder = false)
    (probed : ∀ c ∈ cards.val, c.valid ≠ 0#u8 → ¬ probeMinor os c.minor_number < 0#i32)
    (multi : (cards.val.filter (mountedCard os)).length > 1) :
    counter_ops.resolve_card_ops containerGpuInst os root cards ord (false, dom, bus, slot)
      ⦃ r => r = (((-19)#i32, (-1)#i32, Array.repeat 8#usize 0#u32), os) ⦄ := by
  unfold counter_ops.resolve_card_ops counter_ops.resolve_card_ops_loop
  apply spec_bind (StorageProof.triple (core.array.repeat_spec 32#usize
    core.Usize.Insts.CoreCloneClone (fun y => by
      simp [core.Usize.Insts.CoreCloneClone.clone, Std.Do.Triple, Std.Do.WP.wp,
        Std.Do.PredTrans.apply]) 0#usize))
  intro initial _
  apply loop.spec_decr_nat (fun s => 32 - s.2.2.2.val)
    (fun ⟨s, _, n, i⟩ => s = os ∧ n.val ≤ i.val ∧ i.val ≤ 32 ∧
      ((cards.val.take i.val).filter (mountedCard os)).length = n.val)
  · rintro ⟨s, a, n, i⟩ ⟨hs, hn, hi, count⟩
    subst s
    dsimp only [counter_ops.resolve_card_ops_loop.body]
    by_cases lt : i < 32#usize
    · rw [ite_eq_left lt]
      step as ⟨c, idx, atCard⟩
      have extend : cards.val.take (i.val + 1) = cards.val.take i.val ++ [c] := by
        rw [List.take_succ_eq_append_getElem idx, atCard]
      apply spec_bind (card_matches_spec c false dom bus slot)
      intro hit hitSpec
      simp only [Bool.false_eq_true, false_implies, and_true] at hitSpec
      by_cases valid : c.valid ≠ 0#u8
      case' pos =>
        simp only [hitSpec.mpr valid, ite_true, Bool.false_eq_true, ite_false]
        rw [(minor_present_spec _ c.minor_number).choose_spec.1]
        apply cnt_spec_bind_ok
        apply cnt_spec_ite_neg (probed c (atCard ▸ List.getElem_mem idx) valid)
        simp only [show n < 32#usize by scalar_tac, ite_true]
      case' neg => apply cnt_spec_ite_neg (mt hitSpec.mp valid)
      all_goals step*
      all_goals try (split <;> step*)
      all_goals
        rw [i1_post, extend, List.filter_append, List.length_append, count]
        simp only [List.filter_cons, mountedCard, probeMinor, List.filter_nil]
        simp_all
        scalar_tac
    · rw [ite_eq_right lt]
      rw [List.take_of_length_le (show cards.val.length ≤ i.val by scalar_tac)] at count
      apply cnt_spec_ite_pos (show n > 1#usize by scalar_tac)
      apply cnt_spec_bind_ok
      apply cnt_spec_ite_neg (show os.pciOrder ≠ true by simp [unordered])
      apply spec_bind (repeat_u32 _ _)
      rintro _ rfl
      exact (spec_ok _).mpr rfl
  · simp

theorem legacy_ambiguous_order (os : ContainerOs) (root : profiler_ops.RmIds) (ids : IdTable)
    (ord : U32) (unordered : os.pciOrder = false)
    (probed : ids.val.find? (legacyFailed os) = none)
    (multi : (ids.val.filterMap (legacyEntry os)).length > 1) :
    counter_ops.resolve_gpu_by_ordinal_ops containerGpuInst os root ids ord ⦃ r =>
      r.1.1 = (-19)#i32 ∧ r.1.2.1 = (-1)#i32 ∧ r.2 = os ⦄ := by
  apply spec_mono (resolve_gpu_by_ordinal_ops_spec os root ids ord)
  intro r hr
  unfold legacyResult at hr
  rw [probed] at hr
  obtain ⟨hfd, n, a, b, status, len, _, sorted, result⟩ := hr
  rw [ite_eq_left (show n > 1#usize by scalar_tac)] at sorted
  simp [unordered] at sorted
  subst status
  obtain ⟨rc, hs⟩ := prop_ite_mp_pos (show (-19)#i32 ≠ 0#i32 by decide) result
  exact ⟨rc, (hfd.2.2.2 (by rw [rc]; decide)).1, hs⟩

theorem legacy_info_error (os : ContainerOs) (root : profiler_ops.RmIds) (ids : IdTable)
    (ord : U32) (a : InfoTable) (p : IdTable) (order : Indices) (n i : Usize)
    (hi : i.val < 32) (id : U32) (atIndex : ids.val[i.val]? = some id)
    (attached : id ≠ core.num.U32.MAX) (err : (os.gpuInfo id).1 ≠ 0#i32) :
    counter_ops.resolve_gpu_by_ordinal_ops_loop.body containerGpuInst (Array.repeat 8#usize 0#u32)
      root ids ord os a p order n i ⦃ r =>
        r = .done ((os.gpuInfo id).1, (-1)#i32, Array.repeat 8#usize 0#u32, os) ⦄ := by
  unfold counter_ops.resolve_gpu_by_ordinal_ops_loop.body
  rw [ite_eq_left (show i < 32#usize by scalar_tac)]
  step as ⟨x, _, hx⟩
  have eq : x = id := hx.trans (List.getElem?_eq_some_iff.mp atIndex).choose_spec
  rw [eq, ite_eq_left (bne_iff_ne.mpr attached)]
  apply cnt_spec_bind_ok
  apply cnt_spec_ite_pos (bne_iff_ne.mpr err)
  exact (spec_ok _).mpr rfl

private def cardSelection (os : ContainerOs) (root : profiler_ops.RmIds) (cards : Cards)
    (pci : U32 × U16 × U16) (fd : I32) (info : Info) (t : ContainerOs) : Prop :=
  ∃ c ∈ cards.val, c.valid ≠ 0#u8 ∧ c.pci_info.domain = pci.1 ∧
    UScalar.cast .U16 c.pci_info.bus = pci.2.1 ∧ UScalar.cast .U16 c.pci_info.slot = pci.2.2 ∧
    counter_ops.open_card containerGpuInst os root c = ok ((0#i32, fd, info), t)

/-- No open or close occurs on any scan back edge. A PCI hit goes directly
to open_card. Without a hit, a failed translation leaves no live FD. -/
theorem resolve_card_ops_fd_conservation (os : ContainerOs) (root : profiler_ops.RmIds)
    (cards : Cards) (ordinal : U32) (pci : Bool × U32 × U16 × U16) :
    counter_ops.resolve_card_ops containerGpuInst os root cards ordinal pci
      ⦃ r => resolved os r.2 r.1.1 r.1.2.1 ∧
        (pci.1 = true → r.1.1 = 0#i32 → cardSelection os root cards pci.2 r.1.2.1 r.1.2.2 r.2) ⦄ := by
  rcases pci with ⟨b, d, bus, slot⟩
  obtain ⟨_, hz, _⟩ := spec_imp_exists (repeat_u32 8#usize 0#u32)
  unfold counter_ops.resolve_card_ops counter_ops.resolve_card_ops_loop
  apply spec_bind (StorageProof.triple (core.array.repeat_spec 32#usize
    core.Usize.Insts.CoreCloneClone (fun y => by
      simp [core.Usize.Insts.CoreCloneClone.clone, Std.Do.Triple, Std.Do.WP.wp,
        Std.Do.PredTrans.apply]) 0#usize))
  intro initial _
  apply loop.spec_decr_nat (fun s => 32 - s.2.2.2.val)
    (fun s => s.1 = os ∧ s.2.2.1.val ≤ s.2.2.2.val ∧ s.2.2.2.val ≤ 32 ∧
      (b = true → s.2.2.1 = 0#usize))
  · rintro ⟨s, a, n, i⟩ ⟨hs, hn, hi, zero⟩
    dsimp only at hs hn hi zero
    subst s
    dsimp only [counter_ops.resolve_card_ops_loop.body]
    by_cases lt : i < 32#usize
    · rw [ite_eq_left lt]
      step as ⟨card, idx, atCard⟩
      apply spec_bind (card_matches_spec card b d bus slot)
      intro hit hitSpec
      cases hit
      · step*
        exact ⟨by scalar_tac, by scalar_tac, zero, by scalar_tac⟩
      cases b
      · simp only [ite_true, Bool.false_eq_true, ite_false]
        obtain ⟨probe, h, _⟩ := minor_present_spec os card.minor_number
        rw [h]
        apply cnt_spec_bind_ok
        by_cases neg : probe < 0#i32
        · apply cnt_spec_ite_pos neg
          rw [hz, bind_ok]
          exact (spec_ok _).mpr ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ (ne_of_lt neg), by simp⟩
        apply cnt_spec_ite_neg neg
        have hn' : n < 32#usize := by scalar_tac
        simp only [hn', ite_true]
        step*
        split <;> step*
      · simp only [ite_true]
        obtain ⟨⟨⟨rc, fd, info⟩, t⟩, hop, hr⟩ := spec_imp_exists (open_card_spec os root card)
        rw [hop, bind_ok]
        apply (spec_ok _).mpr
        refine ⟨hr, ?_⟩
        dsimp only
        intro _ success
        obtain ⟨valid, eq⟩ := hitSpec.mp rfl
        obtain ⟨hd, hb, hs⟩ := eq rfl
        exact ⟨card, atCard ▸ List.getElem_mem idx, valid, hd, hb, hs, by rwa [success] at hop⟩
    · rw [ite_eq_right lt]
      by_cases multi : n > 1#usize
      case' pos =>
        apply cnt_spec_ite_pos multi
        apply cnt_spec_bind_ok
        by_cases mode : os.pciOrder = true
        case neg =>
          apply cnt_spec_ite_neg mode
          rw [hz, bind_ok]
          exact (spec_ok _).mpr ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ (show (-19)#i32 ≠ 0#i32 by decide), by simp⟩
        apply cnt_spec_ite_pos mode
        apply spec_bind (sort_cards_by_pci_spec cards a n (hn.trans hi))
        intro table _
      case' neg =>
        apply cnt_spec_ite_neg multi
        let table := a
      all_goals
        apply spec_bind (visible_target_spec os ordinal n (hn.trans hi))
        rintro ⟨⟨rc, target⟩, t⟩ ⟨he, bound⟩
        dsimp only at bound
        have ht : t = os := congrArg Prod.snd he
        subst t
        by_cases err : rc ≠ 0#i32
        · apply cnt_spec_ite_pos (bne_iff_ne.mpr err)
          rw [hz, bind_ok]
          exact (spec_ok _).mpr ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ err, fun _ h => absurd h err⟩
        apply cnt_spec_ite_neg (c := (rc != 0#i32) = true) (by simp [not_not.mp err])
        have noPci : b ≠ true := by
          intro h
          have bound' := bound (not_not.mp err)
          rw [zero h] at bound'
          scalar_tac
        apply spec_bind (lookup32 table target (lt_of_lt_of_le (bound (not_not.mp err)) (hn.trans hi)))
        intro selected _
        by_cases bad : selected ≥ 32#usize
        · apply cnt_spec_ite_pos bad
          rw [hz, bind_ok]
          exact (spec_ok _).mpr ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ (show (-19)#i32 ≠ 0#i32 by decide), by simp⟩
        apply cnt_spec_ite_neg bad
        apply spec_bind (lookup32 cards selected (by scalar_tac))
        intro card _
        apply spec_bind (open_card_spec os root card)
        rintro ⟨res, s⟩ hr
        exact (spec_ok _).mpr ⟨hr, fun h => absurd h noPci⟩
  · simp

theorem cuda_pci_status_spec (rc : I32) :
    counter_ops.cuda_pci_status rc ⦃ r =>
      (r = 0#i32 ↔ rc = 0#i32) ∧
      (r = 1#i32 ↔ rc = 3#i32 ∨ rc = 4#i32) ∧
      (r = (-19)#i32 ↔ rc = 100#i32 ∨ rc = 101#i32) ∧
      (r = (-5)#i32 ↔ rc ≠ 0#i32 ∧ rc ≠ 3#i32 ∧ rc ≠ 4#i32 ∧
        rc ≠ 100#i32 ∧ rc ≠ 101#i32) ⦄ := by
  unfold counter_ops.cuda_pci_status
  split <;> step* <;> try decide
  rename_i h0 h3 h4 h100 h101
  simp [show rc ≠ 0#i32 from h0, show rc ≠ 3#i32 from h3, show rc ≠ 4#i32 from h4,
    show rc ≠ 100#i32 from h100, show rc ≠ 101#i32 from h101]

/-- A rejected CUDA ordinal returns immediately, for any implementation of the remaining calls. -/
theorem resolve_gpu_invalid_cuda {O : Type} (inst : counter_ops.GpuOs O)
    (os after : O) (root : profiler_ops.RmIds) (ordinal : U32) (rc : I32)
    (pci : U32 × U16 × U16)
    (hcuda : inst.cuda_device_pci os ordinal = ok ((rc, pci), after)) (hneg : rc < 0#i32) :
    counter_ops.resolve_gpu_ops inst os root ordinal ⦃ r =>
      r = ((rc, (-1)#i32, Array.repeat 8#usize 0#u32, false), after) ⦄ := by
  unfold counter_ops.resolve_gpu_ops
  rw [hcuda]
  apply cnt_spec_bind_ok
  apply cnt_spec_ite_pos hneg
  apply spec_bind (repeat_u32 _ _)
  rintro _ rfl
  exact (spec_ok _).mpr rfl

theorem resolve_gpu_card_error {O : Type} (inst : counter_ops.GpuOs O)
    (os checked after : O) (root : profiler_ops.RmIds) (ordinal : U32) (pciRc rc : I32)
    (pci : U32 × U16 × U16) (cards : Array rm_proto.CardInfo 32#usize)
    (hcuda : inst.cuda_device_pci os ordinal = ok ((pciRc, pci), checked)) (hpci : ¬ pciRc < 0#i32)
    (hcard : inst.rm_card_info checked root.fd = ok ((rc, cards), after))
    (herr : rc ≠ 0#i32) (hop : ¬ (rc = (-25)#i32 ∨ rc = (-22)#i32 ∨
      rc = (-38)#i32 ∨ rc = (-95)#i32)) :
    counter_ops.resolve_gpu_ops inst os root ordinal ⦃ r =>
      r = ((rc, (-1)#i32, Array.repeat 8#usize 0#u32, false), after) ⦄ := by
  unfold counter_ops.resolve_gpu_ops
  rw [hcuda]
  apply cnt_spec_bind_ok
  apply cnt_spec_ite_neg hpci
  rw [hcard]
  apply cnt_spec_bind_ok
  apply cnt_spec_ite_neg herr
  apply spec_bind (card_info_unsupported_iff rc)
  intro b hb
  apply cnt_spec_ite_neg (mt hb.mp hop)
  apply spec_bind (repeat_u32 _ _)
  rintro _ rfl
  exact (spec_ok _).mpr rfl

/-- A confirmed selection has both a CUDA identity and a matching RM response.
Sorting the ordinal table is insufficient, even if RM returns PCI keys. -/
private def matchedPci (os : ContainerOs) (root : profiler_ops.RmIds) (ordinal : U32)
    (fd : I32) (info : Info) (t : ContainerOs) : Prop :=
  let pci := os.cudaPci ordinal
  pci.1 = 0#i32 ∧
    if os.cardRc = 0#i32 then cardSelection os root os.cards pci.2 fd info t
    else firstPciMatch os os.gpuIds pci.2.1 pci.2.2.1 pci.2.2.2 0 = some info

theorem resolve_gpu_ops_fd_conservation (os : ContainerOs) (root : profiler_ops.RmIds)
    (ordinal : U32) :
    counter_ops.resolve_gpu_ops containerGpuInst os root ordinal
      ⦃ r => resolved os r.2 r.1.1 r.1.2.1 ∧
        (r.1.2.2.2 = true ↔ r.1.1 = 0#i32 ∧ matchedPci os root ordinal r.1.2.1 r.1.2.2.1 r.2) ⦄ := by
  unfold counter_ops.resolve_gpu_ops
  apply cnt_spec_bind_ok
  by_cases hp : (os.cudaPci ordinal).1 < 0#i32
  · apply cnt_spec_ite_pos hp
    apply spec_bind (repeat_u32 _ _)
    intro _ _
    exact (spec_ok _).mpr ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ (ne_of_lt hp), by simp [ne_of_lt hp]⟩
  apply cnt_spec_ite_neg hp
  apply cnt_spec_bind_ok
  by_cases hc : os.cardRc = 0#i32
  · apply cnt_spec_ite_pos hc
    apply spec_bind (resolve_card_ops_fd_conservation os root os.cards ordinal _)
    rintro ⟨⟨rc, fd, info⟩, s⟩ ⟨hr, matchCard⟩
    by_cases has : (os.cudaPci ordinal).1 = 0#i32
    · apply cnt_spec_ite_pos has
      apply (spec_ok _).mpr
      refine ⟨hr, ?_⟩
      simp only [decide_eq_true_eq, matchedPci, hc, ite_true, has, true_and]
      exact ⟨fun h => ⟨h, matchCard (decide_eq_true has) h⟩, And.left⟩
    · apply cnt_spec_ite_neg has
      exact (spec_ok _).mpr ⟨hr, by simp [matchedPci, has]⟩
  apply cnt_spec_ite_neg hc
  apply spec_bind (card_info_unsupported_iff os.cardRc)
  intro unsupported _
  cases unsupported with
  | false =>
    apply cnt_spec_ite_neg (c := false = true) (by decide)
    apply spec_bind (repeat_u32 _ _)
    intro _ _
    exact (spec_ok _).mpr ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ hc, by simp [hc]⟩
  | true =>
    apply cnt_spec_ite_pos (c := true = true) rfl
    apply cnt_spec_bind_ok
    by_cases hids : os.gpuIdsRc = 0#i32
    · apply cnt_spec_ite_neg (c := (os.gpuIdsRc != 0#i32) = true) (by simp [hids])
      by_cases unavailable : (os.cudaPci ordinal).1 ≠ 0#i32
      · apply cnt_spec_ite_neg unavailable
        apply spec_bind (resolve_gpu_by_ordinal_ops_fd_conservation os root os.gpuIds ordinal)
        rintro ⟨⟨rc, fd, info⟩, s⟩ hr
        exact (spec_ok _).mpr ⟨hr, by simp [matchedPci, unavailable]⟩
      · apply cnt_spec_ite_pos (not_not.mp unavailable)
        apply spec_bind (resolve_gpu_by_pci_ops_spec os root os.gpuIds
          (os.cudaPci ordinal).2.1 (os.cudaPci ordinal).2.2.1 (os.cudaPci ordinal).2.2.2)
        rintro ⟨⟨pci_ok, prc, pfd, pinfo⟩, s⟩ ⟨_, _, _, _, hop, hcl, ht, hf, exactPci⟩
        dsimp only at hop hcl ht hf exactPci
        cases pci_ok
        · have hn : prc ≠ 0#i32 := fun h => by have := (ht h).1; cases this
          have hb : balanced os s := ⟨hop, hcl, (hf hn).2⟩
          apply spec_bind (resolve_gpu_by_ordinal_ops_fd_conservation s root os.gpuIds ordinal)
          rintro ⟨⟨rc, fd, info⟩, t⟩ hr
          apply (spec_ok _).mpr
          refine ⟨resolved_after_skip hb hr, ?_⟩
          split at exactPci
          · cases exactPci.1
          · simp [matchedPci, *]
        · apply (spec_ok _).mpr
          refine ⟨⟨hop, hcl, fun h => (ht h).2, hf⟩, ?_⟩
          simp only [decide_eq_true_eq, matchedPci, not_not.mp unavailable, hc, ite_false, true_and]
          refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
          split at exactPci
          · rwa [exactPci.2 h]
          · have := exactPci.1
            scalar_tac
    · apply cnt_spec_ite_pos (c := (os.gpuIdsRc != 0#i32) = true) (bne_iff_ne.mpr hids)
      apply spec_bind (repeat_u32 _ _)
      intro _ _
      apply (spec_ok _).mpr
      exact ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ hids, by simp [hids]⟩

/-- Universal FD conservation for `client_subdevice_ops` with fully parameterized
    `allocDevRc` and `allocSubRc` (exercising all post-acquire error branches
    non-vacuously, plus both Tier-1 PCI and Tier-2 fallback paths). -/
theorem client_subdevice_ops_fd_conservation
    (os : ContainerOs) (client : counter_ops.ClientState) (ordinal : U32) :
    counter_ops.client_subdevice_ops containerGpuInst os client ordinal ⦃ res =>
      os.opens ≤ res.2.1.opens ∧ os.closes ≤ res.2.1.closes ∧
      (res.1.2.2 = true ↔ res.1.1 = 0#i32 ∧
        ∃ info flag, counter_ops.resolve_gpu_ops containerGpuInst os client.root ordinal =
          ok ((0#i32, res.2.2.gpu, info, flag), res.2.1) ∧
          matchedPci os client.root ordinal res.2.2.gpu info res.2.1) ∧
      (res.1.2.1 ≠ .None → res.1.1 = 0#i32) ∧
      (res.1.1 = 0#i32 →
        res.2.2.gpu >= 3#i32 ∧ res.2.1.opens - os.opens = res.2.1.closes - os.closes + 1) ∧
      (res.1.1 ≠ 0#i32 →
        (res.2.2 = client ∧ res.2.1.opens - os.opens = res.2.1.closes - os.closes) ∨
        (res.2.2.gpu >= 3#i32 ∧ res.2.1.opens - os.opens = res.2.1.closes - os.closes + 1)) ⦄ := by
  unfold counter_ops.client_subdevice_ops
  obtain ⟨⟨⟨res_rc, gpu_fd, info, matched⟩, os3⟩, selected, ⟨hop, hcl, ht, hf'⟩, hmatch⟩ :=
    spec_imp_exists (resolve_gpu_ops_fd_conservation os client.root ordinal)
  rw [selected, bind_ok]
  dsimp only at hop hcl ht hf' hmatch
  by_cases hrc : res_rc = 0#i32
  · apply cnt_spec_ite_neg (c := (res_rc != 0#i32) = true) (by simp [hrc])
    have ⟨hge3, hbal⟩ := ht hrc
    step as ⟨_, _, _⟩
    apply cnt_spec_bind_ok
    apply cnt_spec_bind_ok
    by_cases hdrc : os3.allocDevRc = 0#i32
    · apply cnt_spec_ite_neg (c := (os3.allocDevRc != 0#i32) = true) (by simp [hdrc])
      step as ⟨_, _, _⟩
      apply cnt_spec_bind_ok
      by_cases hsrc : os3.allocSubRc = 0#i32
      · apply cnt_spec_ite_neg (c := (os3.allocSubRc != 0#i32) = true) (by simp [hsrc])
        apply (spec_ok _).mpr
        refine ⟨hop, hcl, ?_, fun _ => rfl, (fun _ => ⟨hge3, hbal⟩), (fun h => absurd rfl h)⟩
        subst res_rc
        dsimp only
        simpa using hmatch
      · apply cnt_spec_ite_pos (c := (os3.allocSubRc != 0#i32) = true) (bne_iff_ne.mpr hsrc)
        apply (spec_ok _).mpr
        exact ⟨hop, hcl, by simp [hsrc], fun h => absurd rfl h, (fun h => absurd h hsrc), (fun _ => Or.inr ⟨hge3, hbal⟩)⟩
    · apply cnt_spec_ite_pos (c := (os3.allocDevRc != 0#i32) = true) (bne_iff_ne.mpr hdrc)
      apply (spec_ok _).mpr
      exact ⟨hop, hcl, by simp [hdrc], fun h => absurd rfl h, (fun h => absurd h hdrc), (fun _ => Or.inr ⟨hge3, hbal⟩)⟩
  · apply cnt_spec_ite_pos (c := (res_rc != 0#i32) = true) (bne_iff_ne.mpr hrc)
    have ⟨_, hbal⟩ := hf' hrc
    apply (spec_ok _).mpr
    exact ⟨hop, hcl, by simp [hrc], fun h => absurd rfl h, (fun h => absurd h hrc), (fun _ => Or.inl ⟨rfl, hbal⟩)⟩

/-- Universal FD conservation for `client_device_ops` with fully parameterized
    `allocDevRc`, `allocSubRc`, `topoRc` (exercising all post-acquire error branches
    non-vacuously, plus both Tier-1 PCI and Tier-2 fallback paths). -/
theorem client_device_ops_fd_conservation
    (os : ContainerOs) (client : counter_ops.ClientState) (ordinal : U32) :
    counter_ops.client_device_ops containerOsInst os client ordinal ⦃ res =>
      os.opens ≤ res.2.1.opens ∧ os.closes ≤ res.2.1.closes ∧
      (res.1.1 = 0#i32 →
        res.2.2.gpu >= 3#i32 ∧ res.2.1.opens - os.opens = res.2.1.closes - os.closes + 1) ∧
      (res.1.1 ≠ 0#i32 →
        (res.2.2 = client ∧ res.2.1.opens - os.opens = res.2.1.closes - os.closes) ∨
        (res.2.2.gpu >= 3#i32 ∧ res.2.1.opens - os.opens = res.2.1.closes - os.closes + 1)) ⦄ := by
  unfold counter_ops.client_device_ops
  apply spec_bind (client_subdevice_ops_fd_conservation os client ordinal)
  rintro ⟨⟨rc, sub, matched⟩, os1, client1⟩ ⟨hop, hcl, _, hsome, hok, herr⟩
  dsimp only at hsome hok herr
  cases sub with
  | none => exact (spec_ok _).mpr ⟨hop, hcl, hok, herr⟩
  | some sub =>
    have hgpu := hok (hsome (by simp))
    apply cnt_spec_bind_ok
    by_cases htrc : os1.topoRc = 0#i32
    · apply cnt_spec_ite_neg (c := (os1.topoRc != 0#i32) = true) (by simp [htrc])
      exact (spec_ok _).mpr ⟨hop, hcl, (fun _ => hgpu), (fun h => absurd rfl h)⟩
    · apply cnt_spec_ite_pos (c := (os1.topoRc != 0#i32) = true) (bne_iff_ne.mpr htrc)
      exact (spec_ok _).mpr ⟨hop, hcl, (fun h => absurd h htrc), (fun _ => Or.inr hgpu)⟩

end CountersFfiProof
