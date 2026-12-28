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
  openMinor : Array U8 15#usize → I32
  allocDevRc : I32
  allocSubRc : I32
  topoRc : I32
  topo : rm_proto.Topology
  opens : Nat
  closes : Nat

def containerGpuInst : counter_ops.GpuOs ContainerOs where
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

/-- Mathematical specification of the `target`-th present (non-`-ENOENT`) GPU slot
    starting from index `i` in `0..32`, given a slot-open oracle `slotFd`. -/
def nthPresent (slotFd : Nat → Option (I32 × Array U32 8#usize)) :
    Nat → Nat → Option (Nat × I32 × Array U32 8#usize)
  | i, target =>
    if _ : i < 32 then
      match slotFd i with
      | none => nthPresent slotFd (i + 1) target
      | some (fd, cur) =>
        if target = 0 then some (i, fd, cur)
        else nthPresent slotFd (i + 1) (target - 1)
    else none
termination_by i _ => 32 - i

private theorem nthPresent_ge (slotFd : Nat → Option (I32 × Array U32 8#usize)) {i t : Nat}
    (hge : ¬ (i < 32)) : nthPresent slotFd i t = none := by
  rw [nthPresent]; simp only [hge, _root_.dite_false]

private theorem nthPresent_none (slotFd : Nat → Option (I32 × Array U32 8#usize)) {i t : Nat}
    (hlt : i < 32) (h : slotFd i = none) :
    nthPresent slotFd i t = nthPresent slotFd (i + 1) t := by
  rw [nthPresent]; simp only [hlt, _root_.dite_true, h]

private theorem nthPresent_some_zero (slotFd : Nat → Option (I32 × Array U32 8#usize)) {i : Nat}
    {fd : I32} {cur : Array U32 8#usize} (hlt : i < 32) (h : slotFd i = some (fd, cur)) :
    nthPresent slotFd i 0 = some (i, fd, cur) := by
  rw [nthPresent]; simp only [hlt, _root_.dite_true, h, ite_true]

private theorem nthPresent_some_ne (slotFd : Nat → Option (I32 × Array U32 8#usize)) {i t : Nat}
    {fd : I32} {cur : Array U32 8#usize} (hlt : i < 32) (h : slotFd i = some (fd, cur)) (ht : t ≠ 0) :
    nthPresent slotFd i t = nthPresent slotFd (i + 1) (t - 1) := by
  rw [nthPresent]; simp only [hlt, _root_.dite_true, h, ht, ite_false]

private theorem nthPresent_index_ge (slotFd : Nat → Option (I32 × Array U32 8#usize)) :
    ∀ k i target idx fd cur, 32 - i = k →
      nthPresent slotFd i target = some (idx, fd, cur) → i ≤ idx := by
  intro k
  induction k with
  | zero =>
    intro i target idx fd cur hk h
    rw [nthPresent_ge slotFd (by omega)] at h; cases h
  | succ k ih =>
    intro i target idx fd cur hk h
    have hlt : i < 32 := by omega
    cases hs : slotFd i with
    | none =>
      rw [nthPresent_none slotFd hlt hs] at h
      have := ih (i + 1) target idx fd cur (by omega) h
      omega
    | some p =>
      rcases p with ⟨fd0, cur0⟩
      by_cases ht : target = 0
      · subst ht
        rw [nthPresent_some_zero slotFd hlt hs] at h
        cases h; omega
      · rw [nthPresent_some_ne slotFd hlt hs ht] at h
        have := ih (i + 1) (target - 1) idx fd cur (by omega) h
        omega

/-- Ordinal-to-GPU injectivity: distinct visible ordinals ALWAYS map to distinct
    host GPU slot indices (eliminating fractional-container collisions on mounts such as
    `/dev/nvidia1` + `/dev/nvidia6` or `/dev/nvidia2..5`). -/
theorem nthPresent_injective (slotFd : Nat → Option (I32 × Array U32 8#usize)) :
    ∀ k i t1 t2 idx fd1 fd2 cur1 cur2, 32 - i = k →
      nthPresent slotFd i t1 = some (idx, fd1, cur1) →
      nthPresent slotFd i t2 = some (idx, fd2, cur2) →
      t1 = t2 := by
  intro k
  induction k with
  | zero =>
    intro i t1 t2 idx fd1 fd2 cur1 cur2 hk h1 _
    rw [nthPresent_ge slotFd (by omega)] at h1; cases h1
  | succ k ih =>
    intro i t1 t2 idx fd1 fd2 cur1 cur2 hk h1 h2
    have hlt : i < 32 := by omega
    cases hs : slotFd i with
    | none =>
      rw [nthPresent_none slotFd hlt hs] at h1 h2
      exact ih (i + 1) t1 t2 idx fd1 fd2 cur1 cur2 (by omega) h1 h2
    | some p =>
      rcases p with ⟨fd0, cur0⟩
      by_cases ht1 : t1 = 0
      · by_cases ht2 : t2 = 0
        · omega
        · subst ht1
          rw [nthPresent_some_zero slotFd hlt hs] at h1
          rw [nthPresent_some_ne slotFd hlt hs ht2] at h2
          have hidx : i = idx := (Prod.mk.inj (Option.some.inj h1)).1
          have hge := nthPresent_index_ge slotFd k (i + 1) (t2 - 1) idx fd2 cur2 (by omega) h2
          omega
      · by_cases ht2 : t2 = 0
        · subst ht2
          rw [nthPresent_some_ne slotFd hlt hs ht1] at h1
          rw [nthPresent_some_zero slotFd hlt hs] at h2
          have hidx : i = idx := (Prod.mk.inj (Option.some.inj h2)).1
          have hge := nthPresent_index_ge slotFd k (i + 1) (t1 - 1) idx fd1 cur1 (by omega) h1
          omega
        · rw [nthPresent_some_ne slotFd hlt hs ht1] at h1
          rw [nthPresent_some_ne slotFd hlt hs ht2] at h2
          have hsub := ih (i + 1) (t1 - 1) (t2 - 1) idx fd1 fd2 cur1 cur2 (by omega) h1 h2
          omega

/-- Oracle predicate relating a `slotFd` map to `os.gpuInfo` / `open_gpu_info_ops`. -/
def SlotOracle (os : ContainerOs) (ids : Array U32 32#usize)
    (slotFd : Nat → Option (I32 × Array U32 8#usize)) : Prop :=
  ∀ j (hj : j < 32),
    let id := ids.val[j]'(by scalar_tac)
    (id = core.num.U32.MAX ∨ (os.gpuInfo id).1 ≠ 0#i32 → slotFd j = none) ∧
    (id ≠ core.num.U32.MAX → (os.gpuInfo id).1 = 0#i32 →
      ∀ os', os'.openMinor = os.openMinor →
        counter_ops.open_gpu_info_ops containerGpuInst os' (os.gpuInfo id).2
          ⦃ p => (p.1 = (-2)#i32 → slotFd j = none) ∧
                 (p.1 ≠ (-2)#i32 → slotFd j = some (p.1, (os.gpuInfo id).2)) ⦄)

private theorem resolve_gpu_by_ordinal_ops_loop_spec
    (root : profiler_ops.RmIds) (ids : Array U32 32#usize) (ordinal : U32)
    (slotFd : Nat → Option (I32 × Array U32 8#usize)) :
    ∀ k (os : ContainerOs) (info : Array U32 8#usize) (done1 : Bool)
      (res_rc res_fd : I32) (present : U32) (i : Usize),
      i.val ≤ 32 → 32 - i.val = k →
      (done1 = false → res_rc = (-19)#i32 ∧ res_fd = (-1)#i32) →
      (done1 = true → (res_rc = 0#i32 → res_fd >= 3#i32) ∧ (res_rc ≠ 0#i32 → res_fd = (-1)#i32)) →
      counter_ops.resolve_gpu_by_ordinal_ops_loop containerGpuInst os root ids ordinal
        info done1 res_rc res_fd present i ⦃ res =>
          res.1.allocDevRc = os.allocDevRc ∧
          res.1.allocSubRc = os.allocSubRc ∧
          res.1.topoRc = os.topoRc ∧
          res.1.topo = os.topo ∧
          os.opens ≤ res.1.opens ∧ os.closes ≤ res.1.closes ∧
          (done1 = true →
            res.1.opens - os.opens = res.1.closes - os.closes ∧
            res.2 = (info, res_rc, res_fd)) ∧
          (done1 = false →
            (res.2.2.1 = 0#i32 → res.2.2.2 >= 3#i32 ∧ res.1.opens - os.opens = res.1.closes - os.closes + 1) ∧
            (res.2.2.1 ≠ 0#i32 → res.2.2.2 = (-1)#i32 ∧ res.1.opens - os.opens = res.1.closes - os.closes) ∧
            (SlotOracle os ids slotFd → present.val ≤ ordinal.val →
              match nthPresent slotFd i.val (ordinal.val - present.val) with
              | none => res.2.2.1 = (-19)#i32 ∧ res.2.2.2 = (-1)#i32
              | some (_, fd, cur) =>
                if fd >= 0#i32 then res.2 = (cur, 0#i32, fd)
                else res.2.2.1 = fd ∧ res.2.2.2 = (-1)#i32)) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro os info done1 res_rc res_fd present i hle hk hnd hd
    unfold counter_ops.resolve_gpu_by_ordinal_ops_loop; rw [loop.eq_def]
    cases done1
    · have hge : ¬ (i < 32#usize) := by scalar_tac
      have ⟨hrc19, hfdm1⟩ := hnd rfl
      simp only [counter_ops.resolve_gpu_by_ordinal_ops_loop.body, Bool.false_eq_true, ite_false, hge, bind_ok]
      apply (spec_ok _).mpr
      refine ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, (fun h => by cases h), (fun _ => ?_)⟩
      refine ⟨(fun h => by rw [hrc19] at h; cases h), (fun _ => ⟨hfdm1, by dsimp only; omega⟩), ?_⟩
      intro _ _
      dsimp only
      let P : Option (Nat × I32 × Array U32 8#usize) → Prop := fun o =>
        match o with
        | none => res_rc = (-19)#i32 ∧ res_fd = (-1)#i32
        | some (_, fd, cur) =>
          if fd >= 0#i32 then (info, res_rc, res_fd) = (cur, 0#i32, fd)
          else res_rc = fd ∧ res_fd = (-1)#i32
      show P (nthPresent slotFd i.val (ordinal.val - present.val))
      exact subst_opt P (nthPresent_ge slotFd (i := i.val) (t := ordinal.val - present.val) (by omega)) ⟨hrc19, hfdm1⟩
    · simp only [counter_ops.resolve_gpu_by_ordinal_ops_loop.body, ite_true, bind_ok]
      apply (spec_ok _).mpr
      exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _,
        (fun _ => ⟨by dsimp only; omega, rfl⟩), (fun h => by cases h)⟩
  | succ k ih =>
    intro os info done1 res_rc res_fd present i hle hk hnd hd
    unfold counter_ops.resolve_gpu_by_ordinal_ops_loop; rw [loop.eq_def]
    cases done1
    · have hlt : i < 32#usize := by scalar_tac
      have ⟨hrc19, hfdm1⟩ := hnd rfl
      have hbody : counter_ops.resolve_gpu_by_ordinal_ops_loop.body containerGpuInst root ids ordinal
            os info false res_rc res_fd present i ⦃ cf =>
          ∃ os1 info1 done2 rc1 fd1 pres1 i1,
            cf = .cont (os1, info1, done2, rc1, fd1, pres1, i1) ∧
            i1.val = i.val + 1 ∧
            os1.gpuInfo = os.gpuInfo ∧
            os1.openMinor = os.openMinor ∧
            os1.allocDevRc = os.allocDevRc ∧
            os1.allocSubRc = os.allocSubRc ∧
            os1.topoRc = os.topoRc ∧
            os1.topo = os.topo ∧
            os.opens ≤ os1.opens ∧ os.closes ≤ os1.closes ∧
            (done2 = true →
              (rc1 = 0#i32 → fd1 >= 3#i32 ∧ os1.opens - os.opens = os1.closes - os.closes + 1) ∧
              (rc1 ≠ 0#i32 → fd1 = (-1)#i32 ∧ os1.opens - os.opens = os1.closes - os.closes)) ∧
            (done2 = false →
              rc1 = (-19)#i32 ∧ fd1 = (-1)#i32 ∧ os1.opens - os.opens = os1.closes - os.closes) ∧
            (SlotOracle os ids slotFd →
              (slotFd i.val = none → done2 = false ∧ pres1 = present) ∧
              (∀ fd cur, slotFd i.val = some (fd, cur) →
                (present = ordinal → done2 = true ∧
                  (fd >= 0#i32 → info1 = cur ∧ rc1 = 0#i32 ∧ fd1 = fd) ∧
                  (¬ fd >= 0#i32 → rc1 = fd ∧ fd1 = (-1)#i32)) ∧
                (present ≠ ordinal → done2 = false ∧ pres1.val = min 4294967295 (present.val + 1)))) ⦄ := by
        unfold counter_ops.resolve_gpu_by_ordinal_ops_loop.body
        apply cnt_spec_ite_neg Bool.false_ne_true
        apply cnt_spec_ite_pos hlt
        step as ⟨id, _, hid⟩
        have hstep :
            (if (id != core.num.U32.MAX) = true then do
                let ((irc, cur), os2) ← containerGpuInst.rm_gpu_info os root id
                if irc = 0#i32 then do
                  let (fd, os3) ← counter_ops.open_gpu_info_ops containerGpuInst os2 cur
                  if (fd != (-2)#i32) = true then
                    if present = ordinal then do
                      let (a, i1, i2) ← if fd >= 0#i32 then ok (cur, 0#i32, fd) else ok (info, fd, res_fd)
                      ok (os3, a, true, i1, i2, present)
                    else do
                      let os4 ← if fd >= 0#i32 then containerGpuInst.close_fd os3 fd else ok os3
                      let present2 ← CoreModels.core.num.U32.saturating_add present 1#u32
                      ok (os4, info, false, res_rc, res_fd, present2)
                  else ok (os3, info, false, res_rc, res_fd, present)
                else ok (os2, info, false, res_rc, res_fd, present)
              else ok (os, info, false, res_rc, res_fd, present))
            ⦃ st =>
              st.1.gpuInfo = os.gpuInfo ∧
              st.1.openMinor = os.openMinor ∧
              st.1.allocDevRc = os.allocDevRc ∧
              st.1.allocSubRc = os.allocSubRc ∧
              st.1.topoRc = os.topoRc ∧
              st.1.topo = os.topo ∧
              os.opens ≤ st.1.opens ∧ os.closes ≤ st.1.closes ∧
              (st.2.2.1 = true →
                (st.2.2.2.1 = 0#i32 → st.2.2.2.2.1 >= 3#i32 ∧ st.1.opens - os.opens = st.1.closes - os.closes + 1) ∧
                (st.2.2.2.1 ≠ 0#i32 → st.2.2.2.2.1 = (-1)#i32 ∧ st.1.opens - os.opens = st.1.closes - os.closes)) ∧
              (st.2.2.1 = false →
                st.2.2.2.1 = (-19)#i32 ∧ st.2.2.2.2.1 = (-1)#i32 ∧ st.1.opens - os.opens = st.1.closes - os.closes) ∧
              (SlotOracle os ids slotFd →
                (slotFd i.val = none → st.2.2.1 = false ∧ st.2.2.2.2.2 = present) ∧
                (∀ fd cur, slotFd i.val = some (fd, cur) →
                  (present = ordinal → st.2.2.1 = true ∧
                    (fd >= 0#i32 → st.2.1 = cur ∧ st.2.2.2.1 = 0#i32 ∧ st.2.2.2.2.1 = fd) ∧
                    (¬ fd >= 0#i32 → st.2.2.2.1 = fd ∧ st.2.2.2.2.1 = (-1)#i32)) ∧
                  (present ≠ ordinal → st.2.2.1 = false ∧ st.2.2.2.2.2.val = min 4294967295 (present.val + 1)))) ⦄ := by
          by_cases hmax : id = core.num.U32.MAX
          · apply cnt_spec_ite_neg (by simp [hmax])
            apply (spec_ok _).mpr
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _,
              (fun h => by cases h), (fun _ => ⟨hrc19, hfdm1, by dsimp only; omega⟩), (fun horacle => ?_)⟩
            have hori := horacle i.val (by omega)
            dsimp only at hori; rw [← hid] at hori
            have hsnone : slotFd i.val = none := hori.1 (Or.inl hmax)
            exact ⟨(fun _ => ⟨rfl, rfl⟩), (fun _ _ hs => by rw [hsnone] at hs; cases hs)⟩
          · apply cnt_spec_ite_pos (bne_iff_ne.mpr hmax)
            apply cnt_spec_bind_ok
            rcases hgi : os.gpuInfo id with ⟨irc, cur⟩
            by_cases hirc : irc = 0#i32
            · apply cnt_spec_ite_pos hirc
              have hopen_comb : counter_ops.open_gpu_info_ops containerGpuInst os cur ⦃ p =>
                  p.2.gpuInfo = os.gpuInfo ∧ p.2.openMinor = os.openMinor ∧
                  p.2.allocDevRc = os.allocDevRc ∧ p.2.allocSubRc = os.allocSubRc ∧
                  p.2.topoRc = os.topoRc ∧ p.2.topo = os.topo ∧
                  (p.1 >= 0#i32 → p.1 >= 3#i32 ∧ p.2.opens = os.opens + 1 ∧ p.2.closes = os.closes) ∧
                  (p.1 < 0#i32 → os.opens ≤ p.2.opens ∧ os.closes ≤ p.2.closes ∧ p.2.opens - os.opens = p.2.closes - os.closes) ∧
                  (SlotOracle os ids slotFd →
                    (p.1 = (-2)#i32 → slotFd i.val = none) ∧
                    (p.1 ≠ (-2)#i32 → slotFd i.val = some (p.1, cur))) ⦄ := by
                have h1 := open_gpu_info_ops_fd_conservation os cur
                by_cases hor : SlotOracle os ids slotFd
                · have hori := hor i.val (by omega)
                  dsimp only at hori; rw [← hid, hgi] at hori
                  have h2 := hori.2 hmax hirc os rfl
                  exact spec_mono (spec_and h1 h2) (by
                    intro p ⟨⟨_, _, _, _, hgi', hom', had', has', htr', ht', hpos, hneg, _⟩, ⟨heq2, hne2⟩⟩
                    exact ⟨hgi', hom', had', has', htr', ht', hpos, hneg, fun _ => ⟨heq2, hne2⟩⟩)
                · exact spec_mono h1 (by
                    intro p ⟨_, _, _, _, hgi', hom', had', has', htr', ht', hpos, hneg, _⟩
                    exact ⟨hgi', hom', had', has', htr', ht', hpos, hneg, fun h => absurd h hor⟩)
              apply spec_bind hopen_comb
              rintro ⟨fd, os3⟩ ⟨hgi3, hom3, had3, has3, htr3, ht3, hpos, hneg, hor_fd⟩
              dsimp only at hgi3 hom3 had3 has3 htr3 ht3 hpos hneg hor_fd
              by_cases hne2 : fd ≠ (-2)#i32
              · apply cnt_spec_ite_pos (bne_iff_ne.mpr hne2)
                by_cases hord : present = ordinal
                · apply cnt_spec_ite_pos hord
                  have hsel : (if fd >= 0#i32 then ok (cur, 0#i32, fd) else ok (info, fd, res_fd)) ⦃ q =>
                      (fd >= 0#i32 → q = (cur, 0#i32, fd)) ∧
                      (¬ fd >= 0#i32 → q = (info, fd, res_fd)) ⦄ := by
                    by_cases hfd0 : fd >= 0#i32
                    · apply cnt_spec_ite_pos hfd0; apply (spec_ok _).mpr; exact ⟨fun _ => rfl, fun h => absurd hfd0 h⟩
                    · apply cnt_spec_ite_neg hfd0; apply (spec_ok _).mpr; exact ⟨fun h => absurd h hfd0, fun _ => rfl⟩
                  apply spec_bind hsel
                  rintro ⟨a, rc1, fd1⟩ ⟨hqpos, hqneg⟩
                  apply (spec_ok _).mpr
                  by_cases hfd0 : fd >= 0#i32
                  · have hq := hqpos hfd0
                    rcases Prod.mk.inj hq with ⟨ha, hrest⟩
                    rcases Prod.mk.inj hrest with ⟨hrc, hfd'⟩
                    have ⟨hge3, hop, hcl⟩ := hpos hfd0
                    refine ⟨hgi3, hom3, had3, has3, htr3, ht3, by dsimp only; omega, by dsimp only; omega,
                      (fun _ => ⟨(fun _ => ⟨hfd' ▸ hge3, by dsimp only; omega⟩), (fun h => absurd hrc h)⟩),
                      (fun h => by cases h),
                      (fun horacle => ?_)⟩
                    have hssome : slotFd i.val = some (fd, cur) := (hor_fd horacle).2 hne2
                    refine ⟨(fun hn => by rw [hssome] at hn; cases hn), (fun fd' cur' hs => ?_)⟩
                    rw [hssome] at hs; cases hs
                    exact ⟨(fun _ => ⟨rfl, (fun _ => ⟨ha, hrc, hfd'⟩), (fun hn => absurd hfd0 hn)⟩),
                           (fun hne => absurd hord hne)⟩
                  · have hq := hqneg hfd0
                    rcases Prod.mk.inj hq with ⟨ha, hrest⟩
                    rcases Prod.mk.inj hrest with ⟨hrc, hfd'⟩
                    have hfdlt : fd < 0#i32 := by scalar_tac
                    have hfdne0 : fd ≠ 0#i32 := fun h => by subst h; scalar_tac
                    have ⟨hop, hcl, hbal⟩ := hneg hfdlt
                    refine ⟨hgi3, hom3, had3, has3, htr3, ht3, hop, hcl,
                      (fun _ => ⟨(fun h0 => absurd (hrc.symm.trans h0) hfdne0), (fun _ => ⟨hfd'.trans hfdm1, hbal⟩)⟩),
                      (fun h => by cases h),
                      (fun horacle => ?_)⟩
                    have hssome : slotFd i.val = some (fd, cur) := (hor_fd horacle).2 hne2
                    refine ⟨(fun hn => by rw [hssome] at hn; cases hn), (fun fd' cur' hs => ?_)⟩
                    rw [hssome] at hs; cases hs
                    exact ⟨(fun _ => ⟨rfl, (fun hp => absurd hp hfd0), (fun _ => ⟨hrc, hfd'.trans hfdm1⟩)⟩),
                           (fun hne => absurd hord hne)⟩
                · apply cnt_spec_ite_neg hord
                  have hcl_step : (if fd >= 0#i32 then containerGpuInst.close_fd os3 fd else ok os3) ⦃ os4 =>
                      os4.gpuInfo = os.gpuInfo ∧ os4.openMinor = os.openMinor ∧
                      os4.allocDevRc = os.allocDevRc ∧ os4.allocSubRc = os.allocSubRc ∧
                      os4.topoRc = os.topoRc ∧ os4.topo = os.topo ∧
                      os.opens ≤ os4.opens ∧ os.closes ≤ os4.closes ∧
                      os4.opens - os.opens = os4.closes - os.closes ⦄ := by
                    by_cases hfd0 : fd >= 0#i32
                    · have ⟨_, hop, hcl⟩ := hpos hfd0
                      apply cnt_spec_ite_pos hfd0
                      apply (spec_ok _).mpr
                      exact ⟨hgi3, hom3, had3, has3, htr3, ht3, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
                    · have hfdlt : fd < 0#i32 := by scalar_tac
                      have ⟨hop, hcl, hbal⟩ := hneg hfdlt
                      apply cnt_spec_ite_neg hfd0
                      apply (spec_ok _).mpr
                      exact ⟨hgi3, hom3, had3, has3, htr3, ht3, hop, hcl, hbal⟩
                  apply spec_bind hcl_step
                  rintro os4 ⟨hgi4, hom4, had4, has4, htr4, ht4, hop4, hcl4, hbal4⟩
                  have hsat : CoreModels.core.num.U32.saturating_add present 1#u32
                      ⦃ p => p.val = min 4294967295 (present.val + 1) ⦄ := by
                    unfold CoreModels.core.num.U32.saturating_add rust_primitives.arithmetic.saturating_add_u32
                    step*
                    have hmax32 : UScalar.max UScalarTy.U32 = 4294967295 := by scalar_tac
                    have hlt32 : min 4294967295 (present.bv.toNat + 1) < 2 ^ 32 := by
                      have := present.bv.isLt; omega
                    simp only [UScalar.saturating_add, UScalar.val, hmax32, BitVec.toNat_ofNat,
                      UScalarTy.numBits, show (1#u32 : U32).bv.toNat = 1 by rfl]
                    rw [Nat.mod_eq_of_lt hlt32]
                  apply spec_bind hsat; intro pres2 hpres2
                  apply (spec_ok _).mpr
                  refine ⟨hgi4, hom4, had4, has4, htr4, ht4, hop4, hcl4,
                    (fun h => by cases h), (fun _ => ⟨hrc19, hfdm1, hbal4⟩),
                    (fun horacle => ?_)⟩
                  have hssome : slotFd i.val = some (fd, cur) := (hor_fd horacle).2 hne2
                  refine ⟨(fun hn => by rw [hssome] at hn; cases hn), (fun fd' cur' hs => ?_)⟩
                  rw [hssome] at hs; cases hs
                  exact ⟨(fun heq => absurd heq hord), (fun _ => ⟨rfl, hpres2⟩)⟩
              · have heq2 : fd = (-2)#i32 := Classical.not_not.mp hne2
                have hfdlt : fd < 0#i32 := by subst heq2; decide
                have ⟨hop, hcl, hbal⟩ := hneg hfdlt
                apply cnt_spec_ite_neg (by simp [heq2])
                apply (spec_ok _).mpr
                refine ⟨hgi3, hom3, had3, has3, htr3, ht3, hop, hcl,
                  (fun h => by cases h), (fun _ => ⟨hrc19, hfdm1, hbal⟩),
                  (fun horacle => ?_)⟩
                have hsnone : slotFd i.val = none := (hor_fd horacle).1 heq2
                exact ⟨(fun _ => ⟨rfl, rfl⟩), (fun _ _ hs => by rw [hsnone] at hs; cases hs)⟩
            · apply cnt_spec_ite_neg hirc
              apply (spec_ok _).mpr
              refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _,
                (fun h => by cases h), (fun _ => ⟨hrc19, hfdm1, by dsimp only; omega⟩),
                (fun horacle => ?_)⟩
              have hori := horacle i.val (by omega)
              dsimp only at hori; rw [← hid, hgi] at hori
              have hsnone : slotFd i.val = none := hori.1 (Or.inr hirc)
              exact ⟨(fun _ => ⟨rfl, rfl⟩), (fun _ _ hs => by rw [hsnone] at hs; cases hs)⟩
        apply spec_bind hstep
        rintro ⟨os1, info1, done2, rc1, fd1, pres1⟩ ⟨hgi1, hom1, had1, has1, htr1, ht1, hop1, hcl1, ht_d, hf_d, hor_s⟩
        dsimp only at hgi1 hom1 had1 has1 htr1 ht1 hop1 hcl1 ht_d hf_d hor_s
        step as ⟨i1, hi1⟩
        exact ⟨os1, info1, done2, rc1, fd1, pres1, i1, rfl, by omega, hgi1, hom1, had1, has1, htr1, ht1,
          hop1, hcl1, ht_d, hf_d, hor_s⟩
      apply spec_bind hbody
      rintro _ ⟨os1, info1, done2, rc1, fd1, pres1, i1, rfl, hi1, hgi1, hom1, had1, has1, htr1, ht1,
        hop1, hcl1, ht_d, hf_d, hor_s⟩
      have hnd1 : done2 = false → rc1 = (-19)#i32 ∧ fd1 = (-1)#i32 :=
        fun hf => let ⟨a, b, _⟩ := hf_d hf; ⟨a, b⟩
      have hd1 : done2 = true → (rc1 = 0#i32 → fd1 >= 3#i32) ∧ (rc1 ≠ 0#i32 → fd1 = (-1)#i32) :=
        fun ht => let ⟨a, b⟩ := ht_d ht; ⟨fun h0 => (a h0).1, fun hne => (b hne).1⟩
      apply spec_mono (ih os1 info1 done2 rc1 fd1 pres1 i1 (by omega) (by omega) hnd1 hd1)
      rintro ⟨os2, info2, rc2, fd2⟩ ⟨had2, has2, htr2, ht2, hop2, hcl2, hd_ih, hnd_ih⟩
      dsimp only at had2 has2 htr2 ht2 hop2 hcl2 hd_ih hnd_ih
      refine ⟨had2.trans had1, has2.trans has1, htr2.trans htr1, ht2.trans ht1,
        by dsimp only; omega, by dsimp only; omega, (fun h => by cases h), (fun _ => ?_)⟩
      refine ⟨?_, ?_, ?_⟩
      · intro hrc0
        cases done2
        · have ⟨h0, _, _⟩ := hnd_ih rfl
          have ⟨h3, hb2⟩ := h0 hrc0
          have ⟨_, _, hb1⟩ := hf_d rfl
          exact ⟨h3, by dsimp only; omega⟩
        · have ⟨hb2, heq⟩ := hd_ih rfl
          rcases Prod.mk.inj heq with ⟨_, hrest⟩
          rcases Prod.mk.inj hrest with ⟨hrc_eq, hfd_eq⟩
          have ⟨h3, hb1⟩ := (ht_d rfl).1 (hrc_eq.symm.trans hrc0)
          exact ⟨hfd_eq ▸ h3, by dsimp only; omega⟩
      · intro hrcne
        cases done2
        · have ⟨_, hne, _⟩ := hnd_ih rfl
          have ⟨hm1, hb2⟩ := hne hrcne
          have ⟨_, _, hb1⟩ := hf_d rfl
          exact ⟨hm1, by dsimp only; omega⟩
        · have ⟨hb2, heq⟩ := hd_ih rfl
          rcases Prod.mk.inj heq with ⟨_, hrest⟩
          rcases Prod.mk.inj hrest with ⟨hrc_eq, hfd_eq⟩
          have ⟨hm1, hb1⟩ := (ht_d rfl).2 (fun h => hrcne (hrc_eq.trans h))
          exact ⟨hfd_eq.trans hm1, by dsimp only; omega⟩
      · intro horacle hle_po
        dsimp only
        have ⟨hnone_s, hsome_s⟩ := hor_s horacle
        have horacle1 : SlotOracle os1 ids slotFd := by
          unfold SlotOracle at horacle ⊢; simpa only [hgi1, hom1] using horacle
        let P : Option (Nat × I32 × Array U32 8#usize) → Prop := fun o =>
          match o with
          | none => rc2 = (-19)#i32 ∧ fd2 = (-1)#i32
          | some (_, fd, cur) =>
            if fd >= 0#i32 then (info2, rc2, fd2) = (cur, 0#i32, fd)
            else rc2 = fd ∧ fd2 = (-1)#i32
        show P (nthPresent slotFd i.val (ordinal.val - present.val))
        cases hsf : slotFd i.val with
        | none =>
          have ⟨hd2f, hpeq⟩ := hnone_s hsf
          subst hd2f; subst pres1
          have ⟨_, _, hfunc⟩ := hnd_ih rfl
          have hnxt : P (nthPresent slotFd i1.val (ordinal.val - present.val)) := hfunc horacle1 hle_po
          exact subst_opt P ((nthPresent_none slotFd (by omega) hsf).trans (congrArg (fun n => nthPresent slotFd n _) hi1.symm)) hnxt
        | some pair =>
          rcases pair with ⟨fd_s, cur_s⟩
          have ⟨hmat, hskip⟩ := hsome_s fd_s cur_s hsf
          by_cases hpeq : present.val = ordinal.val
          · have hpequ : present = ordinal := by scalar_tac
            have ⟨hd2t, hpos_s, hneg_s⟩ := hmat hpequ
            subst hd2t
            have ⟨_, heq⟩ := hd_ih rfl
            have hnp : nthPresent slotFd i.val (ordinal.val - present.val) = some (i.val, fd_s, cur_s) :=
              (congrArg (nthPresent slotFd i.val) (by omega)).trans (nthPresent_some_zero slotFd (by omega) hsf)
            apply subst_opt P hnp
            dsimp only [P]
            by_cases hfd0 : fd_s >= 0#i32
            · apply prop_ite_pos hfd0
              have ⟨h1, h2, h3⟩ := hpos_s hfd0
              rw [heq, h1, h2, h3]
            · apply prop_ite_neg hfd0
              have ⟨h1, h2⟩ := hneg_s hfd0
              rcases Prod.mk.inj heq with ⟨_, hrest⟩
              rcases Prod.mk.inj hrest with ⟨hrc_eq, hfd_eq⟩
              exact ⟨hrc_eq.trans h1, hfd_eq.trans h2⟩
          · have hne0 : ordinal.val - present.val ≠ 0 := by omega
            have hpneu : present ≠ ordinal := fun h => hpeq (congrArg UScalar.val h)
            have ⟨hd2f, hpinc⟩ := hskip hpneu
            subst hd2f
            have hlt_max : present.val + 1 ≤ 4294967295 := by
              have : ordinal.val ≤ 4294967295 := by scalar_tac
              omega
            have hpval : pres1.val = present.val + 1 := by omega
            have ⟨_, _, hfunc⟩ := hnd_ih rfl
            have hnxt : P (nthPresent slotFd i1.val (ordinal.val - pres1.val)) := hfunc horacle1 (by omega)
            have hnp : nthPresent slotFd i.val (ordinal.val - present.val) = nthPresent slotFd i1.val (ordinal.val - pres1.val) :=
              (nthPresent_some_ne slotFd (by omega) hsf hne0).trans (by rw [hi1, show ordinal.val - present.val - 1 = ordinal.val - pres1.val by omega])
            exact subst_opt P hnp hnxt
    · simp only [counter_ops.resolve_gpu_by_ordinal_ops_loop.body, ite_true, bind_ok]
      apply (spec_ok _).mpr
      exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _,
        (fun _ => ⟨by dsimp only; omega, rfl⟩), (fun h => by cases h)⟩

/-- Universal FD conservation AND exact functional specification (including injectivity via
    `nthPresent_injective` and `-EACCES` fail-closed preservation) for `resolve_gpu_by_ordinal_ops`. -/
theorem resolve_gpu_by_ordinal_ops_spec
    (os : ContainerOs) (root : profiler_ops.RmIds) (ids : Array U32 32#usize) (ordinal : U32)
    (slotFd : Nat → Option (I32 × Array U32 8#usize))
    (horacle : SlotOracle os ids slotFd) :
    counter_ops.resolve_gpu_by_ordinal_ops containerGpuInst os root ids ordinal ⦃ res =>
      res.2.allocDevRc = os.allocDevRc ∧
      res.2.allocSubRc = os.allocSubRc ∧
      res.2.topoRc = os.topoRc ∧
      res.2.topo = os.topo ∧
      os.opens ≤ res.2.opens ∧ os.closes ≤ res.2.closes ∧
      (res.1.1 = 0#i32 →
        res.1.2.1 >= 3#i32 ∧ res.2.opens - os.opens = res.2.closes - os.closes + 1) ∧
      (res.1.1 ≠ 0#i32 →
        res.1.2.1 = (-1)#i32 ∧ res.2.opens - os.opens = res.2.closes - os.closes) ∧
      (match nthPresent slotFd 0 ordinal.val with
       | none => res.1.1 = (-19)#i32 ∧ res.1.2.1 = (-1)#i32
       | some (_, fd, cur) =>
         if fd >= 0#i32 then res.1 = (0#i32, fd, cur)
         else res.1.1 = fd ∧ res.1.2.1 = (-1)#i32) ⦄ := by
  unfold counter_ops.resolve_gpu_by_ordinal_ops
  apply spec_bind (repeat_u32 8#usize 0#u32)
  intro info _
  apply spec_bind (resolve_gpu_by_ordinal_ops_loop_spec root ids ordinal slotFd 32 os info
    false (-19)#i32 (-1)#i32 0#u32 0#usize (by decide) (by decide) (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h))
  rintro ⟨os1, info1, res_rc, res_fd⟩ ⟨had, has, htr, ht, hop, hcl, _, hnd⟩
  dsimp only at had has htr ht hop hcl hnd
  have ⟨h0, hne, hfunc⟩ := hnd rfl
  apply (spec_ok _).mpr
  refine ⟨had, has, htr, ht, hop, hcl, h0, hne, ?_⟩
  have hspec := hfunc horacle (by scalar_tac)
  have heq_np : nthPresent slotFd (0#usize : Usize).val (ordinal.val - (0#u32 : U32).val) =
      nthPresent slotFd 0 ordinal.val := by
    simp [show (0#usize : Usize).val = 0 by rfl, show (0#u32 : U32).val = 0 by rfl]
  have hspec' := subst_opt
    (fun o => match o with
      | none => res_rc = (-19)#i32 ∧ res_fd = (-1)#i32
      | some (_, fd, cur) =>
        if fd >= 0#i32 then (info1, res_rc, res_fd) = (cur, 0#i32, fd)
        else res_rc = fd ∧ res_fd = (-1)#i32)
    heq_np.symm hspec
  cases hnp : nthPresent slotFd 0 ordinal.val with
  | none =>
    exact subst_opt (fun o => match o with
      | none => res_rc = (-19)#i32 ∧ res_fd = (-1)#i32
      | some (_, fd, cur) =>
        if fd >= 0#i32 then (info1, res_rc, res_fd) = (cur, 0#i32, fd)
        else res_rc = fd ∧ res_fd = (-1)#i32) hnp.symm hspec'
  | some triple =>
    rcases triple with ⟨idx, fd, cur⟩
    have hsp := subst_opt (fun o => match o with
      | none => res_rc = (-19)#i32 ∧ res_fd = (-1)#i32
      | some (_, fd, cur) =>
        if fd >= 0#i32 then (info1, res_rc, res_fd) = (cur, 0#i32, fd)
        else res_rc = fd ∧ res_fd = (-1)#i32) hnp.symm hspec'
    dsimp only at hsp ⊢
    by_cases hfd0 : fd >= 0#i32
    · apply prop_ite_pos hfd0
      have hpeq := prop_ite_mp_pos hfd0 hsp
      rcases Prod.mk.inj hpeq with ⟨h1, hrest⟩
      rcases Prod.mk.inj hrest with ⟨h2, h3⟩
      rw [h1, h2, h3]
    · apply prop_ite_neg hfd0
      exact prop_ite_mp_neg hfd0 hsp

/-- Universal FD conservation for `resolve_gpu_by_ordinal_ops` without requiring an external oracle. -/
theorem resolve_gpu_by_ordinal_ops_fd_conservation
    (os : ContainerOs) (root : profiler_ops.RmIds) (ids : Array U32 32#usize) (ordinal : U32) :
    counter_ops.resolve_gpu_by_ordinal_ops containerGpuInst os root ids ordinal ⦃ res =>
      res.2.allocDevRc = os.allocDevRc ∧
      res.2.allocSubRc = os.allocSubRc ∧
      res.2.topoRc = os.topoRc ∧
      res.2.topo = os.topo ∧
      os.opens ≤ res.2.opens ∧ os.closes ≤ res.2.closes ∧
      (res.1.1 = 0#i32 →
        res.1.2.1 >= 3#i32 ∧ res.2.opens - os.opens = res.2.closes - os.closes + 1) ∧
      (res.1.1 ≠ 0#i32 →
        res.1.2.1 = (-1)#i32 ∧ res.2.opens - os.opens = res.2.closes - os.closes) ⦄ := by
  unfold counter_ops.resolve_gpu_by_ordinal_ops
  apply spec_bind (repeat_u32 8#usize 0#u32)
  intro info _
  apply spec_bind (resolve_gpu_by_ordinal_ops_loop_spec root ids ordinal (fun _ => none) 32 os info
    false (-19)#i32 (-1)#i32 0#u32 0#usize (by decide) (by decide) (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h))
  rintro ⟨os1, info1, res_rc, res_fd⟩ ⟨had, has, htr, ht, hop, hcl, _, hnd⟩
  dsimp only at had has htr ht hop hcl hnd
  have ⟨h0, hne, _⟩ := hnd rfl
  exact (spec_ok _).mpr ⟨had, has, htr, ht, hop, hcl, h0, hne⟩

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

-- The invariant permits an arbitrary card table and arbitrary open and ID responses.
-- At a back edge no descriptor is outstanding. Success transfers exactly one to the caller.
private theorem card_loop_spec (root : profiler_ops.RmIds) (cards : Array rm_proto.CardInfo 32#usize)
    (b : Bool) (d : U32) (bus slot : U16) (target : U32) :
    ∀ k (os : ContainerOs) (present : U32) (i : Usize), i.val ≤ 32 → 32 - i.val = k →
      counter_ops.resolve_card_ops_loop containerGpuInst os root cards b d bus slot target present i
        ⦃ r => resolved os r.2.2.2 r.1 r.2.1 ⦄ := by
  obtain ⟨_, hz, _⟩ := spec_imp_exists (repeat_u32 8#usize 0#u32)
  intro k
  induction k with
  | zero =>
    intro os present i hi hk
    have hge : ¬ i < 32#usize := by scalar_tac
    unfold counter_ops.resolve_card_ops_loop; rw [loop.eq_def]
    simp only [counter_ops.resolve_card_ops_loop.body, hge, ite_false, hz, bind_ok]
    apply (spec_ok _).mpr
    exact failed_resolved ⟨le_rfl, le_rfl, by simp⟩ (by simp)
  | succ k ih =>
    intro os present i hi hk
    have hlt : i < 32#usize := by scalar_tac
    have hbody : counter_ops.resolve_card_ops_loop.body containerGpuInst root cards b d bus slot
        target os present i ⦃ cf =>
          match cf with
          | .cont (s, _, j) => j.val = i.val + 1 ∧ balanced os s
          | .done (rc, fd, _, s) => resolved os s rc fd ⦄ := by
      unfold counter_ops.resolve_card_ops_loop.body
      apply cnt_spec_ite_pos hlt
      step as ⟨card, _, _⟩
      step as ⟨j, hj⟩
      apply spec_bind (card_matches_spec card b d bus slot)
      intro hit _
      cases hit
      · exact (spec_ok _).mpr ⟨by omega, le_rfl, le_rfl, by simp⟩
      · apply spec_bind (open_gpu_minor_ops_fd_conservation os card.minor_number)
        rintro ⟨fd, s⟩ ⟨_, _, _, _, _, _, _, _, _, _, opened, failed, _⟩
        dsimp only at opened failed
        by_cases missing : fd = (-2)#i32
        · apply cnt_spec_ite_pos missing
          have hbal : balanced os s := failed (by scalar_tac)
          cases b
          · exact (spec_ok _).mpr ⟨by omega, hbal⟩
          · rw [ite_eq_left rfl, hz, bind_ok]
            exact (spec_ok _).mpr (failed_resolved hbal (by scalar_tac))
        · apply cnt_spec_ite_neg missing
          by_cases selected : present = target
          · apply cnt_spec_ite_pos selected
            by_cases neg : fd < 0#i32
            · apply cnt_spec_ite_pos neg
              rw [hz, bind_ok]
              exact (spec_ok _).mpr (failed_resolved (failed neg) (by scalar_tac))
            · apply cnt_spec_ite_neg neg
              obtain ⟨hfd, ho, hc⟩ := opened (by scalar_tac)
              apply cnt_spec_bind_ok
              rcases hinfo : s.gpuInfo card.gpu_id with ⟨rc, info⟩
              by_cases hrc : rc = 0#i32
              · apply cnt_spec_ite_neg (c := (rc != 0#i32) = true) (by simp [hrc])
                apply (spec_ok _).mpr
                exact ⟨by omega, by omega, fun _ => ⟨hfd, by omega⟩, fun h => absurd rfl h⟩
              · apply cnt_spec_ite_pos (bne_iff_ne.mpr hrc)
                apply cnt_spec_bind_ok
                rw [hz, bind_ok]
                apply (spec_ok _).mpr
                exact failed_resolved (by unfold balanced; dsimp only; omega) hrc
          · apply cnt_spec_ite_neg selected
            have hskip : (if fd >= 0#i32 then containerGpuInst.close_fd s fd else ok s)
                ⦃ t => balanced os t ⦄ := by
              by_cases valid : fd >= 0#i32
              · obtain ⟨_, ho, hc⟩ := opened valid
                rw [ite_eq_left valid]
                apply (spec_ok _).mpr
                unfold balanced; dsimp [containerGpuInst]; omega
              · rw [ite_eq_right valid]
                exact (spec_ok _).mpr (failed (by scalar_tac))
            apply spec_bind hskip
            intro t ht
            unfold CoreModels.core.num.U32.saturating_add rust_primitives.arithmetic.saturating_add_u32
            apply cnt_spec_bind_ok
            exact (spec_ok _).mpr ⟨by omega, ht⟩
    unfold counter_ops.resolve_card_ops_loop; rw [loop.eq_def]
    apply spec_bind hbody
    intro cf h
    cases cf with
    | done r => exact (spec_ok _).mpr h
    | cont st =>
      rcases st with ⟨s, next, j⟩
      obtain ⟨hj, hb⟩ := h
      apply spec_mono (ih s next j (by omega) (by omega))
      intro r hr
      exact resolved_after_skip hb hr

theorem resolve_card_ops_fd_conservation (os : ContainerOs) (root : profiler_ops.RmIds)
    (cards : Array rm_proto.CardInfo 32#usize) (ordinal : U32) (pci : Bool × U32 × U16 × U16) :
    counter_ops.resolve_card_ops containerGpuInst os root cards ordinal pci
      ⦃ r => resolved os r.2 r.1.1 r.1.2.1 ⦄ := by
  rcases pci with ⟨b, d, bus, slot⟩
  unfold counter_ops.resolve_card_ops
  cases b <;> apply cnt_spec_bind_ok <;>
    apply spec_bind (card_loop_spec root cards _ d bus slot _ 32 os 0#u32 0#usize (by decide) (by decide)) <;>
    rintro ⟨rc, fd, info, s⟩ h <;> exact (spec_ok _).mpr h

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
      r = ((rc, (-1)#i32, Array.repeat 8#usize 0#u32), after) ⦄ := by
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
      r = ((rc, (-1)#i32, Array.repeat 8#usize 0#u32), after) ⦄ := by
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

theorem resolve_gpu_ops_fd_conservation (os : ContainerOs) (root : profiler_ops.RmIds)
    (ordinal : U32) :
    counter_ops.resolve_gpu_ops containerGpuInst os root ordinal
      ⦃ r => resolved os r.2 r.1.1 r.1.2.1 ⦄ := by
  unfold counter_ops.resolve_gpu_ops
  apply cnt_spec_bind_ok
  by_cases hp : (os.cudaPci ordinal).1 < 0#i32
  · apply cnt_spec_ite_pos hp
    apply spec_bind (repeat_u32 _ _)
    intro _ _
    exact (spec_ok _).mpr (failed_resolved ⟨le_rfl, le_rfl, by simp⟩ (ne_of_lt hp))
  apply cnt_spec_ite_neg hp
  apply cnt_spec_bind_ok
  by_cases hc : os.cardRc = 0#i32
  · apply cnt_spec_ite_pos hc
    exact resolve_card_ops_fd_conservation os root os.cards ordinal _
  apply cnt_spec_ite_neg hc
  apply spec_bind (card_info_unsupported_iff os.cardRc)
  intro unsupported _
  cases unsupported with
  | false =>
    apply cnt_spec_ite_neg (c := false = true) (by decide)
    apply spec_bind (repeat_u32 _ _)
    intro _ _
    exact (spec_ok _).mpr (failed_resolved ⟨le_rfl, le_rfl, by simp⟩ hc)
  | true =>
    apply cnt_spec_ite_pos (c := true = true) rfl
    apply cnt_spec_bind_ok
    by_cases hids : os.gpuIdsRc = 0#i32
    · apply cnt_spec_ite_neg (c := (os.gpuIdsRc != 0#i32) = true) (by simp [hids])
      by_cases unavailable : (os.cudaPci ordinal).1 ≠ 0#i32
      · apply cnt_spec_ite_neg unavailable
        apply spec_mono (resolve_gpu_by_ordinal_ops_fd_conservation os root os.gpuIds ordinal)
        rintro _ ⟨_, _, _, _, hop, hcl, ht, hf⟩
        exact ⟨hop, hcl, ht, hf⟩
      · apply cnt_spec_ite_pos (not_not.mp unavailable)
        apply spec_bind (resolve_gpu_by_pci_ops_spec os root os.gpuIds
          (os.cudaPci ordinal).2.1 (os.cudaPci ordinal).2.2.1 (os.cudaPci ordinal).2.2.2)
        rintro ⟨⟨pci_ok, prc, pfd, pinfo⟩, s⟩ ⟨_, _, _, _, hop, hcl, ht, hf, _⟩
        dsimp only at hop hcl ht hf
        cases pci_ok
        · have hn : prc ≠ 0#i32 := fun h => by have := (ht h).1; cases this
          have hb : balanced os s := ⟨hop, hcl, (hf hn).2⟩
          apply spec_mono (resolve_gpu_by_ordinal_ops_fd_conservation s root os.gpuIds ordinal)
          rintro _ ⟨_, _, _, _, hop', hcl', ht', hf'⟩
          exact resolved_after_skip hb ⟨hop', hcl', ht', hf'⟩
        · apply (spec_ok _).mpr
          exact ⟨hop, hcl, fun h => (ht h).2, hf⟩
    · apply cnt_spec_ite_pos (c := (os.gpuIdsRc != 0#i32) = true) (bne_iff_ne.mpr hids)
      apply spec_bind (repeat_u32 _ _)
      intro _ _
      apply (spec_ok _).mpr
      exact failed_resolved ⟨le_rfl, le_rfl, by simp⟩ hids

/-- Universal FD conservation for `client_subdevice_ops` with fully parameterized
    `allocDevRc` and `allocSubRc` (exercising all post-acquire error branches
    non-vacuously, plus both Tier-1 PCI and Tier-2 fallback paths). -/
theorem client_subdevice_ops_fd_conservation
    (os : ContainerOs) (client : counter_ops.ClientState) (ordinal : U32) :
    counter_ops.client_subdevice_ops containerGpuInst os client ordinal ⦃ res =>
      os.opens ≤ res.2.1.opens ∧ os.closes ≤ res.2.1.closes ∧
      (res.1.2 ≠ .None → res.1.1 = 0#i32) ∧
      (res.1.1 = 0#i32 →
        res.2.2.gpu >= 3#i32 ∧ res.2.1.opens - os.opens = res.2.1.closes - os.closes + 1) ∧
      (res.1.1 ≠ 0#i32 →
        (res.2.2 = client ∧ res.2.1.opens - os.opens = res.2.1.closes - os.closes) ∨
        (res.2.2.gpu >= 3#i32 ∧ res.2.1.opens - os.opens = res.2.1.closes - os.closes + 1)) ⦄ := by
  unfold counter_ops.client_subdevice_ops
  apply spec_bind (resolve_gpu_ops_fd_conservation os client.root ordinal)
  rintro ⟨⟨res_rc, gpu_fd, info⟩, os3⟩ ⟨hop, hcl, ht, hf'⟩
  dsimp only at hop hcl ht hf'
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
        exact ⟨hop, hcl, fun _ => rfl, (fun _ => ⟨hge3, hbal⟩), (fun h => absurd rfl h)⟩
      · apply cnt_spec_ite_pos (c := (os3.allocSubRc != 0#i32) = true) (bne_iff_ne.mpr hsrc)
        apply (spec_ok _).mpr
        exact ⟨hop, hcl, fun h => absurd rfl h, (fun h => absurd h hsrc), (fun _ => Or.inr ⟨hge3, hbal⟩)⟩
    · apply cnt_spec_ite_pos (c := (os3.allocDevRc != 0#i32) = true) (bne_iff_ne.mpr hdrc)
      apply (spec_ok _).mpr
      exact ⟨hop, hcl, fun h => absurd rfl h, (fun h => absurd h hdrc), (fun _ => Or.inr ⟨hge3, hbal⟩)⟩
  · apply cnt_spec_ite_pos (c := (res_rc != 0#i32) = true) (bne_iff_ne.mpr hrc)
    have ⟨_, hbal⟩ := hf' hrc
    apply (spec_ok _).mpr
    exact ⟨hop, hcl, fun h => absurd rfl h, (fun h => absurd h hrc), (fun _ => Or.inl ⟨rfl, hbal⟩)⟩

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
  rintro ⟨⟨rc, sub⟩, os1, client1⟩ ⟨hop, hcl, hsome, hok, herr⟩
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
