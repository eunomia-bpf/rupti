import Rupti.Extraction
import Rupti.Proofs.Pma
import Rupti.Proofs.ProfilerFfi
import Rupti.Proofs.PmStream
import Rupti.Proofs.Storage
import Rupti.Proofs.Sampling

open CoreModels Aeneas Aeneas.Std RustM WP rupti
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

def devMajor (rdev : U64) : U32 :=
  ⟨(((rdev.bv >>> 8) &&& 0xfff#64) ||| ((rdev.bv >>> 32) &&& 0xfffffffffffff000#64)).zeroExtend 32⟩

def devMinor (rdev : U64) : U32 :=
  ⟨((rdev.bv &&& 0xff#64) ||| ((rdev.bv >>> 12) &&& 0xffffffffffffff00#64)).zeroExtend 32⟩

theorem linux_dev_major_spec (rdev : U64) :
    counter_ops.linux_dev_major rdev = ok (devMajor rdev) := by
  simp only [counter_ops.linux_dev_major, lift, bind_ok,
    show rdev >>> 8#i32 = ok (⟨rdev.bv >>> 8⟩ : U64) by rfl,
    show rdev >>> 32#i32 = ok (⟨rdev.bv >>> 32⟩ : U64) by rfl]
  rfl

theorem linux_dev_minor_spec (rdev : U64) :
    counter_ops.linux_dev_minor rdev = ok (devMinor rdev) := by
  simp only [counter_ops.linux_dev_minor, lift, bind_ok,
    show rdev >>> 12#i32 = ok (⟨rdev.bv >>> 12⟩ : U64) by rfl]
  rfl

theorem is_nvidia_minor_dev_spec (mode : U32) (rdev : U64) (minor : U32) :
    counter_ops.is_nvidia_minor_dev mode rdev minor ⦃ b => b = true ↔
      mode &&& 0xf000#u32 = 0x2000#u32 ∧ devMajor rdev = 195#u32 ∧ devMinor rdev = minor ⦄ := by
  simp only [counter_ops.is_nvidia_minor_dev, lift, bind_ok, linux_dev_major_spec, linux_dev_minor_spec]
  split <;> simp_all
  split <;> simp_all

theorem card_info_unsupported_iff (rc : I32) :
    counter_ops.card_info_unsupported rc ⦃ b => b = true ↔
      rc = (-25)#i32 ∨ rc = (-22)#i32 ∨ rc = (-38)#i32 ∨ rc = (-95)#i32 ⦄ := by
  unfold counter_ops.card_info_unsupported
  split <;> simp_all
  all_goals first | decide | exact ⟨by assumption, by assumption, by assumption, by assumption⟩

def cntGpuInst : counter_ops.GpuOs CntLog where
  nvidia_minor_exists _s _ _ := ok (1#i32, _s)
  cuda_visible_ordinal := counter_ops.GpuOs.cuda_visible_ordinal.default
  cuda_pci_bus_order := counter_ops.GpuOs.cuda_pci_bus_order.default
  open_nvidiactl s := ok (s.ctlFd, s)
  open_nvidia_minor s _ _ := ok (s.gpuFd, s)
  close_fd s _ := ok { s with closes := s.closes + 1 }
  rm_alloc_root s _ _ := ok ((s.allocRootRc, s.allocRootObj), s)
  cuda_device_pci s _ := ok (s.cudaPci, s)
  rm_card_info := counter_ops.GpuOs.rm_card_info.default
  rm_gpu_ids s _ := ok ((s.gpuIdsRc, s.gpuIds), s)
  rm_gpu_pci_info s _ _ := ok ((s.gpuPciRc, s.gpuPciVal.1, s.gpuPciVal.2.1, s.gpuPciVal.2.2), s)
  rm_gpu_info s _ _ := ok ((s.gpuInfoRc, s.gpuInfo), s)
  rm_alloc_dev s _ _ _ := ok (s.allocDevRc, s)
  rm_alloc_sub s _ _ _ _ := ok (s.allocSubRc, s)
  rm_free s _ := ok (s.rmFreeRc, { s with frees := s.frees + 1 })

def cntLogInst : counter_ops.CounterOs CntLog where
  GpuOsInst := cntGpuInst
  getpid s := ok s.curPid
  getpagesize s := ok s.pageSz
  rm_alloc_mem s _ _ _ _ _ _ := ok (s.allocMemRc, s)
  rm_topology s _ := ok ((s.topoRc, s.topoVal), s)
  pm_open s _ := ok (s.pmOpenRc, s)
  pm_start s _ st := ok (s.pmStartRc, s, st)
  pm_stop s _ _ n := ok (s.pmStopRc, { s with stops := s.stops + 1 }, n)
  set_stream_credits s _ _ _ := ok (s.setCredRc, s)
  pm_program s _ _ _ := ok ((s.pmProgRc, s.pmProgRegs, 0x160f#u32), s)
  pm_stream_enable s _ _ _ := ok (s.pmStreamEnRc, s)
  pm_exec s _ _ b := ok (s.pmExecRc, { s with execs := s.execs + 1 }, b)
  pm_update s _ _ := ok (s.pmUpdateRc, s, s.pmUpdateCur)
  rm_map s _ _ m := ok (s.rmMapRc, s, m)
  rm_unmap s _ m := ok (s.rmUnmapRc, { s with unmaps := s.unmaps + 1 }, { m with address := 0#usize })
  release_domains s _ _ _ _ _ := ok (s.relDomRc, { s with relDoms := s.relDoms + 1 })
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
    counter_ops.read_snapshot_ops inst os active = ok ((if client.closing then (-19)#i32 else (-95)#i32, .None), os) := by
  simp [counter_ops.read_snapshot_ops, owned, CoreModels.core.option.Option.as_ref]; split <;> rfl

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
  simp only [counter_ops.read_snapshot_ops, borrowed, CoreModels.core.option.Option.as_ref,
    bind_ok]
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
    (ord : U32) (hpci : s.cudaPci.1 = 0#i32) (herr : s.gpuIdsRc ≠ 0#i32)
    (hgpu : client.gpu = (-1)#i32) :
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
  dsimp only at hpci
  subst pciRc
  have hlegacy : counter_ops.card_info_unsupported (-25)#i32 = ok true := by rfl
  simp [cntLogInst, cntGpuInst, hcuda, hcard, hlegacy, hne, hz, hgpu]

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
    (p : profiler_ops.RmIds) (armed : Array U32 387#usize) :
    counter_ops.disarm_stream_units_ops inst os p armed 0#usize ⦃ r => r = (0#i32, os) ⦄ := by
  simp [counter_ops.disarm_stream_units_ops]

theorem client_stop_periodic_ops_idle_noop {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (client : counter_ops.ClientState) (hidle : client.stream.streaming = false) (clean : client.stream.trigger_dirty = false)
    (empty : client.armed_count = 0#usize) :
    counter_ops.client_stop_periodic_ops inst os client ⦃ res => res = (0#i32, os, client) ⦄ := by
  simp [counter_ops.client_stop_periodic_ops, hidle, clean, empty]

theorem client_stop_periodic_ops_retained {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client : counter_ops.ClientState) (p : profiler_ops.RmIds) (rc : I32)
    (idle : client.stream.streaming = false) (clean : client.stream.trigger_dirty = false)
    (retained : client.armed_count ≠ 0#usize)
    (prof : counter_ops.client_profiler client.root = ok p)
    (retry : counter_ops.disarm_stream_units_ops inst os p client.armed_bases client.armed_count =
      ok (rc, final)) :
    counter_ops.client_stop_periodic_ops inst os client =
      ok (rc, final, if rc = 0#i32 then { client with armed_count := 0#usize } else client) := by
  by_cases good : rc = 0#i32 <;>
    simp [counter_ops.client_stop_periodic_ops, idle, clean, retained, prof, retry, good]

private def cleanRegisterPrefix (a : Array pma.RegOp 124#usize) (n : Nat) : Prop :=
  ∀ j, j < n → ∀ h : j < a.val.length, (a.val[j]'h).status = 0#u8

private theorem batch_status_scan (a : Array pma.RegOp 124#usize) (lim : Usize) :
    counter_ops.exec_batch_ops_loop a lim 0#usize true ⦃ b =>
      b = true ↔ cleanRegisterPrefix a (min lim.val 124) ⦄ := by
  unfold counter_ops.exec_batch_ops_loop
  apply loop.spec_decr_nat (fun s => 124 - s.1.val)
    (fun s => s.1.val ≤ min lim.val 124 ∧ (s.2 = true ↔ cleanRegisterPrefix a s.1.val))
  · rintro ⟨i, good⟩ ⟨bound, inv⟩
    dsimp only at bound inv
    unfold counter_ops.exec_batch_ops_loop.body
    step*
    · rename_i hg _ _
      have prior := inv.mp hg
      by_cases hz : ro.status = 0#u8
      · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ite_false, bind_ok]
        step as ⟨next, hn⟩
        refine ⟨by scalar_tac, ⟨fun _ j hj h => ?_, fun _ => trivial⟩, by scalar_tac⟩
        by_cases last : j = i.val
        · subst j; rw [← ro_post1]; exact hz
        exact prior j (by omega) h
      · simp only [bne_iff_ne.mpr hz, ite_true, bind_ok]
        step as ⟨next, hn⟩
        refine ⟨by scalar_tac, ⟨by simp, fun clean => ?_⟩, by scalar_tac⟩
        exact absurd (ro_post1 ▸ clean i.val (by omega) ro_post) hz
    · rename_i bad
      exact ⟨by simp, fun clean => False.elim (bad (inv.mpr
        (fun j hj h => clean j (lt_of_lt_of_le hj bound) h)))⟩
  · exact ⟨by simp, by simp [cleanRegisterPrefix]⟩

def cleanRegisters (submitted : U32) (reply : rm_proto.Batch) : Prop :=
  reply.count = submitted ∧ reply.count.val ≤ 124 ∧ cleanRegisterPrefix reply.ops reply.count.val

private theorem reject_count (a : Array pma.RegOp 124#usize) (lim : Usize) :
    counter_ops.exec_batch_ops_loop a lim 0#usize false = ok false := by
  unfold counter_ops.exec_batch_ops_loop
  rw [loop.eq_def]
  simp [counter_ops.exec_batch_ops_loop.body]

private theorem reject_stream_count (a : Array pma.RegOp 124#usize) (lim : Usize) :
    counter_ops.exec_stream_batch_ops_loop a lim 0#usize false = ok false :=
  reject_count a lim

theorem exec_batch_ops_count_mismatch {O : Type} (inst : counter_ops.CounterOs O) (os os' : O)
    (p : profiler_ops.RmIds) (batch reply : rm_proto.Batch)
    (nonempty : batch.count ≠ 0#u32)
    (issued : inst.pm_exec os p counter_ops.BOUNDS batch = ok (0#i32, os', reply))
    (mismatch : reply.count ≠ batch.count) :
    counter_ops.exec_batch_ops inst os p batch true =
      ok ((-5)#i32, os', { reply with count := 0#u32 }) := by
  simp [counter_ops.exec_batch_ops, nonempty, issued, lift, mismatch, reject_count]

theorem exec_batch_ops_zero_reply {O : Type} (inst : counter_ops.CounterOs O) (os os' : O)
    (p : profiler_ops.RmIds) (batch reply : rm_proto.Batch)
    (nonempty : batch.count ≠ 0#u32)
    (issued : inst.pm_exec os p counter_ops.BOUNDS batch = ok (0#i32, os', reply))
    (empty : reply.count = 0#u32) :
    counter_ops.exec_batch_ops inst os p batch true =
      ok ((-5)#i32, os', { reply with count := 0#u32 }) := by
  exact exec_batch_ops_count_mismatch inst os os' p batch reply nonempty issued
    (fun h => nonempty (h.symm.trans empty))

theorem exec_stream_batch_ops_count_mismatch {O : Type} (inst : counter_ops.CounterOs O) (os os' : O)
    (p : profiler_ops.RmIds) (bounds : pma.ChipProfile) (batch reply : rm_proto.Batch)
    (nonempty : batch.count ≠ 0#u32)
    (issued : inst.pm_exec os p bounds batch = ok (0#i32, os', reply))
    (mismatch : reply.count ≠ batch.count) :
    counter_ops.exec_stream_batch_ops inst os p batch bounds =
      ok (((-95)#i32, false, true), os', { reply with count := 0#u32 }) := by
  have diff : reply.count.val ≠ batch.count.val := by scalar_tac
  simp [counter_ops.exec_stream_batch_ops, nonempty, issued, lift, mismatch, diff, reject_stream_count]

theorem exec_stream_batch_ops_zero_reply {O : Type} (inst : counter_ops.CounterOs O) (os os' : O)
    (p : profiler_ops.RmIds) (bounds : pma.ChipProfile) (batch reply : rm_proto.Batch)
    (nonempty : batch.count ≠ 0#u32)
    (issued : inst.pm_exec os p bounds batch = ok (0#i32, os', reply))
    (empty : reply.count = 0#u32) :
    counter_ops.exec_stream_batch_ops inst os p batch bounds =
      ok (((-95)#i32, false, true), os', { reply with count := 0#u32 }) := by
  exact exec_stream_batch_ops_count_mismatch inst os os' p bounds batch reply nonempty issued
    (fun h => nonempty (h.symm.trans empty))

theorem strict_batch_status {O : Type} (inst : counter_ops.CounterOs O) (os os' : O)
    (p : profiler_ops.RmIds) (batch reply : rm_proto.Batch) (rc : I32)
    (nonempty : batch.count ≠ 0#u32)
    (issued : inst.pm_exec os p counter_ops.BOUNDS batch = ok (rc, os', reply)) :
    counter_ops.exec_batch_ops inst os p batch true ⦃ r =>
      r.2.1 = os' ∧ (rc ≠ 0#i32 → r.1 = rc) ∧
      (rc = 0#i32 → ¬cleanRegisters batch.count reply → r.1 = (-5)#i32) ∧
      (r.1 = 0#i32 ↔ rc = 0#i32 ∧ cleanRegisters batch.count reply) ⦄ := by
  simp only [counter_ops.exec_batch_ops, nonempty, ite_false, issued, bind_ok, lift]
  by_cases he : rc = 0#i32
  · subst rc
    by_cases same : reply.count = batch.count
    · have eq : decide (reply.count = batch.count) = true := by simp [same]
      have scan := batch_status_scan reply.ops (UScalar.cast .Usize reply.count)
      have checked : counter_ops.exec_batch_ops_loop reply.ops (UScalar.cast .Usize reply.count)
          0#usize (decide (reply.count = batch.count)) ⦃ b =>
          b = true ↔ cleanRegisterPrefix reply.ops (min (UScalar.cast .Usize reply.count).val 124) ⦄ := by
        rw [eq]
        exact scan
      apply spec_bind checked
      intro good spec
      have hc : (UScalar.cast .Usize reply.count).val = reply.count.val := by scalar_tac
      rw [hc] at spec
      by_cases h : reply.count.val ≤ 124
      · rw [min_eq_left h] at spec
        have le : ¬ UScalar.cast .Usize reply.count > 124#usize := by scalar_tac
        cases good <;> simp [le, cleanRegisters, ← same, h, ← spec]
      · have gt : UScalar.cast .Usize reply.count > 124#usize := by scalar_tac
        cases good <;> simp [gt, cleanRegisters, ← same, h]
    · simp [same, reject_count, cleanRegisters]
  · have hn : rc.val ≠ 0 := fun h => he (by scalar_tac)
    simp [hn]

theorem exec_stream_batch_ops_empty_noop {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (p : profiler_ops.RmIds) (bounds : pma.ChipProfile) (b : rm_proto.Batch) (h0 : b.count = 0#u32) :
    counter_ops.exec_stream_batch_ops inst os p b bounds = ok ((0#i32, false, false), os, b) := by
  simp [counter_ops.exec_stream_batch_ops, h0]

theorem exec_stream_batch_ops_status {O : Type} (inst : counter_ops.CounterOs O) (os os' : O)
    (p : profiler_ops.RmIds) (bounds : pma.ChipProfile) (batch reply : rm_proto.Batch) (rc : I32)
    (nonempty : batch.count ≠ 0#u32)
    (issued : inst.pm_exec os p bounds batch = ok (rc, os', reply)) :
    counter_ops.exec_stream_batch_ops inst os p batch bounds ⦃ r =>
      r.2.1 = os' ∧ r.2.2 = { reply with count := 0#u32 } ∧
      (rc ≠ 0#i32 → r.1 = (rc, true, true)) ∧
      (r.1.2.2 = false ↔ rc = 0#i32 ∧ reply.count = batch.count ∧ reply.count.val ≤ 124) ∧
      (rc = 0#i32 → ¬cleanRegisters batch.count reply →
        r.1 = ((-95)#i32, false, decide (reply.count ≠ batch.count ∨ reply.count.val > 124))) ∧
      (r.1 = (0#i32, false, false) ↔ rc = 0#i32 ∧ cleanRegisters batch.count reply) ⦄ := by
  simp only [counter_ops.exec_stream_batch_ops, nonempty, ite_false, issued, bind_ok, lift]
  by_cases he : rc = 0#i32
  · subst rc
    by_cases same : reply.count = batch.count
    · have eq : decide (reply.count = batch.count) = true := by simp [same]
      have scan := batch_status_scan reply.ops (UScalar.cast .Usize reply.count)
      have checked : counter_ops.exec_batch_ops_loop reply.ops (UScalar.cast .Usize reply.count)
          0#usize (decide (reply.count = batch.count)) ⦃ b =>
          b = true ↔ cleanRegisterPrefix reply.ops (min (UScalar.cast .Usize reply.count).val 124) ⦄ := by
        rw [eq]
        exact scan
      apply spec_bind checked
      intro good spec
      have hc : (UScalar.cast .Usize reply.count).val = reply.count.val := by scalar_tac
      rw [hc] at spec
      by_cases h : reply.count.val ≤ 124
      · rw [min_eq_left h] at spec
        have le : ¬ UScalar.cast .Usize reply.count > 124#usize := by scalar_tac
        cases good <;> simp [le, Nat.not_lt.mpr h, cleanRegisters, ← same, h, ← spec]
      · have gt : UScalar.cast .Usize reply.count > 124#usize := by scalar_tac
        cases good <;> simp [gt, Nat.lt_of_not_ge h, cleanRegisters, ← same, h]
    · have diff : reply.count.val ≠ batch.count.val := by scalar_tac
      simp [same, diff, reject_stream_count, cleanRegisters]
  · have hn : rc.val ≠ 0 := fun h => he (by scalar_tac)
    simp [hn]

private theorem increment_saturating (i : U32) :
    CoreModels.core.num.U32.saturating_add i 1#u32 ⦃ p => p.val = min 4294967295 (i.val + 1) ⦄ := by
    unfold CoreModels.core.num.U32.saturating_add rust_primitives.arithmetic.saturating_add_u32
    step*
    have hmax32 : UScalar.max UScalarTy.U32 = 4294967295 := by scalar_tac
    have hlt : min 4294967295 (i.bv.toNat + 1) < 2 ^ 32 := by
      have : i.bv.toNat < 2 ^ 32 := i.bv.isLt
      omega
    simp only [UScalar.saturating_add, UScalar.val, hmax32, BitVec.toNat_ofNat,
      UScalarTy.numBits, show (1#u32 : U32).bv.toNat = 1 by rfl]
    rw [Nat.mod_eq_of_lt hlt]

private theorem push_mode_count (b : rm_proto.Batch) (off val mask : U32) :
    counter_ops.push_write_ops b off val mask ⦃ r => r.2.mode = b.mode ∧ r.2.count.val ≤ b.count.val + 1 ⦄ := by
  unfold counter_ops.push_write_ops
  simp only [lift, bind_ok]
  split
  · simp
  · apply spec_bind (show pma.RegOp.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄ by
      unfold pma.RegOp.Insts.CoreDefaultDefault.default
      simp [core.U32.Insts.CoreDefaultDefault.default, core.U8.Insts.CoreDefaultDefault.default])
    intro ro _
    step
    apply spec_bind (increment_saturating b.count)
    intro _ hn
    simp [hn]

private theorem push_preserves_mode (b : rm_proto.Batch) (off val mask : U32) :
    counter_ops.push_write_ops b off val mask ⦃ r => r.2.mode = b.mode ⦄ := by
  apply spec_mono (push_mode_count b off val mask)
  exact fun _ h => h.1

private theorem trigger_batch_mode (v : pma.Variant) (b : rm_proto.Batch) :
    counter_ops.disarm_periodic_ops_loop v b 0#u32 ⦃ r => r.mode = b.mode ∧ r.count.val ≤ b.count.val + 2 ⦄ := by
  unfold counter_ops.disarm_periodic_ops_loop
  apply loop.spec_decr_nat (fun s => 2 - s.2.val) (fun s => s.1.mode = b.mode ∧ s.1.count.val ≤ b.count.val + s.2.val ∧ s.2.val ≤ 2)
  · rintro ⟨batch, i⟩ h
    dsimp only at h
    dsimp only [counter_ops.disarm_periodic_ops_loop.body]
    split
    · apply spec_bind (PmStreamProof.pm_periodic_stop_write_spec v i)
      rintro (_ | ⟨off, val, mask⟩) _
      · dsimp only
        step*
        exact ⟨h.1,by scalar_tac,by scalar_tac,by scalar_tac⟩
      · apply spec_bind (show (do
            let (_, x) ← counter_ops.push_write_ops batch off val mask
            ok x) ⦃ r => r.mode = batch.mode ∧ r.count.val ≤ batch.count.val + 1 ⦄ from by
          apply spec_bind (push_mode_count batch off val mask)
          rintro ⟨_, next⟩ hm
          exact (spec_ok _).mpr hm)
        intro next hm
        step*
        exact ⟨hm.1.trans h.1,by scalar_tac,by scalar_tac,by scalar_tac⟩
    · exact (spec_ok _).mpr ⟨h.1,by omega⟩
  · simp

private theorem unit_batch_mode (v : pma.Variant) (base profile tag : U32) (b : rm_proto.Batch) :
    counter_ops.program_rank_ops_loop0_loop0 v base profile tag b 0#u32 true
      ⦃ r => r.mode = b.mode ⦄ := by
  unfold counter_ops.program_rank_ops_loop0_loop0
  apply loop.spec_decr_nat (fun s => if s.2.2 then 30 - s.2.1.val else 0)
    (fun s => s.1.mode = b.mode ∧ s.2.1.val ≤ 29)
  · rintro ⟨batch, i, more⟩ ⟨hm, hi⟩
    dsimp only at hm hi
    unfold counter_ops.program_rank_ops_loop0_loop0.body
    cases more
    · exact (spec_ok _).mpr hm
    simp only [ite_true]
    apply spec_bind (PmStreamProof.pmm_metric_program_write_spec v base profile tag i)
    rintro (_ | ⟨off, val⟩) hw
    · simp [hm, hi]
      omega
    · have bound := (hw off val rfl).2.2.2.2.1
      apply spec_bind (push_preserves_mode batch off val core.num.U32.MAX)
      rintro ⟨_, next⟩ hn
      dsimp only at hn
      apply spec_bind (increment_saturating i)
      intro j hj
      refine (spec_ok _).mpr ⟨⟨hn.trans hm, ?_⟩, ?_⟩
      · change j.val ≤ 29
        omega
      · change 30 - j.val < 30 - i.val
        omega
  · exact ⟨rfl, by simp⟩

private theorem bind_success {α β : Type} {x : RustM α} {k : α → RustM β} {z : β}
    (h : (x >>= k) = ok z) : ∃ y, x = ok y ∧ k y = ok z := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

private theorem disarm_batch_mode (armed : Array U32 387#usize) (count i : Usize)
    (b out : rm_proto.Batch)
    (run : counter_ops.append_disarm_writes_loop b armed count i = ok out) :
    out.mode = b.mode := by
  unfold counter_ops.append_disarm_writes_loop at run
  rw [loop.eq_def] at run
  obtain ⟨stepResult, body, tail⟩ := bind_success run
  dsimp only [counter_ops.append_disarm_writes_loop.body] at body
  unfold counter_ops.MAX_ARMED at body
  split at body
  · split at body
    · obtain ⟨base, _, body⟩ := bind_success body
      obtain ⟨first, _, body⟩ := bind_success body
      obtain ⟨⟨_, b1⟩, w1, body⟩ := bind_success body
      obtain ⟨second, _, body⟩ := bind_success body
      obtain ⟨⟨_, b2⟩, w2, body⟩ := bind_success body
      obtain ⟨j, hj, body⟩ := bind_success body
      have h1 := push_preserves_mode b first 0#u32 core.num.U32.MAX
      have h2 := push_preserves_mode b1 second 0#u32 core.num.U32.MAX
      rw [w1, spec_ok] at h1
      rw [w2, spec_ok] at h2
      have inc := @UScalar.add_equiv .Usize i 1#usize
      have decrease : 387 - j.val < 387 - i.val := by
        simp only [hj, RustM.match.ok] at inc
        scalar_tac
      simp only [RustM.ok.injEq] at body
      subst stepResult
      exact (disarm_batch_mode armed count j b2 out tail).trans (h2.trans h1)
    · simp at body; subst stepResult; simp at tail; rw [tail]
  · simp at body; subst stepResult; simp at tail; rw [tail]
termination_by 387 - i.val
decreasing_by exact decrease

theorem periodic_activation_all_or_none (v : pma.Variant) (ns : U64) (idx : U32)
    (empty : rm_proto.Batch) (init : rm_proto.Batch.empty 0#u32 = ok empty) :
    counter_ops.activate_periodic_stream_ops_loop v ns idx 0#i32 empty true
      ⦃ r => r.2.mode = 0#u32 ⦄ := by
  unfold counter_ops.activate_periodic_stream_ops_loop
  apply loop.spec_decr_nat
    (fun s => if s.2.1 = 0#i32 ∧ s.2.2.2 then 4294967296 - s.1.val else 0)
    (fun s => s.2.2.1.mode = 0#u32)
  · rintro ⟨i, err, batch, more⟩ hm
    dsimp only at hm
    unfold counter_ops.activate_periodic_stream_ops_loop.body
    by_cases he : err = 0#i32
    · subst err
      cases more
      · exact (spec_ok _).mpr hm
      simp only [ite_true]
      have hi : i.val < 4294967296 := by scalar_tac
      apply spec_bind (PmStreamProof.pm_periodic_setup_write_spec v ns i)
      rintro (_ | ⟨off, val, mask⟩) hw
      · simp [hm, hi]
      · have bound : i.val < 27 := (hw off val mask rfl).1
        apply spec_bind (push_preserves_mode batch off val mask)
        rintro ⟨pushed, next⟩ hn
        dsimp only at hn
        cases pushed
        · simp [hn, hm, hi]
        · apply spec_bind (increment_saturating i)
          intro j hj
          refine (spec_ok _).mpr ⟨hn.trans hm, ?_⟩
          change 4294967296 - j.val < 4294967296 - i.val
          omega
    · simp [he, hm]
  · have h := RmGraphFfiProof.batch_empty_zero_count 0#u32
    rw [init, spec_ok] at h
    exact h.2

theorem shutdown_all_or_none (v : pma.Variant) (armed : Array U32 387#usize) (count : Usize)
    (empty triggers batch : rm_proto.Batch)
    (init : rm_proto.Batch.empty 0#u32 = ok empty)
    (writes : counter_ops.disarm_periodic_ops_loop v empty 0#u32 = ok triggers)
    (units : counter_ops.append_disarm_writes triggers armed count = ok batch) :
    batch.mode = 0#u32 := by
  have h := RmGraphFfiProof.batch_empty_zero_count 0#u32
  have t := trigger_batch_mode v empty
  rw [init, spec_ok] at h
  rw [writes, spec_ok] at t
  obtain ⟨i, _, units⟩ := bind_success units
  exact (disarm_batch_mode armed count i triggers batch units).trans (t.1.trans h.2)

theorem disarm_step (n : Usize) :
    counter_ops.disarm_remainder n ⦃ r => r.val = n.val - 61 ∧
      (r ≠ 0#usize → r.val < n.val) ∧ (n.val ≤ 61 → r = 0#usize) ⦄ := by
  unfold counter_ops.disarm_remainder CoreModels.core.num.Usize.saturating_sub
    rust_primitives.arithmetic.saturating_sub_usize
  step*
  have eq : (UScalar.saturating_sub n 61#usize).val = n.val - 61 := by
    simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits,
      Nat.max_eq_right (Nat.zero_le _), show (61#usize : Usize).bv.toNat = 61 by rfl]
    exact Nat.mod_eq_of_lt (by have := n.bv.isLt; omega)
  scalar_tac

theorem disarm_batch_terminal {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (p : profiler_ops.RmIds) (armed : Array U32 387#usize)
    (n : Usize) (empty batch reply : rm_proto.Batch) (rc : I32)
    (bound : ¬ n > counter_ops.MAX_ARMED)
    (writes : counter_ops.append_disarm_writes empty armed n = ok batch)
    (exec : counter_ops.exec_batch_ops inst os p batch true = ok (rc, final, reply))
    (terminal : rc ≠ 0#i32 ∨ n.val ≤ 61) :
    counter_ops.disarm_batches inst os p armed n empty = ok (rc, final) := by
  obtain ⟨r, rem, _, _, last⟩ := spec_imp_exists (disarm_step n)
  simp only [counter_ops.disarm_batches, bound, ite_false, counter_ops.disarm_batches_loop]
  rw [loop.eq_def]
  simp only [counter_ops.disarm_batches_loop.body, writes, bind_ok, exec, rem]
  by_cases h : rc = 0#i32
  · simp [h, last (terminal.resolve_left (by simp [h]))]
  · simp [i32_val_ne_zero h]

theorem disarm_stream_units_ops_strict {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (p : profiler_ops.RmIds) (armed : Array U32 387#usize)
    (n : Usize) (nonzero : n ≠ 0#usize) (empty batch : rm_proto.Batch) (rc : I32)
    (init : rm_proto.Batch.empty 0#u32 = ok empty)
    (writes : counter_ops.append_disarm_writes empty armed n = ok batch)
    (exec : counter_ops.disarm_batches inst os p armed n empty = ok (rc, final)) :
    batch.mode = 0#u32 ∧ counter_ops.disarm_stream_units_ops inst os p armed n = ok (rc, final) := by
  have h := RmGraphFfiProof.batch_empty_zero_count 0#u32
  rw [init, spec_ok] at h
  obtain ⟨i, _, writes⟩ := bind_success writes
  exact ⟨(disarm_batch_mode armed n i empty batch writes).trans h.2,
    by simp [counter_ops.disarm_stream_units_ops, nonzero, init, exec]⟩

abbrev SlotErrors := Array pma.SlotFailure 13#usize

def recordStep (slots : U32) (failure : pma.SlotFailure) (errors : SlotErrors) (s : Nat) : SlotErrors :=
  if slots &&& (⟨1#32 <<< s⟩ : U32) ≠ 0#u32 then
    errors.set (⟨BitVec.ofNat _ s⟩ : Usize) (PmaProof.preferFailure errors.val[s]! failure)
  else errors

def recorded (errors : SlotErrors) (slots : U32) (failure : pma.SlotFailure) : SlotErrors :=
  (List.range' 0 13).foldl (recordStep slots failure) errors

private theorem record_loop_exact (errors : SlotErrors) (slots : U32) (rc : I32)
    (seq : U32) (ioctl : Bool) (s : Usize) :
    counter_ops.record_stream_error_loop errors slots rc seq ioctl s =
      ok ((List.range' s.val (13 - s.val)).foldl (recordStep slots ⟨rc, seq, ioctl⟩) errors) := by
  unfold counter_ops.record_stream_error_loop
  rw [loop.eq_def]
  by_cases h : s < 13#usize
  · have sh : 1#u32 <<< s = ok (⟨1#32 <<< s.val⟩ : U32) := by
      simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
      split
      · rfl
      · scalar_tac
    have idx : Array.index_usize errors s ⦃ x => x = errors.val[s.val]! ⦄ := by
      step*; simp_all [global_simps]
    obtain ⟨_, idx, rfl⟩ := spec_imp_exists idx
    have upd (x : pma.SlotFailure) : Array.update errors s x = ok (errors.set s x) := by
      have u : Array.update errors s x ⦃ a => a = errors.set s x ⦄ := by step*
      obtain ⟨_, e, rfl⟩ := spec_imp_exists u
      exact e
    have inc : (s + 1#usize) ⦃ j => j.val = s.val + 1 ⦄ := by step*
    obtain ⟨j, inc, hj⟩ := spec_imp_exists inc
    have step : counter_ops.record_stream_error_loop.body slots rc seq ioctl errors s =
        ok (.cont (recordStep slots ⟨rc, seq, ioctl⟩ errors s.val, j)) := by
      have hs : (⟨BitVec.ofNat _ s.val⟩ : Usize) = s := by cases s; simp [UScalar.val]
      simp only [counter_ops.record_stream_error_loop.body, h, ite_true, sh, lift, bind_ok,
        bne_iff_ne, idx, PmaProof.pmm_prefer_error_exact, upd, inc, recordStep, hs]
      split <;> simp only [bind_ok]
    have rem : 13 - s.val = (13 - j.val) + 1 := by scalar_tac
    rw [rem, List.range'_succ, List.foldl_cons]
    simp only [step, bind_ok]
    rw [← hj]
    exact record_loop_exact _ slots rc seq ioctl j
  · have rem : 13 - s.val = 0 := by scalar_tac
    simp [counter_ops.record_stream_error_loop.body, h, rem]
termination_by 13 - s.val
decreasing_by scalar_tac

def nextSeq (seq : U32) := UScalar.saturating_add seq 1#u32

theorem record_stream_error_exact (errors : SlotErrors) (slots : U32) (rc : I32)
    (ioctl : Bool) (seq : U32) :
    counter_ops.record_stream_error errors slots rc ioctl seq =
      ok (recorded errors slots ⟨rc, nextSeq seq, ioctl⟩, nextSeq seq) := by
  have inc : CoreModels.core.num.U32.saturating_add seq 1#u32 = ok (nextSeq seq) := by rfl
  simp only [counter_ops.record_stream_error, inc, bind_ok, record_loop_exact, recorded,
    show (0#usize).val = 0 from rfl, Nat.sub_zero]

theorem program_stream_muxes_ops_exact {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32)
    (a : Array U32 32#usize) (seq available routes : U32) (dirty : counter_ops.MuxJournal) (es : SlotErrors)
    (plan : pma.stream_routes v dirty.available = ok available)
    (filter : pma.requested_routes available dirty.required = ok routes) :
    counter_ops.program_stream_muxes_ops inst os p v (g,m,a) es seq dirty =
      counter_ops.program_stream_muxes_ops_loop inst os p v g m a es seq dirty routes 0#u32 := by
  simp [counter_ops.program_stream_muxes_ops, plan, filter]

theorem mux_skip_disabled {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32)
    (a : Array U32 32#usize) (es : SlotErrors) (seq routes i j slots : U32) (dirty : counter_ops.MuxJournal)
    (bound : i < 202#u32) (step : i + 1#u32 = ok j)
    (group : counter_ops.mux_slots v i dirty.required = ok slots) (off : routes &&& slots = 0#u32) :
    counter_ops.program_stream_muxes_ops_loop.body inst p v g m a os es seq dirty routes i =
      ok (.cont (os,es,seq,dirty,routes,j)) := by
  simp only [counter_ops.program_stream_muxes_ops_loop.body, bound, group, lift, bind_ok, off]
  simp [step]

theorem mux_reprogram_preserves_preimage {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (p : profiler_ops.RmIds) (v : pma.Variant)
    (op : U32 × U32 × U32) (j : counter_ops.MuxJournal) (i : U32)
    (result : I32 × Bool × Bool)
    (pending : Array.index_usize j.pending (UScalar.cast .Usize i) = ok true)
    (write : counter_ops.write_mux inst os p v op = ok (result, final)) :
    counter_ops.program_mux inst os p v op j i = ok (result, final, j) := by
  simp only [counter_ops.program_mux, lift, bind_ok, pending, ite_true, write]
  cases result with | mk rc rest => cases rest; rfl

theorem mux_first_access {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (p : profiler_ops.RmIds) (v : pma.Variant)
    (off val mask i : U32) (j : counter_ops.MuxJournal)
    (clean : Array.index_usize j.pending (UScalar.cast .Usize i) = ok false)
    (result : (I32 × Bool × Bool) × O × counter_ops.MuxJournal)
    (run : counter_ops.program_mux inst os p v (off,val,mask) j i = ok result) :
    ∃ batch reply state rc ioctl uncertain,
      counter_ops.exec_stream_batch_ops inst os p batch counter_ops.BOUNDS =
        ok ((rc, ioctl, uncertain), state, reply) ∧ batch.count = 1#u32 ∧
      (if rc ≠ 0#i32 then result = ((rc, ioctl, false), state, j)
       else ∃ reg saved status final,
         Array.index_usize reply.ops 0#usize = ok reg ∧
         Array.update j.saved (UScalar.cast .Usize i) reg.value = ok saved ∧
         counter_ops.write_mux inst state p v (off,val,mask) = ok (status, final) ∧
         result = (status, final, { j with saved })) := by
  simp only [counter_ops.program_mux, lift, bind_ok, clean, Bool.false_eq_true, ite_false] at run
  obtain ⟨_, _, run⟩ := bind_success run
  obtain ⟨⟨_, _⟩, _, run⟩ := bind_success run
  obtain ⟨⟨_, _⟩, _, run⟩ := bind_success run
  obtain ⟨⟨_, _⟩, _, run⟩ := bind_success run
  obtain ⟨⟨⟨rc, ioctl, uncertain⟩, state, reply⟩, read, run⟩ := bind_success run
  refine ⟨_, _, _, _, _, _, read, rfl, ?_⟩
  by_cases success : rc = 0#i32
  · simp only [success, ne_eq, not_true_eq_false, ite_false] at run ⊢
    obtain ⟨reg, entry, run⟩ := bind_success run
    obtain ⟨saved, update, run⟩ := bind_success run
    obtain ⟨⟨status, final⟩, write, run⟩ := bind_success run
    exact ⟨reg, saved, status, final, entry, update, write, (by simpa using run.symm)⟩
  · rw [ite_eq_left success]
    simpa [i32_val_ne_zero success] using run.symm

theorem mux_journal {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32)
    (a : Array U32 32#usize) (es : SlotErrors) (seq routes i j slots : U32)
    (dirty saved : counter_ops.MuxJournal)
    (op : U32 × U32 × U32) (rc : I32) (ioctl uncertain : Bool)
    (bound : i < 202#u32) (step : i + 1#u32 = ok j)
    (unmarked : Array.index_usize saved.pending (UScalar.cast .Usize i) = ok false)
    (flags : Array Bool 202#usize) (update : Array.update saved.pending (UScalar.cast .Usize i) true = ok flags)
    (cnt : U32) (inc : CoreModels.core.num.U32.saturating_add saved.dirty 1#u32 = ok cnt)
    (group : counter_ops.mux_slots v i dirty.required = ok slots) (enabled : routes &&& slots ≠ 0#u32)
    (select : counter_ops.mux_op v (g,m,a) i dirty.required = ok (.Some op))
    (write : counter_ops.program_mux inst os p v op dirty i = ok ((rc,ioctl,uncertain),final,saved)) :
    counter_ops.program_stream_muxes_ops_loop.body inst p v g m a os es seq dirty routes i =
      if rc = 0#i32 then ok (.cont (final,es,seq,{ saved with dirty := cnt, pending := flags },routes,j))
      else ok (.cont (final,recorded es slots ⟨rc,nextSeq seq,ioctl⟩,nextSeq seq,
        if uncertain then { saved with dirty := cnt, pending := flags } else saved,routes &&& ~~~slots,j)) := by
  simp only [counter_ops.program_stream_muxes_ops_loop.body, bound, group, lift, bind_ok,
    bne_iff_ne.mpr enabled, ite_true, select, write]
  by_cases success : rc = 0#i32
  · simp [success, unmarked, update, inc, step]
  · cases uncertain <;> simp [i32_val_ne_zero success, unmarked, update, inc, step, record_stream_error_exact]

theorem mux_restore_mask (current saved mask : U32) :
    let restored := (current &&& ~~~mask) ||| (saved &&& mask)
    restored &&& mask = saved &&& mask ∧
    restored &&& ~~~mask = current &&& ~~~mask := by
  constructor
  · apply congrArg UScalar.mk
    change ((current.bv &&& ~~~mask.bv) ||| (saved.bv &&& mask.bv)) &&& mask.bv =
      saved.bv &&& mask.bv
    rw [BitVec.and_or_distrib_right, BitVec.and_assoc, BitVec.not_and_self]
    simp [BitVec.and_assoc]
  · apply congrArg UScalar.mk
    change ((current.bv &&& ~~~mask.bv) ||| (saved.bv &&& mask.bv)) &&& ~~~mask.bv =
      current.bv &&& ~~~mask.bv
    rw [BitVec.and_or_distrib_right]
    simp [BitVec.and_assoc]

theorem mux_clear_reverse {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32)
    (a : Array U32 32#usize) (keep i j slots off val mask old : U32)
    (dirty : counter_ops.MuxJournal)
    (first rc : I32) (ioctl uncertain : Bool)
    (bound : i > 0#u32) (step : i - 1#u32 = ok j)
    (flags : Array Bool 202#usize) (update : Array.update dirty.pending (UScalar.cast .Usize j) false = ok flags)
    (cnt : U32) (dec : CoreModels.core.num.U32.saturating_sub dirty.dirty 1#u32 = ok cnt)
    (group : counter_ops.mux_slots v j dirty.required = ok slots) (pending : Array.index_usize dirty.pending (UScalar.cast .Usize j) = ok true)
    (unused : keep &&& slots = 0#u32)
    (select : counter_ops.mux_op v (g,m,a) j dirty.required = ok (.Some (off,val,mask)))
    (saved : Array.index_usize dirty.saved (UScalar.cast .Usize j) = ok old)
    (write : counter_ops.write_mux inst os p v (off,old &&& mask,mask) = ok ((rc,ioctl,uncertain),final)) :
    counter_ops.clear_muxes_ops_loop.body inst p v g m a keep os dirty i first =
      if rc = 0#i32 then ok (.cont (final,{ dirty with dirty := cnt, pending := flags },j,first))
      else ok (.cont (final,dirty,j,if first = 0#i32 then rc else first)) := by
  simp only [counter_ops.clear_muxes_ops_loop.body, bound, group, step, lift, bind_ok,
    pending, ite_true, unused, select]
  simp [saved, write, update, dec]
  split_ifs <;> rfl

theorem program_rank_ops_exact {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (p : profiler_ops.RmIds) (v : pma.Variant) (gpcs maxTpc : U32) (rank : core.option.Option U32)
    (masks : Array U32 32#usize) (initial : Usize) (armed bases : Array U32 387#usize) (es es' : SlotErrors) (seq seq' : U32)
    (state : O) (count : Usize) (muxBits units : U32) :
    counter_ops.program_rank_ops inst os p v gpcs maxTpc masks muxBits armed es seq rank initial =
      ok ((count, units), state, bases, es', seq') ↔
    counter_ops.program_rank_ops_loop0 inst os p v gpcs maxTpc masks muxBits armed es seq rank
      initial 0#u32 0#u32 = ok (state, bases, es', seq', count, units) := by
  unfold counter_ops.program_rank_ops
  constructor
  · intro h
    obtain ⟨⟨s, a, e, q, n, u⟩, run, result⟩ := bind_success h
    simp at result
    grind
  · intro run
    simp [run]

private theorem slot_shift (slot : U32) (h : slot < 13#u32) :
    1#u32 <<< slot = ok (⟨1#32 <<< slot.val⟩ : U32) := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
  split
  · rfl
  · scalar_tac

private theorem enabled_bit (mux slot : U32)
    (enabled : mux &&& (⟨1#32 <<< slot.val⟩ : U32) ≠ 0#u32) :
    mux.bv &&& (1#32 <<< slot.val) = (1#32 <<< slot.val) := by
  change mux.bv &&& BitVec.twoPow 32 slot.val = _
  rw [BitVec.and_twoPow]
  split
  · rfl
  · rename_i off
    apply False.elim
    apply enabled
    change (⟨mux.bv &&& BitVec.twoPow 32 slot.val⟩ : U32) = _
    rw [BitVec.and_twoPow, ite_eq_right off]
    rfl

private theorem unit_loop_subset {O : Type} (inst : counter_ops.CounterOs O)
    (p : profiler_ops.RmIds) (v : pma.Variant) (gpcs maxTpc : U32) (rank : core.option.Option U32)
    (masks : Array U32 32#usize) (mux : U32) (os : O) (armed : Array U32 387#usize)
    (es es' : SlotErrors) (seq seq' : U32) (n : Usize) (bits slot : U32) (final : O) (bases : Array U32 387#usize)
    (count : Usize) (units : U32) (inv : mux.bv &&& bits.bv = bits.bv)
    (run : counter_ops.program_rank_ops_loop0 inst os p v gpcs maxTpc masks mux
      armed es seq rank n bits slot = ok (final, bases, es', seq', count, units)) :
    mux.bv &&& units.bv = units.bv := by
  unfold counter_ops.program_rank_ops_loop0 at run
  rw [loop.eq_def] at run
  obtain ⟨r, body, tail⟩ := bind_success run
  dsimp only [counter_ops.program_rank_ops_loop0.body] at body
  split at body
  · rename_i bound
    have next : ∀ (state : O) (variant : pma.Variant) (a : Array U32 387#usize) (e : SlotErrors) (q : U32) (k : Usize) (u : U32),
        mux.bv &&& u.bv = u.bv →
        (do let j ← slot + 1#u32; ok (ControlFlow.cont (state, variant, a, e, q, k, u, j))) = ok r →
        mux.bv &&& units.bv = units.bv := by
      intro state variant a e q k u subset advance
      obtain ⟨j, inc, eq⟩ := bind_success advance
      simp only [RustM.ok.injEq] at eq
      subst r
      have add := @UScalar.add_equiv .U32 slot 1#u32
      simp only [inc, RustM.match.ok] at add
      have decrease : 13 - j.val < 13 - slot.val := by scalar_tac
      exact unit_loop_subset inst p variant gpcs maxTpc rank masks mux state a e es' q seq' k u j final bases count units subset tail
    simp only [slot_shift slot bound, lift, bind_ok] at body
    split at body
    · exact next _ _ _ _ _ _ _ inv body
    rename_i enabled
    obtain ⟨_, _, body⟩ := bind_success body
    obtain ⟨⟨v1, haveTpc, g, t⟩, _, body⟩ := bind_success body
    cases haveTpc
    · exact next os v1 armed es seq n bits inv body
    obtain ⟨unit, _, body⟩ := bind_success body
    rcases unit with _ | ⟨base, profile, tag⟩
    · exact next os v1 armed es seq n bits inv body
    obtain ⟨_, _, body⟩ := bind_success body
    obtain ⟨_, _, body⟩ := bind_success body
    obtain ⟨⟨⟨rc, ioctl, uncertain⟩, state, reply⟩, _, body⟩ := bind_success body
    obtain ⟨⟨o, a, e, q, k, u⟩, update, body⟩ := bind_success body
    apply next o v1 a e q k u _ body
    by_cases good : rc = 0#i32
    · by_cases room : n < counter_ops.MAX_ARMED
      · simp only [good, bne_self_eq_false, Bool.false_eq_true, ite_false, room, ite_true] at update
        obtain ⟨⟨a', k', u'⟩, added, update⟩ := bind_success update
        obtain ⟨_, _, added⟩ := bind_success added
        obtain ⟨_, _, added⟩ := bind_success added
        change ok (state, a', es, seq, k', u') = ok (o, a, e, q, k, u) at update
        simp only [RustM.ok.injEq, Prod.mk.injEq] at added update
        rw [← update.2.2.2.2.2, ← added.2.2]
        change mux.bv &&& (bits.bv ||| (1#32 <<< slot.val)) = _
        rw [BitVec.and_or_distrib_left, inv, enabled_bit mux slot enabled]
        rfl
      · simp [good, room] at update
        rw [← update.2.2.2.2.2]
        exact inv
    · simp only [bne_iff_ne.mpr good, ite_true] at update
      obtain ⟨⟨errs, nextSeq'⟩, _, update⟩ := bind_success update
      obtain ⟨⟨state', bases', count'⟩, _, update⟩ := bind_success update
      change ok (state', bases', errs, nextSeq', count', bits) = ok (o, a, e, q, k, u) at update
      simp only [RustM.ok.injEq, Prod.mk.injEq] at update
      rw [← update.2.2.2.2.2]
      exact inv
  · simp at body
    subst r
    simp at tail
    obtain ⟨_, _, _, _, _, rfl⟩ := tail
    exact inv
termination_by 13 - slot.val
decreasing_by exact decrease

theorem program_rank_ops_subset {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (p : profiler_ops.RmIds) (v : pma.Variant) (gpcs maxTpc : U32) (rank : core.option.Option U32)
    (masks : Array U32 32#usize) (initial : Usize) (armed bases : Array U32 387#usize) (es es' : SlotErrors) (seq seq' : U32)
    (count : Usize) (mux units : U32)
    (run : counter_ops.program_rank_ops inst os p v gpcs maxTpc masks mux armed es seq rank initial =
      ok ((count, units), final, bases, es', seq')) : mux.bv &&& units.bv = units.bv := by
  rw [program_rank_ops_exact] at run
  exact unit_loop_subset inst p v gpcs maxTpc rank masks mux os armed es es' seq seq' initial 0#u32 0#u32
    final bases count units (by change mux.bv &&& 0#32 = 0#32; simp) run

theorem disarm_batch_continue {O : Type} (inst : counter_ops.CounterOs O)
    (os next : O) (p : profiler_ops.RmIds) (armed : Array U32 387#usize)
    (n : Usize) (initial batch reply empty : rm_proto.Batch)
    (bound : ¬ n > counter_ops.MAX_ARMED) (large : 61 < n.val)
    (writes : counter_ops.append_disarm_writes initial armed n = ok batch)
    (exec : counter_ops.exec_batch_ops inst os p batch true = ok (0#i32, next, reply))
    (init : rm_proto.Batch.empty 0#u32 = ok empty) :
    ∃ r : Usize, r.val + 61 = n.val ∧ r.val < n.val ∧
      counter_ops.disarm_batches inst os p armed n initial =
        counter_ops.disarm_batches inst next p armed r empty := by
  obtain ⟨r, rem, eq, _, _⟩ := spec_imp_exists (disarm_step n)
  have nz : r ≠ 0#usize := by scalar_tac
  have small : ¬ r > counter_ops.MAX_ARMED := by scalar_tac
  refine ⟨r, by omega, by omega, ?_⟩
  simp only [counter_ops.disarm_batches, bound, small, ite_false, counter_ops.disarm_batches_loop]
  rw [loop.eq_def]
  simp [counter_ops.disarm_batches_loop.body, writes, exec, rem, nz, init]

theorem disarm_pass_bound (n : Usize) (bound : n ≤ counter_ops.MAX_ARMED) :
    (n.val + 60) / 61 ≤ 7 ∧ 2 * min 61 n.val + 2 ≤ 124 := by
  unfold counter_ops.MAX_ARMED at bound
  scalar_tac

private theorem rank_loop_subset {O : Type} (inst : counter_ops.CounterOs O)
    (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32) (a : Array U32 32#usize)
    (mux required : U32) (os : O) (armed : Array U32 387#usize) (es : SlotErrors)
    (seq : U32) (n : Usize) (rank complete : U32)
    (final : O) (bases : Array U32 387#usize) (errors : SlotErrors) (q : U32) (count : Usize) (units : U32)
    (inv : mux.bv &&& complete.bv = complete.bv)
    (run : counter_ops.program_stream_units_ops_loop inst os p v g m a mux required armed es seq n rank complete =
      ok (final,bases,errors,q,count,units)) : mux.bv &&& units.bv = units.bv := by
  unfold counter_ops.program_stream_units_ops_loop at run
  rw [loop.eq_def] at run
  obtain ⟨r,body,tail⟩ := bind_success run
  dsimp only [counter_ops.program_stream_units_ops_loop.body] at body
  have subset (x : U32) : mux.bv &&& (complete.bv &&& x.bv) = (complete.bv &&& x.bv) := by
    rw [← BitVec.and_assoc, inv]
  split at body
  · rename_i bound
    obtain ⟨sel,_,body⟩ := bind_success body
    split at body
    split at body
    · simp at body; subst r; simp at tail; exact tail.2.2.2.2.2 ▸ inv
    obtain ⟨o,_,body⟩ := bind_success body
    obtain ⟨absent,_,body⟩ := bind_success body
    split at body
    · simp at body; subst r; simp at tail; exact tail.2.2.2.2.2 ▸ inv
    all_goals
      obtain ⟨_,_,body⟩ := bind_success body
      obtain ⟨⟨⟨k,confirmed⟩,state,arr,err,j⟩,_,body⟩ := bind_success body
      simp only [lift, bind_ok] at body
      have keep := subset (confirmed ||| ~~~sel)
      by_cases req : required = 0#u32
      · simp [req] at body; subst r; simp at tail; exact tail.2.2.2.2.2 ▸ keep
      simp [req] at body
      split at body
      case isFalse => simp at body; subst r; simp at tail; exact tail.2.2.2.2.2 ▸ keep
      obtain ⟨next,add,body⟩ := bind_success body
      apply RustM.ok_injective at body
      subst r
      have inc := @UScalar.add_equiv .U32 rank 1#u32
      simp only [add, RustM.match.ok] at inc
      have decrease : 192 - next.val < 192 - rank.val := by scalar_tac
      exact rank_loop_subset inst p v g m a mux required state arr err j k next _
        final bases errors q count units keep tail
  · simp at body; subst r; simp at tail; exact tail.2.2.2.2.2 ▸ inv
termination_by 192 - rank.val
decreasing_by all_goals exact decrease

theorem program_stream_units_ops_subset {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32)
    (a : Array U32 32#usize) (mux required : U32) (armed bases : Array U32 387#usize)
    (es errors : SlotErrors) (seq q : U32) (count : Usize) (units : U32)
    (run : counter_ops.program_stream_units_ops inst os p v g m a mux required armed es seq =
      ok ((count,units),final,bases,errors,q)) : mux.bv &&& units.bv = units.bv := by
  unfold counter_ops.program_stream_units_ops at run
  obtain ⟨⟨s,b,e,j,k,u⟩,loopRun,eq⟩ := bind_success run
  simp at eq
  have h := rank_loop_subset inst p v g m a mux required os armed es seq 0#usize 0#u32 mux
    s b e j k u (by simp) loopRun
  grind

private def streamTpc (v : pma.Variant) (phys t : U32) :=
  match v with | .Hopper | .Gb100 | .Gb202 | .Gb20b => phys | _ => t

-- Each selected unit consumes at most one entry of the shared journal.
theorem program_stream_unit_checked {O : Type} (inst : counter_ops.CounterOs O)
    (os os' : O) (p : profiler_ops.RmIds) (v : pma.Variant) (gpcs maxTpc : U32) (rank : core.option.Option U32)
    (masks : Array U32 32#usize) (armed : Array U32 387#usize) (es : SlotErrors) (seq : U32) (ioctl uncertain : Bool) (n : Usize)
    (muxBits bits slot gpc tpc base profile tag : U32) (empty batch reply : rm_proto.Batch) (rc : I32)
    (inRange : slot < 13#u32) (room : n.val < 387)
    (enabled : muxBits &&& (⟨1#32 <<< slot.val⟩ : U32) ≠ 0#u32)
    (selected : (do
      let group ← pma.pmm_stream_slot_tpc slot
      match group with
      | .None => ok (true, 0#u32, 0#u32)
      | .Some index =>
        let target ← core.option.Option.unwrap_or rank index
        let unit ← pma.pmm_stream_tpc_slot gpcs maxTpc masks target
        match unit with
        | .None => ok (false, 0#u32, 0#u32)
        | .Some triple => let (g, phys, t) := triple; ok (true, g, streamTpc v phys t)) = ok (true, gpc, tpc))
    (unit : pma.pmm_stream_unit v gpc tpc slot = ok (.Some (base, profile, tag)))
    (init : rm_proto.Batch.empty 0#u32 = ok empty)
    (writes : counter_ops.program_rank_ops_loop0_loop0 v base profile tag empty 0#u32 true = ok batch)
    (exec : counter_ops.exec_stream_batch_ops inst os p batch counter_ops.BOUNDS = ok ((rc, ioctl, uncertain), os', reply)) :
    counter_ops.program_rank_ops_loop0.body inst p gpcs maxTpc masks muxBits rank os v armed es seq n bits slot
      ⦃ r => batch.mode = 0#u32 ∧ match r with
        | .done _ => False
        | .cont (state, chip, bases, es', seq', count, units, next) =>
          chip = v ∧
          es' = (if rc = 0#i32 then es else recorded es ⟨1#32 <<< slot.val⟩ ⟨rc, nextSeq seq, ioctl⟩) ∧
          seq' = (if rc = 0#i32 then seq else nextSeq seq) ∧
          state = os' ∧ next.val = slot.val + 1 ∧ count.val ≤ 387 ∧
          (count.val = n.val + 1 ↔ rc = 0#i32 ∨ uncertain = true) ∧
          (rc = 0#i32 → bases = armed.set n base ∧ units.bv = bits.bv ||| (1#32 <<< slot.val)) ∧
          (rc ≠ 0#i32 → units = bits ∧
            if uncertain then bases = armed.set n base else bases = armed ∧ count = n) ⦄ := by
  have h := RmGraphFfiProof.batch_empty_zero_count 0#u32
  have m := unit_batch_mode v base profile tag empty
  rw [init, spec_ok] at h
  rw [writes, spec_ok] at m
  have mode := m.trans h.2
  have hn : n < counter_ops.MAX_ARMED := by unfold counter_ops.MAX_ARMED; scalar_tac
  unfold counter_ops.program_rank_ops_loop0.body
  simp only [inRange, ite_true, slot_shift slot inRange, bind_ok, lift, enabled, ite_false]
  obtain ⟨group, hg, rest⟩ := bind_success selected
  cases group with
  | none =>
    simp at rest
    obtain ⟨rfl, rfl⟩ := rest
    simp only [hg, bind_ok, ite_true, init, hn]
    by_cases good : rc = 0#i32
    · simp [good, unit, writes, exec]; step*
    · cases uncertain <;> simp [good, i32_val_ne_zero good, unit, writes, exec, record_stream_error_exact] <;> step*
  | some index =>
    obtain ⟨target, hu, rest⟩ := bind_success rest
    obtain ⟨result, ht, rest⟩ := bind_success rest
    rcases result with _ | ⟨g, phys, t⟩
    · simp at rest
    simp at rest
    obtain ⟨rfl, rfl⟩ := rest
    simp only [hg, hu, ht, bind_ok]
    apply spec_bind (Pₘ := fun x => x = (v, true, g, streamTpc v phys t))
    · cases v <;> simp [streamTpc]
    rintro _ rfl
    simp only [ite_true, init, hn]
    by_cases good : rc = 0#i32
    · simp [good, unit, writes, exec]; step*
    · cases uncertain <;> simp [good, i32_val_ne_zero good, unit, writes, exec, record_stream_error_exact] <;> step*

-- Parameterize the hardware response by the exact trigger and disarm batch issued.
-- No success assumption is made about the ioctl or any register status.
theorem disarm_periodic_ops_strict {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (p : profiler_ops.RmIds) (v : pma.Variant) (armed : Array U32 387#usize)
    (n : Usize) (empty triggers batch : rm_proto.Batch) (rc : I32)
    (init : rm_proto.Batch.empty 0#u32 = ok empty)
    (writes : counter_ops.disarm_periodic_ops_loop v empty 0#u32 = ok triggers)
    (supported : triggers.count ≠ 0#u32)
    (units : counter_ops.append_disarm_writes triggers armed n = ok batch)
    (exec : counter_ops.disarm_batches inst os p armed n triggers = ok (rc, final)) :
    batch.mode = 0#u32 ∧ counter_ops.disarm_periodic_ops inst os p v armed n = ok (rc, final) := by
  exact ⟨shutdown_all_or_none v armed n empty triggers batch init writes units,
    by simp [counter_ops.disarm_periodic_ops, init, writes, supported, exec]⟩

theorem client_stop_periodic_ops_dirty {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client : counter_ops.ClientState) (v : pma.Variant) (p : profiler_ops.RmIds)
    (rc : I32) (idle : client.stream.streaming = false) (dirty : client.stream.trigger_dirty = true)
    (programmed : client.programmed = .Some v) (prof : counter_ops.client_profiler client.root = ok p)
    (retry : counter_ops.disarm_periodic_ops inst os p v client.armed_bases client.armed_count =
      ok (rc, final)) :
    counter_ops.client_stop_periodic_ops inst os client =
      ok (rc, final, if rc = 0#i32 then { client with armed_count := 0#usize, stream := { client.stream with trigger_dirty := false } } else client) := by
  by_cases good : rc = 0#i32
  · simp [counter_ops.client_stop_periodic_ops, idle, dirty, programmed, prof, retry, good]
  · simp [counter_ops.client_stop_periodic_ops, idle, dirty, programmed, prof, retry, good, i32_val_ne_zero good]

def zeroWrite (b : rm_proto.Batch) (addr : Nat) : Prop :=
  ∃ k, k < b.count.val ∧ ∃ h : k < b.ops.val.length,
    let op := b.ops.val[k]'h
    op.op = 1#u8 ∧ op.offset.val = addr ∧ op.value = 0#u32 ∧ op.mask = core.num.U32.MAX

theorem append_zero (b : rm_proto.Batch) (off : U32) (room : b.count.val < 124) :
    counter_ops.push_write_ops b off 0#u32 core.num.U32.MAX ⦃ r =>
      r.2.count.val = b.count.val + 1 ∧ r.2.mode = b.mode ∧
      zeroWrite r.2 off.val ∧ ∀ a, zeroWrite b a → zeroWrite r.2 a ⦄ := by
  unfold counter_ops.push_write_ops
  have ix : (UScalar.cast .Usize b.count).val = b.count.val := by scalar_tac
  have small : ¬ UScalar.cast .Usize b.count ≥ 124#usize := by scalar_tac
  simp only [lift, bind_ok, small, ite_false]
  apply spec_bind (show pma.RegOp.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄ by
    unfold pma.RegOp.Insts.CoreDefaultDefault.default
    simp [core.U32.Insts.CoreDefaultDefault.default, core.U8.Insts.CoreDefaultDefault.default])
  intro ro _
  step
  apply spec_bind (increment_saturating b.count)
  intro n hn
  have eq : n.val = b.count.val + 1 := by omega
  simp only [spec_ok, eq, true_and]
  constructor
  · refine ⟨b.count.val, by simp [eq], by simp; omega, ?_⟩
    simp_all [Array.set_val_eq]
  · rintro a ⟨k,hk,h,prior⟩
    refine ⟨k, by simp [eq]; omega, by simp; omega, ?_⟩
    simp_all [Array.set_val_eq, Ne.symm (Nat.ne_of_lt hk)]

abbrev Banks := Array U32 387#usize
/-- Enumerate selected bases in hardware slot order, independently of the journal. -/
def expectedBanks (mask : U32) (base : Nat → U32) : Nat → List U32
  | 0 => []
  | k+1 => expectedBanks mask base k ++ (if mask.bv.getLsbD k then [base k] else [])

private theorem slotOn (mask i : U32) (bound : i < 13#u32) :
    mask &&& (⟨1#32 <<< i.val⟩ : U32) ≠ 0#u32 ↔ mask.bv.getLsbD i.val = true := by
  change (⟨mask.bv &&& BitVec.twoPow 32 i.val⟩ : U32) ≠ ⟨0#32⟩ ↔ _
  rw [BitVec.and_twoPow]
  split
  · rename_i h
    have nz : BitVec.twoPow 32 i.val ≠ 0#32 := by
      intro eq
      have t := BitVec.getLsbD_twoPow (w := 32) i.val i.val
      rw [eq] at t
      simp [show i.val < 32 by scalar_tac] at t
    exact iff_of_true (fun e => nz (congrArg UScalar.bv e)) h
  · simp_all

def rankReady {O : Type} (inst : counter_ops.CounterOs O) (p : profiler_ops.RmIds)
    (v : pma.Variant) (gpcs maxTpc : U32) (masks : Array U32 32#usize) (rank mask : U32)
    (state : Nat → O) (base : Nat → U32) :=
  (∀ j, 13 ≤ j → mask.bv.getLsbD j = false) ∧
  ∀ slot : U32, slot < 13#u32 →
    if mask.bv.getLsbD slot.val then
      ∃ gpc tpc profile tag empty batch reply ioctl uncertain,
        (do
          let group ← pma.pmm_stream_slot_tpc slot
          match group with
          | .None => ok (true, 0#u32, 0#u32)
          | .Some _ =>
            let unit ← pma.pmm_stream_tpc_slot gpcs maxTpc masks rank
            match unit with
            | .None => ok (false, 0#u32, 0#u32)
            | .Some triple => let (g, phys, t) := triple; ok (true, g, streamTpc v phys t)) = ok (true,gpc,tpc) ∧
        pma.pmm_stream_unit v gpc tpc slot = ok (.Some (base slot.val,profile,tag)) ∧
        rm_proto.Batch.empty 0#u32 = ok empty ∧
        counter_ops.program_rank_ops_loop0_loop0 v (base slot.val) profile tag empty 0#u32 true = ok batch ∧
        counter_ops.exec_stream_batch_ops inst (state slot.val) p batch counter_ops.BOUNDS =
          ok ((0#i32,ioctl,uncertain),state (slot.val+1),reply)
    else state (slot.val+1) = state slot.val

private theorem expectedBanks_mono (mask : U32) (base : Nat → U32) {i j : Nat} (le : i ≤ j) :
    (expectedBanks mask base i).length ≤ (expectedBanks mask base j).length := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [expectedBanks,List.length_append]; omega

private theorem rank_complete {O : Type} (inst : counter_ops.CounterOs O)
    (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32) (a : Array U32 32#usize)
    (rank mask : U32) (state : Nat → O) (base : Nat → U32)
    (ready : rankReady inst p v g m a rank mask state base)
    (prior : List U32) (space : prior.length + (expectedBanks mask base 13).length ≤ 387)
    (armed : Banks) (es : SlotErrors) (q : U32) (n : Usize) (bits slot : U32)
    (idx : slot.val ≤ 13)
    (len : n.val = prior.length + (expectedBanks mask base slot.val).length)
    (pre : armed.val.take n.val = prior ++ expectedBanks mask base slot.val)
    (flags : ∀ k < 32, bits.bv.getLsbD k = (decide (k < slot.val) && mask.bv.getLsbD k))
    (final : O) (bases : Banks) (es' : SlotErrors) (q' : U32) (count : Usize) (units : U32)
    (run : counter_ops.program_rank_ops_loop0 inst (state slot.val) p v g m a mask
      armed es q (.Some rank) n bits slot = ok (final,bases,es',q',count,units)) :
    final = state 13 ∧ units = mask ∧ count.val = prior.length + (expectedBanks mask base 13).length ∧
    bases.val.take count.val = prior ++ expectedBanks mask base 13 := by
  unfold counter_ops.program_rank_ops_loop0 at run
  rw [loop.eq_def] at run
  obtain ⟨r, body, tail⟩ := bind_success run
  by_cases bound : slot < 13#u32
  case neg =>
    have last : slot.val = 13 := by scalar_tac
    have eq : bits.bv = mask.bv := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [flags j hj,last]
      by_cases lt : j < 13
      · simp [lt]
      · simp [ready.1 j (by omega)]
    simp only [counter_ops.program_rank_ops_loop0.body,bound,ite_false,RustM.ok.injEq] at body
    subst r
    simp at tail
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := tail
    rw [last] at len pre ⊢
    exact ⟨rfl, UScalar.eq_of_val_eq (congrArg BitVec.toNat eq),len,pre⟩
  have desc := ready.2 slot bound
  have lt : slot.val < 13 := by scalar_tac
  by_cases onBit : mask.bv.getLsbD slot.val = true
  case neg =>
    have off := not_not.mp (mt (slotOn mask slot bound).mp onBit)
    simp only [onBit] at desc
    simp only [counter_ops.program_rank_ops_loop0.body,bound,ite_true,slot_shift slot bound,lift,bind_ok,off] at body
    obtain ⟨next,inc,eq⟩ := bind_success body
    apply RustM.ok_injective at eq
    subst r
    have add := @UScalar.add_equiv .U32 slot 1#u32
    simp only [inc, RustM.match.ok] at add
    have step : next.val = slot.val + 1 := by scalar_tac
    have decrease : 13 - next.val < 13 - slot.val := by omega
    refine rank_complete inst p v g m a rank mask state base ready prior space armed es q n bits next
      (by omega) ?_ ?_ ?_ final bases es' q' count units ?_
    · simp [step,expectedBanks,onBit,len]
    · simp [step,expectedBanks,onBit,pre]
    · intro j hj
      rw [flags j hj,step]
      by_cases same : j = slot.val
      · simp [same,onBit]
      · simp only [show (j < slot.val + 1) = (j < slot.val) by simp; omega]
    · rw [step,desc]; exact tail
  simp only [onBit,ite_true] at desc
  obtain ⟨x,y,prof,tag,empty,batch,reply,ioctl,uncertain,sel,unit,init,writes,exec⟩ := desc
  have room : n.val < 387 := by
    have small := expectedBanks_mono mask base (show slot.val+1 ≤ 13 by omega)
    rw [expectedBanks,ite_eq_left onBit,List.length_append,List.length_singleton] at small
    omega
  have checked := program_stream_unit_checked inst (state slot.val) (state (slot.val+1)) p v g m (.Some rank)
    a armed es q ioctl uncertain n mask bits slot x y (base slot.val) prof tag empty batch reply 0#i32 bound
    room ((slotOn mask slot bound).mpr onBit) (by simpa [CoreModels.core.option.Option.unwrap_or] using sel)
    unit init writes exec
  dsimp only at body
  rw [body,spec_ok] at checked
  rcases r with ⟨s,chip,b,e,j,k,u,next⟩ | result
  · obtain ⟨_,chipEq,_,_,rfl,step,_,added,success,_⟩ := checked
    subst chip
    obtain ⟨rfl,orBit⟩ := success rfl
    have advance := added.mpr (.inl rfl)
    have decrease : 13 - next.val < 13 - slot.val := by omega
    refine rank_complete inst p v g m a rank mask state base ready prior space (armed.set n (base slot.val)) e j k u next
      (by omega) ?_ ?_ ?_ final bases es' q' count units ?_
    · simp [step,expectedBanks,onBit,advance,len,Nat.add_assoc]
    · rw [advance,Array.set_val_eq,List.take_succ_eq_append_getElem (by simpa),
        List.take_set_of_le (by omega),List.getElem_set_self,pre]
      simp [step,expectedBanks,onBit]
    · intro i hi
      rw [orBit,BitVec.getLsbD_or,flags i hi,step]
      change (_ || (BitVec.twoPow 32 slot.val).getLsbD i) = _
      rw [BitVec.getLsbD_twoPow]
      by_cases same : i = slot.val
      · simp [same,onBit,show slot.val < 32 by omega]
      · simp [Ne.symm same,show (i < slot.val+1) = (i < slot.val) by simp; omega]
    · rw [step]; exact tail
  · exact False.elim checked.2
termination_by 13 - slot.val
decreasing_by all_goals exact decrease

def rankMask (mux : U32) (r : Nat) := if r = 0 then mux else mux &&& 15#u32

def deviceBanks (mux : U32) (base : Nat → Nat → U32) : Nat → List U32
  | 0 => []
  | r+1 => deviceBanks mux base r ++ expectedBanks (rankMask mux r) (base r) 13

private theorem deviceBanks_mono (mux : U32) (base : Nat → Nat → U32) {i j : Nat} (le : i ≤ j) :
    (deviceBanks mux base i).length ≤ (deviceBanks mux base j).length := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [deviceBanks,List.length_append]; omega

/-- A dense active topology with room for all descriptors and successful RM
    replies in issue order. Rank zero includes the peripheral banks. -/
structure ReadyPlan {O : Type} (inst : counter_ops.CounterOs O)
    (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32) (a : Array U32 32#usize)
    (mux : U32) (ranks : Nat) (state : Nat → Nat → O) (base : Nat → Nat → U32) : Prop where
  nonempty : 0 < ranks
  bound : ranks ≤ 192
  space : (deviceBanks mux base ranks).length ≤ 387
  topology : ∀ r : U32, 0 < r.val → r.val < 192 →
    ∃ o, pma.pmm_stream_tpc_slot g m a r = ok o ∧
      (r.val < ranks ↔ rankMask mux r.val ≠ 0#u32 ∧ o ≠ .None)
  replies : ∀ r : U32, r.val < ranks →
    rankReady inst p v g m a r (rankMask mux r.val) (state r.val) (base r.val) ∧
    state (r.val+1) 0 = state r.val 13

private theorem finish_mask (mux sel : U32) : mux &&& (sel ||| ~~~sel) = mux := by
  apply UScalar.eq_of_val_eq
  change (mux.bv &&& (sel.bv ||| ~~~sel.bv)).toNat = _
  rw [BitVec.or_not_self,BitVec.and_allOnes]; rfl

private theorem all_ranks {O : Type} (inst : counter_ops.CounterOs O)
    (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32) (a : Array U32 32#usize)
    (mux required : U32) (req : required ≠ 0#u32)
    (ranks : Nat) (state : Nat → Nat → O) (base : Nat → Nat → U32)
    (plan : ReadyPlan inst p v g m a mux ranks state base)
    (armed : Banks) (es : SlotErrors) (q : U32) (n : Usize) (r : U32)
    (idx : r.val ≤ ranks) (len : n.val = (deviceBanks mux base r.val).length)
    (pre : armed.val.take n.val = deviceBanks mux base r.val)
    (final : O) (bases : Banks) (es' : SlotErrors) (q' : U32) (count : Usize) (units : U32)
    (run : counter_ops.program_stream_units_ops_loop inst (state r.val 0) p v g m a mux required
      armed es q n r mux = ok (final,bases,es',q',count,units)) :
    units = mux ∧ count.val = (deviceBanks mux base ranks).length ∧
    bases.val.take count.val = deviceBanks mux base ranks := by
  unfold counter_ops.program_stream_units_ops_loop at run
  rw [loop.eq_def] at run
  obtain ⟨x,body,tail⟩ := bind_success run
  dsimp only [counter_ops.program_stream_units_ops_loop.body] at body
  have endNow (last : r.val = ranks)
      (eq : ok (ControlFlow.done (state r.val 0,armed,es,q,n,mux)) = (ok x : RustM _)) :
      units = mux ∧ count.val = (deviceBanks mux base ranks).length ∧
      bases.val.take count.val = deviceBanks mux base ranks := by
    apply RustM.ok_injective at eq
    subst x
    simp at tail
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := tail
    rw [← last]
    exact ⟨rfl,len,pre⟩
  split at body
  case isFalse =>
    have := plan.bound
    exact endNow (by scalar_tac) body
  rename_i bound
  let sel := rankMask mux r.val
  have pick : (if r = 0#u32 then ok mux else ok (mux &&& 15#u32)) = ok sel := by
    simp [sel,rankMask]; split_ifs <;> first | rfl | scalar_tac
  rw [pick,bind_ok] at body
  split at body
  case' isTrue positive =>
    obtain ⟨o,read,active⟩ := plan.topology r (by scalar_tac) (by scalar_tac)
    split at body
    · exact endNow (by have off : ¬ r.val < ranks := fun h => (active.mp h).1 (by assumption); omega) body
    rw [read,bind_ok] at body
    cases o <;> simp only [CoreModels.core.option.Option.is_none,CoreModels.core.option.Option.is_some,bind_ok] at body
    · exact endNow (by have off : ¬ r.val < ranks := fun h => (active.mp h).2 rfl; omega) (by simpa using body)
    have inside : r.val < ranks := active.mpr ⟨by assumption,by simp⟩
  case' isFalse => have inside : r.val < ranks := by have := plan.nonempty; scalar_tac
  all_goals
    simp at body
    obtain ⟨⟨⟨k,confirmed⟩,s,b,e,j⟩,issue,done⟩ := bind_success body
    rw [program_rank_ops_exact] at issue
    obtain ⟨ready,nextState⟩ := plan.replies r inside
    have room := (deviceBanks_mono mux base (show r.val + 1 ≤ ranks by omega)).trans plan.space
    rw [deviceBanks,List.length_append] at room
    obtain ⟨returned,eq,advance,recorded⟩ := rank_complete inst p v g m a r sel (state r.val)
      (base r.val) ready (deviceBanks mux base r.val) room armed es q n 0#u32 0#u32
      (by decide) (by simpa [expectedBanks]) (by simpa [expectedBanks]) (by simp) s b e j k confirmed issue
    subst confirmed
    simp [lift,finish_mask] at done
    obtain ⟨next,add,eq⟩ := bind_success done
    apply RustM.ok_injective at eq
    subst x
    have inc := @UScalar.add_equiv .U32 r 1#u32
    simp only [add,RustM.match.ok] at inc
    have step : next.val = r.val + 1 := by scalar_tac
    have decrease : ranks - next.val < ranks - r.val := by omega
    refine all_ranks inst p v g m a mux required req ranks state base plan b e j k next
      (by omega) ?_ ?_ final bases es' q' count units ?_
    · rw [step,deviceBanks,List.length_append]; exact advance
    · rw [step,deviceBanks]; exact recorded
    · rw [step,nextState,← returned]; exact tail
termination_by ranks - r.val
decreasing_by all_goals exact decrease

theorem program_stream_units_ops_complete {O : Type} (inst : counter_ops.CounterOs O)
    (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32) (a : Array U32 32#usize)
    (mux required : U32) (req : required ≠ 0#u32)
    (ranks : Nat) (state : Nat → Nat → O) (base : Nat → Nat → U32)
    (plan : ReadyPlan inst p v g m a mux ranks state base)
    (armed : Banks) (es : SlotErrors) (q : U32)
    (final : O) (bases : Banks) (es' : SlotErrors) (q' : U32) (count : Usize) (units : U32)
    (run : counter_ops.program_stream_units_ops inst (state 0 0) p v g m a mux required armed es q =
      ok ((count,units),final,bases,es',q')) :
    units = mux ∧ count.val = (deviceBanks mux base ranks).length ∧
    bases.val.take count.val = deviceBanks mux base ranks := by
  unfold counter_ops.program_stream_units_ops at run
  obtain ⟨⟨s,b,e,j,k,u⟩,loopRun,eq⟩ := bind_success run
  simp at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  exact all_ranks inst p v g m a mux required req ranks state base plan armed es q 0#usize 0#u32
    (Nat.zero_le _) rfl (by simp [deviceBanks]) _ _ _ _ _ _ loopRun


def cleared (b : rm_proto.Batch) (armed : Banks) (j : Nat) :=
  zeroWrite b (armed.val[j]!.val + 156) ∧ zeroWrite b (armed.val[j]!.val + 264)

def addressable (armed : Banks) (n : Usize) :=
  ∀ j < n.val, armed.val[j]!.val + 264 < 2^32

theorem append_disarm_exact (armed : Banks) (n : Usize) (initial : rm_proto.Batch)
    (bound : n.val ≤ 387) (valid : addressable armed n) (space : initial.count.val ≤ 2) :
    counter_ops.append_disarm_writes initial armed n ⦃ b =>
      b.mode = initial.mode ∧ b.count.val = initial.count.val + 2 * min 61 n.val ∧
      ∀ j, n.val - 61 ≤ j → j < n.val → cleared b armed j ⦄ := by
  unfold counter_ops.append_disarm_writes
  apply spec_bind (disarm_step n)
  rintro r ⟨rem,_,_⟩
  unfold counter_ops.append_disarm_writes_loop
  apply loop.spec_decr_nat (fun s => n.val - s.2.val)
    (fun s => r.val ≤ s.2.val ∧ s.2.val ≤ n.val ∧ s.1.mode = initial.mode ∧
      s.1.count.val = initial.count.val + 2 * (s.2.val - r.val) ∧
      ∀ j, r.val ≤ j → j < s.2.val → cleared s.1 armed j)
  · rintro ⟨b,i⟩ ⟨lo,hi,mode,len,prior⟩
    dsimp only at lo hi mode len prior
    unfold counter_ops.append_disarm_writes_loop.body
    by_cases lt : i < n
    · have small : i < counter_ops.MAX_ARMED := by unfold counter_ops.MAX_ARMED; scalar_tac
      have ilt : i.val < n.val := by scalar_tac
      have addr := valid i.val ilt
      simp only [lt, small, ite_true]
      step
      have baseEq : base = armed.val[i.val]! := by simp_all [global_simps]
      rw [← baseEq] at addr
      step
      apply spec_bind (append_zero b _ (by omega))
      rintro ⟨_,b1⟩ ⟨len1,mode1,w1,keep1⟩
      dsimp only at len1 mode1 w1 keep1
      step
      apply spec_bind (append_zero b1 _ (by omega))
      rintro ⟨_,b2⟩ ⟨len2,mode2,w2,keep2⟩
      dsimp only at len2 mode2 w2 keep2
      step
      refine ⟨by omega, by omega, mode2.trans (mode1.trans mode), by omega, ?_, by omega⟩
      intro j start stop
      by_cases last : j = i.val
      · subst j
        unfold cleared
        rw [← baseEq]
        constructor
        · apply keep2
          convert w1 using 1
          scalar_tac
        · convert w2 using 1
          scalar_tac
      have before := prior j start (by scalar_tac)
      exact ⟨keep2 _ (keep1 _ before.1), keep2 _ (keep1 _ before.2)⟩
    · have eq : i.val = n.val := by scalar_tac
      simp only [lt, ite_false, spec_ok]
      exact ⟨mode, by omega, fun j h l => prior j (by omega) (by omega)⟩
  · dsimp only; exact ⟨le_rfl, by omega, rfl, by simp, fun _ h h1 => by omega⟩

def replies {O : Type} (inst : counter_ops.CounterOs O) (p : profiler_ops.RmIds) :=
  ∀ (os : O) (batch : rm_proto.Batch), batch.mode = 0#u32 → 0 < batch.count.val →
    batch.count.val ≤ 124 → ∃ rc next reply, inst.pm_exec os p counter_ops.BOUNDS batch = ok (rc,next,reply)

inductive ShutdownTrace {O : Type} (inst : counter_ops.CounterOs O) (p : profiler_ops.RmIds) :
    O → List rm_proto.Batch → I32 → O → Prop where
  | last {os next b reply raw status}
      (issue : inst.pm_exec os p counter_ops.BOUNDS b = ok (raw,next,reply))
      (checked : status = 0#i32 ↔ raw = 0#i32 ∧ cleanRegisters b.count reply) :
      ShutdownTrace inst p os [b] status next
  | more {os next final b reply rest status}
      (issue : inst.pm_exec os p counter_ops.BOUNDS b = ok (0#i32,next,reply))
      (clean : cleanRegisters b.count reply)
      (tail : ShutdownTrace inst p next rest status final) :
      ShutdownTrace inst p os (b :: rest) status final

def shutdownResult {O : Type} (inst : counter_ops.CounterOs O) (p : profiler_ops.RmIds)
    (os : O) (armed : Banks) (n : Usize) (result : I32 × O) :=
  ∃ batches, ShutdownTrace inst p os batches result.1 result.2 ∧
    batches.length ≤ max 1 ((n.val + 60) / 61) ∧
    (∀ b ∈ batches, b.mode = 0#u32 ∧ 0 < b.count.val ∧ b.count.val ≤ 124) ∧
    (result.1 = 0#i32 → ∀ j < n.val, ∃ b ∈ batches, cleared b armed j)

theorem disarm_batches_checked {O : Type} (inst : counter_ops.CounterOs O)
    (p : profiler_ops.RmIds) (os : O) (armed : Banks) (n : Usize) (initial : rm_proto.Batch)
    (bound : n.val ≤ 387) (valid : addressable armed n) (mode : initial.mode = 0#u32)
    (space : initial.count.val ≤ 2) (active : 0 < n.val ∨ 0 < initial.count.val)
    (rm : replies inst p) :
    counter_ops.disarm_batches inst os p armed n initial ⦃ r => shutdownResult inst p os armed n r ⦄ := by
  obtain ⟨batch,writes,strict,len,covered⟩ := spec_imp_exists (append_disarm_exact armed n initial bound valid space)
  have size : batch.mode = 0#u32 ∧ 0 < batch.count.val ∧ batch.count.val ≤ 124 :=
    ⟨strict.trans mode,by omega,by omega⟩
  obtain ⟨raw,next,reply,issue⟩ := rm os batch size.1 size.2.1 size.2.2
  have nz : batch.count ≠ 0#u32 := by scalar_tac
  obtain ⟨⟨status,state,result⟩,exec,rfl,_,_,checked⟩ :=
    spec_imp_exists (strict_batch_status inst os next p batch reply raw nz issue)
  have limit : ¬n > counter_ops.MAX_ARMED := by unfold counter_ops.MAX_ARMED; scalar_tac
  by_cases terminal : status ≠ 0#i32 ∨ n.val ≤ 61
  · rw [disarm_batch_terminal inst os state p armed n initial batch result status limit writes exec terminal, spec_ok]
    refine ⟨[batch], .last issue checked, by simp, by simpa, ?_⟩
    intro good j hj
    exact ⟨batch, by simp, covered j (by have := terminal.resolve_left (not_not.mpr good); omega) hj⟩
  push Not at terminal
  obtain ⟨rfl,large⟩ := terminal
  obtain ⟨empty,init,zero,strictEmpty⟩ := spec_imp_exists (RmGraphFfiProof.batch_empty_zero_count 0#u32)
  obtain ⟨r,eq,dec,advance⟩ := disarm_batch_continue inst os state p armed n initial batch result empty
    limit large writes exec init
  rw [advance]
  apply spec_mono (disarm_batches_checked inst p state armed r empty (by omega)
    (fun j hj => valid j (by omega)) strictEmpty (by simp [zero]) (.inl (by omega)) rm)
  rintro ⟨rc,last⟩ ⟨rest,trace,steps,all,done⟩
  obtain ⟨rawOK,clean⟩ := checked.mp rfl
  subst raw
  refine ⟨batch :: rest, .more issue clean trace, by rw [List.length_cons]; omega, ?_, ?_⟩
  · simpa using And.intro size all
  intro good j hj
  by_cases earlier : j < r.val
  · obtain ⟨b,mem,h⟩ := done good j earlier
    exact ⟨b,List.mem_cons_of_mem _ mem,h⟩
  exact ⟨batch,by simp,covered j (by omega) hj⟩
termination_by n.val
decreasing_by exact dec

theorem shutdown_bound {O : Type} {inst : counter_ops.CounterOs O} {p : profiler_ops.RmIds}
    {os : O} {armed : Banks} {n : Usize} {result : I32 × O}
    (bound : n.val ≤ 387) (h : shutdownResult inst p os armed n result) :
    ∃ batches, ShutdownTrace inst p os batches result.1 result.2 ∧ batches.length ≤ 7 ∧
      (∀ b ∈ batches, b.mode = 0#u32 ∧ 0 < b.count.val ∧ b.count.val ≤ 124) ∧
      (result.1 = 0#i32 → ∀ j < n.val, ∃ b ∈ batches, cleared b armed j) := by
  obtain ⟨bs,trace,len,rest⟩ := h
  exact ⟨bs,trace,by omega,rest⟩

theorem disarm_stream_units_ops_checked {O : Type} (inst : counter_ops.CounterOs O)
    (p : profiler_ops.RmIds) (os : O) (armed : Banks) (n : Usize)
    (bound : n.val ≤ 387) (valid : addressable armed n) (rm : replies inst p) :
    counter_ops.disarm_stream_units_ops inst os p armed n ⦃ r =>
      (n = 0#usize ∧ r = (0#i32,os)) ∨ shutdownResult inst p os armed n r ⦄ := by
  unfold counter_ops.disarm_stream_units_ops
  split
  · simp_all
  obtain ⟨empty,init,zero,mode⟩ := spec_imp_exists (RmGraphFfiProof.batch_empty_zero_count 0#u32)
  rw [init, bind_ok]
  apply spec_mono (disarm_batches_checked inst p os armed n empty bound valid mode
    (by simp [zero]) (.inl (by scalar_tac)) rm)
  exact fun _ h => Or.inr h

theorem disarm_periodic_ops_checked {O : Type} (inst : counter_ops.CounterOs O)
    (p : profiler_ops.RmIds) (os : O) (armed : Banks) (n : Usize)
    (v : pma.Variant) (empty triggers : rm_proto.Batch)
    (init : rm_proto.Batch.empty 0#u32 = ok empty)
    (writes : counter_ops.disarm_periodic_ops_loop v empty 0#u32 = ok triggers)
    (supported : triggers.count ≠ 0#u32)
    (bound : n.val ≤ 387) (valid : addressable armed n) (rm : replies inst p) :
    counter_ops.disarm_periodic_ops inst os p v armed n ⦃ r => shutdownResult inst p os armed n r ⦄ := by
  have h := RmGraphFfiProof.batch_empty_zero_count 0#u32
  have t := trigger_batch_mode v empty
  rw [init,spec_ok] at h
  rw [writes,spec_ok] at t
  simp only [counter_ops.disarm_periodic_ops,init,writes,bind_ok,supported,ite_false]
  exact disarm_batches_checked inst p os armed n triggers bound valid (t.1.trans h.2)
    (by scalar_tac) (.inr (by scalar_tac)) rm

theorem client_stop_periodic_ops_checked {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (client : counter_ops.ClientState) (v : pma.Variant)
    (p : profiler_ops.RmIds) (empty triggers : rm_proto.Batch)
    (active : client.stream.streaming = true) (programmed : client.programmed = .Some v)
    (prof : counter_ops.client_profiler client.root = ok p)
    (init : rm_proto.Batch.empty 0#u32 = ok empty)
    (writes : counter_ops.disarm_periodic_ops_loop v empty 0#u32 = ok triggers)
    (supported : triggers.count ≠ 0#u32)
    (bound : client.armed_count.val ≤ 387) (valid : addressable client.armed_bases client.armed_count)
    (rm : replies inst p) :
    counter_ops.client_stop_periodic_ops inst os client ⦃ r =>
      shutdownResult inst p os client.armed_bases client.armed_count (r.1,r.2.1) ∧
      (r.1 ≠ 0#i32 → r.2.2 = client) ∧
      (r.1 = 0#i32 → r.2.2.armed_count = 0#usize ∧ r.2.2.stream.streaming = false ∧
        r.2.2.stream.trigger_dirty = false) ⦄ := by
  simp only [counter_ops.client_stop_periodic_ops, active, ite_true, programmed, prof, bind_ok]
  apply spec_bind (disarm_periodic_ops_checked inst p os _ _ v empty triggers init writes supported bound valid rm)
  rintro ⟨rc,final⟩ trace
  by_cases good : rc = 0#i32
  · subst rc; simp [trace]
  · simp [i32_val_ne_zero good,trace]

/-- Failure can recur indefinitely on a faulty device. Once the driver
    supplies clean replies for a retry, all earlier attempts are immaterial. -/
inductive StopFailures {O : Type} (inst : counter_ops.CounterOs O) :
    O → counter_ops.ClientState → O → counter_ops.ClientState → Prop where
  | start (os c) : StopFailures inst os c os c
  | retry {os c s d next e rc}
      (prior : StopFailures inst os c s d)
      (attempt : counter_ops.client_stop_periodic_ops inst s d = ok (rc,next,e))
      (failed : rc ≠ 0#i32) : StopFailures inst os c next e

theorem shutdown_retry {O : Type} (inst : counter_ops.CounterOs O)
    (os retry : O) (client retained : counter_ops.ClientState) (v : pma.Variant)
    (p : profiler_ops.RmIds) (empty triggers : rm_proto.Batch)
    (active : client.stream.streaming = true) (programmed : client.programmed = .Some v)
    (prof : counter_ops.client_profiler client.root = ok p)
    (init : rm_proto.Batch.empty 0#u32 = ok empty)
    (writes : counter_ops.disarm_periodic_ops_loop v empty 0#u32 = ok triggers)
    (supported : triggers.count ≠ 0#u32)
    (bound : client.armed_count.val ≤ 387) (valid : addressable client.armed_bases client.armed_count)
    (rm : replies inst p) (failed : StopFailures inst os client retry retained) :
    retained = client ∧
    counter_ops.client_stop_periodic_ops inst retry retained ⦃ r =>
      ∃ bs, ShutdownTrace inst p retry bs r.1 r.2.1 ∧ bs.length ≤ 7 ∧
      ((∀ s b rc t reply, b ∈ bs → inst.pm_exec s p counter_ops.BOUNDS b = ok (rc,t,reply) →
          rc = 0#i32 ∧ cleanRegisters b.count reply) →
        r.1 = 0#i32 ∧ r.2.2.armed_count = 0#usize ∧
          ∀ j < client.armed_count.val, ∃ b ∈ bs, cleared b client.armed_bases j) ⦄ := by
  have stop := fun s => client_stop_periodic_ops_checked inst s client v p empty triggers
    active programmed prof init writes supported bound valid rm
  have same : retained = client := by
    induction failed with
    | start => rfl
    | @retry s d next e rc prior attempt bad ih =>
      subst d
      have checked := stop s
      rw [attempt,spec_ok] at checked
      exact checked.2.1 bad
  subst retained
  refine ⟨rfl,spec_mono (stop retry) ?_⟩
  rintro ⟨rc,t,c⟩ ⟨trace,_,success⟩
  obtain ⟨bs,issued,size,_,coverage⟩ := shutdown_bound bound trace
  refine ⟨bs,issued,size,fun clean => ?_⟩
  have finish : ∀ s l code out, ShutdownTrace inst p s l code out → l ⊆ bs → code = 0#i32 := by
    intro s l code out path
    induction path with
    | last call check => exact fun sub => check.mpr (clean _ _ _ _ _ (sub (by simp)) call)
    | more _ _ _ ih => exact fun sub => ih (fun _ mem => sub (List.mem_cons_of_mem _ mem))
  have okRc := finish _ _ _ _ issued (by simp)
  exact ⟨okRc,(success okRc).1,coverage okRc⟩

/-- Each failed stage preserves its handle and all subsequent resources.
    Successful stages are retired before continuing. -/
theorem client_release_ops_full_active_teardown (s : CntLog) (client : counter_ops.ClientState)
    (v : pma.Variant) (ch : U32)
    (hidle : client.stream.streaming = false) (clean : client.stream.trigger_dirty = false)
    (haddr : client.mapping.address ≠ 0#usize)
    (hprog : client.programmed = .Some v)
    (empty : client.armed_count = 0#usize)
    (hchan : client.channel = .Some ch)
    (hroot : client.root.client ≠ 0#u32) :
    counter_ops.client_release_ops cntLogInst s client ⦃ res =>
      res.2.2.closing = true ∧ res.2.1.unmaps = s.unmaps + 1 ∧
      res.2.2.mapping.address = 0#usize ∧
      (if s.rmUnmapRc ≠ 0#i32 then
        res.1 = s.rmUnmapRc ∧ res.2.2.programmed = .Some v ∧ res.2.1.relDoms = s.relDoms
      else if s.relDomRc ≠ 0#i32 then
        res.1 = s.relDomRc ∧ res.2.2.programmed = .Some v ∧ res.2.1.stops = s.stops
      else if s.pmStopRc ≠ 0#i32 then
        res.1 = s.pmStopRc ∧ res.2.2.programmed = .None ∧ res.2.2.channel = .Some ch ∧
          res.2.1.frees = s.frees
      else res.1 = s.rmFreeRc ∧ res.2.1.relDoms = s.relDoms + 1 ∧
        res.2.1.stops = s.stops + 1 ∧ res.2.1.frees = s.frees + 1 ∧
        res.2.2.programmed = .None ∧ res.2.2.channel = .None ∧
        res.2.2.root.client = if s.rmFreeRc = 0#i32 then 0#u32 else client.root.client) ⦄ := by
  simp [counter_ops.client_release_ops, counter_ops.client_stop_periodic_ops,
    counter_ops.client_profiler, hidle, clean, empty, hprog, hchan, cntLogInst, cntGpuInst]
  split_ifs <;> simp_all

theorem client_drop_ops_closes_all_fds (s : CntLog) (client : counter_ops.ClientState)
    (hidle : client.stream.streaming = false) (clean : client.stream.trigger_dirty = false) (empty : client.armed_count = 0#usize)
    (haddr : client.mapping.address = 0#usize) (linear : client.mapping.linear = 0#u64)
    (hprog : client.programmed = .None) (hchan : client.channel = .None)
    (hroot : client.root.client = 0#u32)
    (hmapfd : 0 ≤ client.map_fd.val) (hgpu : 0 ≤ client.gpu.val) (hrfd : 0 ≤ client.root.fd.val) :
    counter_ops.client_drop_ops cntLogInst s client ⦃ res =>
      res.2.1.closes = s.closes + 3 ∧
      res.2.2.map_fd = (-1)#i32 ∧ res.2.2.gpu = (-1)#i32 ∧ res.2.2.root.fd = (-1)#i32 ⦄ := by
  unfold counter_ops.client_drop_ops counter_ops.client_release_ops
    counter_ops.client_stop_periodic_ops counter_ops.client_profiler
  unfold counter_ops.close_client_fds
  simp [hidle, clean, empty, haddr, linear, hprog, hchan, hroot, hmapfd, hgpu, hrfd, cntLogInst, cntGpuInst]

theorem client_drop_attached_gpu (s : CntLog) (client : counter_ops.ClientState)
    (hidle : client.stream.streaming = false) (clean : client.stream.trigger_dirty = false) (empty : client.armed_count = 0#usize)
    (haddr : client.mapping.address = 0#usize) (linear : client.mapping.linear = 0#u64)
    (hprog : client.programmed = .None) (hchan : client.channel = .None)
    (hroot : client.root.client.val ≠ 0) (hrfd : 0 ≤ client.root.fd.val)
    (hmap : client.map_fd = (-1)#i32) (hgpu : client.gpu = (-1)#i32) :
    counter_ops.client_drop_ops cntLogInst s client ⦃ res =>
      res.2.1.frees = s.frees + 1 ∧ res.2.1.closes = s.closes + 1 ∧
      res.2.2.gpu = (-1)#i32 ∧ res.2.2.root.fd = (-1)#i32 ⦄ := by
  unfold counter_ops.client_drop_ops counter_ops.client_release_ops
    counter_ops.client_stop_periodic_ops counter_ops.client_profiler
  unfold counter_ops.close_client_fds
  simp [hidle, clean, empty, haddr, linear, hprog, hchan, hroot, hmap, hgpu, cntLogInst, cntGpuInst]
  split <;> simp [hrfd]

private theorem client_setup_inner_ops_propagates_ids_err (s : CntLog) (client : counter_ops.ClientState)
    (ord : U32) (hpci : s.cudaPci.1 = 0#i32) (herr : s.gpuIdsRc ≠ 0#i32)
    (hgpu : client.gpu = (-1)#i32) :
    counter_ops.client_setup_inner_ops cntLogInst s client ord ⦃ res =>
      res.1.1 = s.gpuIdsRc ∧ res.2.1 = s ∧ res.2.2 = client ⦄ := by
  unfold counter_ops.client_setup_inner_ops
  apply spec_bind (client_device_ops_propagates_ids_err s client ord hpci herr hgpu)
  rintro ⟨⟨rc, top⟩, os1, c1⟩ heq
  rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  apply spec_bind (repeat_u32 5#usize 0#u32)
  intro _ _
  apply spec_bind (repeat_u32 15#usize 0#u32)
  intro _ _
  simp

theorem client_setup_ops_drops_on_ids_fail (s : CntLog) (client : counter_ops.ClientState)
    (ord : U32) (hpci : s.cudaPci.1 = 0#i32) (herr : s.gpuIdsRc ≠ 0#i32)
    (hidle : client.stream.streaming = false) (clean : client.stream.trigger_dirty = false) (empty : client.armed_count = 0#usize)
    (haddr : client.mapping.address = 0#usize) (linear : client.mapping.linear = 0#u64)
    (hprog : client.programmed = .None) (hchan : client.channel = .None)
    (hroot : client.root.client.val ≠ 0)
    (hmapfd : client.map_fd = (-1)#i32) (hgpu : client.gpu = (-1)#i32) (hrfd : 0 ≤ client.root.fd.val) :
    counter_ops.client_setup_ops cntLogInst s client ord ⦃ res =>
      res.1 = (s.gpuIdsRc, .None) ∧ res.2.closes = s.closes + 1 ⦄ := by
  unfold counter_ops.client_setup_ops
  apply spec_bind (client_setup_inner_ops_propagates_ids_err s client ord hpci herr hgpu)
  rintro ⟨⟨rc, _, _, _⟩, os1, c1⟩ ⟨hrc, hos, hc⟩
  dsimp only at hrc hos hc
  rw [hrc, hos, hc]
  have hne : s.gpuIdsRc.val ≠ 0 := i32_val_ne_zero herr
  simp [hne]
  apply spec_bind (client_drop_attached_gpu s client hidle clean empty haddr linear hprog hchan hroot hrfd hmapfd hgpu)
  rintro ⟨_, os2, _⟩ ⟨_, hcl, _, _⟩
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
  cases active; simp only at hborr; subst hborr; simp [CoreModels.core.option.Option.as_mut]

theorem auto_close_slot_ops_owned_drops (s : CntLog) (active : counter_ops.ActiveState)
    (client : counter_ops.ClientState)
    (hown : active.owned = .Some client) (mux : client.mux.dirty = 0#u32)
    (hidle : client.stream.streaming = false) (clean : client.stream.trigger_dirty = false) (empty : client.armed_count = 0#usize)
    (haddr : client.mapping.address = 0#usize) (linear : client.mapping.linear = 0#u64)
    (hprog : client.programmed = .None) (hchan : client.channel = .None)
    (hroot : client.root.client = 0#u32)
    (hmapfd : 0 ≤ client.map_fd.val) (hgpu : 0 ≤ client.gpu.val) (hrfd : 0 ≤ client.root.fd.val) :
    counter_ops.auto_close_slot_ops cntLogInst s (.Some active) ⦃ res =>
      res.2.2 = .None ∧ res.2.1.closes = s.closes + 3 ⦄ := by
  simp [counter_ops.auto_close_slot_ops,
    counter_ops.stream_stop_slot_ops, CoreModels.core.option.Option.as_mut,
    counter_ops.client_stop_periodic_ops, counter_ops.cleanup_idle_muxes, mux,
    counter_ops.client_release_ops, counter_ops.client_profiler, counter_ops.close_client_fds,
    hown, hidle, clean, empty, haddr, linear, hprog, hchan, hroot, hmapfd, hgpu, hrfd,
    cntLogInst, cntGpuInst]

theorem auto_close_retains_late_release_failure {O : Type} (inst : counter_ops.CounterOs O)
    (os stopped final : O) (active idle : counter_ops.ActiveState)
    (client ready pending : counter_ops.ClientState) (rc : I32)
    (owned : active.owned = .Some client) (after : idle.owned = .Some ready)
    (stop : counter_ops.stream_stop_slot_ops inst os (.Some { active with owned := .Some { client with closing := true } }) true = ok (0#i32,stopped,.Some idle))
    (release : counter_ops.client_release_ops inst stopped ready = ok (rc,final,pending))
    (failed : rc ≠ 0#i32) :
    counter_ops.auto_close_slot_ops inst os (.Some active) =
      ok (rc,final,.Some { idle with owned := .Some pending }) := by
  simp [counter_ops.auto_close_slot_ops,
    CoreModels.core.option.Option.as_mut, owned, stop, after, release, i32_val_ne_zero failed]

theorem auto_close_slot_ops_empty_noop {O : Type} (inst : counter_ops.CounterOs O) (os : O) :
    counter_ops.auto_close_slot_ops inst os .None ⦃ res => res = (0#i32, os, .None) ⦄ := by
  unfold counter_ops.auto_close_slot_ops
  simp [CoreModels.core.option.Option.as_mut]

private theorem interval_out_of_range (ns : U64)
    (bad : ns.val < 50000 ∨ 100000000 < ns.val) :
    pma.pm_interval_valid ns = ok false := by
  unfold pma.pm_interval_valid
  by_cases lo : ns ≥ 50000#u64
  · have hi : ¬ ns ≤ 100000000#u64 := by scalar_tac
    simp [lo, hi]
  · simp [lo]

theorem prepare_periodic_setup_ops_unknown_mask {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (p : profiler_ops.RmIds) (v : pma.Variant)
    (gpcs maxTpc : U32) (masks : Array U32 32#usize) (armed : Array U32 387#usize) (dirty : counter_ops.MuxJournal)
    (ns : U64) (required : U32) (bad : required &&& ~~~(PmaProof.supported v) ≠ 0#u32) :
    counter_ops.prepare_periodic_setup_ops inst os p v (gpcs, maxTpc, masks) ns required armed dirty =
      ok (((-95)#i32, 0#usize, 0#u32), os, armed, dirty) := by
  unfold counter_ops.prepare_periodic_setup_ops
  simp only [PmaProof.supported_exact, lift, bind_ok, bne_iff_ne.mpr bad]
  rfl

theorem prepare_periodic_setup_ops_rejects_bad_interval {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (p : profiler_ops.RmIds) (v : pma.Variant)
    (gpcs maxTpc : U32) (masks : Array U32 32#usize) (armed : Array U32 387#usize) (dirty : counter_ops.MuxJournal) (ns : U64)
    (required : U32) (top : pma.stream_topology_valid v gpcs maxTpc = ok true)
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32)
    (bad : ns.val < 50000 ∨ 100000000 < ns.val) :
    counter_ops.prepare_periodic_setup_ops inst os p v (gpcs, maxTpc, masks) ns required armed dirty ⦃ res =>
      res.1 = ((-22)#i32, 0#usize, 0#u32) ∧ res.2.1 = os ∧ res.2.2 = (armed,dirty) ⦄ := by
  unfold counter_ops.prepare_periodic_setup_ops
  simp only [PmaProof.supported_exact, lift, bind_ok, valid]
  simp [top, pma.pm_periodic_ticks, interval_out_of_range ns bad,
    CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some]

/-- No confirmed unit means rollback, even with zero required bits and nonempty bases. -/
theorem prepare_periodic_setup_ops_no_armed_units {O : Type} (inst : counter_ops.CounterOs O)
    (os prepared muxed programmed disarmed : O) (p : profiler_ops.RmIds) (v : pma.Variant)
    (gpcs maxTpc : U32) (masks : Array U32 32#usize) (armed bases : Array U32 387#usize)
    (required muxBits : U32) (top : pma.stream_topology_valid v gpcs maxTpc = ok true)
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32)
    (ns ticks : U64) (start idx : U32) (empty setup cleared : rm_proto.Batch)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (trigger : pma.pm_periodic_start_index v = ok (.Some start))
    (init : rm_proto.Batch.empty 1#u32 = ok empty)
    (build : counter_ops.prepare_periodic_setup_ops_loop v ns start empty 0#u32 0#i32 true =
      ok (setup, idx, 0#i32))
    (exec : counter_ops.exec_batch_ops inst os p setup true = ok (0#i32, prepared, cleared))
    (zero es errors : SlotErrors) (seq finalSeq : U32)
    (clear : core.array.repeat 13#usize pma.SlotFailure.Insts.CoreCloneClone PmaProof.noFailure = ok zero)
    (dirty pending : counter_ops.MuxJournal)
    (mux : counter_ops.program_stream_muxes_ops inst prepared p v (gpcs,maxTpc,masks) zero 0#u32 { dirty with required } = ok (muxBits, muxed, es, seq,pending))
    (n : Usize) (units : counter_ops.program_stream_units_ops inst muxed p v gpcs maxTpc masks muxBits required armed es seq =
      ok ((n, 0#u32), programmed, bases, errors, finalSeq))
    (drc : I32) (rollback : counter_ops.disarm_stream_units_ops inst programmed p bases n = ok (drc, disarmed)) :
    counter_ops.prepare_periodic_setup_ops inst os p v (gpcs, maxTpc, masks) ns required armed dirty =
      ok ((PmaProof.programmingError required 0#u32 errors (-5)#i32, if drc = 0#i32 then 0#usize else n, 0#u32), disarmed, bases,pending) := by
  unfold counter_ops.prepare_periodic_setup_ops
  simp only [PmaProof.supported_exact, lift, bind_ok, valid]
  simp [top, period, CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some,
    trigger, init, build, exec, PmaProof.no_failure_exact, clear, mux, units, PmaProof.pmm_programming_error_exact, rollback]
  split <;> rfl

theorem prepare_periodic_setup_ops_missing_required {O : Type} (inst : counter_ops.CounterOs O)
    (os prepared muxed programmed disarmed : O) (p : profiler_ops.RmIds) (v : pma.Variant)
    (gpcs maxTpc : U32) (masks : Array U32 32#usize) (armed bases : Array U32 387#usize)
    (required muxBits bits : U32) (top : pma.stream_topology_valid v gpcs maxTpc = ok true)
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32)
    (ns ticks : U64) (start idx : U32) (empty setup cleared : rm_proto.Batch)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (trigger : pma.pm_periodic_start_index v = ok (.Some start))
    (init : rm_proto.Batch.empty 1#u32 = ok empty)
    (build : counter_ops.prepare_periodic_setup_ops_loop v ns start empty 0#u32 0#i32 true =
      ok (setup, idx, 0#i32))
    (exec : counter_ops.exec_batch_ops inst os p setup true = ok (0#i32, prepared, cleared))
    (zero es errors : SlotErrors) (seq finalSeq : U32)
    (clear : core.array.repeat 13#usize pma.SlotFailure.Insts.CoreCloneClone PmaProof.noFailure = ok zero)
    (dirty pending : counter_ops.MuxJournal)
    (mux : counter_ops.program_stream_muxes_ops inst prepared p v (gpcs,maxTpc,masks) zero 0#u32 { dirty with required } = ok (muxBits, muxed, es, seq,pending))
    (n : Usize) (nonzero : bits ≠ 0#u32)
    (missing : required &&& ~~~(PmaProof.armedCounters (PmaProof.routed bits muxBits) &&& PmaProof.supported v) ≠ 0#u32)
    (units : counter_ops.program_stream_units_ops inst muxed p v gpcs maxTpc masks muxBits required armed es seq =
      ok ((n, bits), programmed, bases, errors, finalSeq))
    (drc : I32) (rollback : counter_ops.disarm_stream_units_ops inst programmed p bases n = ok (drc, disarmed)) :
    counter_ops.prepare_periodic_setup_ops inst os p v (gpcs, maxTpc, masks) ns required armed dirty =
      ok ((PmaProof.programmingError required (PmaProof.routed bits muxBits) errors (-95)#i32, if drc = 0#i32 then 0#usize else n, 0#u32), disarmed, bases,pending) := by
  simp at missing
  unfold counter_ops.prepare_periodic_setup_ops
  simp only [PmaProof.supported_exact, lift, bind_ok, valid]
  simp [top, period, CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some,
    trigger, init, build, exec, PmaProof.no_failure_exact, clear, mux, units, nonzero, PmaProof.routed_exact, PmaProof.pmm_armed_counter_mask_exact, missing, PmaProof.pmm_programming_error_exact, rollback]
  split <;> rfl

theorem prepare_periodic_setup_ops_ready {O : Type} (inst : counter_ops.CounterOs O)
    (os prepared muxed programmed : O) (p : profiler_ops.RmIds) (v : pma.Variant)
    (gpcs maxTpc : U32) (masks : Array U32 32#usize) (armed bases : Array U32 387#usize)
    (required muxBits bits : U32) (top : pma.stream_topology_valid v gpcs maxTpc = ok true)
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32)
    (ns ticks : U64) (start idx : U32) (empty setup cleared : rm_proto.Batch)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (trigger : pma.pm_periodic_start_index v = ok (.Some start))
    (init : rm_proto.Batch.empty 1#u32 = ok empty)
    (build : counter_ops.prepare_periodic_setup_ops_loop v ns start empty 0#u32 0#i32 true =
      ok (setup, idx, 0#i32))
    (exec : counter_ops.exec_batch_ops inst os p setup true = ok (0#i32, prepared, cleared))
    (zero es errors : SlotErrors) (seq finalSeq : U32)
    (clear : core.array.repeat 13#usize pma.SlotFailure.Insts.CoreCloneClone PmaProof.noFailure = ok zero)
    (dirty pending : counter_ops.MuxJournal)
    (mux : counter_ops.program_stream_muxes_ops inst prepared p v (gpcs,maxTpc,masks) zero 0#u32 { dirty with required } = ok (muxBits, muxed, es, seq,pending))
    (n : Usize) (nonzero : bits ≠ 0#u32)
    (covered : required &&& ~~~(PmaProof.armedCounters (PmaProof.routed bits muxBits) &&& PmaProof.supported v) = 0#u32)
    (units : counter_ops.program_stream_units_ops inst muxed p v gpcs maxTpc masks muxBits required armed es seq =
      ok ((n, bits), programmed, bases, errors, finalSeq))
    (final : O) (left : counter_ops.MuxJournal)
    (clean : counter_ops.clear_muxes_ops inst programmed p v (gpcs,maxTpc,masks) pending
      (PmaProof.routed bits muxBits) = ok (0#i32,final,left))
    : counter_ops.prepare_periodic_setup_ops inst os p v (gpcs, maxTpc, masks) ns required armed dirty =
      ok ((0#i32, n, idx), final, bases,left) := by
  have coveredVal := congrArg UScalar.val covered
  simp at coveredVal
  unfold counter_ops.prepare_periodic_setup_ops
  simp only [PmaProof.supported_exact, lift, bind_ok, valid]
  simp [top, period, CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some,
    trigger, init, build, exec, PmaProof.no_failure_exact, clear, mux, units, nonzero, PmaProof.routed_exact, PmaProof.pmm_armed_counter_mask_exact, coveredVal, clean]

/-- After programming the units, either failing precondition rolls back
    exactly the armed bases. No trigger operation intervenes. -/
theorem activate_periodic_stream_ops_abort {O : Type} (inst : counter_ops.CounterOs O)
    (os after failed disarmed : O) (client cleaned : counter_ops.ClientState)
    (p : profiler_ops.RmIds) (v : pma.Variant) (ns ts : U64) (idx : U32)
    (bases : Array U32 387#usize) (n : Usize) (rc drc : I32) (error : rc ≠ 0#i32)
    (prof : counter_ops.client_profiler client.root = ok p)
    (failure : counter_ops.discard_stream_backlog_ops inst os client = ok (rc, failed, cleaned) ∨
      (counter_ops.discard_stream_backlog_ops inst os client = ok (0#i32, after, cleaned) ∧
       inst.rm_sample_gpu after cleaned.root.fd cleaned.root.client counter_ops.SUB = ok ((rc, ts), failed)))
    (rollback : counter_ops.disarm_stream_units_ops inst failed p bases n = ok (drc, disarmed)) :
    counter_ops.activate_periodic_stream_ops inst os client v ns idx bases n =
      ok ((rc, if drc = 0#i32 then 0#usize else n, false, false, 0#u64), disarmed, cleaned) := by
  rcases failure with discard | ⟨discard, sample⟩
  · simp [counter_ops.activate_periodic_stream_ops, prof, discard, i32_val_ne_zero error, rollback]
    split <;> rfl
  · simp [counter_ops.activate_periodic_stream_ops, prof, discard, sample, i32_val_ne_zero error, rollback]
    split <;> rfl

theorem activate_periodic_stream_ops_trigger_failure {O : Type} (inst : counter_ops.CounterOs O)
    (os after programmed failed disarmed : O) (client cleaned : counter_ops.ClientState)
    (p : profiler_ops.RmIds) (v : pma.Variant) (ns ts : U64) (idx : U32)
    (bases : Array U32 387#usize) (n : Usize)
    (prof : counter_ops.client_profiler client.root = ok p)
    (discard : counter_ops.discard_stream_backlog_ops inst os client = ok (0#i32, after, cleaned))
    (sample : inst.rm_sample_gpu after cleaned.root.fd cleaned.root.client counter_ops.SUB = ok ((0#i32, ts), programmed))
    (batch : rm_proto.Batch) (err rc drc : I32) (error : rc ≠ 0#i32)
    (activation : rm_proto.Batch) (fresh : rm_proto.Batch.empty 0#u32 = ok activation)
    (fill : counter_ops.activate_periodic_stream_ops_loop v ns idx 0#i32 activation true = ok (err, batch))
    (failure : (err = rc ∧ failed = programmed) ∨ (err = 0#i32 ∧
      ∃ reply, counter_ops.exec_batch_ops inst programmed p batch true = ok (rc, failed, reply)))
    (rollback : (if err = 0#i32 then counter_ops.disarm_periodic_ops inst failed p v bases n
      else counter_ops.disarm_stream_units_ops inst failed p bases n) = ok (drc, disarmed)) :
    counter_ops.activate_periodic_stream_ops inst os client v ns idx bases n =
      ok ((rc, if drc = 0#i32 then 0#usize else n, if err = 0#i32 then drc != 0#i32 else false,
        decide (err = 0#i32), 0#u64), disarmed, cleaned) := by
  simp [counter_ops.activate_periodic_stream_ops, prof, discard, sample, fresh, fill]
  rcases failure with ⟨rfl, rfl⟩ | ⟨rfl, reply, send⟩
  · rw [ite_eq_right error] at rollback
    simp [i32_val_ne_zero error, rollback, error]
    split <;> rfl
  · rw [ite_eq_left rfl] at rollback
    simp [send, i32_val_ne_zero error, rollback]
    split <;> simp only [bind_ok]

private theorem control_allowed {α : Type} {owner checked : Bool}
    (allowed : owner = true → checked = true) (x y z : α) :
    (if owner then if checked then x else y else z) = (if owner then x else z) := by
  cases owner <;> simp_all

theorem cleanup_idle_muxes_retains_pending {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client : counter_ops.ClientState) (v : pma.Variant)
    (prof : profiler_ops.RmIds) (rc : I32) (pending : counter_ops.MuxJournal)
    (dirty : client.mux.dirty ≠ 0#u32) (idle : client.stream.streaming = false)
    (empty : client.armed_count = 0#usize) (safe : client.stream.trigger_dirty = false)
    (programmed : client.programmed = .Some v) (ids : counter_ops.client_profiler client.root = ok prof)
    (clear : counter_ops.clear_muxes_ops inst os prof v
      (client.gpcs,client.max_tpc,client.gpc_masks) client.mux 0#u32 = ok (rc,final,pending)) :
    counter_ops.cleanup_idle_muxes inst os client = ok (rc,final,{ client with mux := pending }) := by
  simp [counter_ops.cleanup_idle_muxes, dirty, idle, empty, safe, programmed, ids, clear]

theorem stream_start_slot_ops_rollback {O : Type} (inst : counter_ops.CounterOs O)
    (os mid final : O) (active result : counter_ops.ActiveState)
    (client failed cleaned : counter_ops.ClientState) (v : pma.Variant)
    (ns : U64) (required : U32) (rc clear : I32)
    (owned : active.owned = .Some client) (programmed : client.programmed = .Some v)
    (live : client.closing = false)
    (feasible : U32) (maskOf : pma.topology_counter_mask v client.gpcs client.max_tpc client.gpc_masks client.mux.available = ok feasible)
    (valid : required &&& ~~~feasible = 0#u32)
    (clean : client.mux.dirty = 0#u32)
    (attempt : counter_ops.start_attempt_ops inst os (.Some active) ns required true =
      ok (rc,mid,.Some result)) (bad : rc ≠ 0#i32) (returned : result.owned = .Some failed)
    (cleanup : counter_ops.cleanup_idle_muxes inst mid failed = ok (clear,final,cleaned)) :
    counter_ops.stream_start_slot_ops inst os (.Some active) ns required true =
      ok (rc,final,.Some { result with owned := .Some cleaned }) := by
  cases active
  simp only at owned
  subst owned
  have mask := congrArg UScalar.val valid
  simp at mask
  simp [counter_ops.stream_start_slot_ops, CoreModels.core.option.Option.as_mut,
    live, programmed, maskOf, lift, mask, clean, attempt, i32_val_ne_zero bad,
    returned, cleanup]

theorem auto_close_slot_ops_retains_on_failure {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (rc : I32) (result : CoreModels.core.option.Option counter_ops.ActiveState)
    (owned : active.owned = .Some client)
    (stop : counter_ops.stream_stop_slot_ops inst os (.Some { active with owned := .Some { client with closing := true } }) true = ok (rc,final,result))
    (failed : rc ≠ 0#i32) :
    counter_ops.auto_close_slot_ops inst os (.Some active) = ok (rc,final,result) := by
  simp [counter_ops.auto_close_slot_ops, CoreModels.core.option.Option.as_mut, owned,
    stop, i32_val_ne_zero failed]

/-- Unsupported plans cannot even replay a retained mux cleanup. -/
theorem stream_start_slot_ops_unsupported {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (v : pma.Variant) (ns : U64) (required : U32)
    (owned : active.owned = .Some client) (programmed : client.programmed = .Some v)
    (live : client.closing = false)
    (feasible : U32) (maskOf : pma.topology_counter_mask v client.gpcs client.max_tpc client.gpc_masks client.mux.available = ok feasible)
    (bad : required &&& ~~~feasible ≠ 0#u32) :
    counter_ops.stream_start_slot_ops inst os (.Some active) ns required true =
      ok ((-95)#i32, os, .Some active) := by
  cases active
  simp only at owned
  subst owned
  simp at bad
  simp [counter_ops.stream_start_slot_ops, CoreModels.core.option.Option.as_mut,
    live, programmed, maskOf, lift, bad]

theorem start_attempt_ops_unknown_mask (checked : Bool) {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (v : pma.Variant) (ns ticks : U64) (required : U32)
    (allowed : client.stream.gen_owned = true → checked = true)
    (owned : active.owned = .Some client) (programmed : client.programmed = .Some v)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (bad : required &&& ~~~(PmaProof.supported v) ≠ 0#u32) :
    counter_ops.start_attempt_ops inst os (.Some active) ns required checked =
      ok ((-95)#i32, os, .Some active) := by
  cases active
  simp only at owned
  subst owned
  simp only [counter_ops.start_attempt_ops, CoreModels.core.option.Option.as_mut, bind_ok,
    CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some,
    PmaProof.supported_exact, lift]
  simp at bad
  simp [control_allowed allowed, programmed, period, bad]

theorem start_attempt_ops_active_busy (checked : Bool) {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (v : pma.Variant) (ns ticks : U64) (required : U32)
    (owned : active.owned = .Some client) (programmed : client.programmed = .Some v)
    (busy : client.stream.streaming = true ∨ client.stream.tail_pending = true)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32) :
    counter_ops.start_attempt_ops inst os (.Some active) ns required checked =
      ok ((-16)#i32, os, .Some active) := by
  cases active
  simp only at owned
  subst owned
  simp only [counter_ops.start_attempt_ops, CoreModels.core.option.Option.as_mut, bind_ok,
    CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some,
    PmaProof.supported_exact, lift]
  have validVal := congrArg UScalar.val valid
  simp at validVal
  rcases busy with h | h
  · simp [programmed, period, validVal, h]
  · cases hs : client.stream.streaming <;> simp [programmed, period, validVal, h, hs]

theorem start_attempt_ops_retry (checked : Bool) {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (v : pma.Variant) (p : profiler_ops.RmIds) (ns ticks : U64) (required : U32)
    (allowed : client.stream.gen_owned = true → checked = true)
    (owned : active.owned = .Some client) (programmed : client.programmed = .Some v)
    (stopped : client.stream.streaming = false) (drained : client.stream.tail_pending = false)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32)
    (prof : counter_ops.client_profiler client.root = ok p)
    (clean : client.stream.trigger_dirty = false) (retained : client.armed_count > 0#usize) (drc : I32)
    (retry : counter_ops.disarm_stream_units_ops inst os p client.armed_bases client.armed_count =
      ok (drc, final)) :
    counter_ops.start_attempt_ops inst os (.Some active) ns required checked =
      if drc = 0#i32 then
        counter_ops.start_attempt_ops inst final
          (.Some { active with owned := .Some { client with armed_count := 0#usize } }) ns required checked
      else ok (drc, final, .Some active) := by
  cases active
  simp only at owned
  subst owned
  simp only [counter_ops.start_attempt_ops, CoreModels.core.option.Option.as_mut, bind_ok,
    CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some,
    PmaProof.supported_exact, lift]
  have validVal := congrArg UScalar.val valid
  simp at validVal
  have positive : 0 < client.armed_count.val := by scalar_tac
  by_cases good : drc = 0#i32
  · simp [control_allowed allowed, programmed, period, validVal, stopped, drained, prof, clean, positive, retry, good]
  · simp [control_allowed allowed, programmed, period, validVal, stopped, drained, prof, clean, positive, retry, good, i32_val_ne_zero good]

theorem start_attempt_ops_dirty_retry (checked : Bool) {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (v : pma.Variant) (p : profiler_ops.RmIds) (ns ticks : U64) (required : U32)
    (allowed : client.stream.gen_owned = true → checked = true)
    (owned : active.owned = .Some client) (programmed : client.programmed = .Some v)
    (stopped : client.stream.streaming = false) (drained : client.stream.tail_pending = false)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32)
    (prof : counter_ops.client_profiler client.root = ok p)
    (dirty : client.stream.trigger_dirty = true) (drc : I32)
    (retry : counter_ops.disarm_periodic_ops inst os p v client.armed_bases client.armed_count =
      ok (drc, final)) :
    counter_ops.start_attempt_ops inst os (.Some active) ns required checked =
      if drc = 0#i32 then
        counter_ops.start_attempt_ops inst final
          (.Some { active with owned := .Some { client with armed_count := 0#usize, stream := { client.stream with trigger_dirty := false } } }) ns required checked
      else ok (drc, final, .Some active) := by
  cases active
  simp only at owned
  subst owned
  simp only [counter_ops.start_attempt_ops, CoreModels.core.option.Option.as_mut, bind_ok,
    CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some,
    PmaProof.supported_exact, lift]
  have validVal := congrArg UScalar.val valid
  simp at validVal
  by_cases good : drc = 0#i32
  · simp [control_allowed allowed, programmed, period, validVal, stopped, drained, prof, dirty, retry, good]
  · simp [control_allowed allowed, programmed, period, validVal, stopped, drained, prof, dirty, retry, good, i32_val_ne_zero good]

theorem discard_stream_backlog_ops_invalid {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (client : counter_ops.ClientState)
    (bad : client.channel = .None ∨ client.stream.buf_size < 32#u64) :
    counter_ops.discard_stream_backlog_ops inst os client = ok ((-19)#i32, os, client) := by
  cases h : client.channel <;> simp [counter_ops.discard_stream_backlog_ops, h] at bad ⊢
  simp [bad]

theorem discard_stream_backlog_ops_query_failure {O : Type} (inst : counter_ops.CounterOs O)
    (os queried : O) (rc : I32) (client : counter_ops.ClientState) (channel : U32)
    (prof : profiler_ops.RmIds) (empty cur : rm_proto.Cursor)
    (chan : client.channel = .Some channel) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (rc, queried, cur)) (err : rc ≠ 0#i32) :
    counter_ops.discard_stream_backlog_ops inst os client = ok (rc, queried,
      { client with stream := { client.stream with backlog_dirty := true } }) := by
  simp at size err
  simp [counter_ops.discard_stream_backlog_ops, chan, Nat.not_lt.mpr size, profiler, init, query, err]

theorem discard_stream_backlog_ops_ack_failure {O : Type} (inst : counter_ops.CounterOs O)
    (os queried : O) (client : counter_ops.ClientState) (channel : U32)
    (prof : profiler_ops.RmIds) (empty cur : rm_proto.Cursor)
    (chan : client.channel = .Some channel) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (acked : O) (reply : rm_proto.Cursor) (rc : I32) (err : rc ≠ 0#i32)
    (positive : cur.available &&& (~~~ 31#u64) > 0#u64)
    (ack : inst.pm_update queried prof { empty with consumed := cur.available &&& (~~~ 31#u64), channel } =
      ok (rc, acked, reply)) :
    counter_ops.discard_stream_backlog_ops inst os client = ok (rc, acked,
      { client with stream := { client.stream with backlog_dirty := true } }) := by
  simp at size positive err ack
  simp [counter_ops.discard_stream_backlog_ops, chan, Nat.not_lt.mpr size, profiler, init, query,
    positive, ack, err, lift]

def pendingDiscard (client : counter_ops.ClientState) (cur : rm_proto.Cursor) : counter_ops.ClientState :=
  { client with stream := { client.stream with backlog_dirty :=
      if cur.available &&& (~~~ 31#u64) > 0#u64 then true
      else if cur.overflow ≠ 0#u8 then true else client.stream.backlog_dirty } }

def reconciled (client : counter_ops.ClientState) (cur check : rm_proto.Cursor) : counter_ops.ClientState :=
  let pos : U64 := ⟨check.put.bv % client.stream.buf_size.bv⟩
  { client with stream := { client.stream with
      get := pos, backlog_dirty := if pos ≠ client.stream.get then true
        else (pendingDiscard client cur).stream.backlog_dirty } }

/-- Only whole packets are consumed. Only a successful, aligned, empty,
    overflow-free second read installs GET. Only Start can release a dirty channel. -/
theorem discard_stream_backlog_ops_confirm {O : Type} (inst : counter_ops.CounterOs O)
    (os queried : O) (client : counter_ops.ClientState) (channel : U32)
    (prof : profiler_ops.RmIds) (empty cur : rm_proto.Cursor)
    (chan : client.channel = .Some channel) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (acked : O) (reply : rm_proto.Cursor)
    (ack : if cur.available &&& (~~~ 31#u64) > 0#u64 then
      inst.pm_update queried prof { empty with consumed := cur.available &&& (~~~ 31#u64), channel } =
        ok (0#i32, acked, reply) else queried = acked)
    (final : O) (rc : I32) (check : rm_proto.Cursor)
    (recheck : inst.pm_update acked prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (rc, final, check)) :
    counter_ops.discard_stream_backlog_ops inst os client =
      if rc ≠ 0#i32 then ok (rc, final,
        { client with stream := { client.stream with backlog_dirty := true } })
      else if check.overflow ≠ 0#u8 then ok ((-11)#i32, final,
        { client with stream := { client.stream with backlog_dirty := true } })
      else if check.available ≠ 0#u64 ∨ check.put &&& 31#u64 ≠ 0#u64 ∨ check.put ≠ cur.put then
        ok ((-11)#i32, final, pendingDiscard client cur)
      else ok (0#i32, final, reconciled client cur check) := by
  have nz : client.stream.buf_size.val ≠ 0 := by scalar_tac
  have rem : core.num.U64.checked_rem check.put client.stream.buf_size =
      ok (.Some ⟨check.put.bv % client.stream.buf_size.bv⟩) := by
    simp [core.num.U64.checked_rem, HMod.hMod, UScalar.rem, nz]
  simp at size
  split at ack <;> rename_i amount <;> simp at amount <;> (try simp at ack) <;>
    simp [counter_ops.discard_stream_backlog_ops, chan, Nat.not_lt.mpr size, profiler, init, query,
      amount, ack, recheck, rem, lift, CoreModels.core.option.Option.unwrap_or,
      pendingDiscard, reconciled] <;>
    split_ifs <;> simp_all <;> apply UScalar.eq_of_val_eq <;> symm <;> assumption

theorem discard_stream_backlog_ops_idle {O : Type} (inst : counter_ops.CounterOs O)
    (os queried final : O) (client : counter_ops.ClientState) (channel : U32)
    (prof : profiler_ops.RmIds) (empty cur check : rm_proto.Cursor)
    (chan : client.channel = .Some channel) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (first : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (second : inst.pm_update queried prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, final, check))
    (idle : cur.available = 0#u64) (still : check.available = 0#u64)
    (clear : cur.overflow = 0#u8) (clean : check.overflow = 0#u8)
    (aligned : check.put &&& 31#u64 = 0#u64) (stable : check.put = cur.put)
    (same : (⟨check.put.bv % client.stream.buf_size.bv⟩ : U64) = client.stream.get) :
    counter_ops.discard_stream_backlog_ops inst os client = ok (0#i32, final, client) := by
  rw [discard_stream_backlog_ops_confirm inst os queried client channel prof empty cur chan size
    profiler init first queried empty (by simp [idle]) final 0#i32 check second]
  simp [still, clean, aligned, ← stable, reconciled, same, pendingDiscard, idle, clear]

/-- Empty, individually aligned reads cannot certify a moving producer. -/
theorem discard_stream_backlog_ops_aligned_skew {O : Type} (inst : counter_ops.CounterOs O)
    (os queried final : O) (client : counter_ops.ClientState) (channel : U32)
    (prof : profiler_ops.RmIds) (empty cur check : rm_proto.Cursor)
    (chan : client.channel = .Some channel) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (first : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (second : inst.pm_update queried prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, final, check))
    (idle : cur.available = 0#u64) (still : check.available = 0#u64)
    (clear : check.overflow = 0#u8) (before : cur.put = 64#u64) (after : check.put = 0#u64) :
    counter_ops.discard_stream_backlog_ops inst os client =
      ok ((-11)#i32, final, pendingDiscard client cur) := by
  rw [discard_stream_backlog_ops_confirm inst os queried client channel prof empty cur chan size
    profiler init first queried empty (by simp [idle]) final 0#i32 check second]
  simp [still, clear, before, after]

/-- Recover the actual driver exchanges from any return following a successful
    first query. An acknowledgement error is the only exit before recheck. -/
private theorem discard_exchanges {O : Type} (inst : counter_ops.CounterOs O)
    (os queried : O) (client : counter_ops.ClientState) (channel : U32)
    (prof : profiler_ops.RmIds) (empty cur : rm_proto.Cursor)
    (chan : client.channel = .Some channel) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (rc : I32) (final : O) (next : counter_ops.ClientState)
    (run : counter_ops.discard_stream_backlog_ops inst os client = ok (rc, final, next)) :
    (rc ≠ 0#i32 ∧ next = { client with stream := { client.stream with backlog_dirty := true } } ∧
      cur.available &&& (~~~ 31#u64) > 0#u64 ∧ ∃ reply,
        inst.pm_update queried prof { empty with consumed := cur.available &&& (~~~ 31#u64), channel } =
          ok (rc, final, reply)) ∨
    ∃ acked reply crc result check,
      (if cur.available &&& (~~~ 31#u64) > 0#u64 then
        inst.pm_update queried prof { empty with consumed := cur.available &&& (~~~ 31#u64), channel } =
          ok (0#i32, acked, reply) else queried = acked) ∧
      inst.pm_update acked prof
        { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
          ok (crc, result, check) := by
  simp only [counter_ops.discard_stream_backlog_ops, chan, size, ite_false, profiler, init,
    bind_ok, query, lift] at run
  by_cases pos : cur.available &&& (~~~ 31#u64) > 0#u64
  · have positive := pos
    simp at positive
    simp [positive] at run
    obtain ⟨⟨arc, acked, reply⟩, ack, run⟩ := bind_success run
    by_cases success : arc = 0#i32
    · subst arc
      simp at run
      obtain ⟨⟨crc, result, check⟩, recheck, _⟩ := bind_success run
      exact .inr ⟨acked, reply, crc, result, check, by simpa [pos, positive] using ack, recheck⟩
    · simp [i32_val_ne_zero success] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      exact .inl ⟨success, by rw [chan], pos, reply, by simpa using ack⟩
  · have zero := pos
    simp at zero
    simp [zero] at run
    obtain ⟨_, _, run⟩ := bind_success run
    obtain ⟨⟨crc, result, check⟩, recheck, _⟩ := bind_success run
    exact .inr ⟨queried, empty, crc, result, check, by rw [ite_eq_right pos], recheck⟩

/-- A failed consume, a first-read overflow, or an overflow reported by a
    successful confirmation keeps drains locked out. Without a consume the
    confirmation uses the OS state returned directly by the first query. -/
theorem discard_stream_backlog_ops_marks_dirty_on_ack_or_overflow {O : Type}
    (inst : counter_ops.CounterOs O) (os queried : O) (client : counter_ops.ClientState)
    (channel : U32) (prof : profiler_ops.RmIds) (empty cur : rm_proto.Cursor)
    (chan : client.channel = .Some channel) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (rc : I32) (final : O) (next : counter_ops.ClientState)
    (run : counter_ops.discard_stream_backlog_ops inst os client = ok (rc, final, next))
    (err : rc ≠ 0#i32)
    (risk : cur.available &&& (~~~ 31#u64) > 0#u64 ∨ cur.overflow ≠ 0#u8 ∨
      ∃ result check, inst.pm_update queried prof
        { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
          ok (0#i32, result, check) ∧ check.overflow ≠ 0#u8) :
    next.stream.backlog_dirty = true ∧
      next = { client with stream := { client.stream with backlog_dirty := true } } := by
  suffices next = { client with stream := { client.stream with backlog_dirty := true } } from
    ⟨by rw [this], this⟩
  rcases discard_exchanges inst os queried client channel prof empty cur chan size profiler init
    query rc final next run with ⟨_, rfl, _⟩ | ⟨acked, reply, crc, result, check, ack, read⟩
  · rfl
  rw [discard_stream_backlog_ops_confirm inst os queried client channel prof empty cur chan size
    profiler init query acked reply ack result crc check read] at run
  by_cases marked : cur.available &&& (~~~ 31#u64) > 0#u64 ∨ cur.overflow ≠ 0#u8
  · have dirty : pendingDiscard client cur = { client with stream := { client.stream with backlog_dirty := true } } := by
      unfold pendingDiscard
      split_ifs <;> simp_all
    split_ifs at run <;> simp only [RustM.ok.injEq, Prod.mk.injEq] at run <;>
      obtain ⟨rfl, rfl, rfl⟩ := run <;> first | exact dirty | rfl | contradiction
  · rw [ite_eq_right (fun h => marked (.inl h))] at ack
    subst acked
    obtain ⟨_, _, overflow, flag⟩ := (or_iff_not_imp_left.mp
      (or_assoc.mpr risk)) marked
    rw [read] at overflow
    simp only [RustM.ok.injEq, Prod.mk.injEq] at overflow
    obtain ⟨rfl, rfl, rfl⟩ := overflow
    rw [ite_eq_right (by simp), ite_eq_left flag] at run
    simp at run
    rw [← run.2.2]

/-- A successful discard supplies witnesses for both hardware reads and for
    the whole-packet acknowledgement between them (if any). -/
def confirmedDiscard {O : Type} (inst : counter_ops.CounterOs O) (os after : O)
    (client : counter_ops.ClientState) (prof : profiler_ops.RmIds) (cur check : rm_proto.Cursor) : Prop :=
  ∃ channel empty queried acked reply,
    client.channel = .Some channel ∧ rm_proto.Cursor.empty = ok empty ∧
    inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur) ∧
    (if cur.available &&& (~~~ 31#u64) > 0#u64 then
      inst.pm_update queried prof { empty with consumed := cur.available &&& (~~~ 31#u64), channel } =
        ok (0#i32, acked, reply) else queried = acked) ∧
    inst.pm_update acked prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, after, check) ∧
    check.overflow = 0#u8 ∧ check.available = 0#u64 ∧ check.put &&& 31#u64 = 0#u64 ∧ check.put = cur.put

theorem discard_stream_backlog_ops_success {O : Type} (inst : counter_ops.CounterOs O)
    (os after : O) (client cleaned : counter_ops.ClientState) (prof : profiler_ops.RmIds)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (run : counter_ops.discard_stream_backlog_ops inst os client = ok (0#i32, after, cleaned)) :
    ∃ cur check, confirmedDiscard inst os after client prof cur check ∧ cleaned = reconciled client cur check := by
  cases chan : client.channel with
  | none => simp [counter_ops.discard_stream_backlog_ops, chan] at run
  | some channel =>
    by_cases small : client.stream.buf_size < 32#u64
    · simp [counter_ops.discard_stream_backlog_ops, chan, small] at run
    have exchanges := run
    simp only [counter_ops.discard_stream_backlog_ops, chan, small, ite_false, profiler, bind_ok] at exchanges
    obtain ⟨empty, init, exchanges⟩ := bind_success exchanges
    obtain ⟨⟨urc, queried, cur⟩, query, _⟩ := bind_success exchanges
    by_cases good : urc = 0#i32
    case neg =>
      rw [discard_stream_backlog_ops_query_failure inst os queried urc client channel prof empty cur
        chan small profiler init query good] at run
      simp only [RustM.ok.injEq, Prod.mk.injEq] at run
      exact (good run.1).elim
    subst urc
    rcases discard_exchanges inst os queried client channel prof empty cur chan small profiler init
      query _ after cleaned run with ⟨bad, _⟩ | ⟨acked, reply, crc, result, check, ack, read⟩
    · exact (bad rfl).elim
    rw [discard_stream_backlog_ops_confirm inst os queried client channel prof empty cur chan small
      profiler init query acked reply ack result crc check read] at run
    split at run
    · rename_i err
      simp only [RustM.ok.injEq, Prod.mk.injEq] at run
      exact (err run.1).elim
    rename_i good
    split at run
    · simp at run
    rename_i clear
    split at run
    · simp at run
    rename_i aligned
    simp only [RustM.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl, rfl⟩ := run
    rw [not_ne_iff.mp good] at read
    exact ⟨cur, check, ⟨channel, empty, queried, acked, reply, chan, init, query, ack, read,
      not_ne_iff.mp clear, not_ne_iff.mp (not_or.mp aligned).1, not_ne_iff.mp (not_or.mp (not_or.mp aligned).2).1,
      not_ne_iff.mp (not_or.mp (not_or.mp aligned).2).2⟩, rfl⟩

-- Frame properties are conditional on a normal return, including error codes.
private def onReturn {α : Type} (m : RustM α) (p : α → Prop) :=
  ∀ x, m = ok x → p x

private theorem onReturn_bind {α β : Type} (m : RustM α) (k : α → RustM β) (p : β → Prop) :
    onReturn (Aeneas.Std.bind m k) p ↔ ∀ a, m = ok a → onReturn (k a) p := by
  constructor
  · intro h a run x ret
    exact h x (by rw [run, bind_ok, ret])
  · intro h x run
    obtain ⟨a, first, last⟩ := bind_success run
    exact h a first x last

private theorem onReturn_ok {α : Type} (x : α) (p : α → Prop) :
    onReturn (ok x) p ↔ p x := by simp [onReturn]

private theorem onReturn_if {α : Type} (c : Prop) [Decidable c] (x y : RustM α) (p : α → Prop) :
    onReturn (if c then x else y) p ↔ (c → onReturn x p) ∧ (¬c → onReturn y p) := by
  split <;> simp_all

def count_pending (flags : Array Bool 202#usize) := flags.val.count true
def muxExact (j : counter_ops.MuxJournal) := j.dirty.val = count_pending j.pending

private theorem mux_mark (j : counter_ops.MuxJournal) (inv : muxExact j)
    (i : Usize) (bound : i.val < 202) (flags : Array Bool 202#usize) (n : U32)
    (old : Array.index_usize j.pending i = ok false)
    (update : Array.update j.pending i true = ok flags)
    (inc : CoreModels.core.num.U32.saturating_add j.dirty 1#u32 = ok n) :
    muxExact {j with pending := flags, dirty := n} := by
  have h : i.val < j.pending.val.length := by simpa
  have value : Array.index_usize j.pending i ⦃ v => v = j.pending.val[i.val] ⦄ := by step*
  have set : Array.update j.pending i true ⦃ a => a = j.pending.set i true ⦄ := by step*
  have add := increment_saturating j.dirty
  rw [old,spec_ok] at value
  rw [update,spec_ok] at set
  rw [inc,spec_ok] at add
  have small : j.pending.val.count true ≤ 202 := by simpa using List.count_le_length (a := true) (l := j.pending.val)
  unfold muxExact count_pending at inv ⊢
  simp only [set,Array.set_val_eq,List.count_set h,← value,add]
  simp; omega

private theorem mux_unmark (j : counter_ops.MuxJournal) (inv : muxExact j)
    (i : Usize) (bound : i.val < 202) (flags : Array Bool 202#usize) (n : U32)
    (old : Array.index_usize j.pending i = ok true)
    (update : Array.update j.pending i false = ok flags)
    (dec : CoreModels.core.num.U32.saturating_sub j.dirty 1#u32 = ok n) :
    muxExact {j with pending := flags, dirty := n} := by
  have h : i.val < j.pending.val.length := by simpa
  have value : Array.index_usize j.pending i ⦃ v => v = j.pending.val[i.val] ⦄ := by step*
  have set : Array.update j.pending i false ⦃ a => a = j.pending.set i false ⦄ := by step*
  rw [old,spec_ok] at value
  rw [update,spec_ok] at set
  have sub : n.val = j.dirty.val - 1 := by
    simp only [CoreModels.core.num.U32.saturating_sub, rust_primitives.arithmetic.saturating_sub_u32,
      RustM.ok.injEq] at dec
    subst n
    simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits,
      Nat.max_eq_right (Nat.zero_le _), show (1#u32 : U32).bv.toNat = 1 by rfl]
    exact Nat.mod_eq_of_lt (by have := j.dirty.bv.isLt; omega)
  unfold muxExact count_pending at inv ⊢
  simp only [set,Array.set_val_eq,List.count_set h,← value,sub]
  simp [inv]

theorem program_mux_exact {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (p : profiler_ops.RmIds) (v : pma.Variant) (op : U32 × U32 × U32)
    (j : counter_ops.MuxJournal) (i : U32) (inv : muxExact j) :
    onReturn (counter_ops.program_mux inst os p v op j i) (fun r => muxExact r.2.2) := by
  rcases op with ⟨_,_,_⟩
  simp [counter_ops.program_mux, onReturn_bind, onReturn_if, onReturn_ok, Prod.forall, muxExact] at *
  simp [inv]

private theorem loop_preserves {α β : Type} (body : α → RustM (ControlFlow α β))
    (inv : α → Prop) (post : β → Prop) (measure : α → Nat)
    (one : ∀ s, inv s → onReturn (body s) (fun x => match x with
      | .cont t => inv t ∧ measure t < measure s
      | .done r => post r))
    (s : α) (h : inv s) : onReturn (loop body s) post := by
  rw [loop.eq_def, onReturn_bind]
  intro x step
  have next := one s h x step
  cases x with
  | done r => exact (onReturn_ok _ _).mpr next
  | cont t => exact loop_preserves body inv post measure one t next.1
termination_by measure s
decreasing_by exact next.2

theorem chip_supported_mask_exact (idx : Usize) :
    pma.chip_supported_mask idx = ok
      (if idx.val = 8 ∨ idx.val = 9 then 0xf7#u32
       else if 1 ≤ idx.val ∧ idx.val ≤ 7 then 0x66ff#u32 else 0#u32) := by
  unfold pma.chip_supported_mask
  generalize idx.val = n
  split <;> simp [PmaProof.supported_exact, PmaProof.supported]; split_ifs <;> first | rfl | grind

theorem periodic_mask_feasible_coverage (mask available : U32)
    (accepted : pma.periodic_mask_feasible mask available = ok true) :
    mask ≠ 0#u32 ∧ mask ≤ 1048575#u32 ∧ mask &&& ~~~available = 0#u32 ∧
    ∃ routes, pma.requested_routes core.num.U32.MAX mask = ok routes ∧ routes ≠ 0#u32 ∧
      mask &&& ~~~(PmaProof.armedCounters routes) = 0#u32 := by
  simp only [pma.periodic_mask_feasible,PmaProof.all_metrics_exact,lift,bind_ok,bne_iff_ne] at accepted
  split_ifs at accepted <;> simp at accepted
  obtain ⟨routes,read,yes⟩ := bind_success accepted
  simp [PmaProof.pmm_armed_counter_mask_exact] at yes
  split at yes <;> simp at yes
  exact ⟨by assumption,by scalar_tac,by tauto,routes,read,by scalar_tac,yes⟩

private theorem clean_mux_routes {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32) (a : Array U32 32#usize)
    (es : SlotErrors) (j : counter_ops.MuxJournal) (routes : U32) :
    onReturn (counter_ops.program_stream_muxes_ops_loop inst os p v g m a es 0#u32 j routes 0#u32)
      (fun r => r.2.2.2.1 = 0#u32 → r.1 = routes) := by
  unfold counter_ops.program_stream_muxes_ops_loop
  refine loop_preserves _ (fun s : O × SlotErrors × U32 × counter_ops.MuxJournal × U32 × U32 =>
    s.2.2.1 = 0#u32 → s.2.2.2.2.1 = routes) _ (fun s => 202 - s.2.2.2.2.2.val) ?_
      (os,es,0#u32,j,routes,0#u32) (fun _ => rfl)
  rintro ⟨state,err,q,j,mask,i⟩ hj
  dsimp only at hj
  simp only [counter_ops.program_stream_muxes_ops_loop.body, lift, bind_ok, onReturn_bind,onReturn_if,onReturn_ok]
  refine ⟨?_,fun _ => hj⟩
  intro bound slots _
  have inc (k : U32) (add : i + 1#u32 = ok k) : 202 - k.val < 202 - i.val := by
    have h := @UScalar.add_equiv .U32 i 1#u32
    simp only [add, RustM.match.ok] at h
    scalar_tac
  refine ⟨?_,fun _ k add => ⟨hj,inc k add⟩⟩
  rintro _ (_|op) _
  all_goals simp only [onReturn_if,onReturn_bind,onReturn_ok]
  · exact ⟨fun _ => hj,fun _ k add => ⟨hj,inc k add⟩⟩
  rintro ⟨⟨rc,ioctl,uncertain⟩,next,j'⟩ write
  have nz : nextSeq q ≠ 0#u32 := by
    have h := increment_saturating q
    change ok (nextSeq q) ⦃ p => p.val = min 4294967295 (q.val + 1) ⦄ at h
    rw [spec_ok] at h
    scalar_tac
  by_cases clean : rc = 0#i32
  · subst rc
    simp [onReturn_bind,onReturn_if,onReturn_ok,-Bool.forall_bool]
    intro _ _
    exact ⟨fun _ k a => ⟨hj,inc k a⟩,fun _ _ _ _ _ k a => ⟨hj,inc k a⟩⟩
  have ne : rc.val ≠ 0 := by scalar_tac
  simp [ne,record_stream_error_exact,onReturn_bind,onReturn_if,onReturn_ok,-Bool.forall_bool,nz]
  exact ⟨fun _ _ _ => ⟨fun _ k a => inc k a,fun _ _ _ _ _ k a => inc k a⟩,fun _ k a => inc k a⟩

private theorem routes_filter (mask physical routes : U32) (nz : mask ≠ 0#u32)
    (read : pma.requested_routes core.num.U32.MAX mask = ok routes) :
    pma.requested_routes physical mask = ok (routes &&& physical) := by
  simp only [pma.requested_routes,nz,ite_false] at read ⊢
  obtain ⟨selected,loopRun,result⟩ := bind_success read
  rw [loopRun,bind_ok]
  have all : selected &&& core.num.U32.MAX = selected := by
    apply UScalar.eq_of_val_eq
    change (selected.bv &&& BitVec.allOnes 32).toNat = _
    rw [BitVec.and_allOnes]; rfl
  simp only [lift,bind_ok,all] at result ⊢
  split_ifs at result ⊢ <;> apply RustM.ok_injective at result <;> subst routes <;> try rfl
  all_goals
    congr 1
    apply UScalar.eq_of_val_eq
    change (0#32).toNat = (0#32 &&& physical.bv).toNat
    rw [BitVec.zero_and]

private theorem or_flag (u c : U32) (b : Bool) :
    (if b then u ||| c else u) = u ||| (if b then c else 0#u32) := by
  cases b
  · apply UScalar.eq_of_val_eq
    change u.bv.toNat = (u.bv ||| 0#32).toNat
    rw [BitVec.or_zero]
  · rfl

private theorem flag_bit (u : U32) (b : Bool) (i : Nat) :
    (if b then u else 0#u32).bv.getLsbD i = (b && u.bv.getLsbD i) := by
  cases b <;> simp

private theorem or_bit (u v : U32) (i : Nat) :
    (u ||| v).bv.getLsbD i = (u.bv.getLsbD i || v.bv.getLsbD i) := by
  exact BitVec.getLsbD_or

private theorem armed_bit (u : U32) (i : Nat) :
    (PmaProof.armedCounters u).bv.getLsbD i =
     ((u &&& 1#u32 != 0#u32) && (81#32).getLsbD i ||
      (u &&& 2#u32 != 0#u32) && (32#32).getLsbD i ||
      (u &&& 4#u32 != 0#u32) && (128#32).getLsbD i ||
      (u &&& 8#u32 != 0#u32) && (2#32).getLsbD i ||
      (u &&& 512#u32 != 0#u32) && (1544#32).getLsbD i ||
      (u &&& 1024#u32 != 0#u32) && (4#32).getLsbD i ||
      (u &&& 4096#u32 != 0#u32) && (24576#32).getLsbD i) := by
  simp only [PmaProof.armedCounters,or_flag,or_bit,flag_bit]
  rfl

private theorem one_bit (u : U32) (k : Nat) (small : k < 32) :
    (u &&& (⟨BitVec.twoPow 32 k⟩ : U32) != 0#u32) = u.bv.getLsbD k := by
  change ((⟨u.bv &&& BitVec.twoPow 32 k⟩ : U32) != 0#u32) = _
  rw [BitVec.and_twoPow]
  split
  · rename_i onBit
    rw [onBit, bne_iff_ne]
    intro h
    have e := congrArg (fun u : U32 => u.bv.getLsbD k) h
    change (BitVec.twoPow 32 k).getLsbD k = (0#32).getLsbD k at e
    rw [BitVec.getLsbD_twoPow] at e
    simp [small] at e
  · rename_i off
    simp [off]; rfl

-- The seven physical units have disjoint output words. Checking the 32
-- word positions suffices even for arbitrary symbolic route masks.
private theorem armed_inter (u v : U32) :
    PmaProof.armedCounters (u &&& v) = PmaProof.armedCounters u &&& PmaProof.armedCounters v := by
  apply UScalar.eq_of_val_eq
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change _ = ((PmaProof.armedCounters u).bv &&& (PmaProof.armedCounters v).bv).getLsbD i
  rw [BitVec.getLsbD_and,armed_bit,armed_bit,armed_bit]
  have bit (k : Nat) (small : k < 32) (c : U32) (eq : c = ⟨BitVec.twoPow 32 k⟩) :
      (u &&& v &&& c != 0#u32) = ((u &&& c != 0#u32) && (v &&& c != 0#u32)) := by
    subst c
    rw [one_bit _ _ small,one_bit _ _ small,one_bit _ _ small]
    exact BitVec.getLsbD_and
  simp only [bit 0 (by decide) 1#u32 rfl,bit 1 (by decide) 2#u32 rfl,
    bit 2 (by decide) 4#u32 rfl,bit 3 (by decide) 8#u32 rfl,bit 9 (by decide) 512#u32 rfl,
    bit 10 (by decide) 1024#u32 rfl,bit 12 (by decide) 4096#u32 rfl]
  change i < 32 at hi
  iterate 32
    cases i
    · simp +decide
    rename_i i
  omega

private theorem coverage_inter (mask u v : U32)
    (hu : mask &&& ~~~(PmaProof.armedCounters u) = 0#u32)
    (hv : mask &&& ~~~(PmaProof.armedCounters v) = 0#u32) :
    mask &&& ~~~(PmaProof.armedCounters (u &&& v)) = 0#u32 := by
  rw [armed_inter]
  have a := congrArg UScalar.bv hu
  have b := congrArg UScalar.bv hv
  change mask.bv &&& ~~~(PmaProof.armedCounters u).bv = 0#32 at a
  change mask.bv &&& ~~~(PmaProof.armedCounters v).bv = 0#32 at b
  apply UScalar.eq_of_val_eq
  change (mask.bv &&& ~~~((PmaProof.armedCounters u).bv &&& (PmaProof.armedCounters v).bv)).toNat = _
  rw [BitVec.not_and,BitVec.and_or_distrib_left,a,b]
  rfl

/-- The error sequence starts at zero and saturates. A clean return from
    the actual mux loop therefore cannot have dropped a route. -/
theorem feasible_mux_coverage {O : Type} (inst : counter_ops.CounterOs O)
    (os muxed : O) (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32)
    (a : Array U32 32#usize) (es es' : SlotErrors) (j pending : counter_ops.MuxJournal)
    (physical mux : U32)
    (hardware : pma.stream_routes v j.available = ok physical)
    (feasible : pma.periodic_mask_feasible j.required (PmaProof.armedCounters physical) = ok true)
    (clean : counter_ops.program_stream_muxes_ops inst os p v (g,m,a) es 0#u32 j =
      ok (mux,muxed,es',0#u32,pending)) :
    j.required ≠ 0#u32 ∧ mux ≠ 0#u32 ∧
    j.required &&& ~~~(PmaProof.armedCounters mux) = 0#u32 := by
  obtain ⟨nz,_,avail,routes,read,_,cover⟩ := periodic_mask_feasible_coverage _ _ feasible
  have selected := routes_filter _ physical _ nz read
  rw [program_stream_muxes_ops_exact _ _ _ _ _ _ _ _ _ _ _ _ hardware selected] at clean
  have eq : mux = routes &&& physical := clean_mux_routes inst os p v g m a es j _ _ clean rfl
  rw [eq]
  have both := coverage_inter _ _ _ cover avail
  refine ⟨nz,?_,both⟩
  intro none
  rw [none] at both
  have bv := congrArg UScalar.bv both
  change j.required.bv &&& BitVec.allOnes 32 = 0#32 at bv
  rw [BitVec.and_allOnes] at bv
  exact nz (UScalar.eq_of_val_eq (congrArg BitVec.toNat bv))

private theorem empty_banks_off (mask : U32) (base : Nat → U32) (n : Nat)
    (empty : expectedBanks mask base n = []) :
    ∀ i < n, mask.bv.getLsbD i = false := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [expectedBanks] at empty
    intro i lt
    by_cases last : i = n
    · subst i
      simpa using empty.2
    exact ih empty.1 i (by omega)

/-- Start with the physical stream routes and an accepted mask. No
    hypothesis assumes that the mux result is nonzero or covers a slot.
    The first rank programs the peripheral banks once, and every active
    rank programs the selected TPC banks in descriptor order. -/
theorem periodic_programming_complete {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32)
    (a : Array U32 32#usize) (es muxErrors : SlotErrors) (j pending : counter_ops.MuxJournal)
    (physical mux : U32) (ranks : Nat) (state : Nat → Nat → O) (base : Nat → Nat → U32)
    (hardware : pma.stream_routes v j.available = ok physical)
    (feasible : pma.periodic_mask_feasible j.required (PmaProof.armedCounters physical) = ok true)
    (clean : counter_ops.program_stream_muxes_ops inst os p v (g,m,a) es 0#u32 j =
      ok (mux,state 0 0,muxErrors,0#u32,pending))
    (ready : ReadyPlan inst p v g m a mux ranks state base)
    (armed : Banks) (final : O) (bases : Banks) (es' : SlotErrors) (q' : U32) (count : Usize) (units : U32)
    (run : counter_ops.program_stream_units_ops inst (state 0 0) p v g m a mux j.required
      armed muxErrors 0#u32 = ok ((count,units),final,bases,es',q')) :
    mux ≠ 0#u32 ∧ units = mux ∧ j.required &&& ~~~(PmaProof.armedCounters units) = 0#u32 ∧
    0 < count.val ∧ count.val = (deviceBanks mux base ranks).length ∧
    bases.val.take count.val = deviceBanks mux base ranks := by
  obtain ⟨nz,nonempty,cover⟩ := feasible_mux_coverage inst os _ p v g m a es muxErrors j pending physical mux
    hardware feasible clean
  obtain ⟨same,len,recorded⟩ := program_stream_units_ops_complete inst p v g m a mux j.required nz
    ranks state base ready armed muxErrors 0#u32 final bases es' q' count units run
  subst units
  refine ⟨nonempty,rfl,cover,?_,len,recorded⟩
  have first := deviceBanks_mono mux base (show 1 ≤ ranks from ready.nonempty)
  simp [deviceBanks,rankMask] at first
  by_contra h
  have empty : expectedBanks mux (base 0) 13 = [] := List.length_eq_zero_iff.mp (by omega)
  have high := (ready.replies 0#u32 ready.nonempty).1.1
  apply nonempty
  apply UScalar.eq_of_val_eq
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  change mux.bv.getLsbD i = (0#32).getLsbD i
  rw [BitVec.getLsbD_zero]
  by_cases small : i < 13
  · exact empty_banks_off _ _ _ empty i small
  exact high i (by omega)


theorem clear_muxes_ops_exact {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32) (a : Array U32 32#usize)
    (j : counter_ops.MuxJournal) (keep : U32) (inv : muxExact j) :
    onReturn (counter_ops.clear_muxes_ops inst os p v (g,m,a) j keep) (fun r => muxExact r.2.2) := by
  unfold counter_ops.clear_muxes_ops counter_ops.clear_muxes_ops_loop
  refine loop_preserves _ (fun s : O × counter_ops.MuxJournal × U32 × I32 => muxExact s.2.1 ∧ s.2.2.1.val ≤ 202) _ (fun s => s.2.2.1.val) ?_ _ ⟨inv, by simp⟩
  rintro ⟨state,j,i,first⟩ ⟨hj,bound⟩
  dsimp only at hj bound
  simp only [counter_ops.clear_muxes_ops_loop.body, lift, bind_ok, onReturn_bind,onReturn_if,onReturn_ok, Prod.forall]
  refine ⟨?_,fun _ => hj⟩
  intro pos k sub b read
  have dec := @UScalar.sub_equiv .U32 i 1#u32
  simp only [sub, RustM.match.ok] at dec
  have lt : k.val < i.val := by scalar_tac
  have small : (UScalar.cast .Usize k).val < 202 := by scalar_tac
  have same : (muxExact j ∧ k.val ≤ 202) ∧ k.val < i.val := ⟨⟨hj,by omega⟩,lt⟩
  refine ⟨?_, fun _ => same⟩
  rintro rfl slots _
  refine ⟨?_,fun _ => same⟩
  intro _ op _ next rc _
  simp [onReturn_if,onReturn_bind,onReturn_ok,hj,lt,show k.val ≤ 202 by omega]
  exact fun _ flags upd n decr => mux_unmark j hj _ small flags n read upd decr

theorem program_stream_muxes_ops_dirty_exact {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (p : profiler_ops.RmIds) (v : pma.Variant) (g m : U32) (a : Array U32 32#usize)
    (es : SlotErrors) (seq : U32) (j : counter_ops.MuxJournal) (inv : muxExact j) :
    onReturn (counter_ops.program_stream_muxes_ops inst os p v (g,m,a) es seq j)
      (fun r => muxExact r.2.2.2.2) := by
  simp [counter_ops.program_stream_muxes_ops,onReturn_bind]
  intro _ _ routes _
  unfold counter_ops.program_stream_muxes_ops_loop
  refine loop_preserves _ (fun s : O × SlotErrors × U32 × counter_ops.MuxJournal × U32 × U32 =>
    muxExact s.2.2.2.1) _ (fun s => 202 - s.2.2.2.2.2.val) ?_ (os,es,seq,j,routes,0#u32) inv
  rintro ⟨state,err,q,j,mask,i⟩ hj
  dsimp only at hj
  simp only [counter_ops.program_stream_muxes_ops_loop.body, lift, bind_ok, onReturn_bind,onReturn_if,onReturn_ok]
  refine ⟨?_,fun _ => hj⟩
  intro bound slots _
  have inc (k : U32) (add : i + 1#u32 = ok k) : 202 - k.val < 202 - i.val := by
    have h := @UScalar.add_equiv .U32 i 1#u32
    simp only [add, RustM.match.ok] at h
    scalar_tac
  refine ⟨?_,fun _ k add => ⟨hj,inc k add⟩⟩
  rintro _ (_|op) _
  all_goals simp only [onReturn_if,onReturn_bind,onReturn_ok]
  · exact ⟨fun _ => hj,fun _ k add => ⟨hj,inc k add⟩⟩
  rintro ⟨⟨rc,ioctl,uncertain⟩,next,j'⟩ write
  have good := program_mux_exact inst state p v op j i hj _ write
  dsimp only at good
  have small : (UScalar.cast .Usize i).val < 202 := by scalar_tac
  simp [onReturn_bind,onReturn_if,onReturn_ok,Prod.forall,good, -Bool.forall_bool]
  refine ⟨?_,fun _ => ⟨?_,fun _ _ _ _ _ k add => inc k add⟩⟩
  all_goals
    intro _ b read
    refine ⟨fun _ _ _ _ _ k add => inc k add, ?_⟩
    rintro rfl flags upd n add _ _ _ _ k step
    exact ⟨mux_mark j' good _ small flags n read upd add,inc k step⟩

theorem discard_stream_backlog_ops_monotone {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (client : counter_ops.ClientState) (r : I32 × O × counter_ops.ClientState)
    (run : counter_ops.discard_stream_backlog_ops inst os client = ok r)
    (dirty : client.stream.backlog_dirty = true) : r.2.2.stream.backlog_dirty = true := by
  suffices all : onReturn (counter_ops.discard_stream_backlog_ops inst os client)
      (fun res => res.2.2.stream.backlog_dirty = true) from all r run
  cases h : client.channel <;>
    simp [counter_ops.discard_stream_backlog_ops, h, onReturn_bind, onReturn_if, onReturn_ok,
      Prod.forall, dirty]

theorem discard_stream_backlog_ops_preserves_gen_owned {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (client : counter_ops.ClientState) :
    ∀ r, counter_ops.discard_stream_backlog_ops inst os client = ok r →
      r.2.2.stream.gen_owned = client.stream.gen_owned ∧
      r.2.2.stream.lts_clk_khz = client.stream.lts_clk_khz ∧ r.2.2.stream.min_ts = client.stream.min_ts := by
  change onReturn (counter_ops.discard_stream_backlog_ops inst os client)
    (fun r => r.2.2.stream.gen_owned = client.stream.gen_owned ∧
      r.2.2.stream.lts_clk_khz = client.stream.lts_clk_khz ∧ r.2.2.stream.min_ts = client.stream.min_ts)
  cases h : client.channel <;>
    simp [counter_ops.discard_stream_backlog_ops, h, onReturn_bind, onReturn_if, onReturn_ok,
      Prod.forall]

theorem activate_periodic_stream_ops_frame {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (client : counter_ops.ClientState) (v : pma.Variant) (ns : U64) (idx : U32)
    (bases : Array U32 387#usize) (n : Usize) :
    ∀ r, counter_ops.activate_periodic_stream_ops inst os client v ns idx bases n = ok r →
      r.2.2.stream.gen_owned = client.stream.gen_owned ∧
      r.2.2.stream.lts_clk_khz = client.stream.lts_clk_khz ∧ r.2.2.stream.min_ts = client.stream.min_ts ∧
      (client.stream.backlog_dirty = true → r.2.2.stream.backlog_dirty = true) := by
  change onReturn (counter_ops.activate_periodic_stream_ops inst os client v ns idx bases n)
    (fun r => r.2.2.stream.gen_owned = client.stream.gen_owned ∧
      r.2.2.stream.lts_clk_khz = client.stream.lts_clk_khz ∧ r.2.2.stream.min_ts = client.stream.min_ts ∧
      (client.stream.backlog_dirty = true → r.2.2.stream.backlog_dirty = true))
  unfold counter_ops.activate_periodic_stream_ops
  rw [onReturn_bind]
  intro p _
  rw [onReturn_bind]
  rintro ⟨rc, after, c⟩ discard
  have frame := discard_stream_backlog_ops_preserves_gen_owned _ _ _ _ discard
  have dirty := discard_stream_backlog_ops_monotone _ _ _ _ discard
  dsimp only at frame dirty
  simp [onReturn_bind, onReturn_if, onReturn_ok, Prod.forall, frame.1, frame.2.1, frame.2.2]
  repeat' first | exact dirty | (intro) | apply And.intro

/-- Every successful activation has a confirmed second cursor, followed by
    the GPU sample and an acknowledged trigger batch in that OS state. -/
theorem activate_periodic_stream_ops_success {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client cleaned : counter_ops.ClientState) (p : profiler_ops.RmIds)
    (v : pma.Variant) (ns ts : U64) (idx : U32) (bases : Array U32 387#usize)
    (n kept : Usize) (dirty backlog : Bool)
    (prof : counter_ops.client_profiler client.root = ok p)
    (run : counter_ops.activate_periodic_stream_ops inst os client v ns idx bases n =
      ok ((0#i32, kept, dirty, backlog, ts), final, cleaned)) :
    ∃ after cur check sampled empty trigger reply,
      confirmedDiscard inst os after client p cur check ∧ cleaned = reconciled client cur check ∧
      inst.rm_sample_gpu after cleaned.root.fd cleaned.root.client counter_ops.SUB = ok ((0#i32, ts), sampled) ∧
      rm_proto.Batch.empty 0#u32 = ok empty ∧
      counter_ops.activate_periodic_stream_ops_loop v ns idx 0#i32 empty true = ok (0#i32, trigger) ∧
      counter_ops.exec_batch_ops inst sampled p trigger true = ok (0#i32, final, reply) ∧
      kept = n ∧ dirty = false ∧ backlog = false := by
  simp only [counter_ops.activate_periodic_stream_ops, prof, bind_ok] at run
  obtain ⟨⟨brc, after, c⟩, disc, run⟩ := bind_success run
  by_cases h : brc = 0#i32
  case neg =>
    simp [i32_val_ne_zero h] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_success run
    simp at run
    split at run <;> simp [h] at run
  subst brc
  obtain ⟨cur, check, confirmed, same⟩ := discard_stream_backlog_ops_success _ _ _ _ _ _ prof disc
  simp at run
  obtain ⟨⟨⟨trc, time⟩, sampled⟩, sample, run⟩ := bind_success run
  by_cases h : trc = 0#i32
  case neg =>
    simp [i32_val_ne_zero h] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_success run
    simp at run
    split at run <;> simp [h] at run
  subst trc
  simp at run
  obtain ⟨empty, fresh, run⟩ := bind_success run
  obtain ⟨⟨err, batch⟩, fill, run⟩ := bind_success run
  by_cases h : err = 0#i32
  case neg =>
    simp [i32_val_ne_zero h] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_success run
    simp at run
    split at run <;> simp [h] at run
  subst err
  simp at run
  obtain ⟨⟨rc, done, reply⟩, send, run⟩ := bind_success run
  by_cases h : rc = 0#i32
  case neg =>
    simp [i32_val_ne_zero h] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_success run
    obtain ⟨_, _, run⟩ := bind_success run
    simp [h] at run
  subst rc
  simp at run
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := run
  exact ⟨after, cur, check, sampled, empty, batch, reply, confirmed, same, sample, fresh, fill, send, rfl, rfl, rfl⟩

def startOutcome {O : Type} (inst : counter_ops.CounterOs O) (prepared final : O)
    (first next : counter_ops.ClientState) (v : pma.Variant) (ns : U64) (idx : U32)
    (bases : Array U32 387#usize) (n : Usize) (status rc : I32) : Prop :=
  ∃ c kept dirty backlog ts,
    (if status = 0#i32 then
      counter_ops.activate_periodic_stream_ops inst prepared first v ns idx bases n =
        ok ((rc, kept, dirty, backlog, ts), final, c)
    else final = prepared ∧ c = first ∧ rc = status) ∧
    next.stream.get = c.stream.get ∧
    (if rc = 0#i32 then
      next.stream.min_ts = ts ∧ next.stream.lts_clk_khz = 0#u32 ∧ next.stream.prev_ts = 0#u64 ∧
      next.stream.cur_ts = 0#u64 ∧ next.stream.streaming = true
    else next.stream.min_ts = first.stream.min_ts ∧ next.stream.lts_clk_khz = first.stream.lts_clk_khz)

/-- Once validation and any disarm retries have succeeded, every Start
    returns the discard failure verbatim or runs setup in the confirmed OS
    state. No hypothesis about the previous backlog flag is required. -/
theorem start_attempt_ops_always_reconciles_before_setup (checked : Bool) {O : Type}
    (inst : counter_ops.CounterOs O) (os final : O) (active result : counter_ops.ActiveState)
    (client next : counter_ops.ClientState) (v : pma.Variant) (p : profiler_ops.RmIds)
    (ns ticks : U64) (required : U32) (rc : I32)
    (allowed : client.stream.gen_owned = true → checked = true)
    (owned : active.owned = .Some client) (programmed : client.programmed = .Some v)
    (clean : client.stream.trigger_dirty = false) (idle : client.armed_count = 0#usize)
    (stopped : client.stream.streaming = false) (drained : client.stream.tail_pending = false)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32)
    (prof : counter_ops.client_profiler client.root = ok p)
    (run : counter_ops.start_attempt_ops inst os (.Some active) ns required checked =
      ok (rc, final, .Some result)) (returned : result.owned = .Some next) :
    (rc ≠ 0#i32 ∧ counter_ops.discard_stream_backlog_ops inst os client = ok (rc, final, next) ∧
      result = { active with owned := .Some next }) ∨
    ∃ after cur check empty status n idx prepared bases journal,
      counter_ops.discard_stream_backlog_ops inst os client = ok (0#i32, after, reconciled client cur check) ∧
      confirmedDiscard inst os after client p cur check ∧
      core.array.repeat 387#usize core.U32.Insts.CoreCloneClone 0#u32 = ok empty ∧
      counter_ops.prepare_periodic_setup_ops inst after p v (client.gpcs, client.max_tpc, client.gpc_masks)
        ns required empty client.mux = ok ((status, n, idx), prepared, bases,journal) ∧
      startOutcome inst prepared final { reconciled client cur check with mux := journal } next v ns idx bases n status rc := by
  cases active
  simp only at owned
  subst owned
  simp only [counter_ops.start_attempt_ops, CoreModels.core.option.Option.as_mut, bind_ok,
    CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some,
    PmaProof.supported_exact, lift] at run
  have validVal := congrArg UScalar.val valid
  simp at validVal
  simp [control_allowed allowed, programmed, period, validVal, prof, clean, idle, stopped, drained] at run
  obtain ⟨⟨brc, after, cleaned⟩, discard, run⟩ := bind_success run
  by_cases success : brc = 0#i32
  case neg =>
    simp [i32_val_ne_zero success] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    simp at returned
    subst next
    exact .inl ⟨success, discard, rfl⟩
  subst brc
  obtain ⟨cur, check, confirmed, rfl⟩ :=
    discard_stream_backlog_ops_success inst os after client cleaned p prof discard
  simp at run
  obtain ⟨empty, init, run⟩ := bind_success run
  obtain ⟨⟨⟨status, n, idx⟩, prepared, bases,journal⟩, setup, run⟩ := bind_success run
  refine .inr ⟨after, cur, check, empty, status, n, idx, prepared, bases, journal, discard, confirmed, init, setup, ?_⟩
  obtain ⟨⟨last, c, code, kept, dirty, backlog, ts⟩, activation, run⟩ := bind_success run
  let first := { reconciled client cur check with mux := journal }
  have phase : (if status = 0#i32 then
      counter_ops.activate_periodic_stream_ops inst prepared first v ns idx bases n =
        ok ((code, kept, dirty, backlog, ts), last, c)
      else last = prepared ∧ c = first ∧ code = status) ∧
      c.stream.min_ts = first.stream.min_ts ∧ c.stream.lts_clk_khz = first.stream.lts_clk_khz := by
    split at activation
    · rename_i good
      obtain ⟨⟨_, _, _⟩, act, ret⟩ := bind_success activation
      simp at ret
      obtain ⟨rfl,rfl,rfl⟩ := ret
      have frame := activate_periodic_stream_ops_frame _ _ _ _ _ _ _ _ _ act
      exact ⟨by rw [ite_eq_left (by simpa using good)]; exact act, frame.2.2.1, frame.2.1⟩
    · rename_i bad
      simp only [RustM.ok.injEq, Prod.mk.injEq] at activation
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := activation
      exact ⟨by rw [ite_eq_right (by simpa using bad)]; exact ⟨rfl,rfl,rfl⟩, rfl, rfl⟩
  obtain ⟨a, retain, run⟩ := bind_success run
  obtain ⟨b, trigger, run⟩ := bind_success run
  obtain ⟨t, flag, run⟩ := bind_success run
  have cursor : a.stream = c.stream := by split at retain <;> simp at retain <;> rw [← retain]
  have frame : t.stream.get = c.stream.get ∧ t.stream.min_ts = first.stream.min_ts ∧
      t.stream.lts_clk_khz = first.stream.lts_clk_khz := by
    split at flag <;> split at trigger <;> simp at flag trigger <;>
      rw [← flag, ← trigger] <;> simp [cursor, phase.2.1, phase.2.2]
  obtain ⟨_, clear, rfl⟩ := spec_imp_exists (repeat_u32 20#usize 0#u32)
  simp [clear] at run
  split_ifs at run <;> simp at run <;> obtain ⟨rfl,rfl,rfl⟩ := run <;>
    simp at returned <;> subst next <;>
    refine ⟨c, kept, dirty, backlog, ts, phase.1, frame.1, ?_⟩ <;>
    simp_all only [first, ite_true, ite_false, frame.2.1, frame.2.2, and_self]

/-- A successful start uses the cursor confirmed after setup and publishes
    the timestamp read between that confirmation and trigger submission. -/
theorem start_attempt_ops_session_clock (checked : Bool) {O : Type}
    (inst : counter_ops.CounterOs O) (os final : O) (active result : counter_ops.ActiveState)
    (client next : counter_ops.ClientState) (v : pma.Variant) (p : profiler_ops.RmIds)
    (ns ticks : U64) (required : U32)
    (allowed : client.stream.gen_owned = true → checked = true)
    (owned : active.owned = .Some client) (programmed : client.programmed = .Some v)
    (clean : client.stream.trigger_dirty = false) (idle : client.armed_count = 0#usize)
    (stopped : client.stream.streaming = false) (drained : client.stream.tail_pending = false)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32)
    (prof : counter_ops.client_profiler client.root = ok p)
    (run : counter_ops.start_attempt_ops inst os (.Some active) ns required checked =
      ok (0#i32, final, .Some result)) (returned : result.owned = .Some next) :
    next.stream.streaming = true ∧ next.stream.lts_clk_khz = 0#u32 ∧
    next.stream.prev_ts = 0#u64 ∧ next.stream.cur_ts = 0#u64 ∧
    ∃ initial first before empty n idx prepared bases journal data second after sampled batch trigger reply,
      confirmedDiscard inst os before client p initial first ∧
      core.array.repeat 387#usize core.U32.Insts.CoreCloneClone 0#u32 = ok empty ∧
      counter_ops.prepare_periodic_setup_ops inst before p v (client.gpcs, client.max_tpc, client.gpc_masks)
        ns required empty client.mux = ok ((0#i32, n, idx), prepared, bases,journal) ∧
      confirmedDiscard inst prepared after { reconciled client initial first with mux := journal } p data second ∧
      next.stream.get = (⟨second.put.bv % client.stream.buf_size.bv⟩ : U64) ∧
      inst.rm_sample_gpu after client.root.fd client.root.client counter_ops.SUB =
        ok ((0#i32, next.stream.min_ts), sampled) ∧
      rm_proto.Batch.empty 0#u32 = ok batch ∧
      counter_ops.activate_periodic_stream_ops_loop v ns idx 0#i32 batch true = ok (0#i32, trigger) ∧
      counter_ops.exec_batch_ops inst sampled p trigger true = ok (0#i32, final, reply) := by
  rcases start_attempt_ops_always_reconciles_before_setup checked inst os final active result
    client next v p ns ticks required _ allowed owned programmed clean idle stopped drained period
    valid prof run returned with ⟨err, _⟩ |
      ⟨before, initial, first, empty, status, n, idx, prepared, bases, journal, _, confirmed, init, setup, outcome⟩
  · exact (err rfl).elim
  obtain ⟨c, kept, dirty, backlog, ts, activation, cursor, fields⟩ := outcome
  rw [ite_eq_left rfl] at fields
  obtain ⟨clock, peak, prev, now, live⟩ := fields
  split at activation
  case isFalse =>
    rename_i bad
    exact (bad activation.2.2.symm).elim
  rename_i good
  subst status
  obtain ⟨after, data, second, sampled, batch, trigger, reply, confirmed', rfl, sample, fresh, fill, send, _⟩ :=
    activate_periodic_stream_ops_success inst prepared final { reconciled client initial first with mux := journal } c p v ns ts idx bases n kept dirty backlog prof activation
  exact ⟨live, peak, prev, now, initial, first, before, empty, n, idx, prepared, bases, journal, data, second, after, sampled,
    batch, trigger, reply, confirmed, init, setup, confirmed', cursor, by rw [clock]; exact sample, fresh, fill, send⟩

theorem start_attempt_ops_discard_failure (checked : Bool) {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (v : pma.Variant) (p : profiler_ops.RmIds) (ns ticks : U64) (required : U32)
    (cleaned : counter_ops.ClientState)
    (allowed : client.stream.gen_owned = true → checked = true)
    (owned : active.owned = .Some client) (programmed : client.programmed = .Some v)
    (clean : client.stream.trigger_dirty = false)
    (idle : client.armed_count = 0#usize) (stopped : client.stream.streaming = false) (drained : client.stream.tail_pending = false)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32)
    (prof : counter_ops.client_profiler client.root = ok p)
    (rc : I32) (err : rc ≠ 0#i32)
    (discard : counter_ops.discard_stream_backlog_ops inst os client = ok (rc, final, cleaned)) :
    counter_ops.start_attempt_ops inst os (.Some active) ns required checked =
      ok (rc, final, .Some { active with owned := .Some cleaned }) := by
  cases active
  simp only at owned
  subst owned
  simp only [counter_ops.start_attempt_ops, CoreModels.core.option.Option.as_mut, bind_ok,
    CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some,
    PmaProof.supported_exact, lift]
  have validVal := congrArg UScalar.val valid
  simp at validVal
  simp [control_allowed allowed, programmed, period, validVal, prof, clean, idle, stopped, drained, discard, i32_val_ne_zero err]

theorem start_attempt_ops_discard_before_setup (checked : Bool) {O : Type} (inst : counter_ops.CounterOs O)
    (os after final : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (v : pma.Variant) (p : profiler_ops.RmIds) (ns ticks : U64) (required : U32)
    (cleaned : counter_ops.ClientState)
    (allowed : client.stream.gen_owned = true → checked = true)
    (owned : active.owned = .Some client) (programmed : client.programmed = .Some v)
    (clean : client.stream.trigger_dirty = false)
    (idle : client.armed_count = 0#usize) (stopped : client.stream.streaming = false) (drained : client.stream.tail_pending = false)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32)
    (prof : counter_ops.client_profiler client.root = ok p)
    (discard : counter_ops.discard_stream_backlog_ops inst os client = ok (0#i32, after, cleaned))
    (empty bases : Array U32 387#usize) (n : Usize) (live : n > 0#usize)
    (init : core.array.repeat 387#usize core.U32.Insts.CoreCloneClone 0#u32 = ok empty)
    (prepared : O) (idx : U32) (ready : counter_ops.ClientState) (ts : U64)
    (journal : counter_ops.MuxJournal) (setup : counter_ops.prepare_periodic_setup_ops inst after p v
      (cleaned.gpcs, cleaned.max_tpc, cleaned.gpc_masks) ns required empty cleaned.mux =
        ok ((0#i32, n, idx), prepared, bases,journal))
    (activate : counter_ops.activate_periodic_stream_ops inst prepared { cleaned with mux := journal } v ns idx bases n =
      ok ((0#i32, n, false, false, ts), final, ready)) :
    counter_ops.start_attempt_ops inst os (.Some active) ns required checked =
      ok (0#i32, final, .Some { active with owned := .Some { ready with
        armed_bases := bases, armed_count := n, stream := { ready.stream with
            required := required, streaming := true, gen_owned := checked || ready.stream.gen_owned, tail_pending := true,
            trigger_dirty := false, backlog_dirty := false, overflow_pending := false,
            overflow_seen := false, overflow_remnant := false, has_pending := false, prev_ts := 0#u64, cur_ts := 0#u64,
            cur_words := Array.repeat 20#usize 0#u32, cur_sm0_parts := 0#u32, min_ts := ts, lts_clk_khz := 0#u32 } } }) := by
  cases active
  simp only at owned
  subst owned
  simp only [counter_ops.start_attempt_ops, CoreModels.core.option.Option.as_mut, bind_ok,
    CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some,
    PmaProof.supported_exact, lift]
  obtain ⟨_, clear, rfl⟩ := spec_imp_exists (repeat_u32 20#usize 0#u32)
  have positive : 0 < n.val := by scalar_tac
  have validVal := congrArg UScalar.val valid
  simp at validVal
  simp [control_allowed allowed, programmed, period, validVal, prof, clean, idle, stopped, drained, discard, init, setup, activate, positive, clear]
  cases checked <;> simp

theorem start_attempt_ops_retains_rollback (checked : Bool) {O : Type} (inst : counter_ops.CounterOs O)
    (os after final : O) (cleaned : counter_ops.ClientState) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (v : pma.Variant) (p : profiler_ops.RmIds) (ns ticks : U64) (required : U32)
    (empty bases : Array U32 387#usize) (rc : I32) (n : Usize) (dirty backlog : Bool) (live : n > 0#usize)
    (allowed : client.stream.gen_owned = true → checked = true)
    (owned : active.owned = .Some client) (programmed : client.programmed = .Some v)
    (clean : client.stream.trigger_dirty = false)
    (idle : client.armed_count = 0#usize) (stopped : client.stream.streaming = false) (drained : client.stream.tail_pending = false)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32)
    (prof : counter_ops.client_profiler client.root = ok p)
    (discard : counter_ops.discard_stream_backlog_ops inst os client = ok (0#i32, after, cleaned))
    (init : core.array.repeat 387#usize core.U32.Insts.CoreCloneClone 0#u32 = ok empty)
    (prepared : O) (idx : U32) (count : Usize) (ready : counter_ops.ClientState) (ts : U64)
    (journal : counter_ops.MuxJournal) (setup : counter_ops.prepare_periodic_setup_ops inst after p v
      (cleaned.gpcs, cleaned.max_tpc, cleaned.gpc_masks) ns required empty cleaned.mux = ok ((0#i32, count, idx), prepared, bases,journal))
    (activate : counter_ops.activate_periodic_stream_ops inst prepared { cleaned with mux := journal } v ns idx bases count =
      ok ((rc, n, dirty, backlog, ts), final, ready))
    (error : rc ≠ 0#i32) :
    counter_ops.start_attempt_ops inst os (.Some active) ns required checked =
      ok (rc, final, .Some { active with owned := .Some { ready with armed_bases := bases, armed_count := n, stream :=
        { ready.stream with
          trigger_dirty := dirty || ready.stream.trigger_dirty, backlog_dirty := backlog || ready.stream.backlog_dirty } } }) := by
  cases active
  simp only at owned
  subst owned
  simp only [counter_ops.start_attempt_ops, CoreModels.core.option.Option.as_mut, bind_ok,
    CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some,
    PmaProof.supported_exact, lift]
  have validVal := congrArg UScalar.val valid
  simp at validVal
  have positive : 0 < n.val := by scalar_tac
  have validVal := congrArg UScalar.val valid
  simp at validVal
  simp [control_allowed allowed, programmed, period, validVal, prof, clean, discard, idle, stopped, drained, init, setup, activate, positive, error]
  cases dirty <;> cases backlog <;> simp

theorem start_attempt_ops_setup_failure (checked : Bool) {O : Type} (inst : counter_ops.CounterOs O)
    (os after final : O) (cleaned : counter_ops.ClientState) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (v : pma.Variant) (p : profiler_ops.RmIds) (ns ticks : U64) (required : U32)
    (empty bases : Array U32 387#usize) (rc : I32) (idx : U32) (n : Usize)
    (allowed : client.stream.gen_owned = true → checked = true)
    (owned : active.owned = .Some client) (programmed : client.programmed = .Some v)
    (clean : client.stream.trigger_dirty = false)
    (idle : client.armed_count = 0#usize) (stopped : client.stream.streaming = false) (drained : client.stream.tail_pending = false)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32)
    (prof : counter_ops.client_profiler client.root = ok p)
    (discard : counter_ops.discard_stream_backlog_ops inst os client = ok (0#i32, after, cleaned))
    (init : core.array.repeat 387#usize core.U32.Insts.CoreCloneClone 0#u32 = ok empty)
    (journal : counter_ops.MuxJournal) (setup : counter_ops.prepare_periodic_setup_ops inst after p v
      (cleaned.gpcs, cleaned.max_tpc, cleaned.gpc_masks) ns required empty cleaned.mux = ok ((rc, n, idx), final, bases,journal))
    (error : rc ≠ 0#i32) :
    counter_ops.start_attempt_ops inst os (.Some active) ns required checked =
      ok (rc, final, .Some { active with owned := .Some (if n > 0#usize then { cleaned with mux := journal, armed_bases := bases, armed_count := n } else { cleaned with mux := journal }) }) := by
  cases active
  simp only at owned
  subst owned
  simp only [counter_ops.start_attempt_ops, CoreModels.core.option.Option.as_mut, bind_ok,
    CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some,
    PmaProof.supported_exact, lift]
  have validVal := congrArg UScalar.val valid
  simp at validVal
  simp [control_allowed allowed, programmed, period, validVal, prof, clean, discard, idle,
    stopped, drained, init, setup, error]
  split <;> simp

/-- An invalid period leaves the active stream and its armed units unchanged. -/
theorem start_attempt_ops_bad_interval_preserves_armed (checked : Bool) (s : CntLog) (required : U32)
    (active : counter_ops.ActiveState) (client : counter_ops.ClientState) (v : pma.Variant)
    (allowed : client.stream.gen_owned = true → checked = true)
    (hown : active.owned = .Some client) (hprog : client.programmed = .Some v) (ns : U64)
    (bad : ns.val < 50000 ∨ 100000000 < ns.val) :
    counter_ops.start_attempt_ops cntLogInst s (.Some active) ns required checked ⦃ res =>
      res.1 = (-22)#i32 ∧ res.2.1 = s ∧ res.2.2 = .Some active ∧ res.2.1.execs = s.execs ⦄ := by
  cases active
  simp only at hown
  subst hown
  have period : pma.pm_periodic_ticks v ns = ok .None := by
    simp [pma.pm_periodic_ticks, interval_out_of_range ns bad]
  simp [counter_ops.start_attempt_ops, core.option.Option.as_mut, control_allowed allowed,
    hprog, period, CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some]

theorem start_attempt_ops_requires_slot (checked : Bool) {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (interval_ns : U64) (required : U32) :
    counter_ops.start_attempt_ops inst os .None interval_ns required checked ⦃ res =>
      res = ((-19)#i32, os, .None) ⦄ := by
  unfold counter_ops.start_attempt_ops
  simp [CoreModels.core.option.Option.as_mut]

theorem stream_stop_slot_ops_requires_slot (checked : Bool) {O : Type} (inst : counter_ops.CounterOs O) (os : O) :
    counter_ops.stream_stop_slot_ops inst os .None checked ⦃ res =>
      res = ((-19)#i32, os, .None) ⦄ := by
  unfold counter_ops.stream_stop_slot_ops
  simp [CoreModels.core.option.Option.as_mut]

theorem stream_drain_slot_ops_requires_slot (checked : Bool) {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (out : Slice counter_ops.FullSnapshot) :
    counter_ops.stream_drain_slot_ops inst os .None out checked ⦃ res =>
      res = (((-19)#i32, 0#usize, false), os, .None, out) ⦄ := by
  unfold counter_ops.stream_drain_slot_ops
  simp [CoreModels.core.option.Option.as_mut]

theorem start_attempt_ops_unchecked_busy {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (ns : U64) (required : U32) (owned : active.owned = .Some client)
    (bound : client.stream.gen_owned = true) :
    counter_ops.start_attempt_ops inst os (.Some active) ns required false =
      ok ((-16)#i32, os, .Some active) := by
  cases active
  simp only at owned
  subst owned
  simp [counter_ops.start_attempt_ops, core.option.Option.as_mut, bound]

theorem stream_stop_slot_ops_unchecked_busy {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (owned : active.owned = .Some client) (bound : client.stream.gen_owned = true) :
    counter_ops.stream_stop_slot_ops inst os (.Some active) false =
      ok ((-16)#i32, os, .Some active) := by
  cases active
  simp only at owned
  subst owned
  simp [counter_ops.stream_stop_slot_ops, core.option.Option.as_mut, bound]

theorem closing_rejects_io {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (a : counter_ops.ActiveState) (c : counter_ops.ClientState)
    (owned : a.owned = .Some c) (pending : c.closing = true)
    (ns : U64) (mask : U32) (out : Slice counter_ops.FullSnapshot) (checked : Bool) :
    counter_ops.stream_start_slot_ops inst os (.Some a) ns mask checked =
      ok ((-16)#i32, os, .Some a) ∧
    counter_ops.stream_drain_slot_ops inst os (.Some a) out checked =
      ok (((-16)#i32, 0#usize, false), os, .Some a, out) ∧
    counter_ops.read_snapshot_ops inst os a = ok (((-19)#i32, .None), os) := by
  cases a
  simp only at owned
  subst owned
  simp [counter_ops.stream_start_slot_ops, counter_ops.stream_drain_slot_ops,
    counter_ops.read_snapshot_ops, core.option.Option.as_mut, core.option.Option.as_ref, pending]

theorem stream_drain_slot_ops_unchecked_busy {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (out : Slice counter_ops.FullSnapshot) (owned : active.owned = .Some client)
    (bound : client.stream.gen_owned = true) :
    counter_ops.stream_drain_slot_ops inst os (.Some active) out false =
      ok (((-16)#i32, 0#usize, false), os, .Some active, out) := by
  simp [counter_ops.stream_drain_slot_ops, core.option.Option.as_mut, core.option.Option.as_ref,
    owned, bound]

theorem drain_client_ops_dirty_busy {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (out : Slice counter_ops.FullSnapshot) (channel : U32)
    (owned : active.owned = .Some client) (chan : client.channel = .Some channel)
    (mapped : client.mapping.address ≠ 0#usize) (size : ¬ client.stream.buf_size < 32#u64)
    (dirty : client.stream.trigger_dirty = true ∨ client.stream.backlog_dirty = true) :
    counter_ops.drain_client_ops inst os active out =
      ok (((-16)#i32, 0#usize, false), os, active, out) := by
  simp at size
  cases h : client.stream.trigger_dirty <;> simp [h] at dirty <;>
    simp [counter_ops.drain_client_ops, owned, core.option.Option.as_mut, chan, mapped,
      Nat.not_lt.mpr size, h, dirty] <;> rw [← owned]

/-- Late packets on a previously confirmed stopped channel. A failed
    discard leaves the collector stopped and the next drain busy. Otherwise
    setup receives the state after acknowledgement and clean confirmation. -/
theorem start_attempt_ops_late_stopped_packets {O : Type} (inst : counter_ops.CounterOs O)
    (os queried final : O) (active result : counter_ops.ActiveState)
    (client next : counter_ops.ClientState) (v : pma.Variant) (p : profiler_ops.RmIds)
    (ns ticks : U64) (required channel : U32) (rc : I32) (empty cur : rm_proto.Cursor)
    (owned : active.owned = .Some client) (programmed : client.programmed = .Some v)
    (clean : client.stream.trigger_dirty = false) (idle : client.armed_count = 0#usize)
    (stopped : client.stream.streaming = false) (drained : client.stream.tail_pending = false)
    (fresh : client.stream.backlog_dirty = false)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32)
    (prof : counter_ops.client_profiler client.root = ok p)
    (chan : client.channel = .Some channel) (size : ¬ client.stream.buf_size < 32#u64)
    (mapped : client.mapping.address ≠ 0#usize) (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os p
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } = ok (0#i32, queried, cur))
    (late : cur.available &&& (~~~ 31#u64) > 0#u64)
    (run : counter_ops.start_attempt_ops inst os (.Some active) ns required true =
      ok (rc, final, .Some result)) (returned : result.owned = .Some next) :
    (rc ≠ 0#i32 ∧ counter_ops.discard_stream_backlog_ops inst os client = ok (rc, final, next) ∧
      next.stream.streaming = false ∧ next.armed_count = 0#usize ∧
      next.stream.backlog_dirty = true ∧ next.stream.backlog_dirty ≠ client.stream.backlog_dirty ∧
      ∀ out, counter_ops.drain_client_ops inst final result out =
        ok (((-16)#i32, 0#usize, false), final, result, out)) ∨
    ∃ acked reply after check armed status n idx prepared bases journal,
      inst.pm_update queried p { empty with consumed := cur.available &&& (~~~ 31#u64), channel } =
        ok (0#i32, acked, reply) ∧
      inst.pm_update acked p
        { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
          ok (0#i32, after, check) ∧
      check.overflow = 0#u8 ∧ check.available = 0#u64 ∧ check.put &&& 31#u64 = 0#u64 ∧ check.put = cur.put ∧
      counter_ops.prepare_periodic_setup_ops inst after p v (client.gpcs, client.max_tpc, client.gpc_masks)
        ns required armed client.mux = ok ((status, n, idx), prepared, bases,journal) ∧
      startOutcome inst prepared final { reconciled client cur check with mux := journal } next v ns idx bases n status rc := by
  rcases start_attempt_ops_always_reconciles_before_setup true inst os final active result
    client next v p ns ticks required rc (fun _ => rfl) owned programmed clean idle stopped drained
    period valid prof run returned with ⟨err, discard, _⟩ |
      ⟨after, data, check, armed, status, n, idx, prepared, bases, journal, _, confirmed, _, setup, frame⟩
  · obtain ⟨marked, rfl⟩ := discard_stream_backlog_ops_marks_dirty_on_ack_or_overflow inst os
      queried client channel p empty cur chan size prof init query rc final next discard err (.inl late)
    refine .inl ⟨err, discard, stopped, idle, marked, by simp [fresh], ?_⟩
    intro out
    exact drain_client_ops_dirty_busy inst final result _ out channel returned chan mapped size (.inr marked)
  · obtain ⟨ch, cursor, first, acked, reply, channelEq, initial, read, ack, recheck,
        clear, none, aligned, same⟩ := confirmed
    rw [chan] at channelEq
    rw [init] at initial
    simp at channelEq initial
    subst ch cursor
    rw [query] at read
    simp only [RustM.ok.injEq, Prod.mk.injEq] at read
    obtain ⟨_, rfl, rfl⟩ := read
    rw [ite_eq_left late] at ack
    exact .inr ⟨acked, reply, after, check, armed, status, n, idx, prepared, bases, journal, ack, recheck,
      clear, none, aligned, same, setup, frame⟩

private theorem snapshot_write_length (out : Slice counter_ops.FullSnapshot) (n : Usize)
    (slot : core.option.Option counter_ops.FullSnapshot)
    (back : core.option.Option counter_ops.FullSnapshot → Slice counter_ops.FullSnapshot)
    (access : CoreModels.core.slice.Slice.get_mut
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT counter_ops.FullSnapshot) out n = ok (slot, back)) :
    ∀ v, (back v).val.length = out.val.length := by
  simp [CoreModels.core.slice.Slice.get_mut, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_index_mut, Slice.index_mut_usize] at access
  split at access
  · obtain ⟨⟨_, _⟩, read, access⟩ := bind_success access
    obtain ⟨_, _, read⟩ := bind_success read
    simp at read access
    rw [← access.2, ← read.2]
    simp [Slice.set]
  · simp at access
    rw [← access.2]
    simp

/-- Each span consumes whole packets and can open a pending interval, but
    leaves the cursor and overflow retry bit for the caller to update. -/
theorem drain_span_preserves_tail {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (base : Usize) (peak : U32) (acc : counter_ops.StreamAcc)
    (out : Slice counter_ops.FullSnapshot) (n : Usize) (start len off : U64) (full : Bool)
    (consumed : U64) (next : counter_ops.StreamAcc) (buf : Slice counter_ops.FullSnapshot) (m : Usize)
    (aligned : off.val % 32 = 0) (bound : off.val ≤ len.val)
    (run : counter_ops.drain_span_ops_loop inst os base peak acc out n start len off full =
      ok (consumed, next, buf, m)) :
    consumed.val % 32 = 0 ∧ consumed.val ≤ len.val ∧ next.tail_pending = acc.tail_pending ∧
    next.streaming = acc.streaming ∧ next.get = acc.get ∧
    next.overflow_seen = acc.overflow_seen ∧ (acc.has_pending = true → next.has_pending = true) ∧
    buf.val.length = out.val.length ∧ next.gen_owned = acc.gen_owned := by
  unfold counter_ops.drain_span_ops_loop at run
  rw [loop.eq_def] at run
  obtain ⟨action, body, rest⟩ := bind_success run
  dsimp only [counter_ops.drain_span_ops_loop.body] at body
  split at body
  · simp at body; subst action; simp at rest; obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
    exact ⟨aligned, bound, rfl, rfl, rfl, rfl, id, rfl, rfl⟩
  rename_i live
  simp at live
  rw [live] at body
  obtain ⟨d, sub, body⟩ := bind_success body
  split at body
  · rename_i enough
    have hd : d.val = len.val - off.val := by
      simp only [CoreModels.core.num.U64.saturating_sub, rust_primitives.arithmetic.saturating_sub_u64,
        RustM.ok.injEq] at sub
      subst d
      simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits,
        Nat.max_eq_right (Nat.zero_le _)]
      exact Nat.mod_eq_of_lt (by have := len.bv.isLt; omega)
    have stepOff : ∀ j, CoreModels.core.num.U64.saturating_add off 32#u64 = ok j →
        j.val = off.val + 32 := by
      intro j add
      simp only [CoreModels.core.num.U64.saturating_add, rust_primitives.arithmetic.saturating_add_u64,
        RustM.ok.injEq] at add
      subst j
      have le : off.val + 32 ≤ UScalar.max UScalarTy.U64 := by scalar_tac
      have lt : off.val + 32 < 2 ^ 64 := by scalar_tac
      simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits,
        show (32#u64 : U64).bv.toNat = 32 by rfl]
      unfold UScalar.val at le lt
      rw [min_eq_right le, Nat.mod_eq_of_lt lt]
    obtain ⟨addr, _, body⟩ := bind_success body
    obtain ⟨words, _, body⟩ := bind_success body
    obtain ⟨packet, _, body⟩ := bind_success body
    have advance : ∃ a b i j stop, (action = .cont (a, b, i, j, stop) ∨ (stop = true ∧ action = .done (j,a,b,i))) ∧
        a.tail_pending = acc.tail_pending ∧ a.streaming = acc.streaming ∧
        a.gen_owned = acc.gen_owned ∧ a.get = acc.get ∧ a.overflow_seen = acc.overflow_seen ∧
        (acc.has_pending = true → a.has_pending = true) ∧ b.val.length = out.val.length ∧
        (j.val = off.val + 32 ∨ (j = off ∧ stop = true)) := by
      split at body
      · split at body
        · obtain ⟨j, add, body⟩ := bind_success body
          simp only [RustM.ok.injEq] at body; subst action
          exact ⟨_, _, _, _, _, .inl rfl, rfl, rfl, rfl, rfl, rfl, id, rfl, .inl (stepOff j add)⟩
        split at body
        · rename_i hp
          obtain ⟨okTick, _, body⟩ := bind_success body
          cases okTick
          · obtain ⟨j, add, body⟩ := bind_success body
            apply RustM.ok_injective at body; subst action
            exact ⟨_, _, _, _, true, .inr ⟨rfl,rfl⟩, rfl,rfl,rfl,rfl,rfl,id,rfl,.inl (stepOff j add)⟩
          simp only [hp, ite_true] at body
          obtain ⟨⟨slot, back⟩, access, body⟩ := bind_success body
          have capacity := snapshot_write_length _ _ _ _ access
          cases slot
          · apply RustM.ok_injective at body; subst action
            exact ⟨_, _, _, _, _, .inl rfl, rfl, rfl, rfl, rfl, rfl, id, capacity _, .inr ⟨rfl, rfl⟩⟩
          · obtain ⟨_, _, body⟩ := bind_success body
            obtain ⟨_, _, body⟩ := bind_success body
            obtain ⟨j, add, body⟩ := bind_success body
            simp only [RustM.ok.injEq] at body; subst action
            exact ⟨_, _, _, _, _, .inl rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, capacity _, .inl (stepOff j add)⟩
        · rename_i hp
          obtain ⟨_, _, body⟩ := bind_success body
          obtain ⟨j, add, body⟩ := bind_success body
          simp only [RustM.ok.injEq] at body; subst action
          exact ⟨_, _, _, _, _, .inl rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl (stepOff j add)⟩
      · split at body
        · split at body
          · obtain ⟨⟨accepted, tick⟩, _, body⟩ := bind_success body
            cases accepted
            · obtain ⟨j, add, body⟩ := bind_success body
              apply RustM.ok_injective at body; subst action
              exact ⟨_, _, _, _, true, .inr ⟨rfl,rfl⟩, rfl,rfl,rfl,rfl,rfl,id,rfl,.inl (stepOff j add)⟩
            obtain ⟨⟨_, _⟩, _, body⟩ := bind_success body
            obtain ⟨⟨_, _, _, _⟩, _, body⟩ := bind_success body
            obtain ⟨j, add, body⟩ := bind_success body
            apply RustM.ok_injective at body; subst action
            exact ⟨_, _, _, _, _, .inl rfl, rfl,rfl,rfl,rfl,rfl,id,rfl,.inl (stepOff j add)⟩
          · obtain ⟨⟨_, _⟩, _, body⟩ := bind_success body
            obtain ⟨j, add, body⟩ := bind_success body
            apply RustM.ok_injective at body; subst action
            exact ⟨_, _, _, _, _, .inl rfl, rfl,rfl,rfl,rfl,rfl,id,rfl,.inl (stepOff j add)⟩
        · obtain ⟨j, add, body⟩ := bind_success body
          apply RustM.ok_injective at body; subst action
          exact ⟨_, _, _, _, _, .inl rfl, rfl,rfl,rfl,rfl,rfl,id,rfl,.inl (stepOff j add)⟩
    obtain ⟨a,b,i,j,stop,transition,tail,streaming,owner,cursor,retry,pending,capacity,progress⟩ := advance
    simp at enough
    have aj : j.val % 32 = 0 := by rcases progress with h | ⟨h,_⟩ <;> simp [h] <;> omega
    have bj : j.val ≤ len.val := by rcases progress with h | ⟨h,_⟩ <;> simp [h] <;> omega
    rcases transition with rfl | ⟨_,rfl⟩
    case inr =>
      simp at rest
      obtain ⟨rfl,rfl,rfl,rfl⟩ := rest
      exact ⟨aj,bj,tail,streaming,cursor,retry,pending,capacity,owner⟩
    have decrease : (if stop then 0 else len.val - j.val + 1) < (if full then 0 else len.val - off.val + 1) := by
      rw [live]
      rcases progress with h | ⟨_,h⟩ <;> simp [h]
      split_ifs <;> omega
    obtain ⟨al,bd,t,s,g,r,p,width,claim⟩ := drain_span_preserves_tail inst os base peak a b i start len j stop
      consumed next buf m aj bj rest
    exact ⟨al,bd,t.trans tail,s.trans streaming,g.trans cursor,r.trans retry,p ∘ pending,width.trans capacity,claim.trans owner⟩
  · simp at body; subst action; simp at rest; obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
    exact ⟨aligned, bound, rfl, rfl, rfl, rfl, id, rfl, rfl⟩
termination_by if full then 0 else len.val - off.val + 1
decreasing_by exact decrease

def latchOverflow (client : counter_ops.ClientState) (reply : rm_proto.Cursor) :=
  if reply.overflow ≠ 0#u8 then { client with stream := { client.stream with overflow_pending := true } }
  else client

/-- Acknowledgement commits the staged cursor and count together, even on
    a later pass with an already populated output prefix. -/
theorem drain_decode_ack_ops_commit {O : Type} (inst : counter_ops.CounterOs O)
    (queried fenced acked : O) (client : counter_ops.ClientState) (channel peak : U32)
    (prof : profiler_ops.RmIds) (empty reply : rm_proto.Cursor) (avail first second next c1 consumed : U64)
    (out out1 out2 : Slice counter_ops.FullSnapshot) (n emitted emitted' : Usize)
    (staged staged' : counter_ops.StreamAcc) (rc : I32)
    (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (spans : pma.span client.stream.get avail client.stream.buf_size false =
      ok (.Some (first, second, next)))
    (fence : inst.acquire_fence queried = ok fenced)
    (readFirst : counter_ops.drain_span_ops inst fenced client.mapping.address
      (client.stream.get, first) peak { client.stream with overflow_remnant := false } out n =
        ok (c1, staged, out1, emitted))
    (readTail : (if c1 = first then
        if second ≥ 32#u64 then
          if staged.overflow_pending then ok (out1, staged, emitted, c1)
          else do
            let (c2, acc, buf, n) ← counter_ops.drain_span_ops inst fenced
              client.mapping.address (0#u64, second) peak staged out1 emitted
            let total ← core.num.U64.saturating_add c1 c2
            ok (buf, acc, n, total)
        else ok (out1, staged, emitted, c1)
      else ok (out1, staged, emitted, c1)) = ok (out2, staged', emitted', consumed))
    (positive : consumed > 0#u64)
    (ack : inst.pm_update fenced prof { empty with consumed, channel } = ok (rc, acked, reply)) :
    counter_ops.drain_decode_ack_ops inst queried client channel peak avail out n =
      if rc ≠ 0#i32 then ok ((rc, 0#u64), acked, latchOverflow client reply, out2, n)
      else ok ((0#i32, consumed), acked, latchOverflow { client with stream :=
        { staged' with get := ⟨(staged'.get.bv + consumed.bv) % client.stream.buf_size.bv⟩ } } reply, out2, emitted') := by
  have nz : client.stream.buf_size.val ≠ 0 := by scalar_tac
  simp at positive readTail
  simp [counter_ops.drain_decode_ack_ops, spans, fence, readFirst, readTail, positive, init, profiler, ack,
    CoreModels.core.num.U64.wrapping_add, rust_primitives.arithmetic.wrapping_add_u64,
    core.num.U64.checked_rem, HMod.hMod, UScalar.rem, nz, CoreModels.core.option.Option.unwrap_or, latchOverflow]
  split_ifs <;> rfl

private theorem increment_usize (n : Usize) :
    (UScalar.saturating_add n 1#usize).val = min Usize.max (n.val + 1) := by
  have lt : min Usize.max (n.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
    have bound : Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    omega
  have one : (1#usize : Usize).bv.toNat = 1 := by change (1#usize : Usize).val = 1; simp
  simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, one, UScalar.max_USize_eq]
  exact Nat.mod_eq_of_lt lt

private theorem slice_empty (out : Slice counter_ops.FullSnapshot) :
    CoreModels.core.slice.Slice.is_empty out = ok (decide (out.val.length = 0)) := by
  have eq : out.len = 0#usize ↔ out.val.length = 0 := by
    constructor
    · intro h; simpa using congrArg UScalar.val h
    · intro h; apply UScalar.eq_of_val_eq; simp [h]
  simp [CoreModels.core.slice.Slice.is_empty, core.slice.Slice.len, rust_primitives.slice.slice_length, eq]

/-- Empty probes preserve the previous restart guard. A returned or pending
    snapshot always holds it, even after a prior empty confirmation. -/
theorem flush_stopped_tail_ops_exact (client next : counter_ops.ClientState) (peak : U32)
    (out buf : Slice counter_ops.FullSnapshot) (n count : Usize)
    (run : counter_ops.flush_stopped_tail_ops client peak out n = ok (next, buf, count)) :
    next.stream.tail_pending = ((decide (out.val.length = 0) && client.stream.tail_pending) ||
      count != 0#usize || next.stream.has_pending) := by
  unfold counter_ops.flush_stopped_tail_ops at run
  obtain ⟨⟨_, _, _, data, _⟩, write, result⟩ := bind_success run
  have width : data.val.length = out.val.length := by
    split at write
    · rename_i hp
      obtain ⟨b, _, write⟩ := bind_success write
      cases b
      · simp at write; rw [← write.2.2.2.1]
      simp only [hp, ite_true] at write
      obtain ⟨⟨_, _, buf', _⟩, access, write⟩ := bind_success write
      simp at write
      rw [← write.2.2.2.1]
      obtain ⟨⟨slot, back⟩, get, access⟩ := bind_success access
      have same := snapshot_write_length _ _ _ _ get
      cases slot
      · simp at access; rw [← access.2.2.1]; apply same
      · obtain ⟨_, _, access⟩ := bind_success access
        simp at access; rw [← access.2.2.1]; apply same
    · rename_i hp
      simp [hp] at write; rw [← write.2.2.2.1]
  rw [← width]
  clear width
  simp [slice_empty] at result
  split_ifs at result <;> simp at result <;> obtain ⟨rfl, rfl, rfl⟩ := result <;> simp_all

theorem flush_stopped_tail_ops_zero (client next : counter_ops.ClientState) (peak : U32)
    (out buf : Slice counter_ops.FullSnapshot) (n count : Usize)
    (empty : out.val.length = 0) (held : client.stream.tail_pending = true)
    (run : counter_ops.flush_stopped_tail_ops client peak out n = ok (next, buf, count)) :
    next.stream.tail_pending = true := by
  rw [flush_stopped_tail_ops_exact _ _ _ _ _ _ _ run]
  simp at empty
  simp [empty, held]

private theorem decode_preserves_tail {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client next : counter_ops.ClientState) (channel peak : U32)
    (avail bytes : U64) (out buf : Slice counter_ops.FullSnapshot) (n m : Usize) (rc : I32)
    (run : counter_ops.drain_decode_ack_ops inst os client channel peak avail out n =
      ok ((rc, bytes), final, next, buf, m)) :
    next.stream.tail_pending = client.stream.tail_pending ∧ buf.val.length = out.val.length ∧
      next.stream.gen_owned = client.stream.gen_owned := by
  unfold counter_ops.drain_decode_ack_ops at run
  obtain ⟨spans, _, run⟩ := bind_success run
  cases spans with
  | none => simp at run; rw [← run.2.2.2.1, ← run.2.2.2.2.1]; exact ⟨rfl,rfl,rfl⟩
  | some pair =>
    obtain ⟨first, second, _⟩ := pair
    obtain ⟨fenced, _, run⟩ := bind_success run
    obtain ⟨⟨c1, staged, out1, i⟩, read, run⟩ := bind_success run
    obtain ⟨_,_,t1,_,_,_,_,w1,g1⟩ := drain_span_preserves_tail inst fenced client.mapping.address peak
      { client.stream with overflow_remnant := false } out n client.stream.get first 0#u64 false
      c1 staged out1 i rfl (Nat.zero_le _) read
    obtain ⟨⟨data, acc, _, _⟩, tail, run⟩ := bind_success run
    have kept : acc.tail_pending = client.stream.tail_pending ∧ data.val.length = out.val.length ∧
        acc.gen_owned = client.stream.gen_owned := by
      split_ifs at tail
      rotate_left
      · obtain ⟨⟨c2, _, _, _⟩, read2, tail⟩ := bind_success tail
        obtain ⟨_, _, tail⟩ := bind_success tail
        simp at tail
        obtain ⟨rfl,rfl,rfl,rfl⟩ := tail
        obtain ⟨_,_,t2,_,_,_,_,w2,g2⟩ := drain_span_preserves_tail inst fenced client.mapping.address peak staged out1 i
          0#u64 second 0#u64 false c2 _ _ _ rfl (Nat.zero_le _) read2
        exact ⟨t2.trans t1, w2.trans w1, g2.trans g1⟩
      all_goals simp at tail; rw [← tail.2.1, ← tail.1]; exact ⟨t1,w1,g1⟩
    simp at run
    split at run
    · obtain ⟨_, _, run⟩ := bind_success run
      obtain ⟨_, _, run⟩ := bind_success run
      obtain ⟨⟨_, _, _⟩, _, run⟩ := bind_success run
      simp at run
      split at run
      swap
      · split at run <;> simp at run <;> rw [← run.2.2.2.1, ← run.2.2.2.2.1] <;> exact ⟨rfl,kept.2.1,rfl⟩
      obtain ⟨_, _, run⟩ := bind_success run
      obtain ⟨_, _, run⟩ := bind_success run
      obtain ⟨_, _, run⟩ := bind_success run
      split at run <;> simp at run <;> rw [← run.2.2.2.1, ← run.2.2.2.2.1] <;> exact kept
    · simp at run; rw [← run.2.2.2.1, ← run.2.2.2.2.1]; exact ⟨rfl,kept.2.1,rfl⟩

def cursorConsistent (get available put size : U64) : Bool :=
  decide (32 ≤ size.val ∧ (get.val + available.val) % size.val = put.val % size.val)

theorem cursor_matches_get_spec (get available put size : U64) :
    counter_ops.cursor_matches_get get available put size = ok (cursorConsistent get available put size) := by
  suffices spec : counter_ops.cursor_matches_get get available put size
      ⦃ r => r = cursorConsistent get available put size ⦄ by
    obtain ⟨_, run, rfl⟩ := spec_imp_exists spec
    exact run
  unfold counter_ops.cursor_matches_get
  step*
  all_goals simp_all [global_simps, cursorConsistent]
  rw [← i3_post, ← i5_post]
  exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

theorem confirm_stopped_ops_cursor_mismatch {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client : counter_ops.ClientState) (channel : U32)
    (passes : Usize) (prof : profiler_ops.RmIds) (empty check : rm_proto.Cursor)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, final, check))
    (clean : check.overflow = 0#u8)
    (skew : counter_ops.cursor_matches_get client.stream.get check.available check.put
      client.stream.buf_size = ok false) :
    counter_ops.confirm_stopped_ops inst os client channel passes =
      ok (((-11)#i32, 0#u64), final, client) := by
  simp [counter_ops.confirm_stopped_ops, init, profiler, query, clean, skew]

private theorem confirm_preserves_tail {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client next : counter_ops.ClientState) (channel : U32)
    (passes : Usize) (rc : I32) (remaining : U64)
    (run : counter_ops.confirm_stopped_ops inst os client channel passes =
      ok ((rc, remaining), final, next)) :
    next.stream.tail_pending = client.stream.tail_pending ∧
      (remaining.val ≠ 0 → passes.val < 16) ∧ next.stream.gen_owned = client.stream.gen_owned := by
  unfold counter_ops.confirm_stopped_ops at run
  obtain ⟨_, _, run⟩ := bind_success run
  obtain ⟨_, _, run⟩ := bind_success run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := bind_success run
  simp [lift, cursor_matches_get_spec, counter_ops.MAX_STOPPED_DRAIN_PASSES] at run
  split_ifs at run <;> simp at run <;> obtain ⟨_, rfl, _, rfl⟩ := run <;> simp <;> omega

/-- All early exits re-arm a stopped tail independently of the incoming bit.
    Reaching another pass requires positive output capacity. -/
private theorem drain_batches_tail {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client next : counter_ops.ClientState) (channel peak : U32)
    (avail : U64) (out buf : Slice counter_ops.FullSnapshot) (cap n passes m : Usize) (rc : I32)
    (run : counter_ops.drain_batches_ops_loop inst os client channel peak avail out false cap n passes =
      ok (rc, m, final, next, buf))
    (keep : rc ≠ 0#i32 ∨ m ≠ 0#usize ∨ next.stream.has_pending = true ∨
      (cap.val = 0 ∧ (avail.val ≠ 0 ∨ (out.val.length = 0 ∧ client.stream.tail_pending = true)))) :
    next.stream.tail_pending = true := by
  unfold counter_ops.drain_batches_ops_loop at run
  rw [loop.eq_def] at run
  obtain ⟨action, body, rest⟩ := bind_success run
  dsimp only [counter_ops.drain_batches_ops_loop.body] at body
  split at body
  · rename_i positive
    obtain ⟨⟨⟨_, _⟩, acked, staged, data, count⟩, _, body⟩ := bind_success body
    simp at body
    split at body
    swap
    · split at body <;> apply RustM.ok_injective at body <;> subst action <;>
        simp at rest <;> rw [← rest.2.2.2.1]
    split at body
    · split at body <;> apply RustM.ok_injective at body <;> subst action <;>
        simp at rest <;> rw [← rest.2.2.2.1]
    iterate 2
      split at body
      · apply RustM.ok_injective at body
        subst action
        simp at rest
        rw [← rest.2.2.2.1]
    obtain ⟨p, add, body⟩ := bind_success body
    obtain ⟨⟨⟨_, remaining⟩, checked, c⟩, query, body⟩ := bind_success body
    have limit := (confirm_preserves_tail _ _ _ _ _ _ _ _ _ query).2.1
    simp at body
    split_ifs at body <;> apply RustM.ok_injective at body <;> subst action
    all_goals try (simp at rest; rw [← rest.2.2.2.1])
    have decrease : (if remaining.val = 0 then 0 else 16 - p.val + 1) <
        (if avail.val = 0 then 0 else 16 - passes.val + 1) := by
      simp only [CoreModels.core.num.Usize.saturating_add,
        rust_primitives.arithmetic.saturating_add_usize, RustM.ok.injEq] at add
      subst p
      simp at positive
      have bound : 16 < Usize.max := by scalar_tac
      rw [increment_usize] at limit ⊢
      split_ifs <;> omega
    have room : cap.val ≠ 0 := by omega
    exact drain_batches_tail inst checked final c next channel peak remaining data buf cap count p m rc
      rest (by simpa [room] using keep)
  · rename_i noBytes
    simp at noBytes body
    obtain ⟨⟨_, _, _⟩, flush, body⟩ := bind_success body
    apply RustM.ok_injective at body
    subst action
    simp at rest
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := rest
    rcases keep with err | count | pending | ⟨_,late | ⟨zero, held⟩⟩
    · exact (err rfl).elim
    · rw [flush_stopped_tail_ops_exact _ _ _ _ _ _ _ flush]; simp [count]
    · rw [flush_stopped_tail_ops_exact _ _ _ _ _ _ _ flush]; simp [pending]
    · omega
    · exact flush_stopped_tail_ops_zero _ _ _ _ _ _ _ zero held flush
termination_by if avail.val = 0 then 0 else 16 - passes.val + 1
decreasing_by exact decrease

private theorem drain_batches_live {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client next : counter_ops.ClientState) (channel peak : U32)
    (avail : U64) (out buf : Slice counter_ops.FullSnapshot) (cap n passes m : Usize) (rc : I32)
    (run : counter_ops.drain_batches_ops_loop inst os client channel peak avail out true cap n passes =
      ok (rc, m, final, next, buf)) :
    next.stream.tail_pending = client.stream.tail_pending := by
  unfold counter_ops.drain_batches_ops_loop at run
  rw [loop.eq_def] at run
  obtain ⟨action, body, rest⟩ := bind_success run
  dsimp only [counter_ops.drain_batches_ops_loop.body] at body
  split at body
  · obtain ⟨⟨⟨_, _⟩, _, _, _, _⟩, read, body⟩ := bind_success body
    have same := (decode_preserves_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ read).1
    simp at body
    split_ifs at body <;> apply RustM.ok_injective at body <;> subst action <;>
      simp at rest <;> rw [← rest.2.2.2.1] <;> exact same
  · simp at body
    subst action
    simp at rest
    rw [← rest.2.2.2.1]

private theorem drain_batches_owner {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client next : counter_ops.ClientState) (channel peak : U32)
    (avail : U64) (out buf : Slice counter_ops.FullSnapshot) (live : Bool)
    (cap n passes m : Usize) (rc : I32)
    (run : counter_ops.drain_batches_ops_loop inst os client channel peak avail out live cap n passes =
      ok (rc, m, final, next, buf)) :
    next.stream.gen_owned = client.stream.gen_owned := by
  unfold counter_ops.drain_batches_ops_loop at run
  rw [loop.eq_def] at run
  obtain ⟨action, body, rest⟩ := bind_success run
  dsimp only [counter_ops.drain_batches_ops_loop.body] at body
  split at body
  · rename_i positive
    obtain ⟨⟨⟨_, _⟩, _, staged, data, count⟩, read, body⟩ := bind_success body
    have same := (decode_preserves_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ read).2.2
    cases live
    swap
    · simp at body
      split_ifs at body <;> apply RustM.ok_injective at body <;> subst action <;>
        simp at rest <;> rw [← rest.2.2.2.1] <;> exact same
    simp at body
    split at body
    swap
    · split at body <;> apply RustM.ok_injective at body <;> subst action <;>
        simp at rest <;> rw [← rest.2.2.2.1] <;> exact same
    split at body
    · split at body <;> apply RustM.ok_injective at body <;> subst action <;>
        simp at rest <;> rw [← rest.2.2.2.1] <;> exact same
    iterate 2
      split at body
      · apply RustM.ok_injective at body
        subst action
        simp at rest
        rw [← rest.2.2.2.1]
        exact same
    obtain ⟨p, add, body⟩ := bind_success body
    obtain ⟨⟨⟨_, remaining⟩, checked, c⟩, query, body⟩ := bind_success body
    obtain ⟨_, limit, kept⟩ := confirm_preserves_tail _ _ _ _ _ _ _ _ _ query
    simp at body
    split_ifs at body <;> apply RustM.ok_injective at body <;> subst action
    all_goals try
      simp at rest
      rw [← rest.2.2.2.1]
      exact kept.trans same
    have decrease : (if remaining.val = 0 then 0 else 16 - p.val + 1) <
        (if avail.val = 0 then 0 else 16 - passes.val + 1) := by
      simp only [CoreModels.core.num.Usize.saturating_add,
        rust_primitives.arithmetic.saturating_add_usize, RustM.ok.injEq] at add
      subst p
      simp at positive
      have bound : 16 < Usize.max := by scalar_tac
      rw [increment_usize] at limit ⊢
      split_ifs <;> omega
    exact (drain_batches_owner inst checked final c next channel peak remaining data buf false cap count
      p m rc rest).trans (kept.trans same)
  · cases live <;> simp at body
    · obtain ⟨⟨_, _, _⟩, flush, body⟩ := bind_success body
      apply RustM.ok_injective at body
      subst action
      simp at rest
      rw [← rest.2.2.2.1]
      unfold counter_ops.flush_stopped_tail_ops at flush
      obtain ⟨⟨_, _, _, _⟩, _, flush⟩ := bind_success flush
      obtain ⟨_, _, flush⟩ := bind_success flush
      split_ifs at flush <;> simp at flush <;> rw [← flush.1]
    · subst action
      simp at rest
      rw [← rest.2.2.2.1]
termination_by if avail.val = 0 then 0 else 16 - passes.val + 1
decreasing_by exact decrease

theorem drain_passes_ops_retry {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client next : counter_ops.ClientState) (channel peak : U32)
    (avail : U64) (out buf : Slice counter_ops.FullSnapshot) (rc : I32) (n : Usize) (overflow : Bool)
    (run : counter_ops.drain_passes_ops inst os client channel peak avail out =
      ok ((rc, n, overflow), final, next, buf)) :
    next.stream.gen_owned = client.stream.gen_owned ∧ (overflow = true → next.stream.overflow_seen = true) ∧
    (overflow = false → next.stream.overflow_seen = (if rc = 0#i32 then false else client.stream.overflow_seen)) ∧
    (client.stream.streaming = true → next.stream.tail_pending = client.stream.tail_pending) ∧
    (client.stream.streaming = false →
      (rc ≠ 0#i32 ∨ n ≠ 0#usize ∨ next.stream.has_pending = true ∨
        (out.val.length = 0 ∧ (avail.val ≠ 0 ∨ client.stream.tail_pending = true))) →
      next.stream.tail_pending = true) := by
  simp only [counter_ops.drain_passes_ops, slice_empty, bind_ok] at run
  obtain ⟨⟨⟨r, _⟩, _, _, _⟩, batch, result⟩ := bind_success run
  simp [counter_ops.drain_batches_ops, core.slice.Slice.len, rust_primitives.slice.slice_length] at batch
  obtain ⟨⟨_, _, _, _, _⟩, read, eq⟩ := bind_success batch
  simp at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
  have owner := drain_batches_owner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ read
  obtain ⟨_,zeros,rfl⟩ := spec_imp_exists (repeat_u32 20#usize 0#u32)
  simp [counter_ops.finish_drain_ops, zeros] at result
  split_ifs at result <;> simp at result <;> rcases result with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    refine ⟨owner, by simp, ?_, ?_, ?_⟩
    · split_ifs <;> simp_all
    · intro live
      rw [live] at read
      have same := drain_batches_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ read
      first | exact same | simp_all
    · intro stopped keep
      rw [stopped] at read
      first
      | apply drain_batches_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ read
        by_cases zero : out.val.length = 0 <;> simpa [zero] using keep
      | simp_all

theorem stopped_gap_status (live pending detailed : Bool) :
    counter_ops.drain_status true live pending detailed =
      ok (if detailed && !live && !pending then 2#i32 else 1#i32) ∧
    counter_ops.drain_status false live pending detailed = ok 0#i32 := by
  cases live <;> cases pending <;> cases detailed <;> simp [counter_ops.drain_status, counter_ops.TERMINAL_GAP]

theorem stopped_incomplete_tick_gap {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (client : counter_ops.ClientState) (channel peak : U32)
    (out : Slice counter_ops.FullSnapshot) (capacity : out.val.length ≠ 0)
    (idle : client.stream.streaming = false) (pending : client.stream.has_pending = true)
    (partialTick : pma.complete_tick client.stream.tick = ok false) :
    counter_ops.drain_passes_ops inst os client channel peak 0#u64 out ⦃ r =>
      r.1 = (0#i32,0#usize,true) ∧ r.2.2.1.stream.has_pending = false ∧
      r.2.2.1.stream.overflow_pending = false ∧ r.2.2.1.stream.tail_pending = false ∧
      r.2.2.1.stream.streaming = false ∧
      counter_ops.drain_status r.1.2.2 r.2.2.1.stream.streaming r.2.2.1.stream.tail_pending false = ok 1#i32 ∧
      counter_ops.drain_status r.1.2.2 r.2.2.1.stream.streaming r.2.2.1.stream.tail_pending true = ok 2#i32 ⦄ := by
  obtain ⟨_,zeros,rfl⟩ := spec_imp_exists (repeat_u32 20#usize 0#u32)
  simp only [counter_ops.drain_passes_ops, slice_empty, counter_ops.drain_batches_ops,
    counter_ops.drain_batches_ops_loop, core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  rw [loop.eq_def]
  simp at capacity
  simp [counter_ops.drain_batches_ops_loop.body, idle, counter_ops.flush_stopped_tail_ops,
    pending, partialTick, slice_empty, capacity, counter_ops.finish_drain_ops, zeros,
    counter_ops.drain_status, counter_ops.TERMINAL_GAP]

def syncedPut (cur : rm_proto.Cursor) : U64 :=
  U64.wrapping_sub cur.put (cur.available &&& 31#u64)

def rearm (client : counter_ops.ClientState) (live : Bool) :=
  if live then client else { client with stream := { client.stream with tail_pending := true } }

theorem drain_overflow_ops_skew (finish : Bool) {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (client : counter_ops.ClientState) (channel : U32) (cur : rm_proto.Cursor)
    (skew : syncedPut cur &&& 31#u64 ≠ 0#u64) :
    counter_ops.drain_overflow_ops inst os client channel cur finish =
      ok (((-71)#i32, 0#usize, false), os,
        rearm (if cur.overflow = 0#u8 then client
          else { client with stream := { client.stream with overflow_pending := true } })
          client.stream.streaming) := by
  simp [syncedPut] at skew
  cases live : client.stream.streaming <;>
    simp [counter_ops.drain_overflow_ops, lift, CoreModels.core.num.U64.wrapping_sub,
      rust_primitives.arithmetic.wrapping_sub_u64, skew, live, rearm] <;>
    split_ifs <;> simp_all
  rw [← live]

theorem packet_cursor_aligned (put size : U64) (aligned : put &&& 31#u64 = 0#u64)
    (multiple : size.val % 32 = 0) :
    (⟨put.bv % size.bv⟩ : U64).val % 32 = 0 := by
  have h : put.val &&& 31 = 0 := by simpa using congrArg UScalar.val aligned
  change (put.bv % size.bv).toNat % 32 = 0
  rw [BitVec.toNat_umod]
  change put.val % size.val % 32 = 0
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero multiple)]
  exact (Nat.and_two_pow_sub_one_eq_mod put.val 5).symm.trans h

/-- The normal consume path uses wrapping addition before ring reduction.
    Both moduli preserve whole-packet alignment. -/
theorem packet_cursor_advance_aligned (get consumed size : U64)
    (start : get.val % 32 = 0) (packets : consumed.val % 32 = 0)
    (multiple : size.val % 32 = 0) :
    (⟨(get.bv + consumed.bv) % size.bv⟩ : U64).val % 32 = 0 := by
  change ((get.bv + consumed.bv) % size.bv).toNat % 32 = 0
  rw [BitVec.toNat_umod, BitVec.toNat_add]
  change (get.val + consumed.val) % (2^64) % size.val % 32 = 0
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero multiple),
    Nat.mod_mod_of_dvd _ (show 32 ∣ (2^64) by decide), Nat.add_mod, start, packets]

/-- The two spans fit in one cursor report, so adding their byte counts
    cannot saturate and break alignment. -/
private theorem packet_sum_aligned (x y total : U64)
    (ax : x.val % 32 = 0) (ay : y.val % 32 = 0) (fits : x.val + y.val < 2^64)
    (add : CoreModels.core.num.U64.saturating_add x y = ok total) :
    total.val % 32 = 0 := by
  have le : x.val + y.val ≤ UScalar.max UScalarTy.U64 := by scalar_tac
  simp only [CoreModels.core.num.U64.saturating_add, rust_primitives.arithmetic.saturating_add_u64,
    RustM.ok.injEq] at add
  subst total
  simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits]
  unfold UScalar.val at le fits ax ay
  rw [min_eq_right le, Nat.mod_eq_of_lt fits, Nat.add_mod, ax, ay]

/-- Neither a wrapped second span nor a rejected acknowledgement can
    misalign the cursor or advance the stopped overflow retry state. -/
theorem drain_decode_ack_ops_aligned {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client next : counter_ops.ClientState) (channel peak : U32)
    (avail bytes : U64) (out buf : Slice counter_ops.FullSnapshot) (n m : Usize) (rc : I32)
    (start : client.stream.get.val % 32 = 0) (multiple : client.stream.buf_size.val % 32 = 0)
    (size : ¬ client.stream.buf_size < 32#u64)
    (run : counter_ops.drain_decode_ack_ops inst os client channel peak avail out n =
      ok ((rc, bytes), final, next, buf, m)) :
    next.stream.get.val % 32 = 0 ∧ next.stream.overflow_seen = client.stream.overflow_seen := by
  unfold counter_ops.drain_decode_ack_ops at run
  obtain ⟨spans, span, run⟩ := bind_success run
  cases spans with
  | none =>
    simp at run
    obtain ⟨_, _, _, rfl, _, _⟩ := run
    exact ⟨start, rfl⟩
  | some pair =>
    obtain ⟨first, second, pos⟩ := pair
    obtain ⟨_, h, _, shape⟩ := spec_imp_exists
      (Completeness.span client.stream.get avail client.stream.buf_size false)
    rw [span] at h
    apply RustM.ok_injective at h
    obtain ⟨len, rest, _⟩ := shape first second pos h.symm
    obtain ⟨fenced, _, run⟩ := bind_success run
    obtain ⟨⟨c1, staged, out1, i⟩, read, run⟩ := bind_success run
    obtain ⟨a1,b1,_,_,g1,r1,_⟩ := drain_span_preserves_tail inst fenced client.mapping.address peak
      { client.stream with overflow_remnant := false } out n client.stream.get first 0#u64 false
      c1 staged out1 i rfl (Nat.zero_le _) read
    obtain ⟨⟨out2, acc, j, consumed⟩, tail, run⟩ := bind_success run
    have joined : consumed.val % 32 = 0 ∧ acc.get = client.stream.get ∧
        acc.overflow_seen = client.stream.overflow_seen := by
      split_ifs at tail
      rotate_left
      · obtain ⟨⟨c2, _, _, _⟩, read2, tail⟩ := bind_success tail
        obtain ⟨total, add, tail⟩ := bind_success tail
        simp at tail
        obtain ⟨rfl,rfl,rfl,rfl⟩ := tail
        obtain ⟨a2,b2,_,_,g2,r2,_⟩ := drain_span_preserves_tail inst fenced client.mapping.address
          peak staged out1 i 0#u64 second 0#u64 false c2 _ _ _ rfl (Nat.zero_le _) read2
        have fits : c1.val + c2.val < 2^64 := by
          have bound : avail.val < 2^64 := avail.bv.isLt
          omega
        exact ⟨packet_sum_aligned _ _ _ a1 a2 fits add, g2.trans g1, r2.trans r1⟩
      all_goals
        simp at tail
        obtain ⟨rfl,rfl,rfl,rfl⟩ := tail
        exact ⟨a1, g1, r1⟩
    obtain ⟨packets, cursor, retry⟩ := joined
    simp at run
    split at run
    · obtain ⟨_, _, run⟩ := bind_success run
      obtain ⟨_, _, run⟩ := bind_success run
      obtain ⟨⟨_, _, _⟩, _, run⟩ := bind_success run
      have nz : client.stream.buf_size.val ≠ 0 := by scalar_tac
      simp at run
      split at run
      · simp [CoreModels.core.num.U64.wrapping_add, rust_primitives.arithmetic.wrapping_add_u64,
          core.num.U64.checked_rem, HMod.hMod, UScalar.rem, nz, CoreModels.core.option.Option.unwrap_or] at run
        split at run <;> simp at run <;> obtain ⟨_, _, _, rfl, _, _⟩ := run <;>
          exact ⟨packet_cursor_advance_aligned acc.get consumed _ (cursor ▸ start) packets multiple, retry⟩
      · split at run <;> simp at run <;> obtain ⟨_, _, _, rfl, _, _⟩ := run <;> exact ⟨start, rfl⟩
    · simp at run
      obtain ⟨_, _, _, rfl, _, _⟩ := run
      exact ⟨start, rfl⟩

/-- Restart can only install the aligned cursor from a clean confirmation.
    All unsuccessful paths keep the old cursor. -/
theorem discard_stream_backlog_ops_aligned {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client next : counter_ops.ClientState) (rc : I32)
    (start : client.stream.get.val % 32 = 0) (multiple : client.stream.buf_size.val % 32 = 0)
    (run : counter_ops.discard_stream_backlog_ops inst os client = ok (rc, final, next)) :
    next.stream.get.val % 32 = 0 := by
  cases chan : client.channel with
  | none =>
    simp [counter_ops.discard_stream_backlog_ops, chan] at run
    exact run.2.2 ▸ start
  | some channel =>
    by_cases small : client.stream.buf_size < 32#u64
    · simp [counter_ops.discard_stream_backlog_ops, chan, small] at run
      exact run.2.2 ▸ start
    by_cases good : rc = 0#i32
    · subst rc
      obtain ⟨cur, check, confirmed, rfl⟩ := discard_stream_backlog_ops_success inst os final
        client next _ (by unfold counter_ops.client_profiler; rfl) run
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, aligned, _⟩ := confirmed
      exact packet_cursor_aligned check.put _ aligned multiple
    suffices all : onReturn (counter_ops.discard_stream_backlog_ops inst os client)
        (fun r => r.1 ≠ 0#i32 → r.2.2.stream.get.val % 32 = 0) from all _ run good
    simp [counter_ops.discard_stream_backlog_ops, chan, onReturn_bind, onReturn_if, onReturn_ok,
      Prod.forall, start]

def gapRemnant (acc : counter_ops.StreamAcc) (available : U64) : Prop :=
  acc.streaming = false ∧ acc.overflow_remnant = true ∧
    available &&& (~~~ 31#u64) = 0#u64 ∧ available &&& 31#u64 ≠ 0#u64

theorem gap_remnant_excludes_packets (acc : counter_ops.StreamAcc) (available : U64)
    (clear : available &&& (~~~ 31#u64) ≠ 0#u64 ∨ acc.overflow_remnant = false) :
    ¬gapRemnant acc available := by
  rintro ⟨_, marked, none, _⟩
  rcases clear with h | h <;> simp_all

/-- A failed first query preserves the output and latches any reported loss,
    even if the hardware flag clears before the next drain. -/
theorem drain_client_ops_failed_query {O : Type} (inst : counter_ops.CounterOs O)
    (os queried : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (channel : U32) (prof : profiler_ops.RmIds) (empty cur : rm_proto.Cursor)
    (out : Slice counter_ops.FullSnapshot) (rc : I32)
    (owned : active.owned = .Some client) (chan : client.channel = .Some channel)
    (safe : client.stream.trigger_dirty = false) (fresh : client.stream.backlog_dirty = false)
    (mapped : client.mapping.address ≠ 0#usize) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (rc, queried, cur)) (err : rc ≠ 0#i32) :
    counter_ops.drain_client_ops inst os active out =
      ok ((rc, 0#usize, false), queried, { active with
        owned := .Some (rearm (latchOverflow client cur) client.stream.streaming) }, out) := by
  simp at size
  cases live : client.stream.streaming <;> by_cases ov : cur.overflow.val = 0 <;>
    simp [counter_ops.drain_client_ops, core.option.Option.as_mut, owned, chan, safe, fresh,
      mapped, Nat.not_lt.mpr size, profiler, init, query, i32_val_ne_zero err, live, ov,
      rearm, latchOverflow]
  rw [← chan, ← live]
  nth_rw 1 [← safe]
  rw [← fresh]

/-- Rejection commits no decoded packets. Latch loss from the reply and
    re-arm a stopped tail. Scratch snapshots are outside the returned count. -/
theorem drain_client_ops_ack_failure {O : Type} (inst : counter_ops.CounterOs O)
    (os queried fenced failed : O) (active : counter_ops.ActiveState)
    (client : counter_ops.ClientState) (channel : U32) (prof : profiler_ops.RmIds)
    (empty cur reply : rm_proto.Cursor) (avail first second next c1 consumed : U64)
    (out out1 out2 : Slice counter_ops.FullSnapshot) (emitted emitted' : Usize)
    (staged staged' : counter_ops.StreamAcc) (rc : I32)
    (owned : active.owned = .Some client) (chan : client.channel = .Some channel)
    (safe : client.stream.trigger_dirty = false) (fresh : client.stream.backlog_dirty = false)
    (mapped : client.mapping.address ≠ 0#usize) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (clear : client.stream.overflow_pending = false)
    (unmarked : client.stream.overflow_remnant = false)
    (noGap : cur.overflow = 0#u8) (aligned : cur.available &&& (~~~ 31#u64) = avail)
    (consistent : client.stream.streaming = false →
      counter_ops.cursor_matches_get client.stream.get cur.available cur.put client.stream.buf_size = ok true)
    (ready : client.stream.streaming = false → cur.available &&& 31#u64 = 0#u64)
    (enough : avail ≥ 32#u64)
    (spans : pma.span client.stream.get avail client.stream.buf_size false =
      ok (.Some (first, second, next)))
    (fence : inst.acquire_fence queried = ok fenced)
    (readFirst : counter_ops.drain_span_ops inst fenced client.mapping.address
      (client.stream.get, first) active.peak { client.stream with overflow_remnant := false } out 0#usize =
        ok (c1, staged, out1, emitted))
    (readTail : (if c1 = first then
        if second ≥ 32#u64 then
          if staged.overflow_pending then ok (out1, staged, emitted, c1)
          else do
            let (c2, acc, buf, n) ← counter_ops.drain_span_ops inst fenced
              client.mapping.address (0#u64, second) active.peak staged out1 emitted
            let total ← core.num.U64.saturating_add c1 c2
            ok (buf, acc, n, total)
        else ok (out1, staged, emitted, c1)
      else ok (out1, staged, emitted, c1)) = ok (out2, staged', emitted', consumed))
    (positive : consumed > 0#u64)
    (ack : inst.pm_update fenced prof { empty with consumed, channel } = ok (rc, failed, reply))
    (err : rc ≠ 0#i32) :
    counter_ops.drain_client_ops inst os active out =
      ok ((rc, 0#usize, false), failed, { active with owned := .Some (rearm (latchOverflow client reply) client.stream.streaming) }, out2) := by
  have pos : avail > 0#u64 := by scalar_tac
  have rejected : counter_ops.drain_decode_ack_ops inst queried client channel active.peak avail out 0#usize =
      ok ((rc, 0#u64), failed, latchOverflow client reply, out2, 0#usize) := by
    rw [drain_decode_ack_ops_commit inst queried fenced failed client channel active.peak prof empty reply
      avail first second next c1 consumed out out1 out2 0#usize emitted emitted' staged staged' rc
      size profiler init spans fence readFirst readTail positive ack, ite_eq_left err]
  have pass : counter_ops.drain_passes_ops inst queried client channel active.peak avail out =
      ok ((rc, 0#usize, false), failed, rearm (latchOverflow client reply) client.stream.streaming, out2) := by
    unfold counter_ops.drain_passes_ops counter_ops.drain_batches_ops counter_ops.drain_batches_ops_loop
    rw [slice_empty,bind_ok]
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
    rw [loop.eq_def]
    simp at pos err
    cases live : client.stream.streaming <;>
      simp [counter_ops.drain_batches_ops_loop.body, pos, rejected, err, live, rearm, latchOverflow, counter_ops.finish_drain_ops] <;>
      split_ifs <;> simp [live]
    rw [← live]
  subst avail
  simp at size pass
  have cleared : counter_ops.drain_passes_ops inst queried
      { client with stream := { client.stream with overflow_remnant := false } }
      channel active.peak (cur.available &&& (~~~ 31#u64)) out =
      ok ((rc, 0#usize, false), failed, rearm (latchOverflow client reply) client.stream.streaming, out2) := by
    rw [show { client.stream with overflow_remnant := false } = client.stream by rw [← unmarked]]
    exact pass
  cases running : client.stream.streaming <;>
    simp [running] at ready consistent <;>
    simp [running, chan, safe, fresh, clear] at cleared <;>
    simp [counter_ops.drain_client_ops, safe, fresh, running, unmarked, ready, consistent, owned, core.option.Option.as_mut,
      chan, mapped, Nat.not_lt.mpr size, profiler, init, query, clear, noGap, lift, cleared, pass]

theorem drain_client_ops_overflow_ack_failure_latches_pending {O : Type} (inst : counter_ops.CounterOs O)
    (os queried final : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (out : Slice counter_ops.FullSnapshot) (channel : U32) (prof : profiler_ops.RmIds)
    (empty cur reply : rm_proto.Cursor) (avail : U64)
    (owned : active.owned = .Some client) (chan : client.channel = .Some channel)
    (safe : client.stream.trigger_dirty = false) (fresh : client.stream.backlog_dirty = false)
    (mapped : client.mapping.address ≠ 0#usize) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (aligned : cur.available &&& (~~~ 31#u64) = avail)
    (sync : syncedPut cur &&& 31#u64 = 0#u64)
    (gap : cur.overflow ≠ 0#u8) (positive : avail > 0#u64) (rc : I32) (err : rc ≠ 0#i32)
    (ack : inst.pm_update queried prof { empty with consumed := avail, channel } = ok (rc, final, reply)) :
    counter_ops.drain_client_ops inst os active out =
      ok ((rc, 0#usize, false), final,
        { active with owned := .Some (rearm { client with stream := { client.stream with overflow_pending := true } } client.stream.streaming) }, out) := by
  subst avail
  simp [syncedPut] at sync
  simp at size positive err gap ack
  cases running : client.stream.streaming <;> cases marked : client.stream.overflow_remnant <;>
    simp [counter_ops.drain_client_ops, running, marked, safe, fresh, owned, core.option.Option.as_mut,
      chan, mapped, Nat.not_lt.mpr size, profiler, init, query, lift, gap, slice_empty, rearm, counter_ops.drain_overflow_ops,
      CoreModels.core.num.U64.wrapping_sub, rust_primitives.arithmetic.wrapping_sub_u64,
      positive, ack, err] <;> split <;> simp_all

def afterGap (finish : Bool) (acc : counter_ops.StreamAcc) (suffix : Bool) (r : U64) (zeros : Array U32 20#usize) (ackOverflow : Bool := false) :=
  { acc with
    get := r, overflow_pending := if !acc.streaming && acc.overflow_seen && finish then false else ackOverflow,
    has_pending := false, prev_ts := 0#u64, cur_ts := 0#u64,
    cur_words := zeros, cur_sm0_parts := 0#u32,
    overflow_remnant := if !acc.streaming && acc.overflow_seen && finish then false else suffix,
    overflow_seen := if acc.streaming then acc.overflow_seen else !(acc.overflow_seen && finish),
    backlog_dirty := if !acc.streaming && acc.overflow_seen && finish then true else acc.backlog_dirty,
    tail_pending := if acc.streaming then acc.tail_pending else !(acc.overflow_seen && finish) }

def discardAckOverflow (cur reply : rm_proto.Cursor) :=
  if cur.available &&& (~~~ 31#u64) > 0#u64 then reply.overflow != 0#u8 else false

theorem drain_overflow_ops_exact (finish : Bool) {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client : counter_ops.ClientState) (channel : U32) (prof : profiler_ops.RmIds)
    (empty cur reply : rm_proto.Cursor) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (sync : syncedPut cur &&& 31#u64 = 0#u64)
    (ack : if cur.available &&& (~~~ 31#u64) > 0#u64 then
      inst.pm_update os prof { empty with consumed := cur.available &&& (~~~ 31#u64), channel } =
        ok (0#i32, final, reply) else os = final) :
    counter_ops.drain_overflow_ops inst os client channel cur finish =
      ok ((0#i32, 0#usize, true), final, { client with stream := (afterGap finish client.stream (cur.available &&& 31#u64 != 0#u64)
        ⟨(cur.put.bv - (cur.available.bv &&& 31#64)) % client.stream.buf_size.bv⟩
        (Array.repeat 20#usize 0#u32)
        (discardAckOverflow cur reply)) }) := by
  obtain ⟨_, clear, rfl⟩ := spec_imp_exists (repeat_u32 20#usize 0#u32)
  have nz : client.stream.buf_size.val ≠ 0 := by scalar_tac
  have syncVal := congrArg UScalar.val sync
  simp [syncedPut, HMod.hMod] at syncVal
  split at ack <;> rename_i amount <;> simp at amount <;> (try simp at ack) <;>
    cases running : client.stream.streaming <;> cases seen : client.stream.overflow_seen <;> cases finish <;>
    simp [counter_ops.drain_overflow_ops, lift, amount, init, profiler, ack,
      CoreModels.core.num.U64.wrapping_sub, rust_primitives.arithmetic.wrapping_sub_u64,
      core.num.U64.checked_rem, HMod.hMod, UScalar.rem, nz, CoreModels.core.option.Option.unwrap_or,
      clear, running, seen, afterGap, discardAckOverflow, syncVal]

theorem drain_client_ops_overflow_exact {O : Type} (inst : counter_ops.CounterOs O)
    (os queried final : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (out : Slice counter_ops.FullSnapshot) (channel : U32) (prof : profiler_ops.RmIds)
    (empty cur reply : rm_proto.Cursor) (avail : U64)
    (owned : active.owned = .Some client) (chan : client.channel = .Some channel)
    (safe : client.stream.trigger_dirty = false) (fresh : client.stream.backlog_dirty = false)
    (mapped : client.mapping.address ≠ 0#usize) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (sync : syncedPut cur &&& 31#u64 = 0#u64)
    (gap : cur.overflow ≠ 0#u8 ∨ client.stream.overflow_pending = true ∨
      gapRemnant client.stream cur.available)
    (aligned : cur.available &&& (~~~ 31#u64) = avail)
    (ack : if avail > 0#u64 then
      inst.pm_update queried prof { empty with consumed := avail, channel } = ok (0#i32, final, reply)
      else queried = final) :
    counter_ops.drain_client_ops inst os active out =
      ok ((0#i32, 0#usize, true), final,
        { active with owned := .Some { client with stream := (afterGap (decide (out.val.length ≠ 0)) client.stream (cur.available &&& 31#u64 != 0#u64)
          ⟨(cur.put.bv - (cur.available.bv &&& 31#64)) % client.stream.buf_size.bv⟩
          (Array.repeat 20#usize 0#u32)
        (discardAckOverflow cur reply)) } }, out) := by
  subst avail
  have recovery := drain_overflow_ops_exact (decide (out.val.length ≠ 0)) inst queried final client channel prof empty cur reply
    size profiler init sync ack
  simp at size
  cases running : client.stream.streaming <;> cases rem : client.stream.overflow_remnant <;>
    simp [gapRemnant, running, rem] at gap <;>
    simp [counter_ops.drain_client_ops, safe, fresh, owned, core.option.Option.as_mut, chan, mapped,
      Nat.not_lt.mpr size, profiler, init, query, lift, slice_empty, running, rem] <;>
    split_ifs <;> simp_all

theorem drain_client_ops_stopped_cursor_mismatch {O : Type} (inst : counter_ops.CounterOs O)
    (os queried : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (out : Slice counter_ops.FullSnapshot) (channel : U32) (prof : profiler_ops.RmIds)
    (empty cur : rm_proto.Cursor)
    (owned : active.owned = .Some client) (chan : client.channel = .Some channel)
    (safe : client.stream.trigger_dirty = false) (fresh : client.stream.backlog_dirty = false)
    (mapped : client.mapping.address ≠ 0#usize) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (clear : client.stream.overflow_pending = false)
    (clean : cur.overflow = 0#u8) (stopped : client.stream.streaming = false)
    (noGap : ¬gapRemnant client.stream cur.available)
    (skew : counter_ops.cursor_matches_get client.stream.get cur.available cur.put client.stream.buf_size = ok false) :
    counter_ops.drain_client_ops inst os active out =
      ok (((-11)#i32, 0#usize, false), queried, { active with owned := .Some { client with stream := { client.stream with tail_pending := true } } }, out) := by
  simp at size
  cases rem : client.stream.overflow_remnant <;>
    by_cases zero : cur.available &&& (~~~ 31#u64) = 0#u64 <;>
    simp at zero <;>
    simp [gapRemnant, stopped, rem, zero] at noGap <;>
    simp [counter_ops.drain_client_ops, safe, fresh, owned, core.option.Option.as_mut, chan, mapped,
      Nat.not_lt.mpr size, profiler, init, query, lift, clean, clear, stopped, rem, zero, noGap, skew]

theorem drain_client_ops_stopped_partial_tail_eagain {O : Type} (inst : counter_ops.CounterOs O)
    (os queried : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (out : Slice counter_ops.FullSnapshot) (channel : U32) (prof : profiler_ops.RmIds)
    (empty cur : rm_proto.Cursor)
    (owned : active.owned = .Some client) (chan : client.channel = .Some channel)
    (safe : client.stream.trigger_dirty = false) (fresh : client.stream.backlog_dirty = false)
    (mapped : client.mapping.address ≠ 0#usize) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (clear : client.stream.overflow_pending = false)
    (clean : cur.overflow = 0#u8) (stopped : client.stream.streaming = false)
    (unmarked : client.stream.overflow_remnant = false)
    (unseen : client.stream.overflow_seen = false) (partialPacket : cur.available &&& 31#u64 ≠ 0#u64) :
    counter_ops.drain_client_ops inst os active out =
      ok (((-11)#i32, 0#usize, false), queried, { active with owned := .Some { client with stream := { client.stream with tail_pending := true } } }, out) := by
  simp at size partialPacket
  simp [counter_ops.drain_client_ops, safe, fresh, owned, core.option.Option.as_mut, chan, mapped,
    Nat.not_lt.mpr size, profiler, init, query, lift, clean, clear, stopped, unseen, unmarked, partialPacket, cursor_matches_get_spec]

theorem drain_client_ops_stopped_passes {O : Type} (inst : counter_ops.CounterOs O)
    (os queried : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (out : Slice counter_ops.FullSnapshot) (channel : U32) (prof : profiler_ops.RmIds)
    (empty cur : rm_proto.Cursor)
    (owned : active.owned = .Some client) (chan : client.channel = .Some channel)
    (safe : client.stream.trigger_dirty = false) (fresh : client.stream.backlog_dirty = false)
    (mapped : client.mapping.address ≠ 0#usize) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (consistent : counter_ops.cursor_matches_get client.stream.get cur.available cur.put client.stream.buf_size = ok true)
    (clear : client.stream.overflow_pending = false)
    (clean : cur.overflow = 0#u8) (stopped : client.stream.streaming = false)
    (aligned : cur.available &&& 31#u64 = 0#u64) :
    counter_ops.drain_client_ops inst os active out = (do
      let (result, final, next, buf) ← counter_ops.drain_passes_ops inst queried
        { client with stream := { client.stream with overflow_remnant := false } }
        channel active.peak (cur.available &&& (~~~ 31#u64)) out
      ok (result, final, { active with owned := .Some next }, buf)) := by
  simp at size
  cases rem : client.stream.overflow_remnant <;>
    simp [counter_ops.drain_client_ops, safe, fresh, owned, core.option.Option.as_mut, chan, mapped,
      Nat.not_lt.mpr size, profiler, init, query, consistent, lift, aligned, clean, clear, stopped, rem]

theorem drain_client_ops_complete_packets_after_gap {O : Type} (inst : counter_ops.CounterOs O)
    (os queried : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (out : Slice counter_ops.FullSnapshot) (channel : U32) (prof : profiler_ops.RmIds)
    (empty cur : rm_proto.Cursor)
    (owned : active.owned = .Some client) (chan : client.channel = .Some channel)
    (safe : client.stream.trigger_dirty = false) (fresh : client.stream.backlog_dirty = false)
    (mapped : client.mapping.address ≠ 0#usize) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (consistent : counter_ops.cursor_matches_get client.stream.get cur.available cur.put client.stream.buf_size = ok true)
    (clear : client.stream.overflow_pending = false)
    (clean : cur.overflow = 0#u8) (stopped : client.stream.streaming = false)
    (complete : cur.available &&& (~~~ 31#u64) ≠ 0#u64)
    (suffix : cur.available &&& 31#u64 ≠ 0#u64)
    (loss : client.stream.overflow_seen = true ∨ client.stream.overflow_remnant = true) :
    counter_ops.drain_client_ops inst os active out = (do
      let (result, final, next, buf) ← counter_ops.drain_passes_ops inst queried client
        channel active.peak (cur.available &&& (~~~ 31#u64)) out
      ok (result, final, { active with owned := .Some next }, buf)) := by
  simp at size complete suffix
  cases rem : client.stream.overflow_remnant <;> cases seen : client.stream.overflow_seen <;>
    simp [rem, seen] at loss <;>
    simp [counter_ops.drain_client_ops, safe, fresh, owned, core.option.Option.as_mut, chan, mapped,
      Nat.not_lt.mpr size, profiler, init, query, consistent, lift, clean, clear, stopped, rem, seen, complete, suffix]

theorem drain_client_ops_confirmed_empty {O : Type} (inst : counter_ops.CounterOs O)
    (os queried : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (out : Slice counter_ops.FullSnapshot) (channel : U32) (prof : profiler_ops.RmIds)
    (empty cur : rm_proto.Cursor)
    (owned : active.owned = .Some client) (chan : client.channel = .Some channel)
    (safe : client.stream.trigger_dirty = false) (fresh : client.stream.backlog_dirty = false)
    (mapped : client.mapping.address ≠ 0#usize) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (emptyTail : cur.available = 0#u64)
    (consistent : counter_ops.cursor_matches_get client.stream.get cur.available cur.put client.stream.buf_size = ok true)
    (clear : client.stream.overflow_pending = false)
    (clean : cur.overflow = 0#u8) (stopped : client.stream.streaming = false)
    (capacity : out.val.length ≠ 0) (done : client.stream.has_pending = false) :
    counter_ops.drain_client_ops inst os active out =
      ok ((0#i32, 0#usize, false), queried,
        { active with owned := .Some { client with stream :=
          { client.stream with overflow_seen := false, overflow_remnant := false, tail_pending := false } } }, out) := by
  rw [drain_client_ops_stopped_passes inst os queried active client out channel prof empty cur
    owned chan safe fresh mapped size profiler init query consistent clear clean stopped (by rw [emptyTail]; rfl)]
  unfold counter_ops.drain_passes_ops counter_ops.drain_batches_ops counter_ops.drain_batches_ops_loop
  rw [slice_empty,bind_ok]
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  rw [loop.eq_def]
  simp at capacity
  simp [counter_ops.drain_batches_ops_loop.body, emptyTail, stopped, counter_ops.flush_stopped_tail_ops, done, slice_empty, capacity, clear, counter_ops.finish_drain_ops]

theorem drain_overflow_ops_aligned (finish : Bool) {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client next : counter_ops.ClientState) (channel : U32)
    (empty cur reply : rm_proto.Cursor) (prof : profiler_ops.RmIds)
    (size : ¬ client.stream.buf_size < 32#u64) (multiple : client.stream.buf_size.val % 32 = 0)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (sync : syncedPut cur &&& 31#u64 = 0#u64)
    (ack : if cur.available &&& (~~~ 31#u64) > 0#u64 then
      inst.pm_update os prof { empty with consumed := cur.available &&& (~~~ 31#u64), channel } =
        ok (0#i32, final, reply) else os = final)
    (run : counter_ops.drain_overflow_ops inst os client channel cur finish =
      ok ((0#i32, 0#usize, true), final, next)) :
    next.stream.get.val % 32 = 0 := by
  rw [drain_overflow_ops_exact finish inst os final client channel prof empty cur reply
    size profiler init sync ack] at run
  simp at run
  subst next
  exact packet_cursor_aligned (syncedPut cur) client.stream.buf_size sync multiple

/-- Compose the exact overflow postcondition with Stop and two observations
    of the same incomplete suffix. Neither retry requires a hardware flag. -/
theorem live_remnant_stopped_termination (s : counter_ops.StreamAcc) (pos bytes : U64)
    (live : s.streaming = true) (unseen : s.overflow_seen = false)
    (none : bytes &&& (~~~ 31#u64) = 0#u64) (suffix : bytes &&& 31#u64 ≠ 0#u64) :
    let discard := fun a => afterGap true a true pos (Array.repeat 20#usize 0#u32)
    let stopped := { discard s with streaming := false }
    let first := discard stopped
    let last := discard first
    gapRemnant stopped bytes ∧ stopped.overflow_seen = false ∧
    gapRemnant first bytes ∧ first.overflow_seen = true ∧ first.tail_pending = true ∧
    last.overflow_seen = false ∧ last.overflow_remnant = false ∧
    last.tail_pending = false ∧ last.backlog_dirty = true := by
  simp at none
  simp [afterGap, gapRemnant, live, unseen, none, suffix]

/-- Only a nonzero-capacity second stopped overflow can finish a gap.
    A skew or failed acknowledgement leaves the retry bit unchanged. -/
theorem drain_overflow_ops_status {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (client next : counter_ops.ClientState) (channel : U32) (cur : rm_proto.Cursor)
    (finish : Bool) (rc : I32) (n : Usize) (overflow : Bool)
    (run : counter_ops.drain_overflow_ops inst os client channel cur finish =
      ok ((rc, n, overflow), final, next)) :
    next.stream.gen_owned = client.stream.gen_owned ∧ n = 0#usize ∧
    (overflow = false → rc ≠ 0#i32 ∧ next.stream.overflow_seen = client.stream.overflow_seen) ∧
    (client.stream.streaming = true → next.stream.tail_pending = client.stream.tail_pending) ∧
    (client.stream.streaming = false → next.stream.tail_pending = true ∨
      (overflow = true ∧ rc = 0#i32 ∧ next.stream.has_pending = false ∧
       client.stream.overflow_seen = true ∧ finish = true)) := by
  unfold counter_ops.drain_overflow_ops at run
  obtain ⟨b, init, run⟩ := bind_success run
  have same : client.stream.streaming = true → b = client.stream.tail_pending := by
    intro h; simp [h] at init; exact init.symm
  have held : client.stream.streaming = false → b = true := by
    intro h; simp [h] at init; exact init
  obtain ⟨_, _, run⟩ := bind_success run
  obtain ⟨_, _, run⟩ := bind_success run
  obtain ⟨_, _, run⟩ := bind_success run
  split at run
  · split at run <;> simp at run <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := run <;> simp <;> exact ⟨same, held⟩
  obtain ⟨_, _, run⟩ := bind_success run
  obtain ⟨_, _, run⟩ := bind_success run
  split at run
  obtain ⟨_, _, run⟩ := bind_success run
  obtain ⟨_, _, run⟩ := bind_success run
  obtain ⟨⟨arc, _, _⟩, _, run⟩ := bind_success run
  by_cases err : arc ≠ 0#i32
  · simp [i32_val_ne_zero err] at run
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := run
    simp [err]
    exact ⟨same, held⟩
  simp at err
  simp [err] at run
  all_goals
    iterate 4 obtain ⟨_, _, run⟩ := bind_success run
    split_ifs at run <;> simp at run <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := run <;>
      simp <;> constructor
    all_goals first
      | exact same
      | intro live; contradiction
      | intro stopped; exact .inl (held stopped)
      | intro stopped; exact ⟨by assumption, by assumption⟩

/-- Preflight failures leave the client untouched. All hardware errors on a
    stopped channel, including unconfirmed reads with no output, hold restart. -/
def drainReady (c : counter_ops.ClientState) : Prop :=
  c.channel ≠ .None ∧ c.mapping.address ≠ 0#usize ∧ ¬ c.stream.buf_size < 32#u64 ∧
  c.stream.trigger_dirty = false ∧ c.stream.backlog_dirty = false

theorem drain_client_ops_retry {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (active result : counter_ops.ActiveState) (client next : counter_ops.ClientState)
    (out buf : Slice counter_ops.FullSnapshot) (rc : I32) (n : Usize)
    (owned : active.owned = .Some client) (returned : result.owned = .Some next)
    (ov : Bool)
    (run : counter_ops.drain_client_ops inst os active out = ok ((rc, n, ov), final, result, buf)) :
    next.stream.gen_owned = client.stream.gen_owned ∧
    (ov = false → next.stream.overflow_seen = (if rc = 0#i32 then false else client.stream.overflow_seen)) ∧
    (client.stream.streaming = true → next.stream.tail_pending = client.stream.tail_pending) ∧
    (client.stream.streaming = false →
      (n ≠ 0#usize ∨ (if rc = 0#i32 then next.stream.has_pending = true else drainReady client) ∨
       (out.val.length = 0 ∧ client.stream.tail_pending = true) ∨
       (ov = true ∧ client.stream.overflow_seen = false ∧ client.stream.overflow_pending = true)) → next.stream.tail_pending = true) := by
  cases chan : client.channel
  · simp [counter_ops.drain_client_ops, core.option.Option.as_mut, owned, chan] at run
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
    simp at returned
    subst next
    simp [drainReady, chan]
  by_cases mapped : client.mapping.address = 0#usize
  · simp [counter_ops.drain_client_ops, core.option.Option.as_mut, owned, chan, mapped] at run
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
    simp at returned
    subst next
    simp [drainReady, mapped]
  simp at mapped
  by_cases small : client.stream.buf_size < 32#u64
  · simp at small
    simp [counter_ops.drain_client_ops, core.option.Option.as_mut, owned, chan, mapped, small] at run
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
    simp at returned
    subst next
    simp [drainReady, small]
  by_cases dirty : client.stream.trigger_dirty = true ∨ client.stream.backlog_dirty = true
  · rw [drain_client_ops_dirty_busy inst os active client out _ owned chan (by simpa using mapped)
      small dirty] at run
    simp at run
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := run
    rw [owned] at returned
    simp at returned
    subst next
    simp [show ¬drainReady client by unfold drainReady; grind]
  simp at dirty small
  simp [counter_ops.drain_client_ops, core.option.Option.as_mut, owned, chan, mapped,
    Nat.not_lt.mpr small, dirty.1, dirty.2, counter_ops.client_profiler, rm_proto.Cursor.empty, lift] at run
  obtain ⟨⟨urc, queried, cur⟩, _, res⟩ := bind_success run
  clear run
  by_cases good : urc = 0#i32
  case neg =>
    have err := i32_val_ne_zero good
    simp [err] at res
    cases live : client.stream.streaming <;> simp [live] at res <;> split_ifs at res <;> simp at res <;>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := res <;> simp at returned <;>
      subst next <;> simp [err]
  subst urc
  simp at res
  obtain ⟨⟨os', cursor, gap⟩, _, h⟩ := bind_success res
  clear res
  by_cases running : client.stream.streaming = true <;>
    simp [running, slice_empty, cursor_matches_get_spec] at h <;> split_ifs at h
  all_goals
    first
    | obtain ⟨⟨⟨r, m, overflow⟩, _, c⟩, loss, eq⟩ := bind_success h
      simp at eq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := eq
      simp at returned
      subst next
      obtain ⟨owner, zero, bit, live, tail⟩ := drain_overflow_ops_status _ _ _ _ _ _ _ _ _ _ _ loss
      refine ⟨owner, ?_, ?_⟩
      · intro no
        exact (bit no).2.trans (ite_eq_right (bit no).1).symm
      · refine ⟨live, ?_⟩
        intro stopped keep
        rcases tail stopped with t | ⟨_,good,done,seen,finish⟩
        · exact t
        simp [zero, good, done, seen] at keep
        simp [keep.1] at finish
    | obtain ⟨⟨⟨r, m, overflow⟩, _, c, _⟩, pass, eq⟩ := bind_success h
      simp at eq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := eq
      simp at returned
      subst next
      obtain ⟨owner, _, bit, live, tail⟩ := drain_passes_ops_retry _ _ _ _ _ _ _ _ _ _ _ _ _ pass
      refine ⟨owner, bit, fun l => live (by first | rfl | exact l | contradiction),
        fun stopped keep => tail (by first | rfl | exact stopped | simp_all only [Bool.false_eq_true]) ?_⟩
      rcases keep with count | retry | ⟨empty,held⟩ | ⟨_,_,pending⟩
      · exact .inr (.inl count)
      · split at retry
        · exact .inr (.inr (.inl retry))
        · exact .inl (by assumption)
      · exact .inr (.inr (.inr ⟨empty,.inr held⟩))
      · simp_all
    | simp at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      simp at returned
      subst next
      simp [running]

private theorem activation_fields {O : Type} (inst : counter_ops.CounterOs O)
    (os last : O) (client c : counter_ops.ClientState) (v : pma.Variant) (ns : U64) (idx : U32)
    (bases : Array U32 387#usize) (n : Usize) (status : I32)
    (outcome : I32 × Usize × Bool × Bool × U64)
    (run : (if status = 0#i32 then do
      let (code, after, next) ← counter_ops.activate_periodic_stream_ops inst os client v ns idx bases n
      ok (after, next, code)
    else ok (os, client, status, n, false, false, 0#u64)) = ok (last, c, outcome)) :
    c.stream.gen_owned = client.stream.gen_owned ∧
    c.stream.lts_clk_khz = client.stream.lts_clk_khz ∧ c.stream.min_ts = client.stream.min_ts ∧
    (client.stream.backlog_dirty = true → c.stream.backlog_dirty = true) := by
  split at run
  · obtain ⟨⟨_, _, _⟩, act, ret⟩ := bind_success run
    simp at ret
    rw [← ret.2.1]
    exact activate_periodic_stream_ops_frame _ _ _ _ _ _ _ _ _ act
  · simp at run
    rw [← run.2.1]
    exact ⟨rfl, rfl, rfl, id⟩

private theorem retain_fields (s a b t : counter_ops.ClientState) (bases : Array U32 387#usize)
    (n : Usize) (trigger backlog : Bool)
    (retain : (if 0 < n.val then ok { s with armed_bases := bases, armed_count := n } else ok s) = ok a)
    (dirty : (if trigger then ok { a with stream := { a.stream with trigger_dirty := true } } else ok a) = ok b)
    (pending : (if backlog then ok { b with stream := { b.stream with backlog_dirty := true } } else ok b) = ok t) :
    t.stream.gen_owned = s.stream.gen_owned ∧ t.stream.lts_clk_khz = s.stream.lts_clk_khz ∧
    t.stream.min_ts = s.stream.min_ts ∧
    (s.stream.backlog_dirty = true → t.stream.backlog_dirty = true) := by
  have same : a.stream = s.stream := by split at retain <;> simp at retain <;> rw [← retain]
  cases trigger <;> cases backlog <;> simp at dirty pending <;>
    rw [← pending, ← dirty] <;> simp [same]

private theorem success_not_error {rc : I32} (err : rc.val ≠ 0) (success : rc = 0#i32) : False :=
  err (by rw [success]; rfl)

private def startClocks {O : Type} (previous : counter_ops.StreamAcc)
    (r : I32 × O × core.option.Option counter_ops.ActiveState) : Prop :=
  match r.2.2 with
  | .Some a => match a.owned with
    | .Some c => r.1.val ≠ 0 → (c.stream.lts_clk_khz, c.stream.min_ts) = (previous.lts_clk_khz, previous.min_ts)
    | .None => False
  | .None => False

/-- Include rejected controls, failed shutdown retries, either discard,
    failed setup or sample and uncertain activation, for either entry point. -/
theorem start_attempt_ops_failure_clocks {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (active result : counter_ops.ActiveState) (client next : counter_ops.ClientState)
    (ns : U64) (mask : U32) (checked : Bool) (rc : I32)
    (owned : active.owned = .Some client) (returned : result.owned = .Some next)
    (run : counter_ops.start_attempt_ops inst os (.Some active) ns mask checked =
      ok (rc, final, .Some result)) (err : rc ≠ 0#i32) :
    next.stream.lts_clk_khz = client.stream.lts_clk_khz ∧ next.stream.min_ts = client.stream.min_ts := by
  suffices all : onReturn (counter_ops.start_attempt_ops inst os (.Some active) ns mask checked)
      (startClocks client.stream) by
    simpa [startClocks, returned, i32_val_ne_zero err] using all _ run
  clear run returned err
  cases h : client.programmed <;>
    simp [counter_ops.start_attempt_ops, core.option.Option.as_mut, owned, h]
  all_goals simp [-Bool.forall_bool, onReturn_bind, onReturn_if, onReturn_ok, Prod.forall, startClocks]
  repeat' first | (intro) | apply And.intro
  all_goals
    have hd := (discard_stream_backlog_ops_preserves_gen_owned _ _ _ _ (by assumption)).2
    first
    | exact hd.1
    | exact hd.2
    | rename_i err
      exact (success_not_error err (by assumption)).elim
    | have ha := (activation_fields _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).2
      have hb := (retain_fields _ _ _ _ _ _ _ _ (by assumption) (by assumption) (by assumption)).2
      first | exact hb.1.trans (ha.1.trans hd.1) | exact hb.2.1.trans (ha.2.1.trans hd.2)

private def startBacklog {O : Type} (r : I32 × O × core.option.Option counter_ops.ActiveState) : Prop :=
  match r.2.2 with
  | .Some a => match a.owned with
    | .Some c => c.stream.backlog_dirty = false ↔ r.1.val = 0
    | .None => False
  | .None => False

/-- A dirty channel is released exactly on successful Start, even when
    either cursor reconciliation succeeds before a later error. -/
theorem start_attempt_ops_dirty_until_success {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (active result : counter_ops.ActiveState) (client next : counter_ops.ClientState)
    (ns : U64) (mask : U32) (checked : Bool) (rc : I32)
    (owned : active.owned = .Some client) (returned : result.owned = .Some next)
    (dirty : client.stream.backlog_dirty = true)
    (run : counter_ops.start_attempt_ops inst os (.Some active) ns mask checked =
      ok (rc, final, .Some result)) :
    next.stream.backlog_dirty = false ↔ rc = 0#i32 := by
  suffices all : onReturn (counter_ops.start_attempt_ops inst os (.Some active) ns mask checked)
      startBacklog by
    have zero : rc.val = 0 ↔ rc = 0#i32 := by scalar_tac
    simpa [startBacklog, returned, zero] using all _ run
  clear run returned
  cases h : client.programmed <;>
    simp [counter_ops.start_attempt_ops, core.option.Option.as_mut, owned, h]
  all_goals simp [-Bool.forall_bool, onReturn_bind, onReturn_if, onReturn_ok, Prod.forall, startBacklog, dirty]
  repeat' first | (intro) | apply And.intro
  all_goals
    have hd := discard_stream_backlog_ops_monotone _ _ _ _ (by assumption)
    have marked := hd (by first | rfl | exact dirty)
    dsimp only at marked
    first
    | exact congrArg IScalar.val (by assumption)
    | rw [marked]; simp; assumption
    | have ha := (activation_fields _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).2.2.2
      have hb := (retain_fields _ _ _ _ _ _ _ _ (by assumption) (by assumption) (by assumption)).2.2.2
      rw [hb (ha marked)]
      simp
      assumption

private def startOwner {O : Type} (owner : Bool)
    (r : I32 × O × core.option.Option counter_ops.ActiveState) : Prop :=
  match r.2.2 with
  | .Some a => match a.owned with
    | .Some c => c.stream.gen_owned = (decide (r.1 = 0#i32) || owner)
    | .None => False
  | .None => False

private theorem error_flag (rc : I32) (h : rc.val ≠ 0) : decide (rc = 0#i32) = false := by
  exact decide_eq_false fun eq => h (by rw [eq]; rfl)

private theorem start_claimed {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (ns : U64) (mask : U32) (owned : active.owned = .Some client)
    (g : client.stream.gen_owned = true) :
    onReturn (counter_ops.start_attempt_ops inst os (.Some active) ns mask true)
      (startOwner client.stream.gen_owned) := by
  cases h : client.programmed <;>
    simp [counter_ops.start_attempt_ops, core.option.Option.as_mut, owned, h, g]
  all_goals simp [-Bool.forall_bool,
      onReturn_bind, onReturn_if, onReturn_ok, Prod.forall, startOwner, g]
  repeat' first | (intro) | apply And.intro
  all_goals
    have hd := (discard_stream_backlog_ops_preserves_gen_owned _ _ _ _ (by assumption)).1
    try
      have ha := (activation_fields _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).1
      have hb := (retain_fields _ _ _ _ _ _ _ _ (by assumption) (by assumption) (by assumption)).1
      rw [hb, ha]
    first | exact hd | exact hd.trans g

private theorem start_unclaimed {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (ns : U64) (mask : U32) (owned : active.owned = .Some client)
    (g : client.stream.gen_owned = false) :
    onReturn (counter_ops.start_attempt_ops inst os (.Some active) ns mask true)
      (startOwner client.stream.gen_owned) := by
  cases h : client.programmed <;>
    simp [counter_ops.start_attempt_ops, core.option.Option.as_mut, owned, h, g]
  all_goals simp [-Bool.forall_bool,
      onReturn_bind, onReturn_if, onReturn_ok, Prod.forall, startOwner, g]
  repeat' first | (intro) | apply And.intro | assumption
  all_goals
    rw [error_flag _ (by assumption)]
    have hd := (discard_stream_backlog_ops_preserves_gen_owned _ _ _ _ (by assumption)).1
    try
      have ha := (activation_fields _ _ _ _ _ _ _ _ _ _ _ _ (by assumption)).1
      have hb := (retain_fields _ _ _ _ _ _ _ _ (by assumption) (by assumption) (by assumption)).1
      rw [hb, ha]
    first | exact hd | exact hd.trans g

/-- A checked Start claims the collector on success and preserves its prior
    ownership on every failure, including failed rollback and stale backlog. -/
theorem start_attempt_ops_monotone {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (active result : counter_ops.ActiveState) (client next : counter_ops.ClientState)
    (ns : U64) (mask : U32) (rc : I32)
    (owned : active.owned = .Some client) (returned : result.owned = .Some next)
    (run : counter_ops.start_attempt_ops inst os (.Some active) ns mask true =
      ok (rc, final, .Some result)) :
    next.stream.gen_owned = (decide (rc = 0#i32) || client.stream.gen_owned) := by
  have claim : startOwner client.stream.gen_owned (rc, final, .Some result) := by
    by_cases g : client.stream.gen_owned = false
    · exact start_unclaimed inst os active client ns mask owned g _ run
    · exact start_claimed inst os active client ns mask owned (by simp_all) _ run
  simpa [startOwner, returned] using claim

theorem stream_drain_slot_ops_monotone {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (active result : counter_ops.ActiveState) (client next : counter_ops.ClientState)
    (out buf : Slice counter_ops.FullSnapshot) (status : I32 × Usize × Bool)
    (owned : active.owned = .Some client) (returned : result.owned = .Some next)
    (run : counter_ops.stream_drain_slot_ops inst os (.Some active) out true =
      ok (status, final, .Some result, buf)) :
    next.stream.gen_owned = client.stream.gen_owned := by
  simp [counter_ops.stream_drain_slot_ops, core.option.Option.as_mut, core.option.Option.as_ref,
    owned] at run
  by_cases h : client.closing = true
  · simp [h] at run
    obtain ⟨_,_,rfl,_⟩ := run
    rw [owned] at returned
    cases returned
    rfl
  simp only [h] at run
  obtain ⟨⟨⟨rc, n, ov⟩, _, _, _⟩, drain, eq⟩ := bind_success run
  simp at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  exact (drain_client_ops_retry inst os _ active _ client next out _ rc n
    owned returned ov drain).1

theorem stream_stop_slot_ops_monotone {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (active result : counter_ops.ActiveState) (client next : counter_ops.ClientState)
    (rc : I32) (owned : active.owned = .Some client) (returned : result.owned = .Some next)
    (run : counter_ops.stream_stop_slot_ops inst os (.Some active) true =
      ok (rc, final, .Some result)) :
    next.stream.gen_owned = client.stream.gen_owned := by
  have frame : onReturn (counter_ops.client_stop_periodic_ops inst os client)
      (fun r => r.2.2.stream.gen_owned = client.stream.gen_owned) := by
    cases h : client.programmed <;>
      simp [counter_ops.client_stop_periodic_ops, h, onReturn_bind, onReturn_if, onReturn_ok,
        Prod.forall]
  simp [counter_ops.stream_stop_slot_ops, core.option.Option.as_mut, owned] at run
  obtain ⟨⟨code, mid, stopped⟩, stop, eq⟩ := bind_success run
  have kept : stopped.stream.gen_owned = client.stream.gen_owned := frame _ stop
  simp at eq
  split at eq
  · obtain ⟨⟨_, _, clean⟩, clear, done⟩ := bind_success eq
    simp at done
    obtain ⟨rfl, rfl, rfl⟩ := done
    simp at returned
    subst next
    have same : onReturn (counter_ops.cleanup_idle_muxes inst mid stopped)
        (fun r => r.2.2.stream.gen_owned = stopped.stream.gen_owned) := by
      cases h : stopped.programmed <;>
        simp [counter_ops.cleanup_idle_muxes, h, onReturn_bind, onReturn_if, onReturn_ok, Prod.forall]
    exact (same _ clear).trans kept

  · simp at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    simp at returned
    subst next
    exact kept

/-- External stop, drain and replacement start all return the live slot
    untouched, so the three calls can be chained in any order. -/
theorem checked_start_excludes_unchecked_controls {O : Type} (inst : counter_ops.CounterOs O)
    (os live : O) (active result : counter_ops.ActiveState) (client running : counter_ops.ClientState)
    (ns other : U64) (mask : U32) (out : Slice counter_ops.FullSnapshot)
    (owned : active.owned = .Some client) (returned : result.owned = .Some running)
    (start : counter_ops.start_attempt_ops inst os (.Some active) ns mask true =
      ok (0#i32, live, .Some result)) :
    counter_ops.stream_stop_slot_ops inst live (.Some result) false =
      ok ((-16)#i32, live, .Some result) ∧
    counter_ops.stream_drain_slot_ops inst live (.Some result) out false =
      ok (((-16)#i32, 0#usize, false), live, .Some result, out) ∧
    counter_ops.start_attempt_ops inst live (.Some result) other 0#u32 false =
      ok ((-16)#i32, live, .Some result) := by
  have held : running.stream.gen_owned = true :=
    start_attempt_ops_monotone inst os live active result client running ns mask _ owned returned start
  exact ⟨stream_stop_slot_ops_unchecked_busy inst live result running returned held,
    stream_drain_slot_ops_unchecked_busy inst live result running out returned held,
    start_attempt_ops_unchecked_busy inst live result running other _ returned held⟩

/-- An empty confirmation followed by a late one-snapshot read cannot
    expose the remaining packets to any unchecked reader, at any capacity. -/
theorem checked_empty_then_late_packet_excludes_unchecked {O : Type}
    (inst : counter_ops.CounterOs O) (os live stopped empty final : O)
    (a b c d e : counter_ops.ActiveState) (initial running idle confirmed late : counter_ops.ClientState)
    (ns : U64) (mask : U32) (out buf one data : Slice counter_ops.FullSnapshot)
    (ha : a.owned = .Some initial) (hb : b.owned = .Some running) (hc : c.owned = .Some idle)
    (hd : d.owned = .Some confirmed) (he : e.owned = .Some late)
    (start : counter_ops.start_attempt_ops inst os (.Some a) ns mask true =
      ok (0#i32, live, .Some b))
    (stop : counter_ops.stream_stop_slot_ops inst live (.Some b) true =
      ok (0#i32, stopped, .Some c))
    (confirm : counter_ops.stream_drain_slot_ops inst stopped (.Some c) out true =
      ok ((0#i32, 0#usize, false), empty, .Some d, buf))
    (packet : counter_ops.stream_drain_slot_ops inst empty (.Some d) one true =
      ok ((0#i32, 1#usize, false), final, .Some e, data)) :
    late.stream.gen_owned = true ∧ ∀ probe,
      counter_ops.stream_drain_slot_ops inst final (.Some e) probe false =
        ok (((-16)#i32, 0#usize, false), final, .Some e, probe) := by
  have claimed := start_attempt_ops_monotone inst os live a b initial running ns mask _ ha hb start
  have disarmed := stream_stop_slot_ops_monotone inst live stopped b c running idle _ hb hc stop
  have cleared := stream_drain_slot_ops_monotone inst stopped empty c d idle confirmed out buf _ hc hd confirm
  have rearmed := stream_drain_slot_ops_monotone inst empty final d e confirmed late one data _ hd he packet
  have held : late.stream.gen_owned = true := by rw [rearmed, cleared, disarmed, claimed]; rfl
  exact ⟨held, fun probe => stream_drain_slot_ops_unchecked_busy inst final e late probe he held⟩

theorem drain_client_ops_zero_capacity {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (active result : counter_ops.ActiveState) (client next : counter_ops.ClientState)
    (out buf : Slice counter_ops.FullSnapshot) (rc : I32) (n : Usize) (ov : Bool)
    (owned : active.owned = .Some client) (returned : result.owned = .Some next)
    (empty : out.val.length = 0)
    (held : client.stream.tail_pending = true)
    (run : counter_ops.drain_client_ops inst os active out = ok ((rc, n, ov), final, result, buf)) :
    next.stream.tail_pending = true := by
  obtain ⟨_,_,live,stopped⟩ := drain_client_ops_retry inst os final active result client next out buf rc n
    owned returned ov run
  cases h : client.stream.streaming
  · exact stopped h (.inr (.inr (.inl ⟨empty, held⟩)))
  · exact (live h).trans held

/-- A valid restart after a nonempty read, pending snapshot, hardware error
    or previously pending first gap preserves the entire slot, including any pending snapshot. -/
theorem drain_client_ops_nonempty_blocks_start {O : Type} (inst : counter_ops.CounterOs O)
    (os final : O) (active result : counter_ops.ActiveState) (client next : counter_ops.ClientState)
    (out buf : Slice counter_ops.FullSnapshot) (rc : I32) (n : Usize) (ov checked : Bool)
    (owned : active.owned = .Some client) (returned : result.owned = .Some next)
    (stopped : client.stream.streaming = false)
    (run : counter_ops.drain_client_ops inst os active out = ok ((rc, n, ov), final, result, buf))
    (unconfirmed : n > 0#usize ∨ (if rc = 0#i32 then next.stream.has_pending = true else drainReady client) ∨
      (ov = true ∧ client.stream.overflow_seen = false ∧ client.stream.overflow_pending = true))
    (v : pma.Variant) (ns ticks : U64) (required : U32)
    (programmed : next.programmed = .Some v)
    (period : pma.pm_periodic_ticks v ns = ok (.Some ticks))
    (valid : required &&& ~~~(PmaProof.supported v) = 0#u32) :
    next.stream.tail_pending = true ∧
    counter_ops.start_attempt_ops inst final (.Some result) ns required checked =
      ok ((-16)#i32, final, .Some result) := by
  have tail := (drain_client_ops_retry inst os final active result client next out buf rc n
    owned returned ov run).2.2.2 stopped
  have blocked : next.stream.tail_pending = true := by
    rcases unconfirmed with count | retry | gap
    · exact tail (.inl (by scalar_tac))
    · exact tail (.inr (.inl retry))
    · exact tail (.inr (.inr (.inr gap)))
  exact ⟨blocked, start_attempt_ops_active_busy checked inst final result next v ns ticks required
    returned programmed (.inr blocked) period valid⟩

/-- An exhausted output buffer, a partial decode or a live stream ends the pass
    before the confirming read. A rejected pass returns only the committed prefix. -/
theorem drain_passes_ops_early_return {O : Type} (inst : counter_ops.CounterOs O)
    (os acked : O) (client next : counter_ops.ClientState) (channel peak : U32)
    (avail consumed : U64) (out buf : Slice counter_ops.FullSnapshot) (n m passes len : Usize)
    (rc : I32) (positive : avail > 0#u64)
    (decode : counter_ops.drain_decode_ack_ops inst os client channel peak avail out n =
      ok ((rc, consumed), acked, next, buf, m))
    (clean : next.stream.overflow_pending = false)
    (stop : rc ≠ 0#i32 ∨ client.stream.streaming = true ∨ m ≥ len ∨ consumed < avail) :
    counter_ops.drain_batches_ops_loop inst os client channel peak avail out client.stream.streaming len n passes =
      ok ((if m > 0#usize then 0#i32 else rc), m, acked, rearm next client.stream.streaming, buf) := by
  unfold counter_ops.drain_batches_ops_loop
  rw [loop.eq_def]
  simp at positive
  by_cases accepted : rc = 0#i32
  · subst rc
    cases live : client.stream.streaming <;>
      simp [counter_ops.drain_batches_ops_loop.body, positive, decode, clean, rearm, live] at stop ⊢
    rcases stop with enough | short
    · simp [enough]
    · simp [short]
  · cases live : client.stream.streaming <;>
      simp [counter_ops.drain_batches_ops_loop.body, positive, decode, i32_val_ne_zero accepted, rearm] <;>
      split <;> simp

/-- A consume reply reporting loss terminates this pass even with room for
    more output. Retain the committed prefix and the stopped tail. -/
theorem drain_batches_ops_ack_overflow {O : Type} (inst : counter_ops.CounterOs O)
    (os acked : O) (client next : counter_ops.ClientState) (channel peak : U32)
    (avail consumed : U64) (out buf : Slice counter_ops.FullSnapshot) (n m passes len : Usize)
    (live : Bool) (rc : I32) (positive : avail > 0#u64)
    (decode : counter_ops.drain_decode_ack_ops inst os client channel peak avail out n =
      ok ((rc, consumed), acked, next, buf, m))
    (pending : next.stream.overflow_pending = true) :
    counter_ops.drain_batches_ops_loop inst os client channel peak avail out live len n passes =
      ok ((if m > 0#usize then 0#i32 else if rc = 0#i32 then (-11)#i32 else rc),
        m, acked, rearm next live, buf) := by
  unfold counter_ops.drain_batches_ops_loop
  rw [loop.eq_def]
  simp at positive
  cases live <;> by_cases accepted : rc = 0#i32
  all_goals
    first
    | subst rc
      simp [counter_ops.drain_batches_ops_loop.body, positive, decode, pending, rearm]
      split <;> simp <;> rw [← pending]
    | simp [counter_ops.drain_batches_ops_loop.body, positive, decode, accepted,
        i32_val_ne_zero accepted, rearm]
      split <;> simp

/-- The last snapshot is written at the end of the committed prefix.
    Even a short result keeps the tail open for public confirmation. -/
theorem flush_stopped_tail_ops_pending (client : counter_ops.ClientState) (peak : U32)
    (out : Slice counter_ops.FullSnapshot) (emitted : Usize)
    (complete : pma.complete_tick client.stream.tick = ok true)
    (pending : client.stream.has_pending = true) (hbound : emitted.val < out.val.length) :
    counter_ops.flush_stopped_tail_ops client peak out emitted ⦃ r =>
      let (next, buf, count) := r
      count = UScalar.saturating_add emitted 1#usize ∧
      buf.val = out.val.set emitted.val {
        time := client.stream.cur_ts, words := client.stream.cur_words,
        peak_warps := peak, reserved := client.stream.cur_sm0_parts } ∧
      next.stream.has_pending = false ∧
      next.stream.tail_pending = true ⦄ := by
  have hgm : CoreModels.core.slice.Slice.get_mut
      (CoreModels.core.Usize.Insts.CoreSliceIndexSliceIndexSliceT counter_ops.FullSnapshot) out emitted
      ⦃ p => ∃ cur, p.1 = .Some cur ∧ ∀ v, (p.2 (.Some v)).val = out.val.set emitted.val v ⦄ := by
    unfold CoreModels.core.slice.Slice.get_mut
      CoreModels.core.Usize.Insts.CoreSliceIndexSliceIndexSliceT
      CoreModels.core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut
      rust_primitives.slice.slice_length rust_primitives.slice.slice_index_mut
    step*
    simp_all [global_simps]
  obtain ⟨⟨slot, back⟩, access, cur, someSlot, write⟩ := spec_imp_exists hgm
  dsimp only at someSlot write
  subst slot
  simp [counter_ops.flush_stopped_tail_ops, slice_empty, pending, complete, access, CoreModels.core.num.Usize.saturating_add,
    rust_primitives.arithmetic.saturating_add_usize, increment_usize, write, show out.val ≠ [] from List.ne_nil_of_length_pos (by omega)]
  split <;> simp_all
  scalar_tac

/-- The loop can reach the tail flush only with zero bytes. -/
theorem drain_passes_ops_empty {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (client : counter_ops.ClientState) (channel peak : U32)
    (out : Slice counter_ops.FullSnapshot) (cap n passes : Usize)
    (stopped : client.stream.streaming = false)
    (next : counter_ops.ClientState) (buf : Slice counter_ops.FullSnapshot) (m : Usize)
    (flush : counter_ops.flush_stopped_tail_ops client peak out n = ok (next, buf, m)) :
    counter_ops.drain_batches_ops_loop inst os client channel peak 0#u64 out client.stream.streaming cap n passes =
      ok (0#i32, m, os, next, buf) := by
  unfold counter_ops.drain_batches_ops_loop
  rw [loop.eq_def]
  simp [counter_ops.drain_batches_ops_loop.body, stopped, flush]

/-- One arbitrary stopped pass, including the fresh post-ack RM query. Failure
    returns the committed prefix and the unflushed accumulator. Success recurs
    with exactly the new byte count, including zero on a clean, empty read. -/
theorem drain_passes_ops_post_ack {O : Type} (inst : counter_ops.CounterOs O)
    (os acked final : O) (client next : counter_ops.ClientState) (channel peak : U32)
    (avail : U64) (out buf : Slice counter_ops.FullSnapshot) (n m passes len : Usize)
    (prof : profiler_ops.RmIds) (empty check : rm_proto.Cursor) (rc : I32)
    (positive : avail > 0#u64)
    (decode : counter_ops.drain_decode_ack_ops inst os client channel peak avail out n =
      ok ((0#i32, avail), acked, next, buf, m))
    (clean : next.stream.overflow_pending = false)
    (room : m < len)
    (profiler : counter_ops.client_profiler next.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update acked prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (rc, final, check)) :
    counter_ops.drain_batches_ops_loop.body inst channel peak false len os client avail out n passes =
      let count := UScalar.saturating_add passes 1#usize
      let retry := if m > 0#usize then 0#i32 else (-11)#i32
      if rc ≠ 0#i32 then ok (.done ((if m > 0#usize then 0#i32 else rc), m, final, rearm (latchOverflow next check) false, buf))
      else if check.overflow ≠ 0#u8 then
        ok (.done (retry, m, final, { next with stream := { next.stream with overflow_pending := true, tail_pending := true } }, buf))
      else if cursorConsistent next.stream.get check.available check.put next.stream.buf_size = false ∨
          check.available ≠ 0#u64 ∧ (check.available &&& 31#u64 ≠ 0#u64 ∨ count ≥ 16#usize) then
        ok (.done (retry, m, final, rearm next false, buf))
      else ok (.cont (final, next, check.available, buf, m, count)) := by
  simp at positive room
  simp [counter_ops.drain_batches_ops_loop.body, positive, decode, clean, rearm, latchOverflow, Nat.not_le.mpr room,
    CoreModels.core.num.Usize.saturating_add, rust_primitives.arithmetic.saturating_add_usize,
    counter_ops.confirm_stopped_ops, init, profiler, query, lift, cursor_matches_get_spec, counter_ops.MAX_STOPPED_DRAIN_PASSES]
  split_ifs <;> simp_all <;> omega

/-- Start from the actual post-discard state. A flag-cleared skew returns
    the entire client unchanged. The next public read runs the ordinary
    packet decoder on the corrected span, with its original aligned get. -/
theorem drain_client_ops_skew_then_packets {O : Type} (inst : counter_ops.CounterOs O)
    (os queried corrected : O) (active : counter_ops.ActiveState) (client : counter_ops.ClientState)
    (out : Slice counter_ops.FullSnapshot) (channel : U32) (prof : profiler_ops.RmIds)
    (empty bad good : rm_proto.Cursor) (prior : counter_ops.StreamAcc) (pos : U64)
    (owned : active.owned = .Some client) (chan : client.channel = .Some channel)
    (discard : client.stream = afterGap true prior true pos (Array.repeat 20#usize 0#u32))
    (stopped : prior.streaming = false) (first : prior.overflow_seen = false)
    (safe : client.stream.trigger_dirty = false) (fresh : client.stream.backlog_dirty = false)
    (mapped : client.mapping.address ≠ 0#usize) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, bad))
    (retry : inst.pm_update queried prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, corrected, good))
    (clear : bad.overflow = 0#u8) (partialOnly : bad.available &&& (~~~ 31#u64) = 0#u64)
    (suffix : bad.available &&& 31#u64 ≠ 0#u64) (skew : syncedPut bad &&& 31#u64 ≠ 0#u64)
    (consistent : counter_ops.cursor_matches_get client.stream.get good.available good.put client.stream.buf_size = ok true)
    (clean : good.overflow = 0#u8) (aligned : good.available &&& 31#u64 = 0#u64)
    (bytes : U64) (complete : good.available &&& (~~~ 31#u64) = bytes)
    (positive : bytes > 0#u64)
    (acked final : O) (staged : counter_ops.ClientState) (check : rm_proto.Cursor)
    (data : Slice counter_ops.FullSnapshot) (count len : Usize)
    (decode : counter_ops.drain_decode_ack_ops inst corrected
      { client with stream := { client.stream with overflow_remnant := false } }
      channel active.peak bytes out 0#usize = ok ((0#i32, bytes), acked, staged, data, count))
    (capacity : core.slice.Slice.len out = ok len) (room : count < len)
    (tickReady : pma.complete_tick staged.stream.tick = ok true)
    (last : staged.stream.has_pending = true) (noAckGap : staged.stream.overflow_pending = false)
    (confirm : inst.pm_update acked prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, final, check))
    (coherent : cursorConsistent staged.stream.get check.available check.put staged.stream.buf_size = true)
    (root : staged.root = client.root) (emptyCheck : check.available = 0#u64)
    (noGap : check.overflow = 0#u8) :
    ∃ (flushed : counter_ops.ClientState) (buf : Slice counter_ops.FullSnapshot),
    flushed.stream.tail_pending = true ∧
    buf.val = data.val.set count.val {
      time := staged.stream.cur_ts, words := staged.stream.cur_words,
      peak_warps := active.peak, reserved := staged.stream.cur_sm0_parts } ∧
    (do
      let (status, os', state, data) ← counter_ops.drain_client_ops inst os active out
      let next ← counter_ops.drain_client_ops inst os' state data
      ok (status, state, next)) =
      ok (((-71)#i32, 0#usize, false), active, (0#i32, UScalar.saturating_add count 1#usize, false), final,
        { active with owned := .Some { flushed with stream := { flushed.stream with overflow_seen := false } } }, buf) := by
  have idle : client.stream.streaming = false := by rw [discard]; exact stopped
  have mark : client.stream.overflow_remnant = true := by simp [discard, afterGap, first]
  have pending : client.stream.overflow_pending = false := by simp [discard, afterGap]
  have fail := drain_overflow_ops_skew (decide (out.val.length ≠ 0)) inst queried client channel bad skew
  have held : client.stream.tail_pending = true := by simp [discard, afterGap, stopped, first]
  rw [ite_eq_left clear, idle] at fail
  have sameTail : rearm client false = client := by unfold rearm; simp only [Bool.false_eq_true, ite_false]; rw [← held]
  rw [sameTail] at fail
  simp at fail
  have same : counter_ops.drain_client_ops inst os active out =
      ok (((-71)#i32, 0#usize, false), queried, active, out) := by
    simp at size partialOnly suffix
    simp [counter_ops.drain_client_ops, safe, fresh, owned, core.option.Option.as_mut, chan, mapped,
      Nat.not_lt.mpr size, profiler, init, query, lift, idle, mark, partialOnly, suffix, clear, pending, slice_empty, fail]
    rw [← owned]
  have resume := drain_client_ops_stopped_passes inst queried corrected active client out
    channel prof empty good owned chan safe fresh mapped size profiler init retry consistent pending clean idle aligned
  rw [complete] at resume
  have bound : count.val < data.val.length := by
    rw [(decode_preserves_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ decode).2.1]
    simp [core.slice.Slice.len, rust_primitives.slice.slice_length] at capacity
    subst len
    simpa using room
  obtain ⟨⟨flushed, buf, emitted⟩, flush, written, snapshot, _, held⟩ := spec_imp_exists
    (flush_stopped_tail_ops_pending staged active.peak data count tickReady last bound)
  subst emitted
  refine ⟨flushed, buf, held, snapshot, ?_⟩
  have pass := drain_passes_ops_post_ack inst corrected acked final _ staged channel active.peak
    bytes out data 0#usize count 0#usize len prof empty check 0#i32 positive decode noAckGap room (by rw [root]; exact profiler) init confirm
  simp [emptyCheck, noGap, idle] at coherent pass
  simp [coherent] at pass
  simp [same, resume, slice_empty, counter_ops.drain_passes_ops, counter_ops.drain_batches_ops,
    counter_ops.drain_batches_ops_loop, capacity, idle]
  rw [loop.eq_def]
  simp [pass]
  rw [loop.eq_def]
  have positiveCount : UScalar.saturating_add count 1#usize ≠ 0#usize := by
    have h := increment_usize count
    have : 0 < Usize.max := by scalar_tac
    scalar_tac
  simp [counter_ops.drain_batches_ops_loop.body, flush, counter_ops.finish_drain_ops, positiveCount]

theorem lts_clock_khz_spec (cycles : U32) (prev now : U64) :
    counter_ops.lts_clock_khz cycles prev now ⦃ r =>
      let dt := now.val - prev.val
      let k := (cycles.val * 1000000 + dt - 1) / dt
      r.val = if prev.val = 0 ∨ now.val ≤ prev.val ∨ k ≥ 2^32 then 0 else k ⦄ := by
  unfold counter_ops.lts_clock_khz
  step*
  all_goals simp_all [global_simps, show U32.rMax = 4294967295 by rfl]
  all_goals (try split_ifs) <;> omega

open SamplingProof in
theorem lts_clock_khz_wrap_guard_sound (v : pma.Variant) (lts_count cycles khz : U32)
    (prev now dt peak : U64) (hp : 0 < prev.val) (hn : prev.val < now.val)
    (hd : dt.val = now.val - prev.val)
    (clock : counter_ops.lts_clock_khz cycles prev now = ok khz) (hk : 0 < khz.val)
    (rate : pma.peak_lts_sectors_per_sec v lts_count khz = ok peak)
    (fits : pma.lts_window_representable peak dt = ok true) :
    4 * lts_count.val * ltsSectors v * cycles.val ≤ U32.max := by
  have hcval := lts_clock_khz_spec cycles prev now
  have hrval := peak_lts_exact v lts_count khz
  have hfval := lts_window_representable_exact peak dt
  rw [clock, spec_ok] at hcval
  rw [rate, spec_ok] at hrval
  rw [fits, spec_ok] at hfval
  obtain ⟨nonzero, bound⟩ := hfval.mp rfl
  unfold rate64 at hrval
  split at hrval <;> [skip; contradiction]
  dsimp only at hcval
  rw [← hd] at hcval
  split at hcval <;> [omega; skip]
  have ceil : cycles.val * 1000000 ≤ khz.val * dt.val := by
    rw [Nat.mul_comm khz.val dt.val, hcval]
    have rem := Nat.mod_lt (cycles.val * 1000000 + dt.val - 1) (show dt.val > 0 by omega)
    have div := Nat.div_add_mod (cycles.val * 1000000 + dt.val - 1) dt.val
    omega
  have exposure : 4 * lts_count.val * ltsSectors v * cycles.val * 1000000000 ≤
      peak.val * 4 * dt.val := by
    rw [hrval, show 1000000000 = 1000000 * 1000 by rfl]
    calc
      _ = 4 * lts_count.val * ltsSectors v * (cycles.val * 1000000) * 1000 := by ac_rfl
      _ ≤ 4 * lts_count.val * ltsSectors v * (khz.val * dt.val) * 1000 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ceil)
      _ = _ := by ac_rfl
  rw [U32.max_eq]
  omega

/-- A stale trigger or an orphan counter consumes just its packet. The
    entire accumulator, output buffer and emitted count remain unchanged. -/
theorem drain_span_ops_drop_packet {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (base : Usize) (peak : U32) (start len off addr remaining : U64)
    (acc : counter_ops.StreamAcc) (out : Slice counter_ops.FullSnapshot) (emitted : Usize)
    (words : Array U32 8#usize) (rec : pma.PmaRecord)
    (room : CoreModels.core.num.U64.saturating_sub len off = ok remaining) (enough : remaining ≥ 32#u64)
    (address : CoreModels.core.num.U64.wrapping_add start off = ok addr)
    (read : inst.read_pma_packet os base addr = ok words)
    (decode : pma.decode_pma_packet words = ok rec)
    (drop : (rec.kind = 1#u8 ∧ rec.timestamp_ns < acc.min_ts) ∨
      (rec.kind = 2#u8 ∧ acc.has_pending = false ∧ acc.cur_ts = 0#u64)) :
    counter_ops.drain_span_ops_loop.body inst os base peak start len acc out emitted off false =
      ok (.cont (acc, out, emitted, UScalar.saturating_add off 32#u64, false)) := by
  simp at enough
  rcases drop with ⟨kind, stale⟩ | ⟨kind, orphan, zero⟩
  · simp at stale
    simp [counter_ops.drain_span_ops_loop.body, room, enough, address, read, decode, kind, stale,
      CoreModels.core.num.U64.saturating_add, rust_primitives.arithmetic.saturating_add_u64]
  · simp [counter_ops.drain_span_ops_loop.body, room, enough, address, read, decode, kind, orphan, zero,
      CoreModels.core.num.U64.saturating_add, rust_primitives.arithmetic.saturating_add_u64]
    rw [← orphan, ← zero]

/-- Even if more packets are readable, consume only the counter whose
    trigger was already published. The next loop test exits on full. -/
theorem drain_span_ops_delayed_counter {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (base : Usize) (peak : U32) (start len : U64) (acc : counter_ops.StreamAcc)
    (out : Slice counter_ops.FullSnapshot) (n : Usize)
    (words : Array U32 8#usize) (rec : pma.PmaRecord)
    (enough : len ≥ 32#u64)
    (read : inst.read_pma_packet os base start = ok words)
    (decode : pma.decode_pma_packet words = ok rec) (kind : rec.kind = 2#u8)
    (flushed : acc.has_pending = false) (stamp : acc.cur_ts ≠ 0#u64) :
    counter_ops.drain_span_ops inst os base (start, len) peak acc out n =
      ok (32#u64, { acc with overflow_pending := true }, out, n) := by
  have sub : CoreModels.core.num.U64.saturating_sub len 0#u64 = ok len := by
    simp [CoreModels.core.num.U64.saturating_sub, rust_primitives.arithmetic.saturating_sub_u64,
      UScalar.saturating_sub]
  have addr : CoreModels.core.num.U64.wrapping_add start 0#u64 = ok start := by
    simp [CoreModels.core.num.U64.wrapping_add, rust_primitives.arithmetic.wrapping_add_u64,
      U64.wrapping_add, UScalar.wrapping_add]
  have step : counter_ops.drain_span_ops_loop.body inst os base peak start len acc out n 0#u64 false =
      ok (.cont ({ acc with overflow_pending := true }, out, n, 32#u64, true)) := by
    simp at enough
    simp [counter_ops.drain_span_ops_loop.body, sub, enough, addr, read, decode, kind, flushed,
      stamp, CoreModels.core.num.U64.saturating_add, rust_primitives.arithmetic.saturating_add_u64]
    simp [UScalar.saturating_add, U64.max_eq]
    rfl
  change counter_ops.drain_span_ops_loop inst os base peak acc out n start len 0#u64 false = _
  unfold counter_ops.drain_span_ops_loop
  rw [loop.eq_def]
  simp only [step, bind_ok]
  rw [loop.eq_def]
  simp [counter_ops.drain_span_ops_loop.body]

def afterDelayedCounter (client : counter_ops.ClientState) :=
  { client with stream := { client.stream with
      get := ⟨(client.stream.get.bv + 32#64) % client.stream.buf_size.bv⟩,
      overflow_remnant := false, overflow_pending := true, tail_pending := true } }

/-- A stopped batch commits exactly one packet and returns the prior prefix.
    No assumption on the contents or length of the wrapped span is needed. -/
theorem drain_batches_ops_delayed_counter {O : Type} (inst : counter_ops.CounterOs O)
    (os fenced acked : O) (client : counter_ops.ClientState) (channel peak : U32)
    (prof : profiler_ops.RmIds) (empty reply : rm_proto.Cursor) (avail first second next : U64)
    (out : Slice counter_ops.FullSnapshot) (n passes cap : Usize)
    (words : Array U32 8#usize) (rec : pma.PmaRecord)
    (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (positive : avail > 0#u64)
    (spans : pma.span client.stream.get avail client.stream.buf_size false =
      ok (.Some (first, second, next)))
    (enough : first ≥ 32#u64)
    (fence : inst.acquire_fence os = ok fenced)
    (read : inst.read_pma_packet fenced client.mapping.address client.stream.get = ok words)
    (decode : pma.decode_pma_packet words = ok rec) (kind : rec.kind = 2#u8)
    (flushed : client.stream.has_pending = false) (stamp : client.stream.cur_ts ≠ 0#u64)
    (ack : inst.pm_update fenced prof { empty with consumed := 32#u64, channel } =
      ok (0#i32, acked, reply)) :
    counter_ops.drain_batches_ops_loop inst os client channel peak avail out false cap n passes =
      ok ((if n > 0#usize then 0#i32 else (-11)#i32), n, acked, afterDelayedCounter client, out) := by
  let staged := { client.stream with overflow_remnant := false, overflow_pending := true }
  have packet := drain_span_ops_delayed_counter inst fenced client.mapping.address peak
    client.stream.get first { client.stream with overflow_remnant := false } out n words rec
    enough read decode kind flushed stamp
  have commit := drain_decode_ack_ops_commit inst os fenced acked client channel peak prof empty reply
    avail first second next 32#u64 32#u64 out out out n n n staged staged 0#i32
    size profiler init spans fence packet (by simp [staged])
    (by decide) ack
  simp only [ne_eq, not_true_eq_false, ite_false] at commit
  rw [drain_batches_ops_ack_overflow inst os acked client _ channel peak avail 32#u64 out out
    n n passes cap false 0#i32 positive commit (by unfold latchOverflow; split <;> rfl)]
  simp [rearm, latchOverflow, staged, afterDelayedCounter]

/-- From a delayed counter through two public reads. The first read preserves
    the empty-overflow retry bit and does not query for confirmation. With a
    synchronized cursor and successful discard, the next read reports loss
    and breaks the timestamp pair, even without a hardware overflow flag. -/
theorem drain_client_ops_delayed_counter_recovery {O : Type} (inst : counter_ops.CounterOs O)
    (os queried fenced acked checked final : O) (active : counter_ops.ActiveState)
    (client : counter_ops.ClientState) (out : Slice counter_ops.FullSnapshot)
    (channel : U32) (prof : profiler_ops.RmIds) (empty cur reply gap discard : rm_proto.Cursor)
    (first second next : U64) (words : Array U32 8#usize) (rec : pma.PmaRecord)
    (owned : active.owned = .Some client) (chan : client.channel = .Some channel)
    (safe : client.stream.trigger_dirty = false) (fresh : client.stream.backlog_dirty = false)
    (mapped : client.mapping.address ≠ 0#usize) (size : ¬ client.stream.buf_size < 32#u64)
    (profiler : counter_ops.client_profiler client.root = ok prof)
    (init : rm_proto.Cursor.empty = ok empty)
    (query : inst.pm_update os prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, queried, cur))
    (consistent : counter_ops.cursor_matches_get client.stream.get cur.available cur.put client.stream.buf_size = ok true)
    (clear : client.stream.overflow_pending = false)
    (clean : cur.overflow = 0#u8) (stopped : client.stream.streaming = false)
    (aligned : cur.available &&& 31#u64 = 0#u64)
    (positive : cur.available &&& (~~~ 31#u64) > 0#u64)
    (spans : pma.span client.stream.get (cur.available &&& (~~~ 31#u64)) client.stream.buf_size false =
      ok (.Some (first, second, next)))
    (enough : first ≥ 32#u64)
    (fence : inst.acquire_fence queried = ok fenced)
    (read : inst.read_pma_packet fenced client.mapping.address client.stream.get = ok words)
    (decode : pma.decode_pma_packet words = ok rec) (kind : rec.kind = 2#u8)
    (flushed : client.stream.has_pending = false) (stamp : client.stream.cur_ts ≠ 0#u64)
    (ack : inst.pm_update fenced prof { empty with consumed := 32#u64, channel } =
      ok (0#i32, acked, reply))
    (retry : inst.pm_update acked prof
      { empty with update := 1#u8, wait := 1#u8, request := 1#u8, channel } =
        ok (0#i32, checked, gap))
    (sync : syncedPut gap &&& 31#u64 = 0#u64)
    (discarded : if gap.available &&& (~~~ 31#u64) > 0#u64 then
      inst.pm_update checked prof { empty with consumed := gap.available &&& (~~~ 31#u64), channel } =
        ok (0#i32, final, discard) else checked = final) :
    ∃ pending recovered : counter_ops.ClientState,
      counter_ops.drain_client_ops inst os active out =
        ok (((-11)#i32, 0#usize, false), acked, { active with owned := .Some pending }, out) ∧
      pending.stream.overflow_pending = true ∧ pending.stream.tail_pending = true ∧
      pending.stream.overflow_seen = client.stream.overflow_seen ∧
      counter_ops.drain_client_ops inst acked { active with owned := .Some pending } out =
        ok ((0#i32, 0#usize, true), final, { active with owned := .Some recovered }, out) ∧
      recovered.stream.cur_ts = 0#u64 ∧ recovered.stream.prev_ts = 0#u64 ∧
      recovered.stream.cur_words = Array.repeat 20#usize 0#u32 := by
  let pending := afterDelayedCounter client
  have recover := drain_client_ops_overflow_exact inst acked checked final
    { active with owned := .Some pending } pending out channel prof empty gap discard _
    rfl chan safe fresh mapped size profiler init retry sync (.inr (.inl rfl)) rfl discarded
  refine ⟨pending, _, ?_, rfl, rfl, rfl, recover, rfl, rfl, rfl⟩
  rw [drain_client_ops_stopped_passes inst os queried active client out channel prof empty cur
    owned chan safe fresh mapped size profiler init query consistent clear clean stopped aligned]
  have batch := drain_batches_ops_delayed_counter inst queried fenced acked
    { client with stream := { client.stream with overflow_remnant := false } }
    channel active.peak prof empty reply _ first second next out 0#usize 0#usize out.len words rec
    size profiler init positive spans enough fence read decode kind flushed stamp ack
  simp only [stopped] at batch
  simp only [counter_ops.drain_passes_ops, slice_empty, counter_ops.drain_batches_ops, core.slice.Slice.len,
    rust_primitives.slice.slice_length, bind_ok, stopped, batch]
  simp [pending, afterDelayedCounter, stopped, counter_ops.finish_drain_ops]

theorem drain_span_ops_first_trigger {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (base : Usize) (peak : U32) (start len off addr remaining : U64)
    (acc : counter_ops.StreamAcc) (out : Slice counter_ops.FullSnapshot) (emitted : Usize)
    (words : Array U32 8#usize) (rec : pma.PmaRecord)
    (room : CoreModels.core.num.U64.saturating_sub len off = ok remaining) (enough : remaining ≥ 32#u64)
    (address : CoreModels.core.num.U64.wrapping_add start off = ok addr)
    (read : inst.read_pma_packet os base addr = ok words)
    (decode : pma.decode_pma_packet words = ok rec)
    (kind : rec.kind = 1#u8) (fresh : ¬rec.timestamp_ns < acc.min_ts)
    (idle : acc.has_pending = false)
    (tick : pma.Tick) (beginTick : pma.begin_tick rec.seq acc.required acc.tpcs = ok tick) :
    counter_ops.drain_span_ops_loop.body inst os base peak start len acc out emitted off false =
      ok (.cont ({ acc with
        has_pending := true, cur_ts := rec.timestamp_ns, prev_ts := acc.cur_ts,
        tick := tick, cur_sm0_parts := 0#u32 },
        out, emitted, UScalar.saturating_add off 32#u64, false)) := by
  simp at enough fresh
  simp [counter_ops.drain_span_ops_loop.body, room, enough, address, read, decode, kind,
    Nat.not_lt.mpr fresh, idle, beginTick, CoreModels.core.num.U64.saturating_add, rust_primitives.arithmetic.saturating_add_u64]

/-- Only the LTS record supplies the clock, using the last two trigger times. -/
theorem drain_span_ops_lts_clock {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (base : Usize) (peak : U32) (start len off : U64)
    (acc : counter_ops.StreamAcc) (out : Slice counter_ops.FullSnapshot) (emitted : Usize)
    (words : Array U32 8#usize) (rec : pma.PmaRecord) (okFlag : Bool) (a : Array U32 20#usize)
    (hrem : 32 ≤ len.val - off.val)
    (hread : ∀ addr : U64, inst.read_pma_packet os base addr = ok words)
    (hdec : pma.decode_pma_packet words = ok rec)
    (hkind : rec.kind = 2#u8) (pending : acc.has_pending = true)
    (tick : pma.Tick) (accept : pma.accept_packet acc.tick rec acc.required = ok (true, tick))
    (htag : rec.tag = pma.PMA_TAG_FBP_LTS)
    (happly : pma.pma_record_apply acc.cur_words rec = ok (okFlag, a)) :
    counter_ops.drain_span_ops_loop.body inst os base peak start len acc out emitted off false
      ⦃ r => ∃ acc' off', r = .cont (acc', out, emitted, off', false) ∧
        acc'.cur_words = a ∧
        acc'.cur_sm0_parts = acc.cur_sm0_parts ∧
        ∃ khz, counter_ops.lts_clock_khz rec.elapsed acc.prev_ts acc.cur_ts = ok khz ∧
          acc'.lts_clk_khz.val = max acc.lts_clk_khz.val khz.val ⦄ := by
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
  simp only [hread addr, bind_ok, hdec, hkind, pending, accept, htag, happly, ite_true]
  have hne1 : ¬((2#u8 : U8) = 1#u8) := by decide
  simp only [hne1, ite_false]
  have distinct : pma.PMA_TAG_FBP_LTS ≠ pma.PMA_TAG_SM0 := by
    unfold pma.PMA_TAG_FBP_LTS pma.PMA_TAG_SM0
    decide
  obtain ⟨k, hk, _⟩ := spec_imp_exists (lts_clock_khz_spec rec.elapsed acc.prev_ts acc.cur_ts)
  simp only [distinct, ite_false, hk, bind_ok]
  have hoff : CoreModels.core.num.U64.saturating_add off 32#u64 ⦃ _ => True ⦄ := by
    unfold CoreModels.core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
    step*
  obtain ⟨off2, ho, _⟩ := spec_imp_exists hoff
  split <;> simp [ho, global_simps] <;> scalar_tac

/-- Each `PMA_TAG_SM0` counter packet (`kind = 2`) increments `StreamAcc.cur_sm0_parts`
    (saturating at `u32::MAX`) so multi-partition elapsed cycles normalize accurately. -/
theorem drain_span_ops_sm0_increments_parts {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (base : Usize) (peak : U32) (start len off : U64)
    (acc : counter_ops.StreamAcc) (out : Slice counter_ops.FullSnapshot) (emitted : Usize)
    (words : Array U32 8#usize) (rec : pma.PmaRecord) (okFlag : Bool) (a : Array U32 20#usize)
    (hrem : 32 ≤ len.val - off.val)
    (hread : ∀ addr : U64, inst.read_pma_packet os base addr = ok words)
    (hdec : pma.decode_pma_packet words = ok rec)
    (hkind : rec.kind = 2#u8) (pending : acc.has_pending = true)
    (tick : pma.Tick) (accept : pma.accept_packet acc.tick rec acc.required = ok (true, tick))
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
  simp only [hread addr, bind_ok, hdec, hkind, pending, accept, htag, happly, ite_true]
  have hne1 : ¬((2#u8 : U8) = 1#u8) := by decide
  simp only [hne1, ite_false]
  have hsat := increment_saturating acc.cur_sm0_parts
  obtain ⟨parts, hp, hv⟩ := spec_imp_exists hsat
  simp [hp]
  have hoff : CoreModels.core.num.U64.saturating_add off 32#u64 ⦃ _ => True ⦄ := by
    unfold CoreModels.core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
    step*
  apply spec_bind hoff; intro off' _
  exact (spec_ok _).mpr ⟨_, ⟨off', rfl⟩, rfl, hv⟩

/-- On a sample trigger (`kind = 1`) with a pending snapshot and space in `out`,
    `drain_span_ops_loop.body` emits `FullSnapshot.reserved = acc.cur_sm0_parts`
    and keeps cumulative words and resets the partition count for the next interval. -/
theorem drain_span_ops_trigger_emits_sm0_parts {O : Type} (inst : counter_ops.CounterOs O) (os : O)
    (base : Usize) (peak : U32) (start len off : U64)
    (acc : counter_ops.StreamAcc) (out : Slice counter_ops.FullSnapshot) (emitted : Usize)
    (words : Array U32 8#usize) (rec : pma.PmaRecord)
    (hrem : 32 ≤ len.val - off.val)
    (complete : pma.complete_tick acc.tick = ok true)
    (tick : pma.Tick) (beginTick : pma.begin_tick rec.seq acc.required acc.tpcs = ok tick)
    (hpending : acc.has_pending = true)
    (hbound : emitted.val < out.val.length)
    (hread : ∀ addr : U64, inst.read_pma_packet os base addr = ok words)
    (hdec : pma.decode_pma_packet words = ok rec)
    (hkind : rec.kind = 1#u8) (fresh : ¬rec.timestamp_ns < acc.min_ts) :
    counter_ops.drain_span_ops_loop.body inst os base peak start len acc out emitted off false
      ⦃ r => ∃ acc' out' emitted' off' snap, r = .cont (acc', out', emitted', off', false) ∧
        out'.val[emitted.val]? = some snap ∧
        snap.reserved = acc.cur_sm0_parts ∧
        acc'.cur_sm0_parts = 0#u32 ∧
        acc'.cur_words = acc.cur_words ∧ acc'.tick = tick ∧
        acc'.prev_ts = acc.cur_ts ∧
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
  simp only [hread addr, bind_ok, hdec, hkind, hpending, complete, fresh, ite_false, ite_true]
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
  simp only [beginTick, bind_ok]
  have hoff : CoreModels.core.num.U64.saturating_add off 32#u64 ⦃ _ => True ⦄ := by
    unfold CoreModels.core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
    step*
  apply spec_bind hoff; intro off' _
  apply (spec_ok _).mpr
  let snap : counter_ops.FullSnapshot :=
    { time := acc.cur_ts, words := acc.cur_words, peak_warps := peak, reserved := acc.cur_sm0_parts }
  refine ⟨{ acc with has_pending := true, cur_ts := rec.timestamp_ns, prev_ts := acc.cur_ts, tick := tick, cur_sm0_parts := 0#u32 },
    back (.Some snap), emitted', off', snap, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [snap]
  · rw [hback]
    simp [List.getElem?_set_self hbound]

-- GPU identity, ordinal visibility and descriptor ownership.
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
  devices : Nat
  -- Pair each released object with the number of descriptors already closed.
  frees : List (profiler_ops.RmIds × Nat)

private def addDevice (s : ContainerOs) := { s with devices := s.devices + 1 }

def containerGpuInst : counter_ops.GpuOs ContainerOs where
  nvidia_minor_exists s p _ := ok (s.probe p, s)
  cuda_visible_ordinal s ord count := ok (s.translate ord count, s)
  cuda_pci_bus_order s := ok (s.pciOrder, s)
  open_nvidiactl s := ok (3#i32, s)
  open_nvidia_minor s p _ :=
    let fd := s.openMinor p
    ok (fd, if fd >= 0#i32 then { s with opens := s.opens + 1 } else s)
  close_fd s _ := ok { s with closes := s.closes + 1 }
  rm_alloc_root s _ _ := ok ((0#i32, 1#u32), s)
  cuda_device_pci s ord := ok (s.cudaPci ord, s)
  rm_card_info s _ := ok ((s.cardRc, s.cards), s)
  rm_gpu_ids s _ := ok ((s.gpuIdsRc, s.gpuIds), s)
  rm_gpu_pci_info s _ id := ok (s.gpuPci id, s)
  rm_gpu_info s _ id := ok (s.gpuInfo id, s)
  rm_alloc_dev s _ _ _ := ok (s.allocDevRc, if s.allocDevRc = 0#i32 then addDevice s else s)
  rm_alloc_sub s _ _ _ _ := ok (s.allocSubRc, s)
  rm_free s id := ok (0#i32, { s with devices := s.devices - 1, frees := (id, s.closes) :: s.frees })

def containerOsInst : counter_ops.CounterOs ContainerOs where
  GpuOsInst := containerGpuInst
  getpid _ := ok 1#i32
  getpagesize _ := ok 4096#i32
  rm_alloc_mem s _ _ _ _ _ _ := ok (0#i32, s)
  rm_topology s _ := ok ((s.topoRc, s.topo), s)
  pm_open s _ := ok (0#i32, s)
  pm_start s _ st := ok (0#i32, s, st)
  pm_stop s _ _ _ := ok (0#i32, s, 0#u8)
  set_stream_credits s _ _ _ := ok (0#i32, s)
  pm_program s _ _ _ := ok ((0#i32, Array.repeat 9#usize 0#u32, 0x160f#u32), s)
  pm_stream_enable s _ _ _ := ok (0#i32, s)
  pm_exec s _ _ b := ok (0#i32, s, b)
  pm_update s _ c := ok (0#i32, s, c)
  rm_map s _ _ m := ok (0#i32, s, m)
  rm_unmap s _ m := ok (0#i32, s, m)
  release_domains s _ _ _ _ _ := ok (0#i32, s)
  rm_sample_gpu s _ _ _ := ok ((0#i32, 0#u64), s)
  acquire_fence s := ok s
  read_pma_packet _ _ _ := ok (Array.repeat 8#usize 0#u32)

private theorem cnt_spec_ite_pos {α : Type} {c : Prop} [Decidable c] {t e : RustM α} {P : α → Prop}
    (hc : c) (h : t ⦃ P ⦄) : (if c then t else e) ⦃ P ⦄ := by simp [hc, h]

private theorem cnt_spec_ite_neg {α : Type} {c : Prop} [Decidable c] {t e : RustM α} {P : α → Prop}
    (hc : ¬ c) (h : e ⦃ P ⦄) : (if c then t else e) ⦃ P ⦄ := by simp [hc, h]

private theorem cnt_spec_bind_ok {α β : Type} {x : α} {f : α → RustM β} {P : β → Prop}
    (h : f x ⦃ P ⦄) : (ok x >>= f) ⦃ P ⦄ := by simpa using h

/-- `open_gpu_minor_ops` never leaks an FD and preserves the driver responses. -/
theorem open_gpu_minor_ops_fd_conservation (os : ContainerOs) (minor : U32) :
    counter_ops.open_gpu_minor_ops containerGpuInst os minor ⦃ res =>
      res.2.devices = os.devices ∧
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
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun h => by scalar_tac,
      fun _ => ⟨Nat.le_refl _, Nat.le_refl _, by dsimp only; omega⟩,
      fun _ => rfl⟩
  · apply cnt_spec_ite_neg hgt
    apply spec_bind (format_nvidia_path_valid minor (by scalar_tac))
    intro opt _
    cases opt with
    | none =>
      apply (spec_ok _).mpr
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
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
        refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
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
          refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            fun h => by scalar_tac,
            fun _ => ⟨by omega, by omega, by omega⟩,
            fun h' => absurd h' hgt⟩
        · have hge3 : os.openMinor path >= 3#i32 := by scalar_tac
          apply cnt_spec_ite_neg hlt3
          apply (spec_ok _).mpr
          simp only [hge, ite_true]
          refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
            fun _ => ⟨hge3, trivial, trivial⟩,
            fun h => absurd h hneg,
            fun h' => absurd h' hgt⟩

private def balanced (s t : ContainerOs) : Prop :=
  s.opens ≤ t.opens ∧ s.closes ≤ t.closes ∧ t.opens - s.opens = t.closes - s.closes

private def acquired (s t : ContainerOs) (fd : I32) (attached : Bool) : Prop :=
  if attached then fd = (-1)#i32 ∧ t = s
  else fd >= 3#i32 ∧ t.opens - s.opens = t.closes - s.closes + 1

private def resolved (s t : ContainerOs) (rc fd : I32) (attached := false) : Prop :=
  t.devices = s.devices ∧ s.opens ≤ t.opens ∧ s.closes ≤ t.closes ∧
  (rc = 0#i32 → acquired s t fd attached) ∧
  (rc ≠ 0#i32 → fd = (-1)#i32 ∧ t.opens - s.opens = t.closes - s.closes)

private theorem failed_resolved {attached : Bool} {s t : ContainerOs} {rc : I32} (h : balanced s t)
    (hne : rc ≠ 0#i32) (dev : t.devices = s.devices := by rfl) : resolved s t rc (-1)#i32 attached :=
  ⟨dev, h.1, h.2.1, fun he => absurd he hne, fun _ => ⟨rfl, h.2.2⟩⟩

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

/-- Translate against the final count of mounted cards. Negative replies are
preserved, and passthrough cannot bypass the bounds check. -/
theorem visible_target_spec (os : ContainerOs) (ord : U32) (n : Usize) (hn : n.val ≤ 32) :
    counter_ops.visible_target containerGpuInst os ord n ⦃ r =>
      r = (visibleChoice os ord n, os) ∧ (r.1.1 = 0#i32 → r.1.2.val < n.val) ⦄ := by
  rcases h : os.translate ord (UScalar.cast .U32 n) with ⟨rc, mapped⟩
  simp [counter_ops.visible_target, visibleChoice, containerGpuInst, lift, h]
  split_ifs <;> simp_all <;> (split_ifs <;> simp_all <;> scalar_tac)

private abbrev Indices := Array Usize 32#usize
private abbrev Cards := Array rm_proto.CardInfo 32#usize

def packedKey (d b s f : Nat) := d <<< 24 ||| b <<< 16 ||| s <<< 8 ||| f

def cardKey (card : rm_proto.CardInfo) :=
  packedKey card.pci_info.domain.val card.pci_info.bus.val
    card.pci_info.slot.val card.pci_info.function.val

@[step] theorem pci_key_spec (card : rm_proto.CardInfo) :
    counter_ops.pci_key card ⦃ k => k.val = cardKey card ⦄ := by
  unfold counter_ops.pci_key
  step*
  simp [*, cardKey, packedKey, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show card.pci_info.domain.val * 16777216 < U64.size by scalar_tac),
      Nat.mod_eq_of_lt (show card.pci_info.bus.val * 65536 < U64.size by scalar_tac),
      Nat.mod_eq_of_lt (show card.pci_info.slot.val * 256 < U64.size by scalar_tac)]

private def keyOf (cards : Cards) (x : Usize) := ((cards.val[x.val]?).map cardKey).getD 0
private def rankAt (cards : Cards) (a : Indices) (i : Nat) :=
  keyOf cards (a.val[i]?.getD 0#usize)

private def validIndices (n : Nat) (a : Indices) :=
  ∀ x ∈ a.val.take n, x.val < 32

/-- Only adjacent strict inversions can be exchanged, so ties never cross. -/
private inductive StableSteps (cards : Cards) : Indices → Indices → Prop
  | refl (a) : StableSteps cards a a
  | swap (a b : Indices) (i j : Nat) (hi : i < a.val.length) (hj : j < a.val.length)
      (adj : i + 1 = j) (lt : rankAt cards a j < rankAt cards a i)
      (eq : b.val = (a.val.set i a.val[j]).set j a.val[i]) : StableSteps cards a b
  | trans {a b c} : StableSteps cards a b → StableSteps cards b c → StableSteps cards a c

private def reorders (cards : Cards) (n : Nat) (a b : Indices) : Prop :=
  b.val.Perm a.val ∧ b.val.drop n = a.val.drop n ∧ StableSteps cards a b

private def ordered (cards : Cards) (a : Indices) (n : Nat) :=
  ∀ p q, p < q → q < n → rankAt cards a p ≤ rankAt cards a q

-- During insertion, only pairs ending at the moving index can be inverted.
private def inserting (cards : Cards) (a : Indices) (n t : Nat) :=
  ∀ p q, p < q → q < n → q ≠ t → rankAt cards a p ≤ rankAt cards a q

private theorem move_left {cards : Cards} {a b : Indices} {i j n : Nat}
    (hi : i < a.val.length) (hj : j < a.val.length) (adj : i + 1 = j)
    (lt : rankAt cards a j < rankAt cards a i)
    (eq : b.val = (a.val.set i a.val[j]).set j a.val[i])
    (inv : inserting cards a n j) : inserting cards b n i := by
  have h (p : Nat) : rankAt cards b p =
      rankAt cards a (if j = p then i else if i = p then j else p) := by
    unfold rankAt
    rw [eq, List.getElem?_set, List.length_set, List.getElem?_set]
    split_ifs <;> simp_all only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  intro p q hp hq hne
  rw [h, h]
  split_ifs
  all_goals first | omega | exact inv _ _ (by omega) (by omega) (by omega)

private theorem rank_eq {cards : Cards} {a : Indices} {i : Usize} {x : Usize} {c : rm_proto.CardInfo}
    {hi : i.val < a.val.length} {hx : x.val < cards.val.length}
    (ex : x = a.val[i.val]) (ec : c = cards.val[x.val]) : rankAt cards a i.val = cardKey c := by
  simp only [rankAt, keyOf, List.getElem?_eq_getElem hi, Option.getD_some, ← ex,
    List.getElem?_eq_getElem hx, ec, Option.map_some]

private theorem pci_insert (cards : Cards) (a : Indices) (j : Usize) (n : Nat)
    (hj : j.val < n) (hn : n ≤ 32) :
    counter_ops.sort_cards_by_pci_loop0_loop0 cards a j ⦃ b =>
      reorders cards n a b ∧
      (validIndices n a → ordered cards a j.val → ordered cards b (j.val + 1)) ⦄ := by
  apply loop.spec_decr_nat (fun s => s.2.val)
    (fun s => s.2.val ≤ j.val ∧ reorders cards n a s.1 ∧
      (validIndices n a → ordered cards a j.val → inserting cards s.1 (j.val+1) s.2.val))
  · rintro ⟨b, t⟩ ⟨ht, ⟨hp, hd, hs⟩, inv⟩
    dsimp only at ht hp hd hs inv
    have valid (hv : validIndices n a) (k : Nat) (hk : k ≤ j.val) (h : k < b.val.length) :
        (b.val[k]).val < 32 := by
      apply hv
      apply (hp.take (i := n) (by rw [hd])).mem_iff.mp
      exact List.mem_of_getElem? (by rw [List.getElem?_take_of_lt (show k < n by omega),
        List.getElem?_eq_getElem h])
    unfold counter_ops.sort_cards_by_pci_loop0_loop0.body
    step*
    all_goals try refine ⟨⟨hp, hd, hs⟩, ?_⟩
    all_goals try (intro hv ho; have hv' := valid hv i.val (by omega) left_post; rw [← left_post1] at hv'; scalar_tac)
    all_goals try (intro hv ho; have hv' := valid hv t.val ht right_post; rw [← right_post1] at hv'; scalar_tac)
    all_goals try (intro hv ho p q hq hq'; exact inv hv ho p q hq hq' (by scalar_tac))
    all_goals
      have hl := rank_eq (cards := cards) left_post1 ci_post1
      have hr := rank_eq (cards := cards) right_post1 ci1_post1
    · intro hv ho p q hpq hq
      by_cases he : q = t.val
      · subst q
        have le : rankAt cards b i.val ≤ rankAt cards b t.val := by rw [hl, hr, ← i1_post, ← i2_post]; scalar_tac
        by_cases h : p = i.val
        · exact h ▸ le
        exact le_trans (inv hv ho p i.val (by omega) (by omega) (by omega)) le
      exact inv hv ho p q hpq hq he
    · have lt : rankAt cards b t.val < rankAt cards b i.val := by rw [hl, hr, ← i1_post, ← i2_post]; scalar_tac
      have eq : a.val = (b.val.set i.val b.val[t.val]).set t.val b.val[i.val] := by
        rw [a_post, indices1_post, left_post1, right_post1, Array.set_val_eq, Array.set_val_eq]
      refine ⟨by omega, ⟨?_, ?_, .trans hs (.swap b _ _ _ left_post right_post (by omega) lt eq)⟩,
        fun hv ho => move_left left_post right_post (by omega) lt eq (inv hv ho), by omega⟩
      · rw [eq]; exact (List.set_set_perm left_post right_post).trans hp
      · rw [eq, List.drop_set_of_lt (show t.val < n by omega), List.drop_set_of_lt (show i.val < n by omega), hd]
  · exact ⟨le_rfl, ⟨.refl _, rfl, .refl _⟩, fun _ h p q hp hq ne => h p q hp (by dsimp only at hq ne; omega)⟩

private def SortedPrefix (cards : Cards) (a b : Indices) (n : Nat) :=
  (b.val.take n).Perm (a.val.take n) ∧ b.val.drop n = a.val.drop n ∧
    StableSteps cards a b ∧ (validIndices n a → ordered cards b n)

theorem sort_cards_by_pci_spec (cards : Cards) (a : Indices) (n : Usize) (hn : n.val ≤ 32) :
    counter_ops.sort_cards_by_pci cards a n ⦃ b => SortedPrefix cards a b n.val ⦄ := by
  unfold counter_ops.sort_cards_by_pci counter_ops.sort_cards_by_pci_loop0
  apply loop.spec_decr_nat (fun s => n.val - s.2.val)
    (fun s => reorders cards n.val a s.1 ∧ (validIndices n.val a → ordered cards s.1 s.2.val))
  · rintro ⟨b, i⟩ ⟨⟨hp, hd, hs⟩, ho⟩
    dsimp only at hp hd hs ho
    have ht := hp.take (i := n.val) (by rw [hd])
    dsimp only [counter_ops.sort_cards_by_pci_loop0.body]
    by_cases hi : i < n
    · rw [ite_eq_left hi, ite_eq_left (show i < 32#usize by scalar_tac)]
      apply spec_bind (pci_insert cards b i n.val (by scalar_tac) hn)
      rintro c ⟨⟨hp', hd', hs'⟩, ho'⟩
      step*
      refine ⟨⟨hp'.trans hp, hd'.trans hd, .trans hs hs'⟩, ?_, by scalar_tac⟩
      intro hv
      rw [i1_post]
      exact ho' (fun x hx => hv x (ht.mem_iff.mp hx)) (ho hv)
    · rw [ite_eq_right hi]
      exact (spec_ok _).mpr ⟨ht, hd, hs, fun h p q h1 h2 => ho h p q h1 (by scalar_tac)⟩
  · exact ⟨⟨.refl _, rfl, .refl _⟩, fun _ p q h1 h2 => by scalar_tac⟩

private def strictOrder (cards : Cards) (a : Indices) (n : Nat) :=
  ∀ p q, p < q → q < n → rankAt cards a p < rankAt cards a q

/-- On a sorted live prefix, adjacent comparisons exclude every tied pair. -/
theorem unique_pci_keys_spec (cards : Cards) (a : Indices) (n : Usize)
    (hn : n.val ≤ 32) (hv : validIndices n.val a) (ho : ordered cards a n.val) :
    counter_ops.unique_pci_keys cards a n ⦃ ok => ok = true ↔ strictOrder cards a n.val ⦄ := by
  unfold counter_ops.unique_pci_keys counter_ops.unique_pci_keys_loop
  apply loop.spec_decr_nat (fun k => n.val - k.val)
    (fun k => 1 ≤ k.val ∧ strictOrder cards a k.val)
  · intro k inv
    obtain ⟨hk, prev⟩ := inv
    dsimp only [counter_ops.unique_pci_keys_loop.body]
    by_cases lt : k < n
    · rw [ite_eq_left lt, ite_eq_left (show k < 32#usize by scalar_tac)]
      have valid (j : Usize) (hj : j.val < n.val) (h : j.val < a.val.length) :
          a.val[j.val].val < 32 := by
        apply hv
        exact List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj, List.getElem?_eq_getElem h])
      step*
      all_goals try (have hl := valid i (by scalar_tac) left_post; rw [← left_post1] at hl; scalar_tac)
      all_goals try (have hr := valid k (by scalar_tac) right_post; rw [← right_post1] at hr; scalar_tac)
      all_goals
        have hl := rank_eq (cards := cards) left_post1 ci_post1
        have hr := rank_eq (cards := cards) right_post1 ci1_post1
      · refine ⟨by simp, fun h => ?_⟩
        have hlt := h i.val k.val (by omega) (by scalar_tac)
        rw [hl, hr, ← i1_post, ← i2_post] at hlt
        scalar_tac
      · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro p q hp hq
        by_cases eq : q = k.val
        · subst q
          have last : rankAt cards a i.val < rankAt cards a k.val := by
            have le := ho i.val k.val (by omega) (by scalar_tac)
            rw [hl, hr, ← i1_post, ← i2_post] at le ⊢
            scalar_tac
          by_cases he : p = i.val
          · exact he ▸ last
          exact lt_trans (prev p i.val (by omega) (by omega)) last
        exact prev p q hp (by scalar_tac)
    · rw [ite_eq_right lt]
      exact (spec_ok _).mpr ⟨fun _ p q hp hq => prev p q hp (by scalar_tac), fun _ => rfl⟩
  · exact ⟨by decide, fun p q hp hq => by scalar_tac⟩

private abbrev IdTable := Array U32 32#usize
private abbrev Info := Array U32 8#usize

private theorem first_hit {α} (xs : List α) (p : α → Bool) (i : Nat) (hi : i < xs.length)
    (prev : (xs.take i).find? p = none) (hit : p xs[i] = true) :
    xs.find? p = some xs[i] := by
  conv => lhs; rw [← List.take_append_drop i xs, List.find?_append, prev,
    List.drop_eq_getElem_cons hi, List.find?_cons_of_pos hit]
  rfl

private theorem lookup32 {α : Type} (a : Array α 32#usize) (i : Usize) (hi : i.val < 32) :
    a.index_usize i ⦃ x => x = a.val[i.val]'(by scalar_tac) ⦄ := by
  step; assumption

theorem open_card_spec (os : ContainerOs) (root : profiler_ops.RmIds) (card : rm_proto.CardInfo) :
    counter_ops.open_card containerGpuInst os root card
      ⦃ r => resolved os r.2 r.1.1 r.1.2.1 ⦄ := by
  obtain ⟨_, hz, _⟩ := spec_imp_exists (repeat_u32 8#usize 0#u32)
  unfold counter_ops.open_card
  apply spec_bind (open_gpu_minor_ops_fd_conservation os card.minor_number)
  rintro ⟨fd, s⟩ ⟨dev, _, _, _, _, _, _, _, _, _, _, opened, failed, _⟩
  dsimp only at opened failed
  by_cases neg : fd < 0#i32
  · apply cnt_spec_ite_pos neg
    rw [hz, bind_ok]
    exact (spec_ok _).mpr (failed_resolved (failed neg) (ne_of_lt neg) dev)
  apply cnt_spec_ite_neg neg
  obtain ⟨hfd, ho, hc⟩ := opened (by scalar_tac)
  apply cnt_spec_bind_ok
  rcases hinfo : s.gpuInfo card.gpu_id with ⟨rc, info⟩
  by_cases hrc : rc = 0#i32
  · apply cnt_spec_ite_neg (c := (rc != 0#i32) = true) (by simp [hrc])
    apply (spec_ok _).mpr
    exact ⟨dev, by dsimp only; omega, by dsimp only; omega, fun _ => ⟨hfd, by dsimp only; omega⟩, fun h => absurd rfl h⟩
  · apply cnt_spec_ite_pos (bne_iff_ne.mpr hrc)
    apply cnt_spec_bind_ok
    rw [hz, bind_ok]
    apply (spec_ok _).mpr
    exact failed_resolved (by unfold balanced; dsimp only; omega) hrc dev

/-- At any position in the CARD_INFO scan a negative probe returns the
original errno, no descriptor and no information, with no further iteration. -/
theorem card_probe_error (os : ContainerOs) (root : profiler_ops.RmIds) (cards : Cards)
    (ord : U32) (a : Indices) (n i : Usize) (hi : i.val < 32)
    (card : rm_proto.CardInfo) (atIndex : cards.val[i.val]? = some card)
    (valid : card.valid ≠ 0#u8) (err : probeMinor os card.minor_number < 0#i32) :
    counter_ops.resolve_card_ops_loop1.body containerGpuInst root cards ord
      os a n i ⦃ r => r = .done ((probeMinor os card.minor_number, (-1)#i32,
        Array.repeat 8#usize 0#u32), os) ⦄ := by
  unfold counter_ops.resolve_card_ops_loop1.body
  rw [ite_eq_left (show i < 32#usize by scalar_tac)]
  step as ⟨c, _, hc⟩
  have eq : c = card := hc.trans (List.getElem?_eq_some_iff.mp atIndex).choose_spec
  rw [eq]
  apply cnt_spec_ite_pos (bne_iff_ne.mpr valid)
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
  simp only [counter_ops.resolve_card_ops, counter_ops.resolve_card_ops_loop1]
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
    dsimp only [counter_ops.resolve_card_ops_loop1.body]
    by_cases lt : i < 32#usize
    · rw [ite_eq_left lt]
      step as ⟨c, idx, atCard⟩
      have extend : cards.val.take (i.val + 1) = cards.val.take i.val ++ [c] := by
        rw [List.take_succ_eq_append_getElem idx, atCard]
      by_cases valid : c.valid ≠ 0#u8
      case' pos =>
        apply cnt_spec_ite_pos (bne_iff_ne.mpr valid)
        rw [(minor_present_spec _ c.minor_number).choose_spec.1]
        apply cnt_spec_bind_ok
        apply cnt_spec_ite_neg (probed c (atCard ▸ List.getElem_mem idx) valid)
        simp only [show n < 32#usize by scalar_tac, ite_true]
      case' neg => apply cnt_spec_ite_neg (mt bne_iff_ne.mp valid)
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

private abbrev Pci := U32 × U16 × U16

private def cardHit (pci : Pci) (c : rm_proto.CardInfo) :=
  decide (c.valid ≠ 0#u8 ∧ c.pci_info.domain = pci.1 ∧
    UScalar.cast .U16 c.pci_info.bus = pci.2.1 ∧ UScalar.cast .U16 c.pci_info.slot = pci.2.2)

def cardMatchCount (cards : List rm_proto.CardInfo) (pci : Pci) :=
  (cards.filter (cardHit pci)).length

theorem card_matches_spec (c : rm_proto.CardInfo) (d : U32) (bus slot : U16) :
    counter_ops.card_matches c d bus slot ⦃ hit => hit = cardHit (d, bus, slot) c ⦄ := by
  simp [counter_ops.card_matches, cardHit, lift]
  split_ifs <;> simp_all

private def savedCard (cards : Cards) (pci : Pci) (j : Usize) :=
  ∃ h : j.val < cards.val.length, cardHit pci cards.val[j.val] = true

private theorem card_scan (cards : Cards) (d : U32) (bus slot : U16) :
    counter_ops.resolve_card_ops_loop0 cards d bus slot 0#usize 32#usize 0#usize
      ⦃ r => r.1.val = cardMatchCount cards.val (d, bus, slot) ∧
        (r.1.val > 0 → savedCard cards (d, bus, slot) r.2) ⦄ := by
  unfold counter_ops.resolve_card_ops_loop0
  apply loop.spec_decr_nat (fun s => 32 - s.2.2.val)
    (fun ⟨n, j, i⟩ => n.val ≤ i.val ∧ i.val ≤ 32 ∧
      n.val = cardMatchCount (cards.val.take i.val) (d, bus, slot) ∧
      (n.val > 0 → savedCard cards (d, bus, slot) j))
  · rintro ⟨n, j, i⟩ ⟨hn, hi, count, saved⟩
    dsimp only [counter_ops.resolve_card_ops_loop0.body]
    by_cases lt : i < 32#usize
    · rw [ite_eq_left lt]
      step as ⟨c, idx, atCard⟩
      have extend : cards.val.take (i.val + 1) = cards.val.take i.val ++ [c] := by
        rw [List.take_succ_eq_append_getElem idx, atCard]
      apply spec_bind (card_matches_spec c d bus slot)
      rintro _ rfl
      by_cases hit : cardHit (d, bus, slot) c = true
      · rw [ite_eq_left hit]
        step*
        refine ⟨by scalar_tac, by scalar_tac, ?_, fun _ => ⟨idx, atCard ▸ hit⟩, by scalar_tac⟩
        rw [x_post, i4_post, extend, count]
        simp [cardMatchCount, hit]
      · rw [ite_eq_right hit]
        step*
        refine ⟨by scalar_tac, by scalar_tac, ?_, saved, by scalar_tac⟩
        rw [i4_post, extend, count]
        simp [cardMatchCount, hit]
    · rw [ite_eq_right lt]
      rw [List.take_of_length_le (show cards.val.length ≤ i.val by scalar_tac)] at count
      exact (spec_ok _).mpr ⟨count, saved⟩
  · simp [cardMatchCount]

private def cardSelection (os : ContainerOs) (root : profiler_ops.RmIds) (cards : Cards)
    (pci : Pci) (rc fd : I32) (info : Info) (t : ContainerOs) : Prop :=
  ∃ c ∈ cards.val, cardHit pci c = true ∧
    counter_ops.open_card containerGpuInst os root c = ok ((rc, fd, info), t)

/-- Only the unique valid card can reach open_card. All other counts preserve the entire state. -/
theorem resolve_card_ops_pci_spec (os : ContainerOs) (root : profiler_ops.RmIds)
    (cards : Cards) (ordinal : U32) (pci : Pci) :
    counter_ops.resolve_card_ops containerGpuInst os root cards ordinal (true, pci)
      ⦃ r => resolved os r.2 r.1.1 r.1.2.1 ∧
        if cardMatchCount cards.val pci = 1 then
          cardSelection os root cards pci r.1.1 r.1.2.1 r.1.2.2 r.2
        else r = (((-19)#i32, (-1)#i32, Array.repeat 8#usize 0#u32), os) ⦄ := by
  rcases pci with ⟨d, bus, slot⟩
  simp only [counter_ops.resolve_card_ops]
  apply spec_bind (card_scan cards d bus slot)
  rintro ⟨n, j⟩ ⟨count, saved⟩
  dsimp only at count saved
  by_cases one : n = 1#usize
  · apply cnt_spec_ite_neg (by simp [one])
    obtain ⟨idx, hit⟩ := saved (by scalar_tac)
    apply cnt_spec_ite_neg (show ¬ j ≥ 32#usize by scalar_tac)
    step as ⟨c, _, atCard⟩
    obtain ⟨⟨⟨rc, fd, info⟩, t⟩, hop, hr⟩ := spec_imp_exists (open_card_spec os root c)
    rw [hop]
    apply (spec_ok _).mpr
    rw [ite_eq_left (show cardMatchCount cards.val (d, bus, slot) = 1 by scalar_tac)]
    exact ⟨hr, c, atCard ▸ List.getElem_mem idx, atCard ▸ hit, hop⟩
  · apply cnt_spec_ite_pos (bne_iff_ne.mpr one)
    apply spec_bind (repeat_u32 _ _)
    rintro _ rfl
    apply (spec_ok _).mpr
    rw [ite_eq_right (show cardMatchCount cards.val (d, bus, slot) ≠ 1 by scalar_tac)]
    exact ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ (show (-19)#i32 ≠ 0#i32 by decide), rfl⟩

private def pciFailed (os : ContainerOs) (id : U32) :=
  id != core.num.U32.MAX && (os.gpuPci id).1 != 0#i32

private def pciHit (os : ContainerOs) (pci : Pci) (id : U32) :=
  decide (id ≠ core.num.U32.MAX ∧ (os.gpuPci id).2 = pci)

def pciMatchCount (os : ContainerOs) (ids : List U32) (pci : Pci) :=
  (ids.filter (pciHit os pci)).length

private def pciSelection (os : ContainerOs) (ids : List U32) (pci : Pci)
    (rc fd : I32) (info : Info) (t : ContainerOs) :=
  ∃ id ∈ ids, pciHit os pci id = true ∧
    if (os.gpuInfo id).1 ≠ 0#i32 then
      (rc, fd, info, t) = ((os.gpuInfo id).1, (-1)#i32, Array.repeat 8#usize 0#u32, os)
    else (rc, fd, info, t) = (0#i32, (-1)#i32, (os.gpuInfo id).2, os)

private def pciResult (os : ContainerOs) (ids : List U32) (pci : Pci)
    (rc fd : I32) (info : Info) (t : ContainerOs) :=
  match ids.find? (pciFailed os) with
  | some id => (rc, fd, info, t) = ((os.gpuPci id).1, (-1)#i32, Array.repeat 8#usize 0#u32, os)
  | none =>
    if pciMatchCount os ids pci = 1 then pciSelection os ids pci rc fd info t
    else (rc, fd, info, t) = ((-19)#i32, (-1)#i32, Array.repeat 8#usize 0#u32, os)

private theorem pci_scan (os : ContainerOs) (root : profiler_ops.RmIds)
    (ids : IdTable) (d : U32) (bus slot : U16) :
    counter_ops.resolve_gpu_by_pci_ops_loop containerGpuInst os root ids d bus slot 0#usize 0#u32 0#usize
      ⦃ r => r.2.2 = os ∧
        pciResult os ids.val (d, bus, slot) r.1 (-1)#i32 r.2.1 r.2.2 ⦄ := by
  obtain ⟨_, hz, he⟩ := spec_imp_exists (repeat_u32 8#usize 0#u32)
  rw [he] at hz
  unfold counter_ops.resolve_gpu_by_pci_ops_loop
  apply loop.spec_decr_nat (fun s => 32 - s.2.2.2.val)
    (fun ⟨s, n, matched, i⟩ => s = os ∧ n.val ≤ i.val ∧ i.val ≤ 32 ∧
      (ids.val.take i.val).find? (pciFailed os) = none ∧
      n.val = pciMatchCount os (ids.val.take i.val) (d, bus, slot) ∧
      (n.val > 0 → matched ∈ ids.val ∧ pciHit os (d, bus, slot) matched = true))
  · rintro ⟨s, n, matched, i⟩ ⟨hs, hn, hi, prev, count, saved⟩
    subst s
    dsimp only [counter_ops.resolve_gpu_by_pci_ops_loop.body]
    by_cases lt : i < 32#usize
    · rw [ite_eq_left lt]
      step as ⟨id, idx, atId⟩
      have extend : ids.val.take (i.val + 1) = ids.val.take i.val ++ [id] := by
        rw [List.take_succ_eq_append_getElem idx, atId]
      have mem : id ∈ ids.val := atId ▸ List.getElem_mem idx
      by_cases live : id ≠ core.num.U32.MAX
      case' pos =>
        apply cnt_spec_ite_pos (bne_iff_ne.mpr live)
        apply cnt_spec_bind_ok
        rcases reply : os.gpuPci id with ⟨rc, dom, b, s⟩
        by_cases err : rc ≠ 0#i32
        · apply cnt_spec_ite_pos (bne_iff_ne.mpr err)
          have first : ids.val.find? (pciFailed os) = some id := by
            rw [atId]
            exact first_hit _ _ _ idx prev (by rw [← atId]; simp [pciFailed, live, reply, err])
          rw [hz, bind_ok]
          apply (spec_ok _).mpr
          exact ⟨rfl, by simp [pciResult, first, reply]⟩
        apply cnt_spec_ite_neg (by simp [not_not.mp err])
        have good : pciFailed os id = false := by simp [pciFailed, reply, not_not.mp err]
        clear atId
        split_ifs <;> step*
        · have hit : pciHit os (d, bus, slot) id = true := by simp [pciHit, *]
          refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, fun _ => ⟨mem, hit⟩, by scalar_tac⟩
          · simp [i1_post, extend, List.find?_append, prev, good]
          · rw [x_post, i1_post, extend, count]
            simp [pciMatchCount, hit]
        all_goals have miss : pciHit os (d, bus, slot) id = false := by simp [pciHit, *]
      case' neg =>
        apply cnt_spec_ite_neg (mt bne_iff_ne.mp live)
        have good : pciFailed os id = false := by simp [pciFailed, not_not.mp live]
        have miss : pciHit os (d, bus, slot) id = false := by simp [pciHit, not_not.mp live]
        step*
      all_goals
        refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, saved, by scalar_tac⟩
        · simp [i1_post, extend, List.find?_append, prev, good]
        · rw [i1_post, extend, count]
          simp [pciMatchCount, miss]
    · rw [ite_eq_right lt]
      rw [List.take_of_length_le (show ids.val.length ≤ i.val by scalar_tac)] at prev count
      by_cases one : n = 1#usize
      · apply cnt_spec_ite_neg (by simp [one])
        obtain ⟨mem, hit⟩ := saved (by scalar_tac)
        have unique : pciMatchCount os ids.val (d, bus, slot) = 1 := by scalar_tac
        apply cnt_spec_bind_ok
        rcases reply : os.gpuInfo matched with ⟨rc, info⟩
        by_cases err : rc ≠ 0#i32
        · apply cnt_spec_ite_pos (bne_iff_ne.mpr err)
          rw [hz, bind_ok]
          apply (spec_ok _).mpr
          refine ⟨rfl, ?_⟩
          simp only [pciResult, prev, unique, ite_true]
          exact ⟨matched, mem, hit, by simp [reply, err]⟩
        apply cnt_spec_ite_neg (by simp [not_not.mp err])
        apply (spec_ok _).mpr
        refine ⟨rfl, ?_⟩
        simp only [pciResult, prev, unique, ite_true]
        exact ⟨matched, mem, hit, by simp [reply, not_not.mp err]⟩
      · apply cnt_spec_ite_pos (bne_iff_ne.mpr one)
        rw [hz, bind_ok]
        apply (spec_ok _).mpr
        have h : pciMatchCount os ids.val (d, bus, slot) ≠ 1 := by scalar_tac
        exact ⟨rfl,
          by simp [pciResult, prev, h]⟩
  · simp [pciMatchCount]

/-- The first failed PCI query takes precedence over the match count. A complete
scan must identify exactly one attached ID before querying its instance. -/
theorem resolve_gpu_by_pci_ops_spec (os : ContainerOs) (root : profiler_ops.RmIds)
    (ids : IdTable) (d : U32) (bus slot : U16) :
    counter_ops.resolve_gpu_by_pci_ops containerGpuInst os root ids d bus slot
      ⦃ r => r.2 = os ∧ r.1.2.1 = (-1)#i32 ∧
        pciResult os ids.val (d, bus, slot) r.1.1 r.1.2.1 r.1.2.2 r.2 ⦄ := by
  unfold counter_ops.resolve_gpu_by_pci_ops
  apply spec_bind (pci_scan os root ids d bus slot)
  rintro ⟨rc, info, t⟩ ⟨ht, post⟩
  exact (spec_ok _).mpr ⟨ht, rfl, post⟩

private noncomputable def presentIndices (os : ContainerOs) (cards : Cards) (limit : Nat) :=
  (List.range limit).filter fun i => cards.val[i]?.any (mountedCard os)

/-- The live prefix contains exactly the mounted indices in scan order. The
translated ordinal selects from its stable, strictly ordered permutation. -/
def ordinalSelection (os : ContainerOs) (root : profiler_ops.RmIds) (cards : Cards)
    (ordinal : U32) (fd : I32) (info : Info) (t : ContainerOs) : Prop :=
  ∃ (present sorted : Indices) (n target selected : Usize) (card : rm_proto.CardInfo),
    n.val ≤ 32 ∧ (present.val.take n.val).map UScalar.val = presentIndices os cards 32 ∧
    (n.val > 1 → os.pciOrder = true) ∧ SortedPrefix cards present sorted n.val ∧
    strictOrder cards sorted n.val ∧ visibleChoice os ordinal n = (0#i32, target) ∧
    target.val < n.val ∧ (sorted.val.take n.val)[target.val]? = some selected ∧
    cards.val[selected.val]? = some card ∧
    counter_ops.open_card containerGpuInst os root card = ok ((0#i32, fd, info), t)

private theorem ordinal_fd_conservation (os : ContainerOs) (root : profiler_ops.RmIds)
    (cards : Cards) (ordinal d : U32) (bus slot : U16) :
    counter_ops.resolve_card_ops containerGpuInst os root cards ordinal (false, d, bus, slot)
      ⦃ r => resolved os r.2 r.1.1 r.1.2.1 ∧
        (r.1.1 = 0#i32 → ordinalSelection os root cards ordinal r.1.2.1 r.1.2.2 r.2) ⦄ := by
  obtain ⟨_, hz, _⟩ := spec_imp_exists (repeat_u32 8#usize 0#u32)
  simp only [counter_ops.resolve_card_ops, counter_ops.resolve_card_ops_loop1]
  apply spec_bind (StorageProof.triple (core.array.repeat_spec 32#usize
    core.Usize.Insts.CoreCloneClone (fun y => by
      simp [core.Usize.Insts.CoreCloneClone.clone, Std.Do.Triple, Std.Do.WP.wp,
        Std.Do.PredTrans.apply]) 0#usize))
  intro initial _
  apply loop.spec_decr_nat (fun s => 32 - s.2.2.2.val)
    (fun ⟨s, a, n, i⟩ => s = os ∧ n.val ≤ i.val ∧ i.val ≤ 32 ∧
      (a.val.take n.val).map UScalar.val = presentIndices os cards i.val)
  · rintro ⟨s, a, n, i⟩ ⟨hs, hn, hi, hprefix⟩
    subst s
    dsimp only [counter_ops.resolve_card_ops_loop1.body]
    by_cases lt : i < 32#usize
    · rw [ite_eq_left lt]
      step as ⟨card, idx, atCard⟩
      have extend : presentIndices os cards (i.val + 1) =
          presentIndices os cards i.val ++ (if mountedCard os card then [i.val] else []) := by
        simp [presentIndices, List.range_succ, List.filter_append,
          List.getElem?_eq_getElem idx, ← atCard, List.filter_cons]
      by_cases valid : card.valid ≠ 0#u8
      case' pos =>
        apply cnt_spec_ite_pos (bne_iff_ne.mpr valid)
        rw [(minor_present_spec _ card.minor_number).choose_spec.1]
        apply cnt_spec_bind_ok
        by_cases neg : probeMinor os card.minor_number < 0#i32
        · apply cnt_spec_ite_pos neg
          rw [hz, bind_ok]
          exact (spec_ok _).mpr ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ (ne_of_lt neg),
            fun h => absurd h (ne_of_lt neg)⟩
        apply cnt_spec_ite_neg neg
        simp only [show n < 32#usize by scalar_tac, ite_true]
      case' neg => apply cnt_spec_ite_neg (mt bne_iff_ne.mp valid)
      all_goals step*
      all_goals try (split <;> step*)
      all_goals
        rw [i1_post, extend]
        simp_all [mountedCard, probeMinor]
        try omega
      rw [List.take_succ_eq_append_getElem (by simp; scalar_tac),
        List.take_set_of_le (by omega), List.getElem_set_self, hprefix]
      exact ⟨rfl, by omega⟩
    · rw [ite_eq_right lt]
      rw [show i.val = 32 by scalar_tac] at hprefix
      have hv : validIndices n.val a := by
        intro x hx
        have mem := List.mem_map_of_mem (f := UScalar.val) hx
        rw [hprefix] at mem
        exact List.mem_range.mp (List.mem_filter.mp mem).1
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
        intro table sorted
        apply spec_bind (unique_pci_keys_spec cards table n (hn.trans hi)
          (fun x hx => hv x (sorted.1.mem_iff.mp hx)) (sorted.2.2.2 hv))
        intro unique strict
        by_cases orderedKeys : strictOrder cards table n.val
        case neg =>
          apply cnt_spec_ite_neg (mt strict.mp orderedKeys)
          rw [hz, bind_ok]
          exact (spec_ok _).mpr ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ (show (-19)#i32 ≠ 0#i32 by decide), by simp⟩
        apply cnt_spec_ite_pos (strict.mpr orderedKeys)
      case' neg =>
        apply cnt_spec_ite_neg multi
        let table := a
        have sorted : SortedPrefix cards a table n.val :=
          ⟨.refl _, rfl, .refl _, fun _ p q hp hq => by scalar_tac⟩
        have orderedKeys : strictOrder cards table n.val := fun p q hp hq => by scalar_tac
        have mode : n.val > 1 → os.pciOrder = true := by scalar_tac
      all_goals
        apply spec_bind (visible_target_spec os ordinal n (hn.trans hi))
        rintro ⟨⟨rc, target⟩, t⟩ ⟨he, bound⟩
        dsimp only at bound
        have ht : t = os := congrArg Prod.snd he
        subst t
        by_cases err : rc ≠ 0#i32
        · apply cnt_spec_ite_pos (bne_iff_ne.mpr err)
          rw [hz, bind_ok]
          exact (spec_ok _).mpr ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ err, fun h => absurd h err⟩
        apply cnt_spec_ite_neg (c := (rc != 0#i32) = true) (by simp [not_not.mp err])
        apply spec_bind (lookup32 table target (lt_of_lt_of_le (bound (not_not.mp err)) (hn.trans hi)))
        intro selected atTarget
        by_cases bad : selected ≥ 32#usize
        · apply cnt_spec_ite_pos bad
          rw [hz, bind_ok]
          exact (spec_ok _).mpr ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ (show (-19)#i32 ≠ 0#i32 by decide), by simp⟩
        apply cnt_spec_ite_neg bad
        apply spec_bind (lookup32 cards selected (by scalar_tac))
        intro card atSelected
        obtain ⟨⟨⟨status, fd, info⟩, s⟩, opened, hr⟩ := spec_imp_exists (open_card_spec os root card)
        rw [opened, bind_ok]
        apply (spec_ok _).mpr
        refine ⟨hr, ?_⟩
        intro success
        dsimp only at success
        subst status
        have okTarget := bound (not_not.mp err)
        refine ⟨a, table, n, target, selected, card, hn.trans hi, hprefix, ?_, sorted, orderedKeys,
          ?_, okTarget, ?_, ?_, opened⟩
        · first | exact mode | exact fun _ => mode
        · simpa [not_not.mp err] using (congrArg Prod.fst he).symm
        · rw [List.getElem?_take_of_lt okTarget, List.getElem?_eq_getElem (by scalar_tac), atTarget]
        · rw [List.getElem?_eq_getElem (by scalar_tac), atSelected]
  · simp [presentIndices]

theorem resolve_card_ops_fd_conservation (os : ContainerOs) (root : profiler_ops.RmIds)
    (cards : Cards) (ordinal : U32) (has : Bool) (pci : Pci) :
    counter_ops.resolve_card_ops containerGpuInst os root cards ordinal (has, pci)
      ⦃ r => resolved os r.2 r.1.1 r.1.2.1 ∧
        (r.1.1 = 0#i32 → if has then
          cardMatchCount cards.val pci = 1 ∧ cardSelection os root cards pci 0#i32 r.1.2.1 r.1.2.2 r.2
        else ordinalSelection os root cards ordinal r.1.2.1 r.1.2.2 r.2) ⦄ := by
  cases has
  · exact ordinal_fd_conservation os root cards ordinal pci.1 pci.2.1 pci.2.2
  obtain ⟨⟨⟨rc, fd, info⟩, t⟩, eq, hr, selection⟩ :=
    spec_imp_exists (resolve_card_ops_pci_spec os root cards ordinal pci)
  rw [eq]
  apply (spec_ok _).mpr
  refine ⟨hr, ?_⟩
  intro success
  dsimp only at success
  subst rc
  split at selection
  · exact ⟨by assumption, selection⟩
  · simp at selection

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

/-- The legacy path either rejects the missing identity without querying IDs,
or returns the PCI resolver's result unchanged, including any error. -/
theorem resolve_gpu_legacy {O : Type} (inst : counter_ops.GpuOs O)
    (os checked after : O) (root : profiler_ops.RmIds) (ord : U32) (pciRc rc : I32)
    (pci : Pci) (cards : Cards)
    (cuda : inst.cuda_device_pci os ord = ok ((pciRc, pci), checked)) (hp : ¬ pciRc < 0#i32)
    (card : inst.rm_card_info checked root.fd = ok ((rc, cards), after))
    (err : rc ≠ 0#i32) (legacy : counter_ops.card_info_unsupported rc = ok true) :
    counter_ops.resolve_gpu_ops inst os root ord =
      if pciRc = 0#i32 then do
        let ((status, ids), s) ← inst.rm_gpu_ids after root
        if status != 0#i32 then
          ok ((status, (-1)#i32, Array.repeat 8#usize 0#u32, false), s)
        else
          let ((prc, fd, info), t) ←
            counter_ops.resolve_gpu_by_pci_ops inst s root ids pci.1 pci.2.1 pci.2.2
          ok ((prc, fd, info, decide (prc = 0#i32)), t)
      else ok (((-19)#i32, (-1)#i32, Array.repeat 8#usize 0#u32, false), after) := by
  obtain ⟨_, hz, rfl⟩ := spec_imp_exists (repeat_u32 8#usize 0#u32)
  unfold counter_ops.resolve_gpu_ops
  rw [cuda, bind_ok]
  refine (ite_eq_right hp).trans ?_
  rw [card, bind_ok]
  refine (ite_eq_right err).trans ?_
  rw [legacy, bind_ok, hz]
  simp only [ite_true, bind_ok]

private def matchedPci (os : ContainerOs) (root : profiler_ops.RmIds) (ordinal : U32)
    (fd : I32) (info : Info) (t : ContainerOs) : Prop :=
  let pci := os.cudaPci ordinal
  pci.1 = 0#i32 ∧
    if os.cardRc = 0#i32 then
      cardMatchCount os.cards.val pci.2 = 1 ∧
        cardSelection os root os.cards pci.2 0#i32 fd info t
    else
      os.gpuIds.val.find? (pciFailed os) = none ∧ pciMatchCount os os.gpuIds.val pci.2 = 1 ∧
        pciSelection os os.gpuIds.val pci.2 0#i32 fd info t

theorem resolve_gpu_ops_fd_conservation (os : ContainerOs) (root : profiler_ops.RmIds)
    (ordinal : U32) :
    counter_ops.resolve_gpu_ops containerGpuInst os root ordinal
      ⦃ r => resolved os r.2 r.1.1 r.1.2.1 (os.cardRc != 0#i32) ∧
        (r.1.2.2.2 = true ↔ r.1.1 = 0#i32 ∧ (os.cudaPci ordinal).1 = 0#i32) ∧
        (r.1.2.2.2 = true → matchedPci os root ordinal r.1.2.1 r.1.2.2.1 r.2) ∧
        (r.1.1 = 0#i32 → (os.cudaPci ordinal).1 ≠ 0#i32 →
          os.cardRc = 0#i32 ∧ ordinalSelection os root os.cards ordinal r.1.2.1 r.1.2.2.1 r.2) ⦄ := by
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
    simp only [hc, bne_self_eq_false]
    by_cases has : (os.cudaPci ordinal).1 = 0#i32
    · rw [decide_eq_true has]
      apply spec_bind (resolve_card_ops_fd_conservation os root os.cards ordinal true _)
      rintro ⟨⟨rc, fd, info⟩, s⟩ ⟨hr, selection⟩
      apply cnt_spec_ite_pos has
      apply (spec_ok _).mpr
      exact ⟨hr, by simp [has], by simpa [matchedPci, has, hc] using selection, by simp [has]⟩
    · rw [decide_eq_false has]
      apply spec_bind (resolve_card_ops_fd_conservation os root os.cards ordinal false _)
      rintro ⟨⟨rc, fd, info⟩, s⟩ ⟨hr, selection⟩
      apply cnt_spec_ite_neg has
      exact (spec_ok _).mpr ⟨hr, by simp [has], by simp, fun h _ => ⟨trivial, selection h⟩⟩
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
    by_cases has : (os.cudaPci ordinal).1 = 0#i32
    case neg =>
      apply cnt_spec_ite_neg has
      apply spec_bind (repeat_u32 _ _)
      intro _ _
      exact (spec_ok _).mpr ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ (show (-19)#i32 ≠ 0#i32 by decide),
        by simp⟩
    apply cnt_spec_ite_pos has
    apply cnt_spec_bind_ok
    by_cases hids : os.gpuIdsRc = 0#i32
    · apply cnt_spec_ite_neg (c := (os.gpuIdsRc != 0#i32) = true) (by simp [hids])
      apply spec_bind (resolve_gpu_by_pci_ops_spec os root os.gpuIds
        (os.cudaPci ordinal).2.1 (os.cudaPci ordinal).2.2.1 (os.cudaPci ordinal).2.2.2)
      rintro ⟨⟨rc, fd, info⟩, s⟩ ⟨hs, hf, selection⟩
      dsimp only at hs hf
      subst s fd
      apply (spec_ok _).mpr
      refine ⟨⟨rfl, le_rfl, le_rfl, ?_, fun _ => ⟨rfl, by simp⟩⟩, by simp [has], ?_, by simp [has]⟩
      · simp [acquired, hc]
      simp only [decide_eq_true_eq, matchedPci, has, hc, ite_false, true_and]
      intro success
      subst rc
      unfold pciResult at selection
      split at selection
      · rename_i id first
        have err := List.find?_some first
        simp only [pciFailed, Bool.and_eq_true, bne_iff_ne] at err
        exact absurd (congrArg Prod.fst selection).symm err.2
      · split at selection
        · exact ⟨by assumption, by assumption, selection⟩
        · simp at selection
    · apply cnt_spec_ite_pos (bne_iff_ne.mpr hids)
      apply spec_bind (repeat_u32 _ _)
      intro _ _
      exact (spec_ok _).mpr ⟨failed_resolved ⟨le_rfl, le_rfl, by simp⟩ hids, by simp [hids]⟩

private def releaseGpu (s : ContainerOs) (fd : I32) :=
  if fd ≥ 0#i32 then { s with closes := s.closes + 1 } else s

private theorem release_balanced {s t : ContainerOs} {fd : I32} {attached : Bool}
    (ho : s.opens ≤ t.opens) (hc : s.closes ≤ t.closes) (held : acquired s t fd attached) :
    balanced s (releaseGpu t fd) := by
  unfold acquired at held
  split at held
  · obtain ⟨rfl, rfl⟩ := held
    simp [releaseGpu, balanced]
  · rw [releaseGpu, ite_eq_left (show fd ≥ 0#i32 by scalar_tac)]
    unfold balanced
    dsimp only
    omega

/-- A busy client is untouched. Every failure preserves the client and balances
opens, closes and device handles. A failed subdevice allocation frees the
device at the pre-close descriptor count, including on the legacy path. -/
theorem client_subdevice_ops_fd_conservation
    (os : ContainerOs) (client : counter_ops.ClientState) (ordinal : U32) :
    counter_ops.client_subdevice_ops containerGpuInst os client ordinal ⦃ res =>
      os.opens ≤ res.2.1.opens ∧ os.closes ≤ res.2.1.closes ∧
      (res.1.2.2 = true ↔ res.1.1 = 0#i32 ∧
        ∃ info flag t, counter_ops.resolve_gpu_ops containerGpuInst os client.root ordinal =
          ok ((0#i32, res.2.2.gpu, info, flag), t) ∧ res.2.1 = addDevice t ∧
          matchedPci os client.root ordinal res.2.2.gpu info t) ∧
      (res.1.2.1 ≠ .None → res.1.1 = 0#i32) ∧
      (res.1.1 = 0#i32 →
        ∃ t, res.2.1 = addDevice t ∧ acquired os t res.2.2.gpu (os.cardRc != 0#i32)) ∧
      (res.1.1 ≠ 0#i32 → res.2.2 = client ∧ res.2.1.devices = os.devices ∧ balanced os res.2.1) ∧
      (client.gpu ≥ 0#i32 → res = (((-16)#i32, .None, false), os, client)) ∧
      (client.gpu < 0#i32 → ∀ fd info flag t,
        counter_ops.resolve_gpu_ops containerGpuInst os client.root ordinal =
          ok ((0#i32, fd, info, flag), t) →
        t.allocDevRc ≠ 0#i32 ∨ t.allocSubRc ≠ 0#i32 →
        res.1 = ((if t.allocDevRc ≠ 0#i32 then t.allocDevRc else t.allocSubRc), .None, false) ∧
        res.2.1 = releaseGpu (if t.allocDevRc ≠ 0#i32 then t else
          { t with frees := ({ client.root with parent := client.root.client, object := counter_ops.DEVICE },
            t.closes) :: t.frees }) fd ∧ res.2.2.gpu = client.gpu) ⦄ := by
  unfold counter_ops.client_subdevice_ops
  by_cases busy : client.gpu ≥ 0#i32
  · apply cnt_spec_ite_pos busy
    apply (spec_ok _).mpr
    have hne : ¬ client.gpu < 0#i32 := by scalar_tac
    simp [balanced, hne]
  apply cnt_spec_ite_neg busy
  obtain ⟨⟨⟨res_rc, gpu_fd, info, matched⟩, os3⟩, selected, ⟨dev, hop, hcl, ht, hf'⟩, flag, confirmed, _⟩ :=
    spec_imp_exists (resolve_gpu_ops_fd_conservation os client.root ordinal)
  rw [selected, bind_ok]
  dsimp only at dev hop hcl ht hf' flag confirmed
  have hmatch : matched = true ↔ res_rc = 0#i32 ∧
      matchedPci os client.root ordinal gpu_fd info os3 :=
    ⟨fun h => ⟨(flag.mp h).1, confirmed h⟩, fun h => flag.mpr ⟨h.1, h.2.1⟩⟩
  by_cases hrc : res_rc = 0#i32
  · apply cnt_spec_ite_neg (c := (res_rc != 0#i32) = true) (by simp [hrc])
    have held := ht hrc
    step as ⟨_, _, _⟩
    apply cnt_spec_bind_ok
    apply cnt_spec_bind_ok
    by_cases hdrc : os3.allocDevRc = 0#i32
    case' pos =>
      simp only [ite_eq_left hdrc]
      apply cnt_spec_ite_neg (c := (os3.allocDevRc != 0#i32) = true) (by simp [hdrc])
      step as ⟨_, _, _⟩
      apply cnt_spec_bind_ok
      by_cases hsrc : os3.allocSubRc = 0#i32
      · apply cnt_spec_ite_neg (c := (os3.allocSubRc != 0#i32) = true) (by simp [hsrc])
        apply (spec_ok _).mpr
        refine ⟨hop, hcl, ?_, fun _ => rfl, fun _ => ⟨os3, rfl, held⟩, fun h => absurd rfl h,
          fun h => absurd h busy, ?_⟩
        · subst res_rc
          dsimp only
          simpa using hmatch
        · rintro _ _ _ _ _ _ _ _ _ rfl
          simp [hdrc, hsrc]
      case' neg =>
        apply cnt_spec_ite_pos (bne_iff_ne.mpr hsrc)
        apply cnt_spec_bind_ok
    case' neg =>
      simp only [ite_eq_right hdrc]
      apply cnt_spec_ite_pos (bne_iff_ne.mpr hdrc)
    all_goals
      have bal := release_balanced hop hcl held
      by_cases owns : gpu_fd ≥ 0#i32
      case' pos =>
        apply cnt_spec_ite_pos owns
        apply cnt_spec_bind_ok
      case' neg => apply cnt_spec_ite_neg owns
      all_goals
        apply (spec_ok _).mpr
        simp only [releaseGpu, owns, ite_true, ite_false] at bal
        refine ⟨bal.1, bal.2.1, ?_, fun h => absurd rfl h, ?_, fun _ => ⟨rfl, dev, bal⟩,
          fun h => absurd h busy, ?_⟩
        · exact ⟨by simp, fun h => by have := h.1; contradiction⟩
        · intro h
          contradiction
        · rintro unbound _ _ _ _ _ rfl _ _ rfl _
          simp [releaseGpu, owns, hdrc, addDevice]
  · apply cnt_spec_ite_pos (bne_iff_ne.mpr hrc)
    have ⟨_, hbal⟩ := hf' hrc
    apply (spec_ok _).mpr
    refine ⟨hop, hcl, by simp [hrc], fun h => absurd rfl h, fun h => absurd h hrc,
      fun _ => ⟨rfl, dev, hop, hcl, hbal⟩, fun h => absurd h busy, ?_⟩
    simp [hrc]

/-- Universal FD conservation for `client_device_ops` with fully parameterized
    `allocDevRc`, `allocSubRc`, `topoRc` (exercising all post-acquire error branches
    non-vacuously, including PCI and pre-init CARD_INFO paths). -/
theorem client_device_ops_fd_conservation
    (os : ContainerOs) (client : counter_ops.ClientState) (ordinal : U32) :
    counter_ops.client_device_ops containerOsInst os client ordinal ⦃ res =>
      os.opens ≤ res.2.1.opens ∧ os.closes ≤ res.2.1.closes ∧
      (res.1.1 = 0#i32 →
        ∃ t, res.2.1 = addDevice t ∧ acquired os t res.2.2.gpu (os.cardRc != 0#i32)) ∧
      (res.1.1 ≠ 0#i32 →
        (res.2.2 = client ∧ res.2.1.opens - os.opens = res.2.1.closes - os.closes) ∨
        (∃ t, res.2.1 = addDevice t ∧ acquired os t res.2.2.gpu (os.cardRc != 0#i32))) ⦄ := by
  unfold counter_ops.client_device_ops
  apply spec_bind (client_subdevice_ops_fd_conservation os client ordinal)
  rintro ⟨⟨rc, sub, matched⟩, os1, client1⟩ ⟨hop, hcl, _, hsome, hok, herr, _, _⟩
  dsimp only at hsome hok herr
  cases sub with
  | none => exact (spec_ok _).mpr ⟨hop, hcl, hok, fun h => Or.inl ⟨(herr h).1, (herr h).2.2.2.2⟩⟩
  | some sub =>
    have hgpu := hok (hsome (by simp))
    apply cnt_spec_bind_ok
    by_cases htrc : os1.topoRc = 0#i32
    · apply cnt_spec_ite_neg (c := (os1.topoRc != 0#i32) = true) (by simp [htrc])
      exact (spec_ok _).mpr ⟨hop, hcl, (fun _ => hgpu), (fun h => absurd rfl h)⟩
    · apply cnt_spec_ite_pos (c := (os1.topoRc != 0#i32) = true) (bne_iff_ne.mpr htrc)
      exact (spec_ok _).mpr ⟨hop, hcl, (fun h => absurd h htrc), (fun _ => Or.inr hgpu)⟩

/-- Neither arm of mux_op can select the SM_PM_CTRL broadcast alias.
    The only writes to that selector are per physical TPC. -/
theorem mux_op_no_sm_broadcast (v : pma.Variant) (g m i off value mask : U32)
    (a : Array U32 32#usize)
    (chip : v = .Ada ∨ v = .Hopper ∨ v = .Gb100 ∨ v = .Gb202 ∨ v = .Gb20b)
    (required : U32) (selected : counter_ops.mux_op v (g,m,a) i required = ok (.Some (off,value,mask))) :
    off.val ≠ 0x424304 ∧ (v = .Ada → off.val ≠ 0x419b04) := by
  unfold counter_ops.mux_op at selected
  split at selected
  · change pma.pmm_unit_mux_write v i = _ at selected
    obtain ⟨_,eq,h⟩ := spec_imp_exists (PmStreamProof.pmm_unit_mux_write_spec v i)
    have same := eq.symm.trans selected
    simp at same
    exact (h _ _ _ same).1
  obtain ⟨group,_,selected⟩ := bind_success selected
  obtain ⟨o,_,selected⟩ := bind_success selected
  cases o with
  | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at selected
  | some t =>
    rcases t with ⟨x,y,z⟩
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,bind_ok] at selected
    obtain ⟨sel,_,selected⟩ := bind_success selected
    obtain ⟨_,eq,h⟩ := spec_imp_exists (PmStreamProof.pmm_tpc_mux_write_spec v x z sel)
    have same := eq.symm.trans selected
    simp at same
    obtain ⟨_,_,_,_,_,_,_,_,ada,physical⟩ := h _ _ _ same
    rcases chip with hv | hv
    · have := ada hv
      omega
    · have := (physical hv).1
      omega

/-- Once the CPU mapping and domains are gone the retry starts directly
    at the saved RM stage. Failure preserves the new cursor and channel. -/
theorem client_release_resume {O : Type} (inst : counter_ops.CounterOs O)
    (s t : O) (c : counter_ops.ClientState) (r : profiler_ops.RmIds)
    (ch : U32) (rc : I32) (next : U8)
    (idle : c.stream.streaming = false) (clean : c.stream.trigger_dirty = false)
    (empty : c.armed_count = 0#usize) (unmapped : c.mapping.address = 0#usize)
    (linear : c.mapping.linear = 0#u64) (done : c.programmed = .None)
    (channel : c.channel = .Some ch) (prof : counter_ops.client_profiler c.root = ok r)
    (step : inst.pm_stop s r ch c.release_remaining = ok (rc,t,next)) (bad : rc ≠ 0#i32) :
    counter_ops.client_release_ops inst s c =
      ok (rc,t,{ c with closing := true, release_remaining := next }) := by
  simp [counter_ops.client_release_ops,counter_ops.client_stop_periodic_ops,
    idle,clean,empty,unmapped,linear,done,channel,prof,step,i32_val_ne_zero bad]

end CountersFfiProof
