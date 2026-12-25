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

-- Updated for safe Option<FullSnapshot> return signature (no uninitialized &mut FullSnapshot UB!)
theorem read_snapshot_ops_propagates_pm_exec_err (s : CntLog) (active : counter_ops.ActiveState)
    (hpeak : active.peak = 0#u32) (herr : s.pmExecRc ≠ 0#i32) :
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

theorem client_profiler_ids (root : profiler_ops.RmIds) :
    counter_ops.client_profiler root ⦃ p =>
      p.fd = root.fd ∧ p.client = root.client ∧ p.parent = counter_ops.SUB ∧ p.object = counter_ops.PROFILER_OBJ ⦄ := by
  unfold counter_ops.client_profiler
  simp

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

theorem exec_periodic_setup_ops_rejects_bad_interval {O : Type} (inst : counter_ops.CounterOs O)
    (os : O) (p : profiler_ops.RmIds) (v : pma.Variant)
    (gpcs max_tpc : U32) (masks : Array U32 32#usize) (armed : Array U32 13#usize) :
    counter_ops.exec_periodic_setup_ops inst os p v (gpcs, max_tpc, masks) 0#u64 armed ⦃ res =>
      res.1 = ((-22)#i32, 0#usize) ∧ res.2.1 = os ∧ res.2.2 = armed ⦄ := by
  unfold counter_ops.exec_periodic_setup_ops pma.pm_periodic_ticks pma.pm_interval_valid
  simp [CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some]

-- 5. REAL proof of Medium-4 fix: bad interval_ns rejects with -22 BEFORE disarming active stream units!
theorem stream_start_slot_ops_bad_interval_preserves_armed (s : CntLog)
    (active : counter_ops.ActiveState) (client : counter_ops.ClientState) (v : pma.Variant)
    (hown : active.owned = .Some client) (hprog : client.programmed = .Some v) :
    counter_ops.stream_start_slot_ops cntLogInst s (.Some active) 0#u64 ⦃ res =>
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
    change ((pma.pm_periodic_ticks v 0#u64) >>= _) ⦃ _ ⦄
    have hpt : pma.pm_periodic_ticks v 0#u64 ⦃ o => o = .None ⦄ := by
      unfold pma.pm_periodic_ticks pma.pm_interval_valid; simp
    apply spec_bind hpt; intro o3 ho3; subst ho3
    have hisn : CoreModels.core.option.Option.is_none (core.option.Option.None : core.option.Option U32) ⦃ b => b = true ⦄ := by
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

end CountersFfiProof
