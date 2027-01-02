import Rupti.Extraction

open CoreModels Aeneas Aeneas.Std RustM WP rupti
namespace PmaProof

theorem is_discrete_dram_device_spec (v : core.option.Option pma.Variant)
    (integrated : core.option.Option U32) :
    pma.is_discrete_dram_device v integrated ⦃ b =>
      b = true ↔ match v with
        | .None => integrated = .Some 0#u32
        | .Some .Ga10b | .Some .Gb20b => False
        | .Some _ => integrated ≠ .Some 1#u32 ⦄ := by
  unfold pma.is_discrete_dram_device
  cases v <;> try rename_i v; cases v
  all_goals cases integrated <;> simp [global_simps]
  all_goals split <;>
    simp_all [global_simps, show (0#32#uscalar : U32).val = 0 by rfl,
      show (1#32#uscalar : U32).val = 1 by rfl]
  rfl

def broadcastSlots (i : U32) : U32 :=
  match i with
  | 0#uscalar => 4#u32
  | 1#uscalar => 511#u32
  | 2#uscalar => 1024#u32
  | 4#uscalar => 1024#u32
  | 3#uscalar => 512#u32
  | 5#uscalar => 4096#u32
  | _ => 0#u32

def tpcSlots (group : U32) : U32 :=
  match group with
  | 0#uscalar => 3#u32
  | 1#uscalar => 12#u32
  | 2#uscalar => 16#u32
  | 3#uscalar => 32#u32
  | 4#uscalar => 64#u32
  | 5#uscalar => 384#u32
  | _ => 0#u32

theorem pmm_unit_mux_slot_mask_exact (i : U32) :
    pma.pmm_unit_mux_slot_mask i = ok (broadcastSlots i) := by
  unfold pma.pmm_unit_mux_slot_mask broadcastSlots
  simp only [
    show 1#u32 <<< 10#i32 = ok 1024#u32 from rfl]
  split <;> first | rfl | (split <;> first | contradiction | rfl)

def muxSlots (v : pma.Variant) (i : U32) : U32 :=
  match v with
  | .Gb20b => if i = 3#u32 then 1024#u32 else broadcastSlots i
  | .Ampere | .Ga10x | .Ga10b =>
    if i = 4#u32 then 512#u32 else if i = 5#u32 then 512#u32 else broadcastSlots i
  | _ => broadcastSlots i

theorem mux_slots_exact (v : pma.Variant) (i : U32) :
    pma.mux_slots_for v i = ok (muxSlots v i) := by
  cases v <;> simp only [pma.mux_slots_for, muxSlots, pmm_unit_mux_slot_mask_exact]
  all_goals split_ifs <;> rfl

theorem pmm_tpc_mux_slot_mask_exact (group : U32) :
    pma.pmm_tpc_mux_slot_mask group = ok (tpcSlots group) := by
  unfold pma.pmm_tpc_mux_slot_mask tpcSlots
  simp only [bind_ok,
    show 1#u32 <<< 0#i32 = ok 1#u32 from rfl,
    show 1#u32 <<< 1#i32 = ok 2#u32 from rfl,
    show 1#u32 <<< 2#i32 = ok 4#u32 from rfl,
    show 1#u32 <<< 3#i32 = ok 8#u32 from rfl,
    show 1#u32 <<< 7#i32 = ok 128#u32 from rfl,
    show 1#u32 <<< 8#i32 = ok 256#u32 from rfl]
  split <;> try rfl
  split <;> first | contradiction | rfl

-- Counter positions in a FullSnapshot, indexed by the physical stream units.
def routed (armed muxes : U32) : U32 :=
  armed &&& muxes

theorem routed_exact (armed muxes : U32) :
    pma.routed_units armed muxes = ok (routed armed muxes) := by rfl

def armedCounters (u : U32) : U32 :=
  let sm := if u &&& 1#u32 != 0#u32 then 81#u32 else 0#u32
  let sm := if u &&& 2#u32 != 0#u32 then sm ||| 32#u32 else sm
  let sm := if u &&& 4#u32 != 0#u32 then sm ||| 128#u32 else sm
  let c := if u &&& 8#u32 != 0#u32 then sm ||| 2#u32 else sm
  let c := if u &&& 512#u32 != 0#u32 then c ||| 1544#u32 else c
  let c := if u &&& 1024#u32 != 0#u32 then c ||| 4#u32 else c
  if u &&& 4096#u32 != 0#u32 then c ||| 24576#u32 else c

def supported : pma.Variant → U32
  | .Gb100 | .Hopper | .Gb202 | .Ada => 0x66ff#u32
  | .Gb20b => 0xf7#u32
  | _ => 0#u32

theorem supported_exact (v : pma.Variant) :
    pma.pmm_supported_counter_mask v = ok (supported v) := by cases v <;> rfl

theorem single_pass_limits (v : pma.Variant) :
    supported v &&& 256#u32 = 0#u32 ∧
    supported v &&& 0xf9800#u32 = 0#u32 ∧
    (v = .Gb20b → supported v &&& 0x7e08#u32 = 0#u32) := by
  cases v <;> simp [supported] <;> decide

private theorem select_ok (p : Prop) [Decidable p] (a b : U32) :
    (if p then ok a else ok b) = ok (if p then a else b) := by split <;> rfl

theorem pmm_armed_counter_mask_exact (u : U32) :
    pma.pmm_armed_counter_mask u = ok (armedCounters u) := by
  simp only [pma.pmm_armed_counter_mask, lift, bind_ok, select_ok,
    show 1#u32 <<< 0#i32 = ok 1#u32 from rfl,
    show 1#u32 <<< 1#i32 = ok 2#u32 from rfl,
    show 1#u32 <<< 2#i32 = ok 4#u32 from rfl,
    show 1#u32 <<< 3#i32 = ok 8#u32 from rfl,
    show 1#u32 <<< 4#i32 = ok 16#u32 from rfl,
    show 1#u32 <<< 5#i32 = ok 32#u32 from rfl,
    show 1#u32 <<< 6#i32 = ok 64#u32 from rfl,
    show 1#u32 <<< 7#i32 = ok 128#u32 from rfl,
    show 1#u32 <<< 9#i32 = ok 512#u32 from rfl,
    show 1#u32 <<< 10#i32 = ok 1024#u32 from rfl,
    show 1#u32 <<< 12#i32 = ok 4096#u32 from rfl]
  rfl

theorem all_metrics_exact : cupti_ops.PM_ALL_METRICS = ok 1048575#u32 := by
  have h : cupti_ops.PM_ALL_METRICS ⦃ r => r = 1048575#u32 ⦄ := by
    unfold cupti_ops.PM_ALL_METRICS cupti_ops.PM_COUNTER_SLOTS
    step*
  obtain ⟨_, he, rfl⟩ := spec_imp_exists h
  exact he

theorem pmm_armed_counter_mask_limits :
    pma.pmm_armed_counter_mask 0#u32 = ok 0#u32 ∧
    pma.pmm_armed_counter_mask 8191#u32 = ok 0x66ff#u32 := by
  rw [pmm_armed_counter_mask_exact, pmm_armed_counter_mask_exact]
  constructor <;> rfl

def unitCounters (slot : U32) : U32 :=
  match slot with
  | 0#uscalar => 81#u32
  | 1#uscalar => 32#u32
  | 2#uscalar => 128#u32
  | 3#uscalar => 2#u32
  | 9#uscalar => 1544#u32
  | 10#uscalar => 4#u32
  | 12#uscalar => 24576#u32
  | _ => 0#u32

theorem pmm_unit_counter_mask_exact (slot : U32) :
    pma.pmm_unit_counter_mask slot = ok (unitCounters slot) := by
  unfold pma.pmm_unit_counter_mask unitCounters
  simp only [lift, bind_ok,
    show 1#u32 <<< 0#i32 = ok 1#u32 from rfl,
    show 1#u32 <<< 4#i32 = ok 16#u32 from rfl,
    show 1#u32 <<< 6#i32 = ok 64#u32 from rfl,
    show 1#u32 <<< 3#i32 = ok 8#u32 from rfl,
    show 1#u32 <<< 9#i32 = ok 512#u32 from rfl,
    show 1#u32 <<< 10#i32 = ok 1024#u32 from rfl,
    show 1#u32 <<< 2#i32 = ok 4#u32 from rfl,
    show 1#u32 <<< 13#i32 = ok 8192#u32 from rfl,
    show 1#u32 <<< 14#i32 = ok 16384#u32 from rfl]
  split <;> first | rfl | (split <;> first | contradiction | rfl)

def noFailure : pma.SlotFailure := ⟨0#i32, 0#u32, false⟩

instance : Inhabited pma.SlotFailure := ⟨noFailure⟩

theorem no_failure_exact : pma.SlotFailure.none = ok noFailure := by rfl

def failureRank (f : pma.SlotFailure) : U8 :=
  if f.rc = 0#i32 then 0#u8
  else if f.ioctl then
    if f.rc = (-16)#i32 ∨ f.rc = (-11)#i32 then 3#u8 else 2#u8
  else 1#u8

theorem pmm_failure_rank_exact (f : pma.SlotFailure) :
    pma.pmm_failure_rank f = ok (failureRank f) := by
  unfold pma.pmm_failure_rank failureRank
  split_ifs <;> first | rfl | tauto

def preferFailure (a b : pma.SlotFailure) : pma.SlotFailure :=
  if failureRank b > failureRank a ∨
      (failureRank b = failureRank a ∧ failureRank b > 0#u8 ∧ b.seq < a.seq)
  then b else a

theorem pmm_prefer_error_exact (a b : pma.SlotFailure) :
    pma.pmm_prefer_failure a b = ok (preferFailure a b) := by
  simp only [pma.pmm_prefer_failure, pmm_failure_rank_exact, bind_ok, preferFailure]
  split_ifs <;> first | rfl | tauto

theorem pmm_prefer_failure_earlier (a b : pma.SlotFailure)
    (tie : failureRank a = failureRank b) (positive : failureRank b > 0#u8)
    (earlier : b.seq < a.seq) :
    pma.pmm_prefer_failure a b = ok b := by
  simp only [pmm_prefer_error_exact, preferFailure, tie, positive, earlier, and_self, or_true, ite_true]

def errorStep (required armed : U32) (errors : Array pma.SlotFailure 13#usize) (missing : U32)
    (best : pma.SlotFailure) (s : Nat) : pma.SlotFailure :=
  if armed &&& (⟨1#32 <<< s⟩ : U32) = 0#u32 ∧
      (required = 0#u32 ∨ unitCounters ⟨BitVec.ofNat 32 s⟩ &&& missing ≠ 0#u32)
    then preferFailure best errors.val[s]! else best

private theorem programming_loop_exact (required armed : U32) (errors : Array pma.SlotFailure 13#usize)
    (missing : U32) (best : pma.SlotFailure) (s : U32) :
    pma.pmm_programming_error_loop required armed errors missing best s =
      ok ((List.range' s.val (13 - s.val)).foldl (errorStep required armed errors missing) best) := by
  unfold pma.pmm_programming_error_loop
  rw [loop.eq_def]
  by_cases h : s < 13#u32
  · have sh : 1#u32 <<< s = ok (⟨1#32 <<< s.val⟩ : U32) := by
      simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
      split
      · rfl
      · scalar_tac
    have hc : (UScalar.cast .Usize s).val = s.val := by scalar_tac
    have idx : Array.index_usize errors (UScalar.cast .Usize s) ⦃ x => x = errors.val[s.val]! ⦄ := by
      step*; simp_all [global_simps]
    obtain ⟨_, idx, rfl⟩ := spec_imp_exists idx
    have inc : (s + 1#u32) ⦃ j => j.val = s.val + 1 ⦄ := by step*
    obtain ⟨j, inc, hj⟩ := spec_imp_exists inc
    have step : pma.pmm_programming_error_loop.body required armed errors missing best s =
        ok (.cont (errorStep required armed errors missing best s.val, j)) := by
      have hs : (⟨BitVec.ofNat 32 s.val⟩ : U32) = s := by cases s; simp [UScalar.val]
      simp only [pma.pmm_programming_error_loop.body, h, ite_true, sh, lift, bind_ok,
        pmm_unit_counter_mask_exact, bne_iff_ne, idx, pmm_prefer_error_exact, inc, errorStep, hs]
      split_ifs <;> simp only [bind_ok] <;> tauto
    have rem : 13 - s.val = (13 - j.val) + 1 := by scalar_tac
    rw [rem, List.range'_succ, List.foldl_cons]
    simp only [step, bind_ok]
    rw [← hj]
    exact programming_loop_exact required armed errors missing _ j
  · have rem : 13 - s.val = 0 := by scalar_tac
    simp [pma.pmm_programming_error_loop.body, h, rem]
termination_by 13 - s.val
decreasing_by scalar_tac

def programmingError (required armed : U32) (errors : Array pma.SlotFailure 13#usize) (fallback : I32) : I32 :=
  let best := (List.range' 0 13).foldl
    (errorStep required armed errors (required &&& ~~~(armedCounters armed))) noFailure
  if best.ioctl then best.rc else fallback

theorem pmm_programming_error_exact (required armed : U32) (errors : Array pma.SlotFailure 13#usize)
    (fallback : I32) :
    pma.pmm_programming_error required armed errors fallback =
      ok (programmingError required armed errors fallback) := by
  simp only [pma.pmm_programming_error, pmm_armed_counter_mask_exact, lift, bind_ok,
    no_failure_exact, programming_loop_exact, programmingError, show (0#u32).val = 0 from rfl, Nat.sub_zero]
  split <;> rfl

-- With every unit except DRAM armed, only slot 9 contributes.
theorem pmm_programming_error_dram (errors : Array pma.SlotFailure 13#usize) :
    pma.pmm_programming_error 8#u32 7679#u32 errors (-95)#i32 =
      ok (let f := preferFailure noFailure errors.val[9]!
          if f.ioctl then f.rc else (-95)#i32) := by
  rw [pmm_programming_error_exact]
  rfl

theorem pmm_dram_ioctl_and_rejection (errors : Array pma.SlotFailure 13#usize) :
    (errors.val[9]! = ⟨(-5)#i32, 1#u32, true⟩ →
      pma.pmm_programming_error 8#u32 7679#u32 errors (-95)#i32 = ok (-5)#i32) ∧
    (errors.val[9]! = ⟨(-95)#i32, 1#u32, false⟩ →
      pma.pmm_programming_error 8#u32 7679#u32 errors (-95)#i32 = ok (-95)#i32) := by
  constructor <;> intro h <;> rw [pmm_programming_error_dram, h] <;> rfl

theorem pmm_programming_error_no_units (errors : Array pma.SlotFailure 13#usize) :
    pma.pmm_programming_error 8#u32 0#u32 errors (-5)#i32 =
      ok (let f := preferFailure noFailure errors.val[9]!
          if f.ioctl then f.rc else (-5)#i32) := by
  rw [pmm_programming_error_exact]
  rfl

theorem pmm_unsupported_ioctl_vs_rejection (errors : Array pma.SlotFailure 13#usize)
    (seq : U32) (ioctl : Bool) (h : errors.val[9]! = ⟨(-95)#i32, seq, ioctl⟩) :
    pma.pmm_programming_error 8#u32 0#u32 errors (-5)#i32 =
      ok (if ioctl then (-95)#i32 else (-5)#i32) := by
  rw [pmm_programming_error_no_units, h]
  cases ioctl <;> rfl

private theorem dram_sm_fold (errors : Array pma.SlotFailure 13#usize) :
    programmingError 9#u32 7678#u32 errors (-95)#i32 =
      (let f := preferFailure (preferFailure noFailure errors.val[0]!) errors.val[9]!
       if f.ioctl then f.rc else (-95)#i32) := by rfl

private theorem sm_fold (errors : Array pma.SlotFailure 13#usize) :
    programmingError 1#u32 7678#u32 errors (-95)#i32 =
      (let f := preferFailure noFailure errors.val[0]!
       if f.ioctl then f.rc else (-95)#i32) := by rfl

theorem pmm_dram_mux_before_sm_unit (errors : Array pma.SlotFailure 13#usize)
    (sm : errors.val[0]! = ⟨(-5)#i32, 2#u32, true⟩)
    (dram : errors.val[9]! = ⟨(-13)#i32, 1#u32, true⟩) :
    pma.pmm_programming_error 9#u32 7678#u32 errors (-95)#i32 = ok (-13)#i32 ∧
    pma.pmm_programming_error 1#u32 7678#u32 errors (-95)#i32 = ok (-5)#i32 := by
  rw [pmm_programming_error_exact, pmm_programming_error_exact, dram_sm_fold, sm_fold, sm, dram]
  exact ⟨rfl, rfl⟩

theorem pmm_retryable_priority (prior : pma.SlotFailure) (seq : U32)
    (lower : failureRank prior < 3#u8) :
    pma.pmm_prefer_failure prior ⟨(-16)#i32, seq, true⟩ = ok ⟨(-16)#i32, seq, true⟩ ∧
    pma.pmm_prefer_failure prior ⟨(-11)#i32, seq, true⟩ = ok ⟨(-11)#i32, seq, true⟩ := by
  constructor <;> rw [pmm_prefer_error_exact, preferFailure] <;> split
  all_goals first | rfl | (rename_i h; exact False.elim (h (Or.inl lower)))

theorem default_metric_program (base profile tag i : U32) :
    pma.pmm_metric_program_write base profile tag i =
      pma.pmm_metric_program_write_for .Gb202 base profile tag i := by
  rfl

theorem sm0_active_signal (v : pma.Variant)
    (chip : v = .Gb202 ∨ v = .Gb20b ∨ v = .Gb100 ∨ v = .Hopper ∨ v = .Ada) :
    pma.metric_value v (0#32#uscalar) 0x3f5#u32 (17#32#uscalar) = ok 0x00171d1c#u32 ∧
    pma.metric_value v (0#32#uscalar) 0x3f5#u32 (21#32#uscalar) = ok 0x1b1a1918#u32 := by
  unfold pma.metric_value
  rcases chip with rfl | rfl | rfl | rfl | rfl <;> simp [pma.watchbus]

theorem sm0_program_word (v : pma.Variant) (base : U32)
    (chip : v = .Gb202 ∨ v = .Gb20b ∨ v = .Gb100 ∨ v = .Hopper ∨ v = .Ada)
    (aligned : base &&& 3#u32 = 0#u32) (bound : base.val + 0x130 ≤ 4294967295) :
    pma.pmm_metric_program_write_for v base (0#32#uscalar) 0x3f5#u32 (17#32#uscalar)
      ⦃ r => ∃ off, r = .Some (off, 0x00171d1c#u32) ∧ off.val = base.val + 0x40 ⦄ := by
  unfold pma.pmm_metric_program_write_for
  simp [aligned, lift, (sm0_active_signal v chip).1, global_simps]
  step*
  all_goals simp_all [core.num.U32.MAX, U32.rMax,
    show (0#32#uscalar : U32).val = 0 by rfl, show (17#32#uscalar : U32).val = 17 by rfl]
  omega

theorem ada_periodic_signals :
    pma.watchbus .Ada (1#32#uscalar) 0x3f6#u32 = ok (0x72625242#u32,0#u32,0#u32,0#u32) ∧
    pma.watchbus .Ada (2#32#uscalar) 0x3f7#u32 = ok (0x79787776#u32,0x7d7c7b7a#u32,0x7f7e#u32,0#u32) ∧
    pma.watchbus .Ada (3#32#uscalar) 0x3f8#u32 = ok (0x6f5f4f3f#u32,0#u32,0#u32,0#u32) ∧
    pma.watchbus .Ada (8#32#uscalar) 0x54f#u32 = ok (0x1716#u32,0#u32,0#u32,0#u32) ∧
    pma.watchbus .Ada (9#32#uscalar) 0x551#u32 = ok (0x59585756#u32,0x17#u32,0#u32,0#u32) ∧
    pma.watchbus .Ada (11#32#uscalar) 0x3f3#u32 = ok (0x1a34#u32,0#u32,0#u32,0#u32) := by
  simp [pma.watchbus]

theorem ada_mux :
    pma.pmm_unit_mux_write .Ada 1#u32 = ok .None ∧
    pma.pmm_unit_mux_write .Ada 2#u32 = ok (.Some (0x17e350#u32,1#u32,0x7ff#u32)) ∧
    pma.pmm_unit_mux_write .Ada 3#u32 = ok (.Some (0x9a01e0#u32,0xe1#u32,0xff1#u32)) ∧
    pma.pmm_unit_mux_write .Ada 5#u32 = ok (.Some (0x884f4#u32,0x800001cb#u32,0x800003ff#u32)) := by
  repeat' constructor

theorem tensor_mux :
    pma.sm_mux .Ada (3#32#uscalar) = ok 0x0080ff80#u32 ∧
    pma.sm_mux .Gb100 (3#32#uscalar) = ok 0x8080fe80#u32 ∧
    pma.sm_mux .Hopper (3#32#uscalar) = ok 0x8080ff80#u32 := by
  simp [pma.sm_mux]
  decide

theorem datacenter_sm_mux (v : pma.Variant) (chip : v = .Gb100 ∨ v = .Hopper) :
    pma.sm_mux v (0#32#uscalar) = ok 0x80808081#u32 ∧
    pma.sm_mux v (1#32#uscalar) = ok 0x80808280#u32 ∧
    pma.sm_mux v (2#32#uscalar) = ok 0x80b18080#u32 ∧
    pma.sm_mux v (4#32#uscalar) = ok 0x80808086#u32 ∧
    pma.pmm_unit_mux_write v (1#32#uscalar) =
      ok .None := by
  rcases chip with rfl | rfl <;> simp [pma.sm_mux, pma.pmm_unit_mux_write] <;> decide

theorem datacenter_signals (v : pma.Variant) (chip : v = .Gb100 ∨ v = .Hopper) :
    pma.watchbus v (1#32#uscalar) 0x3f6#u32 = ok (0x74645444#u32,0#u32,0#u32,0#u32) ∧
    pma.watchbus v (2#32#uscalar) 0x3f7#u32 = ok (0x79787776#u32,0x7d7c7b7a#u32,0x7f7e#u32,0#u32) ∧
    pma.watchbus v (3#32#uscalar) 0x3f8#u32 = ok (0x6f5f4f3f#u32,0#u32,0#u32,0#u32) ∧
    pma.watchbus v (8#32#uscalar) 0x54f#u32 = ok (0x1716#u32,0#u32,0#u32,0#u32) ∧
    pma.watchbus v (9#32#uscalar) 0x551#u32 = ok (0x19181716#u32,0x1c#u32,0#u32,0#u32) ∧
    pma.watchbus v (10#32#uscalar) 0x552#u32 = ok (0x1c#u32,0#u32,0#u32,0#u32) := by
  rcases chip with rfl | rfl <;> simp [pma.watchbus]

theorem sys_directions (tag : U32) :
    pma.watchbus .Gb100 (11#32#uscalar) tag = ok (0x1617#u32,0#u32,0#u32,0#u32) ∧
    pma.watchbus .Hopper (11#32#uscalar) tag = ok (0x3938#u32,0#u32,0#u32,0#u32) := by
  simp [pma.watchbus]

theorem gb100_peripheral_selectors :
    pma.pmm_unit_mux_write .Gb100 (2#32#uscalar) = ok (.Some (0x1c6350#u32,0x21#u32,0x1fff#u32)) ∧
    pma.pmm_unit_mux_write .Gb100 (3#32#uscalar) = ok (.Some (0x9a01e0#u32,0x561#u32,0x1ff1#u32)) ∧
    pma.pmm_unit_mux_write .Gb100 (4#32#uscalar) = ok (.Some (0x1c6378#u32,0x0#u32,0xfe0#u32)) ∧
    pma.pmm_unit_mux_write .Gb100 (5#32#uscalar) = ok (.Some (0xe6e0b4#u32,0x108#u32,0x17f#u32)) ∧
    pma.pmm_unit_mux_write .Gb100 (6#32#uscalar) = ok .None := by
  simp [pma.pmm_unit_mux_write]

theorem hopper_peripheral_selectors :
    pma.pmm_unit_mux_write .Hopper (2#32#uscalar) = ok (.Some (0x17e350#u32,0x1#u32,0x7ff#u32)) ∧
    pma.pmm_unit_mux_write .Hopper (3#32#uscalar) = ok (.Some (0x9a01e0#u32,0x5a1#u32,0xff1#u32)) ∧
    pma.pmm_unit_mux_write .Hopper (4#32#uscalar) = ok (.Some (0x17e378#u32,0x0#u32,0x7e0#u32)) := by
  simp [pma.pmm_unit_mux_write]

theorem gb20b_selectors :
    pma.pmm_unit_mux_write .Gb20b 2#u32 = ok (.Some (0x1c6350#u32,0x21#u32,0x1fff#u32)) ∧
    pma.pmm_unit_mux_write .Gb20b 3#u32 = ok (.Some (0x1c6378#u32,0#u32,0xfe0#u32)) := by
  constructor <;> rfl

private def tailSignals : pma.Variant → U32
  | .Hopper | .Gb100 => 0x7f7e#u32
  | _ => 0x9493#u32

theorem l1_inputs (v : pma.Variant)
    (chip : v = .Hopper ∨ v = .Gb100 ∨ v = .Gb202 ∨ v = .Gb20b) :
    pma.metric_value v (2#32#uscalar) 0x3f7#u32 (13#32#uscalar) = ok 0xc10001f#u32 ∧
    pma.metric_value v (2#32#uscalar) 0x3f7#u32 (14#32#uscalar) = ok 0xc38001f#u32 ∧
    pma.metric_value v (2#32#uscalar) 0x3f7#u32 (19#32#uscalar) = ok (tailSignals v) := by
  unfold pma.metric_value
  rcases chip with rfl | rfl | rfl | rfl <;> simp [pma.watchbus,pma.metric_control,tailSignals] <;> exact ⟨rfl,rfl⟩

theorem stall_inputs (v : pma.Variant) (p tag : U32)
    (chip : v = .Hopper ∨ v = .Gb100)
    (metric : p = (5#32#uscalar : U32) ∨ p = (6#32#uscalar : U32) ∨ p = (7#32#uscalar : U32)) :
    pma.metric_value v p tag (13#32#uscalar) = ok 0xc10001f#u32 ∧
    pma.metric_value v p tag (14#32#uscalar) = ok 0xc38001f#u32 ∧
    pma.metric_value v p tag (15#32#uscalar) = ok 0xc60001f#u32 ∧
    pma.metric_value v p tag (16#32#uscalar) = ok 0#u32 := by
  unfold pma.metric_value
  rcases chip with rfl | rfl <;> rcases metric with rfl | rfl | rfl <;>
    simp [pma.watchbus,pma.metric_control] <;> split <;> simp_all [show (5#32#uscalar : U32).val = 5 by rfl,
      show (6#32#uscalar : U32).val = 6 by rfl, show (7#32#uscalar : U32).val = 7 by rfl] <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem datacenter_stall_words (v : pma.Variant) (chip : v = .Hopper ∨ v = .Gb100) :
    pma.watchbus v (6#32#uscalar) 0x3fb#u32 =
      ok (0x43424140#u32,0x52515044#u32,0x61605453#u32,0x646362#u32) ∧
    pma.watchbus v (7#32#uscalar) 0x3fc#u32 =
      ok (0x39383736#u32,0x4847463a#u32,0x57564a49#u32,0x5a5958#u32) ∧
    pma.watchbus v (5#32#uscalar) 0x3fd#u32 =
      ok (0x3e3d3c3b#u32,0x4d4c4b3f#u32,0x5c5b4f4e#u32,0x5f5e5d#u32) ∧
    pma.watchbus v (7#32#uscalar) 0x3fe#u32 =
      ok (0x39383736#u32,0x4847463a#u32,0x57564a49#u32,0x5a5958#u32) := by
  rcases chip with rfl | rfl <;> simp [pma.watchbus]

theorem long_scoreboard_words :
    pma.watchbus .Hopper (5#32#uscalar) 0x3fa#u32 =
      ok (0x43424140#u32,0x52515044#u32,0x61605453#u32,0x646362#u32) ∧
    pma.watchbus .Gb100 (5#32#uscalar) 0x3fa#u32 =
      ok (0x3e3d3c3b#u32,0x4d4c4b3f#u32,0x5c5b4f4e#u32,0x5f5e5d#u32) := by
  simp [pma.watchbus]

theorem one_tpc_mask (v : pma.Variant) (g m : U32) (a : Array U32 32#usize)
    (t : U32 × U32 × U32)
    (first : pma.pmm_stream_tpc_slot g m a 0#u32 = ok (.Some t))
    (missing : pma.pmm_stream_tpc_slot g m a 1#u32 = ok .None) :
    pma.topology_counter_mask v g m a 0x160f#u32 = ok (supported v &&& 0x667d#u32) := by
  cases v <;> simp [pma.topology_counter_mask, pma.stream_routes, first, missing,
    CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some,
    pmm_tpc_mux_slot_mask_exact, lift, supported_exact, pmm_armed_counter_mask_exact] <;> rfl

theorem sm0_cpol_controls (v : pma.Variant)
    (chip : v = .Gb202 ∨ v = .Gb20b ∨ v = .Gb100 ∨ v = .Hopper ∨ v = .Ada) :
    pma.metric_value v (0#32#uscalar) 0x3f5#u32 (10#32#uscalar) = ok 0x08000000#u32 ∧
    pma.metric_value v (0#32#uscalar) 0x3f5#u32 (13#32#uscalar) = ok 0x0c10003f#u32 ∧
    pma.metric_value v (0#32#uscalar) 0x3f5#u32 (14#32#uscalar) = ok 0x02080001#u32 ∧
    pma.metric_value v (0#32#uscalar) 0x3f5#u32 (18#32#uscalar) = ok 0xff00#u32 := by
  unfold pma.metric_value
  rcases chip with rfl | rfl | rfl | rfl | rfl <;> simp [pma.watchbus,pma.metric_control] <;> exact ⟨rfl,rfl⟩

-- Periodic metrics 4 (tensor sum), 5 and 2 each map to their own slot masks;
-- metric 5 is supported, not excluded.
theorem periodic_metric_slot_masks :
    pma.periodic_metric_slot_mask 4#u32 = ok 2#u32 ∧
    pma.periodic_metric_slot_mask 5#u32 = ok 18#u32 ∧
    pma.periodic_metric_slot_mask 2#u32 = ok 32#u32 := by
  refine ⟨rfl, ?_, rfl⟩
  unfold pma.periodic_metric_slot_mask pma.metric_slot_mask
  simp only [show (1#u32 <<< 1#i32 : RustM U32) = ok 2#u32 from rfl,
    show (1#u32 <<< 4#i32 : RustM U32) = ok 16#u32 from rfl, bind_ok]
  rfl

def comboSlots (code : U32) : U32 :=
  match code with
  | 6#uscalar => 9#u32
  | 7#uscalar => 6#u32
  | _ => tpcSlots code

theorem mux_combo_slot_mask_exact (code : U32) :
    counter_ops.mux_combo_slot_mask code = ok (comboSlots code) := by
  unfold counter_ops.mux_combo_slot_mask comboSlots
  simp only [pmm_tpc_mux_slot_mask_exact, bind_ok,
    show 1#u32 <<< 0#i32 = ok 1#u32 from rfl,
    show 1#u32 <<< 1#i32 = ok 2#u32 from rfl,
    show 1#u32 <<< 2#i32 = ok 4#u32 from rfl,
    show 1#u32 <<< 3#i32 = ok 8#u32 from rfl]
  split <;> first | rfl | (split <;> first | contradiction | rfl)

theorem comboSlots_fallthrough (x : U32)
    (h6 : x ≠ 6#uscalar) (h7 : x ≠ 7#uscalar) (h0 : x ≠ 0#uscalar)
    (h1 : x ≠ 1#uscalar) (h2 : x ≠ 2#uscalar) (h3 : x ≠ 3#uscalar)
    (h4 : x ≠ 4#uscalar) (h5 : x ≠ 5#uscalar) : comboSlots x = 0#u32 := by
  unfold comboSlots tpcSlots
  split
  · exact absurd rfl h6
  · exact absurd rfl h7
  · split
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl h3
    · exact absurd rfl h4
    · exact absurd rfl h5
    · rfl

theorem mux_combo_slot_mask_bounds (code : U32) :
    counter_ops.mux_combo_slot_mask code ⦃ m => m.val ≤ 384 ∧
      (code.val = 6 → m.val = 9) ∧ (code.val = 7 → m.val = 6) ⦄ := by
  rw [mux_combo_slot_mask_exact]
  rw [spec_ok]
  cases code with
  | mk bv =>
    by_cases h6 : bv.toNat = 6
    · have hbv : bv = (6 : BitVec UScalarTy.U32.numBits) := BitVec.eq_of_toNat_eq h6
      rw [hbv]
      show ((9#u32 : U32).val ≤ 384) ∧ ((6#u32 : U32).val = 6 → (9#u32 : U32).val = 9) ∧
        ((6#u32 : U32).val = 7 → (9#u32 : U32).val = 6)
      exact ⟨by decide, fun _ => by decide, fun h => absurd h (by decide)⟩
    · by_cases h7 : bv.toNat = 7
      · have hbv : bv = (7 : BitVec UScalarTy.U32.numBits) := BitVec.eq_of_toNat_eq h7
        rw [hbv]
        show ((6#u32 : U32).val ≤ 384) ∧ ((7#u32 : U32).val = 6 → (6#u32 : U32).val = 9) ∧
          ((7#u32 : U32).val = 7 → (6#u32 : U32).val = 6)
        exact ⟨by decide, fun h => absurd h (by decide), fun _ => by decide⟩
      · have hne6 : (bv#uscalar : U32) ≠ 6#uscalar := by
          intro heq
          have hb : bv = (6 : BitVec UScalarTy.U32.numBits) := by
            cases heq
            rfl
          exact h6 (by rw [hb]; rfl)
        have hne7 : (bv#uscalar : U32) ≠ 7#uscalar := by
          intro heq
          have hb : bv = (7 : BitVec UScalarTy.U32.numBits) := by
            cases heq
            rfl
          exact h7 (by rw [hb]; rfl)
        have hval : (bv#uscalar : U32).val = bv.toNat := rfl
        have hnot6 : (bv#uscalar : U32).val ≠ 6 := by rw [hval]; exact h6
        have hnot7 : (bv#uscalar : U32).val ≠ 7 := by rw [hval]; exact h7
        have hval6 : (bv#uscalar : U32).val = bv.toNat := rfl
        by_cases hle : bv.toNat ≤ 5
        · have : bv.toNat = 0 ∨ bv.toNat = 1 ∨ bv.toNat = 2 ∨ bv.toNat = 3 ∨
              bv.toNat = 4 ∨ bv.toNat = 5 := by omega
          rcases this with h0 | h1 | h2 | h3 | h4 | h5
          · have hb : bv = (0 : BitVec UScalarTy.U32.numBits) := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
            rw [hb]; simp [comboSlots, tpcSlots]; decide
          · have hb : bv = (1 : BitVec UScalarTy.U32.numBits) := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
            rw [hb]; simp [comboSlots, tpcSlots]; decide
          · have hb : bv = (2 : BitVec UScalarTy.U32.numBits) := BitVec.eq_of_toNat_eq (by rw [h2]; rfl)
            rw [hb]; simp [comboSlots, tpcSlots]; decide
          · have hb : bv = (3 : BitVec UScalarTy.U32.numBits) := BitVec.eq_of_toNat_eq (by rw [h3]; rfl)
            rw [hb]; simp [comboSlots, tpcSlots]; decide
          · have hb : bv = (4 : BitVec UScalarTy.U32.numBits) := BitVec.eq_of_toNat_eq (by rw [h4]; rfl)
            rw [hb]; simp [comboSlots, tpcSlots]; decide
          · have hb : bv = (5 : BitVec UScalarTy.U32.numBits) := BitVec.eq_of_toNat_eq (by rw [h5]; rfl)
            rw [hb]; simp [comboSlots, tpcSlots]; decide
        · have hge : 8 ≤ bv.toNat := by omega
          have hne0 : (bv#uscalar : U32) ≠ 0#uscalar := by
            intro heq
            have hb : bv = (0 : BitVec UScalarTy.U32.numBits) := by
              cases heq
              rfl
            have hto : bv.toNat = 0 := by rw [hb]; rfl
            omega
          have hne1 : (bv#uscalar : U32) ≠ 1#uscalar := by
            intro heq
            have hb : bv = (1 : BitVec UScalarTy.U32.numBits) := by
              cases heq
              rfl
            have hto : bv.toNat = 1 := by rw [hb]; rfl
            omega
          have hne2 : (bv#uscalar : U32) ≠ 2#uscalar := by
            intro heq
            have hb : bv = (2 : BitVec UScalarTy.U32.numBits) := by
              cases heq
              rfl
            have hto : bv.toNat = 2 := by rw [hb]; rfl
            omega
          have hne3 : (bv#uscalar : U32) ≠ 3#uscalar := by
            intro heq
            have hb : bv = (3 : BitVec UScalarTy.U32.numBits) := by
              cases heq
              rfl
            have hto : bv.toNat = 3 := by rw [hb]; rfl
            omega
          have hne4 : (bv#uscalar : U32) ≠ 4#uscalar := by
            intro heq
            have hb : bv = (4 : BitVec UScalarTy.U32.numBits) := by
              cases heq
              rfl
            have hto : bv.toNat = 4 := by rw [hb]; rfl
            omega
          have hne5 : (bv#uscalar : U32) ≠ 5#uscalar := by
            intro heq
            have hb : bv = (5 : BitVec UScalarTy.U32.numBits) := by
              cases heq
              rfl
            have hto : bv.toNat = 5 := by rw [hb]; rfl
            omega
          have hcs : comboSlots (bv#uscalar) = 0#u32 :=
            comboSlots_fallthrough _ hne6 hne7 hne0 hne1 hne2 hne3 hne4 hne5
          rw [hcs]
          refine ⟨by decide, ?_, ?_⟩
          · intro h; rw [hval] at h; exact absurd h h6
          · intro h; rw [hval] at h; exact absurd h h7

theorem mux_group_characterization (required rank : U32) :
    counter_ops.mux_group required rank ⦃ g =>
      (required.val = 0 → g.val = rank.val) ∧
      (0 < required.val → g.val = 6 ∨ g.val = 7 ∨ g.val = 1 ∨ g.val = 0) ∧
      (0 < required.val → (g.val = 6 ↔
        (required.val &&& 81 ≠ 0 ∧ required.val &&& 2 ≠ 0)) ∧
        (g.val = 7 ↔ (required.val &&& 128 ≠ 0 ∧ required.val &&& 32 ≠ 0 ∧
          (required.val &&& 81 = 0 ∨ required.val &&& 2 = 0)))) ⦄ := by
  unfold counter_ops.mux_group
  split
  · rw [spec_ok]
    exact ⟨fun _ => rfl, fun h => by simp_all, fun h => by simp_all⟩
  · repeat' step
    split_ifs <;> simp_all [global_simps]

theorem mux_group_combo_6 (required rank : U32)
    (h81 : required.val &&& 81 ≠ 0) (h2 : required.val &&& 2 ≠ 0) :
    counter_ops.mux_group required rank = ok 6#u32 := by
  unfold counter_ops.mux_group
  have hne : required ≠ 0#u32 := by
    intro h0; rw [h0] at h81; simp at h81
  have h1b : ((required &&& 81#u32) != 0#u32) = true := by scalar_tac
  have h3b : ((required &&& 2#u32) != 0#u32) = true := by scalar_tac
  simp only [hne, h1b, h3b, lift, bind_ok, ite_true, ite_false]

theorem mux_group_combo_7 (required rank : U32)
    (h128 : required.val &&& 128 ≠ 0) (h32 : required.val &&& 32 ≠ 0)
    (hnot6 : required.val &&& 81 = 0 ∨ required.val &&& 2 = 0) :
    counter_ops.mux_group required rank = ok 7#u32 := by
  unfold counter_ops.mux_group
  have hne : required ≠ 0#u32 := by
    intro h0; rw [h0] at h128; simp at h128
  have h2 : ((required &&& 128#u32) != 0#u32) = true := by scalar_tac
  have h1 : ((required &&& 32#u32) != 0#u32) = true := by scalar_tac
  have u32_eq_zero {x : U32} (h : x.val = 0) : x = 0#u32 := by
    cases x with
    | mk bv =>
      have h2' : (bv#uscalar : U32).val = 0 := h
      have h3 : bv = (0#32 : BitVec 32) := BitVec.eq_of_toNat_eq h2'
      rw [h3]; rfl
  rcases hnot6 with h81 | h2b
  · have hval : (required &&& 81#u32).val = 0 := by scalar_tac
    have hx : required &&& 81#u32 = 0#u32 := u32_eq_zero hval
    have h1'' : ((required &&& 81#u32) != 0#u32) = false := by
      rw [hx]; decide
    simp only [hne, h1'', h1, h2, lift, bind_ok, ite_true, ite_false]
    simp
  · have hval : (required &&& 2#u32).val = 0 := by scalar_tac
    have hx : required &&& 2#u32 = 0#u32 := u32_eq_zero hval
    have h3 : ((required &&& 2#u32) != 0#u32) = false := by
      rw [hx]; decide
    have h1' : ((required &&& 81#u32) != 0#u32) = true ∨
        ((required &&& 81#u32) != 0#u32) = false := by
      by_cases h : (required &&& 81#u32) != 0#u32 <;> simp [h]
    simp only [hne, h1, h2, h3, lift, bind_ok, ite_true, ite_false]
    split <;> simp

theorem mux_slots_for_spec (v : pma.Variant) (i : U32) :
    pma.mux_slots_for v i ⦃ m => m = muxSlots v i ⦄ := by
  rw [mux_slots_exact v i]
  rw [spec_ok]

theorem mux_combo_spec (g : U32) :
    counter_ops.mux_combo_slot_mask g ⦃ m => m = comboSlots g ⦄ := by
  rw [mux_combo_slot_mask_exact g]
  rw [spec_ok]

theorem counter_mux_slots_exact (v : pma.Variant) (i required : U32) :
    counter_ops.mux_slots v i required ⦃ m =>
      (i.val < 10 → m = muxSlots v i) ∧
      (10 ≤ i.val → ∃ g, m = comboSlots g) ⦄ := by
  have hi : (i < 10#u32) = true ∨ (i < 10#u32) = false := by
    by_cases h : (i < 10#u32) <;> simp [h]
  unfold counter_ops.mux_slots
  rcases hi with hi | hi
  · simp only [hi, ite_true]
    apply spec_mono (mux_slots_for_spec v i)
    intro m hm
    exact ⟨fun _ => hm, fun hlt => absurd hlt (by scalar_tac)⟩
  · simp only [hi]
    step*
    · apply spec_bind (mux_group_characterization required _)
      intro g _
      apply spec_mono (mux_combo_spec g)
      intro m hm
      have h1 : (i.val < 10 → m = muxSlots v i) :=
        fun hlt => absurd hlt (by scalar_tac)
      have h2 : (10 ≤ i.val → ∃ gg, m = comboSlots gg) := by
        intro _
        exact Exists.intro g hm
      exact And.intro h1 h2

theorem mux_op_unit_dispatch (v : pma.Variant) (topo : U32 × U32 × Array U32 32#usize)
    (i : U32) (required : U32) (hlt : i.val < 10) :
    counter_ops.mux_op v topo i required = pma.pmm_unit_mux_write v i := by
  have hi : (i < 10#u32) = true := by scalar_tac
  unfold counter_ops.mux_op
  simp only [hi, ite_true]
  rfl

theorem mux_op_tpc_dispatch (v : pma.Variant) (g m : U32) (a : Array U32 32#usize)
    (i group : U32) (required : U32) (hge : 10 ≤ i.val)
    (g' phys «local» combo : U32)
    (hsel : pma.pmm_stream_tpc_slot g m a group = ok (.Some (g', phys, «local»)))
    (hgrp : counter_ops.mux_group required group = ok combo)
    (hsub : (i - 10#u32 : RustM U32) = ok group) :
    counter_ops.mux_op v (g, m, a) i required =
      pma.pmm_tpc_mux_write v g' «local» combo := by
  have hi : (i < 10#u32) = false := by scalar_tac
  unfold counter_ops.mux_op
  simp only [hi, hsub, hgrp, bind_ok]
  show ((match (g, m, a) with
    | (i1, i2, a) =>
      if false = true then pma.pmm_unit_mux_write v i
      else do
        let o ← pma.pmm_stream_tpc_slot i1 i2 a group
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
          | CoreModels.core.ops.control_flow.ControlFlow.Continue val =>
            let (g, _, «local») := val
            pma.pmm_tpc_mux_write v g «local» combo
          | CoreModels.core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (U32 × U32 × U32) residual)) =
      pma.pmm_tpc_mux_write v g' «local» combo
  show (if false = true then pma.pmm_unit_mux_write v i
      else do
        let o ← pma.pmm_stream_tpc_slot g m a group
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
          | CoreModels.core.ops.control_flow.ControlFlow.Continue val =>
            let (g, _, «local») := val
            pma.pmm_tpc_mux_write v g «local» combo
          | CoreModels.core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (U32 × U32 × U32) residual) =
      pma.pmm_tpc_mux_write v g' «local» combo
  rw [hsel]
  simp only [bind_ok]
  split
  · exfalso; exact absurd ‹_› (by decide)
  · have hbr : core.option.Option.Insts.CoreOpsTry_traitTry.branch
        (core.option.Option.Some (g', phys, «local»)) =
        ok (CoreModels.core.ops.control_flow.ControlFlow.Continue (g', phys, «local»)) := rfl
    rw [hbr]
    simp only [bind_ok]
    rfl

theorem ada_sm_mux_zero : pma.sm_mux .Ada 0#u32 = ok 8421505#u32 := by
  unfold pma.sm_mux
  split
  · simp only [bind_ok]; rfl
  all_goals
    first
      | (rename_i heq; cases heq)
      | (exfalso; exact absurd (show (0#u32 : U32) = (0#32#uscalar : U32) from rfl) ‹_›)

theorem ada_sm_mux_one : pma.sm_mux .Ada 1#u32 = ok 8422016#u32 := by
  unfold pma.sm_mux
  split
  · exfalso; exact absurd ‹_› (by decide)
  · simp only [bind_ok]; rfl
  all_goals
    first
      | (rename_i heq; cases heq)
      | (exfalso; exact absurd (show (1#u32 : U32) = (1#32#uscalar : U32) from rfl) ‹_›)

theorem ada_sm_mux_two : pma.sm_mux .Ada 2#u32 = ok 11632768#u32 := by
  unfold pma.sm_mux
  split
  · exfalso; exact absurd ‹_› (by decide)
  · exfalso; exact absurd ‹_› (by decide)
  · simp only [bind_ok]; rfl
  all_goals
    first
      | (rename_i heq; cases heq)
      | (exfalso; exact absurd (show (2#u32 : U32) = (2#32#uscalar : U32) from rfl) ‹_›)

theorem ada_sm_mux_three : pma.sm_mux .Ada 3#u32 = ok 8454016#u32 := by
  unfold pma.sm_mux
  split
  · exfalso; exact absurd ‹_› (by decide)
  · exfalso; exact absurd ‹_› (by decide)
  · exfalso; exact absurd ‹_› (by decide)
  · simp only [bind_ok]
    split
    · simp only [bind_ok]; rfl
    · exfalso; exact absurd ‹_› (by decide)
  all_goals
    first
      | (rename_i heq; cases heq)
      | (exfalso; exact absurd (show (3#u32 : U32) = (3#32#uscalar : U32) from rfl) ‹_›)

theorem pmm_tpc_mux_write_combo6_ada :
    pma.pmm_tpc_mux_write .Ada 1#u32 2#u32 6#u32 =
      ok (.Some (5296900#u32, 8421505#u32 ||| 8454016#u32, 16777215#u32)) := by
  have hm : (1#u32 * 32768#u32 : RustM U32) = ok 32768#u32 := rfl
  have hm2 : (2#u32 * 2048#u32 : RustM U32) = ok 4096#u32 := rfl
  have ha : (5260036#u32 + 32768#u32 : RustM U32) = ok 5292804#u32 := by
    show UScalar.add (5260036#u32 : U32) (32768#u32 : U32) = ok 5292804#u32
    simp only [UScalar.add, UScalar.tryMk]; rfl
  have ha2 : (5292804#u32 + 4096#u32 : RustM U32) = ok 5296900#u32 := by
    show UScalar.add (5292804#u32 : U32) (4096#u32 : U32) = ok 5296900#u32
    simp only [UScalar.add, UScalar.tryMk]; rfl
  unfold pma.pmm_tpc_mux_write
  rw [ada_sm_mux_zero, ada_sm_mux_three]
  split
  · exfalso; exact absurd ‹_› (by decide)
  · split
    · exfalso; exact absurd ‹_› (by decide)
    · split
      · exfalso; exact absurd ‹_› (by decide)
      · simp only [bind_ok, hm, hm2, ha, ha2]
        split
        · exfalso; exact absurd ‹_› (by decide)
        · exfalso; exact absurd ‹_› (by decide)
        · exfalso; exact absurd ‹_› (by decide)
        · exfalso; exact absurd ‹_› (by decide)
        · exfalso; exact absurd ‹_› (by decide)
        · exfalso; exact absurd ‹_› (by decide)
        · simp only [bind_ok]
        · exfalso; exact absurd ‹_› (by decide)

theorem pmm_tpc_mux_write_combo7_ada :
    pma.pmm_tpc_mux_write .Ada 1#u32 2#u32 7#u32 =
      ok (.Some (5296900#u32, 11632768#u32 ||| 8422016#u32, 16777215#u32)) := by
  have hm : (1#u32 * 32768#u32 : RustM U32) = ok 32768#u32 := rfl
  have hm2 : (2#u32 * 2048#u32 : RustM U32) = ok 4096#u32 := rfl
  have ha : (5260036#u32 + 32768#u32 : RustM U32) = ok 5292804#u32 := by
    show UScalar.add (5260036#u32 : U32) (32768#u32 : U32) = ok 5292804#u32
    simp only [UScalar.add, UScalar.tryMk]; rfl
  have ha2 : (5292804#u32 + 4096#u32 : RustM U32) = ok 5296900#u32 := by
    show UScalar.add (5292804#u32 : U32) (4096#u32 : U32) = ok 5296900#u32
    simp only [UScalar.add, UScalar.tryMk]; rfl
  unfold pma.pmm_tpc_mux_write
  rw [ada_sm_mux_two, ada_sm_mux_one]
  split
  · exfalso; exact absurd ‹_› (by decide)
  · split
    · exfalso; exact absurd ‹_› (by decide)
    · split
      · exfalso; exact absurd ‹_› (by decide)
      · simp only [bind_ok, hm, hm2, ha, ha2]
        split
        · exfalso; exact absurd ‹_› (by decide)
        · exfalso; exact absurd ‹_› (by decide)
        · exfalso; exact absurd ‹_› (by decide)
        · exfalso; exact absurd ‹_› (by decide)
        · exfalso; exact absurd ‹_› (by decide)
        · exfalso; exact absurd ‹_› (by decide)
        · exfalso; exact absurd ‹_› (by decide)
        · simp only [bind_ok]

private theorem bind_success {α β : Type} {x : RustM α} {k : α → RustM β} {z : β}
    (h : (x >>= k) = ok z) : ∃ y, x = ok y ∧ k y = ok z := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h
private def rrOnReturn {α : Type} (m : RustM α) (p : α → Prop) :=
  ∀ x, m = ok x → p x
private theorem rrOnReturn_bind {α β : Type} (m : RustM α) (k : α → RustM β) (p : β → Prop) :
    rrOnReturn (Aeneas.Std.bind m k) p ↔ ∀ a, m = ok a → rrOnReturn (k a) p := by
  constructor
  · intro h a run x ret
    exact h x (by rw [run, bind_ok, ret])
  · intro h x run
    obtain ⟨a, first, last⟩ := bind_success run
    exact h a first x last
private theorem rrOnReturn_ok {α : Type} (x : α) (p : α → Prop) :
    rrOnReturn (ok x) p ↔ p x := by simp [rrOnReturn]
private theorem rrLoop_preserves {α β : Type} (body : α → RustM (ControlFlow α β))
    (inv : α → Prop) (post : β → Prop) (measure : α → Nat)
    (one : ∀ s, inv s → rrOnReturn (body s) (fun x => match x with
      | .cont t => inv t ∧ measure t < measure s
      | .done r => post r))
    (s : α) (h : inv s) : rrOnReturn (loop body s) post := by
  rw [loop.eq_def, rrOnReturn_bind]
  intro x step
  have next := one s h x step
  cases x with
  | done r => exact (rrOnReturn_ok r _).mpr next
  | cont t => exact rrLoop_preserves body inv post measure one t next.1
termination_by measure s
decreasing_by exact next.2
def rrMask : Nat → Nat
  | 0 => 81 | 1 => 32 | 2 => 128 | 3 => 2 | 9 => 1544 | 10 => 4 | 12 => 24576 | _ => 0
def unitCounters' (slot : U32) : U32 :=
  match slot with
  | 0#uscalar => 81#u32
  | 1#uscalar => 32#u32
  | 2#uscalar => 128#u32
  | 3#uscalar => 2#u32
  | 9#uscalar => 1544#u32
  | 10#uscalar => 4#u32
  | 12#uscalar => 24576#u32
  | _ => 0#u32
theorem rr_eq_zero_iff (slot : U32) : (slot = 0#u32) ↔ slot.val = 0 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h
    cases slot with
    | mk bv =>
      have : bv = (0#32 : BitVec 32) := BitVec.eq_of_toNat_eq h
      rw [this]; rfl
theorem rr_eq_one_iff (slot : U32) : (slot = 1#u32) ↔ slot.val = 1 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h
    cases slot with
    | mk bv =>
      have : bv = (1#32 : BitVec 32) := BitVec.eq_of_toNat_eq h
      rw [this]; rfl
theorem rr_eq_two_iff (slot : U32) : (slot = 2#u32) ↔ slot.val = 2 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h
    cases slot with
    | mk bv =>
      have : bv = (2#32 : BitVec 32) := BitVec.eq_of_toNat_eq h
      rw [this]; rfl
theorem rr_eq_three_iff (slot : U32) : (slot = 3#u32) ↔ slot.val = 3 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h
    cases slot with
    | mk bv =>
      have : bv = (3#32 : BitVec 32) := BitVec.eq_of_toNat_eq h
      rw [this]; rfl
theorem rr_eq_nine_iff (slot : U32) : (slot = 9#u32) ↔ slot.val = 9 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h
    cases slot with
    | mk bv =>
      have : bv = (9#32 : BitVec 32) := BitVec.eq_of_toNat_eq h
      rw [this]; rfl
theorem rr_eq_ten_iff (slot : U32) : (slot = 10#u32) ↔ slot.val = 10 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h
    cases slot with
    | mk bv =>
      have : bv = (10#32 : BitVec 32) := BitVec.eq_of_toNat_eq h
      rw [this]; rfl
theorem rr_eq_twelve_iff (slot : U32) : (slot = 12#u32) ↔ slot.val = 12 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h
    cases slot with
    | mk bv =>
      have : bv = (12#32 : BitVec 32) := BitVec.eq_of_toNat_eq h
      rw [this]; rfl
theorem rr_mask_val (slot : U32) : (unitCounters' slot).val = rrMask slot.val := by
  by_cases h0 : slot.val = 0
  · rw [(rr_eq_zero_iff _).mpr h0]; rfl
  by_cases h1 : slot.val = 1
  · rw [(rr_eq_one_iff _).mpr h1]; rfl
  by_cases h2 : slot.val = 2
  · rw [(rr_eq_two_iff _).mpr h2]; rfl
  by_cases h3 : slot.val = 3
  · rw [(rr_eq_three_iff _).mpr h3]; rfl
  by_cases h9 : slot.val = 9
  · rw [(rr_eq_nine_iff _).mpr h9]; rfl
  by_cases h10 : slot.val = 10
  · rw [(rr_eq_ten_iff _).mpr h10]; rfl
  by_cases h12 : slot.val = 12
  · rw [(rr_eq_twelve_iff _).mpr h12]; rfl
  cases slot with
  | mk bv =>
    have h' : bv.toNat ≠ 0 ∧ bv.toNat ≠ 1 ∧ bv.toNat ≠ 2 ∧ bv.toNat ≠ 3 ∧
        bv.toNat ≠ 9 ∧ bv.toNat ≠ 10 ∧ bv.toNat ≠ 12 := ⟨h0, h1, h2, h3, h9, h10, h12⟩
    unfold unitCounters' rrMask
    split
    · exfalso; have he := ‹_›; exact h'.1 (by
        have h1 : (bv#uscalar : U32).val = 0 := by rw [he]; rfl
        exact h1)
    · exfalso; have he := ‹_›; exact h'.2.1 (by
        have h1 : (bv#uscalar : U32).val = 1 := by rw [he]; rfl
        exact h1)
    · exfalso; have he := ‹_›; exact h'.2.2.1 (by
        have h1 : (bv#uscalar : U32).val = 2 := by rw [he]; rfl
        exact h1)
    · exfalso; have he := ‹_›; exact h'.2.2.2.1 (by
        have h1 : (bv#uscalar : U32).val = 3 := by rw [he]; rfl
        exact h1)
    · exfalso; have he := ‹_›; exact h'.2.2.2.2.1 (by
        have h1 : (bv#uscalar : U32).val = 9 := by rw [he]; rfl
        exact h1)
    · exfalso; have he := ‹_›; exact h'.2.2.2.2.2.1 (by
        have h1 : (bv#uscalar : U32).val = 10 := by rw [he]; rfl
        exact h1)
    · exfalso; have he := ‹_›; exact h'.2.2.2.2.2.2 (by
        have h1 : (bv#uscalar : U32).val = 12 := by rw [he]; rfl
        exact h1)
    · have hn : bv.toNat ≠ 0 ∧ bv.toNat ≠ 1 ∧ bv.toNat ≠ 2 ∧ bv.toNat ≠ 3 ∧
          bv.toNat ≠ 9 ∧ bv.toNat ≠ 10 ∧ bv.toNat ≠ 12 := h'
      have hmask : rrMask bv.toNat = 0 := by
        unfold rrMask
        split
        · exfalso; exact hn.1 (by simp_all)
        · exfalso; exact hn.2.1 (by simp_all)
        · exfalso; exact hn.2.2.1 (by simp_all)
        · exfalso; exact hn.2.2.2.1 (by simp_all)
        · exfalso; exact hn.2.2.2.2.1 (by simp_all)
        · exfalso; exact hn.2.2.2.2.2.1 (by simp_all)
        · exfalso; exact hn.2.2.2.2.2.2 (by simp_all)
        · rfl
      show (0#u32 : U32).val = rrMask (bv#uscalar).val
      have hv : (bv#uscalar : U32).val = bv.toNat := rfl
      rw [hv, hmask]; rfl
theorem rr_pow_bitvec_toNat (n : Nat) (h : n < 32) : ((2 ^ n : BitVec 32)).toNat = 2 ^ n := by
  rw [BitVec.toNat_pow]
  simp
  have hpow : 2 ^ n < 2 ^ 32 := by
    calc 2 ^ n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ < 2 ^ 32 := by norm_num
  omega
theorem rr_shift_one (slot : U32) (h : slot.val ≤ 13) :
    (1#u32 <<< slot) = ok ⟨(2 ^ slot.val : BitVec 32)⟩ := by
  cases slot with
  | mk bv =>
    have h2 : bv.toNat ≤ 13 := h
    have hlt : bv.toNat < UScalarTy.U32.numBits := by
      show bv.toNat < 32; omega
    show UScalar.shiftLeft (1#u32) bv.toNat = ok ⟨(2 ^ bv.toNat : BitVec 32)⟩
    unfold UScalar.shiftLeft
    rw [ite_eq_left hlt]
    have hsh : ((1#u32 : U32).bv).shiftLeft bv.toNat = (2 ^ bv.toNat : BitVec 32) := by
      have hpow : 2 ^ bv.toNat < 2 ^ 32 := by
        calc 2 ^ bv.toNat ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ < 2 ^ 32 := by norm_num
      apply BitVec.eq_of_toNat_eq
      have h1 : ((2 ^ bv.toNat : BitVec 32)).toNat = 2 ^ bv.toNat % 2 ^ 32 := by
        rw [BitVec.toNat_pow]; rfl
      rw [h1, Nat.mod_eq_of_lt hpow]
      show (((1#u32 : U32).bv).toNat <<< bv.toNat) % 2 ^ 32 = 2 ^ bv.toNat
      have h2' : ((1#u32 : U32).bv).toNat = 1 := rfl
      rw [h2']
      simp only [Nat.shiftLeft_eq, one_mul]
      rw [show (2 ^ 32 : Nat) = 4294967296 by norm_num]
      rw [show (2 ^ bv.toNat % 4294967296) = 2 ^ bv.toNat from Nat.mod_eq_of_lt (by
        calc 2 ^ bv.toNat ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ < 4294967296 := by norm_num)]
    rw [hsh]
theorem rr_mask_exact (slot : U32) :
    pma.pmm_unit_counter_mask slot = ok (unitCounters' slot) := by
  unfold pma.pmm_unit_counter_mask unitCounters'
  simp only [lift, bind_ok,
    show 1#u32 <<< 0#i32 = ok 1#u32 from rfl,
    show 1#u32 <<< 4#i32 = ok 16#u32 from rfl,
    show 1#u32 <<< 6#i32 = ok 64#u32 from rfl,
    show 1#u32 <<< 3#i32 = ok 8#u32 from rfl,
    show 1#u32 <<< 9#i32 = ok 512#u32 from rfl,
    show 1#u32 <<< 10#i32 = ok 1024#u32 from rfl,
    show 1#u32 <<< 2#i32 = ok 4#u32 from rfl,
    show 1#u32 <<< 13#i32 = ok 8192#u32 from rfl,
    show 1#u32 <<< 14#i32 = ok 16384#u32 from rfl]
  split <;> first | rfl | (split <;> first | contradiction | rfl)
def rrInv (required : U32) (s : U32 × U32) : Prop :=
  s.2.val ≤ 13 ∧
  (∀ k, k < s.2.val → k < 13 → (s.1.val.testBit k = true ↔ required.val &&& rrMask k ≠ 0)) ∧
  (∀ k, s.2.val ≤ k → k < 13 → s.1.val.testBit k = false)
theorem rr_one_step (required sel slot : U32) (hslot : slot.val < 13) (hinv : rrInv required (sel, slot)) :
    rrOnReturn (pma.requested_routes_loop.body required sel slot)
      (fun cf => match cf with
        | .cont t => rrInv required t ∧ 13 - t.2.val < 13 - slot.val
        | .done _r => False) := by
  have hlt : (slot < 13#u32) = true := by scalar_tac
  unfold pma.requested_routes_loop.body
  simp only [hlt, ite_true]
  rw [rr_mask_exact]
  rw [rr_shift_one slot (by omega : slot.val ≤ 13)]
  intro cf hcf
  rw [bind_ok, lift, bind_ok] at hcf
  have hne : ((required &&& (unitCounters' slot)) != 0#u32) = true ↔
      required.val &&& (unitCounters' slot).val ≠ 0 := by
    have h1 : ((required &&& (unitCounters' slot)) != 0#u32) = ((required &&& (unitCounters' slot)).val != 0) := rfl
    rw [h1]
    show (((required &&& (unitCounters' slot)).val != 0) = true) ↔ _
    exact bne_iff_ne
  have hval : (required &&& (unitCounters' slot)).val = required.val &&& rrMask slot.val := by
    show (required &&& (unitCounters' slot)).val = required.val &&& rrMask slot.val
    have h2 : (required &&& (unitCounters' slot)).val = required.val &&& (unitCounters' slot).val := rfl
    rw [h2, rr_mask_val]
  have hslot1 : ∀ slot1, slot + 1#u32 = ok slot1 → slot1.val = slot.val + 1 :=
    fun slot1 h => by
      have h2 : slot + 1#u32 = UScalar.tryMk UScalarTy.U32 (slot.val + 1) := rfl
      rw [h2] at h
      unfold UScalar.tryMk at h
      unfold RustM.ofOption at h
      cases hopt : UScalar.tryMkOpt UScalarTy.U32 (slot.val + 1) with
      | some y =>
        have hspec := UScalar.tryMkOpt_eq UScalarTy.U32 (slot.val + 1)
        rw [hopt] at hspec
        have hy : y = slot1 := by
          rw [hopt] at h
          simpa using h
        rw [← hy]
        exact hspec.1
      | none =>
        have hspec := UScalar.tryMkOpt_eq UScalarTy.U32 (slot.val + 1)
        rw [hopt] at hspec
        exfalso
        apply hspec
        show slot.val + 1 < 2 ^ 32
        omega
  by_cases hcond : required.val &&& rrMask slot.val ≠ 0
  · have hpos : ((required &&& (unitCounters' slot)) != 0#u32) = true := by
      rw [hne]
      rw [rr_mask_val]
      exact hcond
    rw [hpos] at hcf
    simp only [ite_true, bind_ok] at hcf
    obtain ⟨slot1, hi4, hret⟩ := bind_success hcf
    have hs1 : slot1.val = slot.val + 1 := hslot1 slot1 hi4
    have hcf_eq : cf = .cont ((sel ||| ⟨(2 ^ slot.val : BitVec 32)⟩), slot1) := by
      exact RustM.ok_injective hret.symm
    rw [hcf_eq]
    refine ⟨?_, ?_⟩
    · obtain ⟨_, hbelow, habove⟩ := hinv
      refine ⟨by show slot1.val ≤ 13; omega, ?_, ?_⟩
      · intro k hk hk13
        have hk1 : k < slot.val + 1 := by
          have : k < slot1.val := hk
          rw [hs1] at this
          exact this
        have hval' : (sel ||| ⟨(2 ^ slot.val : BitVec 32)⟩).val = sel.val ||| 2 ^ slot.val := by
          show (UScalar.or sel ⟨(2 ^ slot.val : BitVec 32)⟩).val = sel.val ||| 2 ^ slot.val
          unfold UScalar.or
          show ((sel.bv ||| (2 ^ slot.val : BitVec 32))#uscalar : U32).val = sel.val ||| 2 ^ slot.val
          unfold UScalar.val
          rw [BitVec.toNat_or]
          have hpow : BitVec.toNat (2 ^ slot.val : BitVec 32) = 2 ^ slot.val := by
            rw [BitVec.toNat_pow]
            rw [Nat.mod_eq_of_lt (by exact pow_lt_pow_right₀ (by norm_num : 1 < 2) (by omega : slot.val < 32))]
            rfl
          show sel.bv.toNat ||| BitVec.toNat (2 ^ slot.val : BitVec 32) = sel.bv.toNat ||| 2 ^ slot.val
          rw [hpow]
        show ((sel ||| ⟨(2 ^ slot.val : BitVec 32)⟩).val.testBit k = true ↔ required.val &&& rrMask k ≠ 0)
        rw [hval', Nat.testBit_lor]
        by_cases hk_eq : k = slot.val
        · subst hk_eq
          rw [Nat.testBit_two_pow_self]
          simp only [Bool.or_true]
          exact Iff.intro (fun _ => hcond) (fun _ => trivial)
        · have hk_lt : k < slot.val := by omega
          rw [Nat.testBit_two_pow_of_ne (Ne.symm hk_eq)]
          simp only [Bool.or_false]
          exact hbelow k hk_lt hk13
      · intro k hk hk13
        have hval' : (sel ||| ⟨(2 ^ slot.val : BitVec 32)⟩).val = sel.val ||| 2 ^ slot.val := by
          show (UScalar.or sel ⟨(2 ^ slot.val : BitVec 32)⟩).val = sel.val ||| 2 ^ slot.val
          unfold UScalar.or
          show ((sel.bv ||| (2 ^ slot.val : BitVec 32))#uscalar : U32).val = sel.val ||| 2 ^ slot.val
          unfold UScalar.val
          rw [BitVec.toNat_or]
          have hpow : BitVec.toNat (2 ^ slot.val : BitVec 32) = 2 ^ slot.val := by
            rw [BitVec.toNat_pow]
            rw [Nat.mod_eq_of_lt (by exact pow_lt_pow_right₀ (by norm_num : 1 < 2) (by omega : slot.val < 32))]
            rfl
          show sel.bv.toNat ||| BitVec.toNat (2 ^ slot.val : BitVec 32) = sel.bv.toNat ||| 2 ^ slot.val
          rw [hpow]
        show ((sel ||| ⟨(2 ^ slot.val : BitVec 32)⟩).val.testBit k = false)
        rw [hval', Nat.testBit_lor]
        have hk_ne : k ≠ slot.val := by
          have hkk : slot1.val ≤ k := hk
          rw [hs1] at hkk
          omega
        rw [Nat.testBit_two_pow_of_ne (Ne.symm hk_ne)]
        simp only [Bool.or_false]
        have hkk : slot1.val ≤ k := hk
        rw [hs1] at hkk
        have hk2 : slot.val ≤ k := by omega
        exact habove k hk2 hk13
    · show 13 - ((sel ||| ⟨(2 ^ slot.val : BitVec 32)⟩, slot1).2).val < 13 - slot.val
      rw [hs1]
      omega
  · have hneg : required.val &&& rrMask slot.val = 0 := by
      by_contra hne'
      exact hcond (by omega)
    have hzero : ((required &&& (unitCounters' slot)) != 0#u32) = false := by
      have h2 : (required &&& (unitCounters' slot)).val = required.val &&& rrMask slot.val := by
        show (required &&& (unitCounters' slot)).val = required.val &&& rrMask slot.val
        have h3 : (required &&& (unitCounters' slot)).val = required.val &&& (unitCounters' slot).val := rfl
        rw [h3, rr_mask_val]
      rw [show ((required &&& (unitCounters' slot)) != 0#u32) = ((required &&& (unitCounters' slot)).val != 0) from rfl]
      rw [h2, hneg]
      rfl
    rw [hzero] at hcf
    rw [ite_eq_right (show ¬(false = true) from by decide)] at hcf
    simp only [bind_ok] at hcf
    obtain ⟨slot1, hi4, hret⟩ := bind_success hcf
    have hs1 : slot1.val = slot.val + 1 := hslot1 slot1 hi4
    have hcf_eq : cf = .cont (sel, slot1) := RustM.ok_injective hret.symm
    rw [hcf_eq]
    refine ⟨?_, ?_⟩
    · obtain ⟨h1, hbelow, habove⟩ := hinv
      refine ⟨by show slot1.val ≤ 13; omega, ?_, ?_⟩
      · intro k hk hk13
        have hkk : k < slot1.val := hk
        rw [hs1] at hkk
        by_cases hkeq : k = slot.val
        · subst hkeq
          rw [show sel.val.testBit slot.val = false from habove slot.val (le_refl _) hslot]
          rw [hneg]
          simp
        · have hk2 : k < slot.val := by omega
          exact hbelow k hk2 hk13
      · intro k hk hk13
        have hkk : slot1.val ≤ k := hk
        rw [hs1] at hkk
        by_cases hkeq : k = slot.val
        · subst hkeq
          show sel.val.testBit slot.val = false
          exact habove slot.val (le_refl _) hslot
        · have hk2 : slot.val ≤ k := by omega
          exact habove k hk2 hk13
    · show 13 - (sel, slot1).2.val < 13 - slot.val
      rw [hs1]
      omega

theorem rr_slot_succ (slot : U32) (h : slot.val ≤ 13) : ∃ v, slot + 1#u32 = ok v ∧ v.val = slot.val + 1 := by
  cases slot with
  | mk bv =>
    have h2 : (bv#uscalar : U32) + 1#u32 = UScalar.tryMk UScalarTy.U32 (bv.toNat + 1) := rfl
    rw [h2]
    have hbound : UScalar.check_bounds UScalarTy.U32 (bv.toNat + 1) = true := by
      unfold UScalar.check_bounds
      show decide (bv.toNat + 1 ≤ UScalar.cMax UScalarTy.U32) = true
      rw [decide_eq_true_eq]
      have h3 : bv.toNat ≤ 13 := h
      have hmax : UScalar.cMax UScalarTy.U32 = 4294967295 := rfl
      rw [hmax]
      omega
    have hlt : bv.toNat + 1 < 2 ^ UScalarTy.U32.numBits := by
      have h3 : bv.toNat ≤ 13 := h
      show bv.toNat + 1 < 2 ^ 32
      omega
    have htry : UScalar.tryMk UScalarTy.U32 (bv.toNat + 1) =
        ok ⟨(bv.toNat + 1 : BitVec UScalarTy.U32.numBits)⟩ := by
      unfold UScalar.tryMk UScalar.tryMkOpt
      rw [dite_eq_left hbound]
      show ofOption (some (UScalar.ofNatCore (bv.toNat + 1) hlt)) Error.panic =
        ok ⟨(bv.toNat + 1 : BitVec UScalarTy.U32.numBits)⟩
      unfold ofOption
      simp only
      congr 1
      unfold UScalar.ofNatCore
      have hfin : ({ toFin := ⟨bv.toNat + 1, hlt⟩ } : BitVec UScalarTy.U32.numBits).toNat =
          (bv.toNat + 1 : BitVec UScalarTy.U32.numBits).toNat := by
        have hlhs : ({ toFin := ⟨bv.toNat + 1, hlt⟩ } : BitVec UScalarTy.U32.numBits).toNat =
            bv.toNat + 1 := rfl
        rw [hlhs, BitVec.toNat_add]
        have h1 : ((1 : BitVec UScalarTy.U32.numBits)).toNat = 1 := by decide
        rw [h1]
        have h2' : (bv.toNat : BitVec UScalarTy.U32.numBits).toNat = bv.toNat := by
          have h3 : bv.toNat < 2 ^ UScalarTy.U32.numBits := by
            have h4 : bv.toNat ≤ 13 := h
            show bv.toNat < 2 ^ 32
            omega
          rw [show (bv.toNat : BitVec UScalarTy.U32.numBits) = BitVec.ofNat UScalarTy.U32.numBits bv.toNat from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3]
        rw [h2']
        have h5 : bv.toNat + 1 < 2 ^ UScalarTy.U32.numBits := by
          have h4 : bv.toNat ≤ 13 := h
          show bv.toNat + 1 < 2 ^ 32
          omega
        rw [Nat.mod_eq_of_lt h5]
      rw [BitVec.eq_of_toNat_eq hfin]
    rw [htry]
    refine ⟨⟨(bv.toNat + 1 : BitVec UScalarTy.U32.numBits)⟩, rfl, ?_⟩
    simp only [UScalar.val]
    have h4 : (bv.toNat + 1 : BitVec UScalarTy.U32.numBits).toNat = bv.toNat + 1 := by
      rw [BitVec.toNat_add]
      have h1 : ((1 : BitVec UScalarTy.U32.numBits)).toNat = 1 := by decide
      rw [h1]
      have h2' : (bv.toNat : BitVec UScalarTy.U32.numBits).toNat = bv.toNat := by
        have h3 : bv.toNat < 2 ^ UScalarTy.U32.numBits := by
          have h4 : bv.toNat ≤ 13 := h
          show bv.toNat < 2 ^ 32
          omega
        rw [show (bv.toNat : BitVec UScalarTy.U32.numBits) = BitVec.ofNat UScalarTy.U32.numBits bv.toNat from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3]
      rw [h2']
      have h5 : bv.toNat + 1 < 2 ^ UScalarTy.U32.numBits := by
        have h4 : bv.toNat ≤ 13 := h
        show bv.toNat + 1 < 2 ^ 32
        omega
      rw [Nat.mod_eq_of_lt h5]
    exact h4

theorem rr_body_total (required sel slot : U32) (_hinv : rrInv required (sel, slot)) :
    ∃ cf, pma.requested_routes_loop.body required sel slot = ok cf := by
  by_cases hs : slot.val < 13
  · have hlt : (slot < 13#u32) = true := by scalar_tac
    unfold pma.requested_routes_loop.body
    simp only [hlt, ite_true]
    rw [rr_mask_exact]
    have hshift := rr_shift_one slot (by omega : slot.val ≤ 13)
    rw [hshift]
    simp only [lift, bind_ok]
    obtain ⟨slot1, hslot1, _⟩ := rr_slot_succ slot (by omega : slot.val ≤ 13)
    rw [hslot1]
    simp only [bind_ok]
    by_cases hne : ((required &&& (unitCounters' slot)) != 0#u32) = true
    · refine ⟨.cont (sel ||| ⟨(2 ^ slot.val : BitVec 32)⟩, slot1), ?_⟩
      simp only [hne, ite_true, bind_ok]
    · refine ⟨.cont (sel, slot1), ?_⟩
      split_ifs with hh
      · exact absurd hh hne
      · simp only [bind_ok]
  · have hge : (slot < 13#u32) = false := by scalar_tac
    unfold pma.requested_routes_loop.body
    simp only [hge, Bool.false_eq_true, ite_false]
    exact ⟨.done sel, rfl⟩

theorem rrLoop_total (required : U32) :
    ∃ sel, pma.requested_routes_loop required 0#u32 0#u32 = ok sel := by
  have hinit : rrInv required (0#u32, 0#u32) := by
    refine ⟨by simp, ?_, ?_⟩
    · intro k hk hk13
      simp at hk
    · intro k hk hk13
      have h0 : (0#u32 : U32).val = 0 := rfl
      show (0#u32 : U32).val.testBit k = false
      rw [h0]
      simp
  have hrec : ∀ (fuel : Nat) (s : U32 × U32), rrInv required s → 13 - s.2.val ≤ fuel →
      ∃ r, loop (fun s => pma.requested_routes_loop.body required s.1 s.2) s = ok r := by
    intro fuel
    induction fuel with
    | zero =>
      intro s hinv hf
      have hslot : s.2.val = 13 := by
        have hle : s.2.val ≤ 13 := hinv.1
        omega
      obtain ⟨cf, hcf⟩ := rr_body_total required s.1 s.2 hinv
      have hcf0 := hcf
      have hge : (s.2 < 13#u32) = false := by scalar_tac
      unfold pma.requested_routes_loop.body at hcf
      simp only [hge, Bool.false_eq_true, ite_false] at hcf
      cases cf with
      | cont t =>
        exact absurd (RustM.ok_injective hcf) (by simp)
      | done r =>
        rw [loop.eq_def, hcf0, bind_ok]
        exact ⟨r, rfl⟩
    | succ fuel ih =>
      intro s hinv hf
      obtain ⟨cf, hcf⟩ := rr_body_total required s.1 s.2 hinv
      rw [loop.eq_def, hcf, bind_ok]
      cases cf with
      | cont t =>
        have hlt : s.2.val < 13 := by
          by_contra hc
          push Not at hc
          have hge : (s.2 < 13#u32) = false := by scalar_tac
          unfold pma.requested_routes_loop.body at hcf
          simp only [hge, Bool.false_eq_true, ite_false] at hcf
          exact absurd (RustM.ok_injective hcf) (by simp)
        have hstep := rr_one_step required s.1 s.2 hlt hinv
        have hnext := hstep (.cont t) (by rw [hcf])
        obtain ⟨hinv_t, hlt⟩ := hnext
        exact ih t hinv_t (by omega)
      | done r => exact ⟨r, rfl⟩
  obtain ⟨sel, hsel⟩ := hrec 13 (0#u32, 0#u32) hinit (by simp)
  unfold pma.requested_routes_loop
  exact ⟨sel, hsel⟩

theorem rr_loop_selected (required : U32) :
    rrOnReturn (pma.requested_routes_loop required 0#u32 0#u32)
      (fun sel => ∀ k, k < 13 → (sel.val.testBit k = true ↔ required.val &&& rrMask k ≠ 0)) := by
  have hone : ∀ s, rrInv required s → rrOnReturn (pma.requested_routes_loop.body required s.1 s.2)
      (fun x => match x with
        | .cont t => rrInv required t ∧ (13 - t.2.val) < (13 - s.2.val)
        | .done r => ∀ k, k < 13 → (r.val.testBit k = true ↔ required.val &&& rrMask k ≠ 0)) := by
    intro s hinv
    by_cases hs : s.2.val < 13
    · have hstep := rr_one_step required s.1 s.2 hs hinv
      refine fun cf hcf => ?_
      have h2 := hstep cf hcf
      cases cf with
      | cont t => exact ⟨h2.1, by
          have : 13 - t.2.val < 13 - s.2.val := h2.2
          exact this⟩
      | done r =>
        exfalso
        exact h2
    · have hge : (s.2 < 13#u32) = false := by scalar_tac
      unfold pma.requested_routes_loop.body
      simp only [hge, Bool.false_eq_true, ite_false]
      intro cf hcf
      have hinj : cf = .done s.1 := RustM.ok_injective hcf.symm
      rw [hinj]
      obtain ⟨_, hbelow, -⟩ := hinv
      intro k hk
      exact hbelow k (by omega) hk
  have hinit : rrInv required (0#u32, 0#u32) := by
    refine ⟨by simp, ?_, ?_⟩
    · intro k hk hk13
      simp at hk
    · intro k hk hk13
      have h0 : (0#u32 : U32).val = 0 := rfl
      show (0#u32 : U32).val.testBit k = false
      rw [h0]
      simp
  have hres : rrOnReturn (loop (fun s => pma.requested_routes_loop.body required s.1 s.2) (0#u32, 0#u32))
      (fun sel => ∀ k, k < 13 → (sel.val.testBit k = true ↔ required.val &&& rrMask k ≠ 0)) := by
    refine rrLoop_preserves (fun s => pma.requested_routes_loop.body required s.1 s.2)
      (rrInv required)
      (fun sel => ∀ k, k < 13 → (sel.val.testBit k = true ↔ required.val &&& rrMask k ≠ 0))
      (fun s => 13 - s.2.val) ?_ (0#u32, 0#u32) hinit
    intro s hinv
    have h := hone s hinv
    intro x hx
    have hx2 := h x hx
    cases x with
    | cont t => exact hx2
    | done r => exact hx2
  show rrOnReturn (pma.requested_routes_loop required 0#u32 0#u32) _
  unfold pma.requested_routes_loop
  exact hres

theorem tb5 (n : Nat) : n.testBit 0 = true → n.testBit 2 = true →
    n.testBit 1 = false → n.testBit 3 = false → 5 ≤ n := by
  intro h0 h2 h1 h3
  have hbits5 : ∀ i, (5 : Nat).testBit i = true → i = 0 ∨ i = 2 := by
    intro i hi
    have hge : 2 ^ i ≤ 5 := by
      apply Nat.le_of_testBit
      intro j hj
      rw [Nat.testBit_two_pow] at hj
      have hji : i = j := of_decide_eq_true hj
      rw [← hji]
      exact hi
    have hlt : i < 3 := by
      by_contra hc
      push Not at hc
      have hge2 : (8 : Nat) ≤ 2 ^ i := by
        have h := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hc
        norm_num at h
        exact h
      omega
    have h012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h012 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hi (by decide)
    · exact Or.inr rfl
  apply Nat.le_of_testBit
  intro i hi
  rcases hbits5 i hi with rfl | rfl
  · exact h0
  · exact h2


theorem tb10 (n : Nat) : n.testBit 1 = true → n.testBit 3 = true →
    n.testBit 0 = false → n.testBit 2 = false → 10 ≤ n := by
  intro h1 h3 h0 h2
  have hbits10 : ∀ i, (10 : Nat).testBit i = true → i = 1 ∨ i = 3 := by
    intro i hi
    have hge : 2 ^ i ≤ 10 := by
      apply Nat.le_of_testBit
      intro j hj
      rw [Nat.testBit_two_pow] at hj
      have hji : i = j := of_decide_eq_true hj
      rw [← hji]
      exact hi
    have hlt : i < 4 := by
      by_contra hc
      push Not at hc
      have hge2 : (16 : Nat) ≤ 2 ^ i := by
        have h := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hc
        norm_num at h
        exact h
      omega
    have h0123 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h0123 with rfl | rfl | rfl | rfl
    · exact absurd hi (by decide)
    · exact Or.inl rfl
    · exact absurd hi (by decide)
    · exact Or.inr rfl
  apply Nat.le_of_testBit
  intro i hi
  rcases hbits10 i hi with rfl | rfl
  · exact h1
  · exact h3


theorem rr_and_val (a b : U32) : (a &&& b).val = a.val &&& b.val := rfl

theorem rr_and_eq_five (sel : U32) :
    (sel &&& 5#u32).val = 5 ↔ (sel.val.testBit 0 = true ∧ sel.val.testBit 2 = true) := by
  rw [rr_and_val]
  have h5 : (5#u32 : U32).val = 5 := rfl
  rw [h5]
  constructor
  · intro h
    have h0 : (sel.val &&& 5).testBit 0 = true := by rw [h]; rfl
    have h2 : (sel.val &&& 5).testBit 2 = true := by rw [h]; rfl
    rw [show (sel.val &&& 5).testBit 0 = sel.val.testBit 0 from by
      rw [Nat.testBit_and]; rw [show (5 : Nat).testBit 0 = true from rfl]; simp] at h0
    rw [show (sel.val &&& 5).testBit 2 = sel.val.testBit 2 from by
      rw [Nat.testBit_and]; rw [show (5 : Nat).testBit 2 = true from rfl]; simp] at h2
    exact ⟨h0, h2⟩
  · rintro ⟨h0, h2⟩
    have h0' : (sel.val &&& 5).testBit 0 = true := by
      rw [show (sel.val &&& 5).testBit 0 = sel.val.testBit 0 from by
        rw [Nat.testBit_and]; rw [show (5 : Nat).testBit 0 = true from rfl]; simp]
      exact h0
    have h2' : (sel.val &&& 5).testBit 2 = true := by
      rw [show (sel.val &&& 5).testBit 2 = sel.val.testBit 2 from by
        rw [Nat.testBit_and]; rw [show (5 : Nat).testBit 2 = true from rfl]; simp]
      exact h2
    have h1' : (sel.val &&& 5).testBit 1 = false := by
      rw [Nat.testBit_and]; rw [show (5 : Nat).testBit 1 = false from rfl]; simp
    have h3' : (sel.val &&& 5).testBit 3 = false := by
      rw [Nat.testBit_and]; rw [show (5 : Nat).testBit 3 = false from rfl]; simp
    have hge : 5 ≤ sel.val &&& 5 := tb5 _ h0' h2' h1' h3'
    have hle : sel.val &&& 5 ≤ 5 := Nat.and_le_right
    omega

theorem rr_and_eq_ten (sel : U32) :
    (sel &&& 10#u32).val = 10 ↔ (sel.val.testBit 1 = true ∧ sel.val.testBit 3 = true) := by
  rw [rr_and_val]
  have h10 : (10#u32 : U32).val = 10 := rfl
  rw [h10]
  constructor
  · intro h
    have h1 : (sel.val &&& 10).testBit 1 = true := by rw [h]; rfl
    have h3 : (sel.val &&& 10).testBit 3 = true := by rw [h]; rfl
    rw [show (sel.val &&& 10).testBit 1 = sel.val.testBit 1 from by
      rw [Nat.testBit_and]; rw [show (10 : Nat).testBit 1 = true from rfl]; simp] at h1
    rw [show (sel.val &&& 10).testBit 3 = sel.val.testBit 3 from by
      rw [Nat.testBit_and]; rw [show (10 : Nat).testBit 3 = true from rfl]; simp] at h3
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    have h1' : (sel.val &&& 10).testBit 1 = true := by
      rw [show (sel.val &&& 10).testBit 1 = sel.val.testBit 1 from by
        rw [Nat.testBit_and]; rw [show (10 : Nat).testBit 1 = true from rfl]; simp]
      exact h1
    have h3' : (sel.val &&& 10).testBit 3 = true := by
      rw [show (sel.val &&& 10).testBit 3 = sel.val.testBit 3 from by
        rw [Nat.testBit_and]; rw [show (10 : Nat).testBit 3 = true from rfl]; simp]
      exact h3
    have h0' : (sel.val &&& 10).testBit 0 = false := by
      rw [Nat.testBit_and]; rw [show (10 : Nat).testBit 0 = false from rfl]; simp
    have h2' : (sel.val &&& 10).testBit 2 = false := by
      rw [Nat.testBit_and]; rw [show (10 : Nat).testBit 2 = false from rfl]; simp
    have hge : 10 ≤ sel.val &&& 10 := tb10 _ h1' h3' h0' h2'
    have hle : sel.val &&& 10 ≤ 10 := Nat.and_le_right
    omega

theorem rr_tail (available sel : U32) :
    (do
       let i ← lift (sel &&& 5#u32)
       if i = 5#u32 then ok 0#u32
       else
         let i1 ← lift (sel &&& 10#u32)
         if i1 = 10#u32 then ok 0#u32
         else ok (sel &&& available)) =
    (if (sel.val.testBit 0 = true ∧ sel.val.testBit 2 = true) ∨
        (sel.val.testBit 1 = true ∧ sel.val.testBit 3 = true)
     then ok 0#u32
     else ok (sel &&& available)) := by
  unfold lift
  simp only [bind_ok]
  have h5 : ((sel &&& 5#u32).val = 5) ↔ (sel.val.testBit 0 = true ∧ sel.val.testBit 2 = true) :=
    rr_and_eq_five sel
  have h10 : ((sel &&& 10#u32).val = 10) ↔ (sel.val.testBit 1 = true ∧ sel.val.testBit 3 = true) :=
    rr_and_eq_ten sel
  have hc5 : (sel &&& 5#u32) = 5#u32 ↔ (sel.val.testBit 0 = true ∧ sel.val.testBit 2 = true) := by
    constructor
    · intro h; exact h5.mp (by rw [h]; rfl)
    · intro h
      have hval : (sel &&& 5#u32).val = 5 := h5.mpr h
      cases hsel : sel &&& 5#u32 with
      | mk bv =>
        rw [hsel] at hval
        simp only [UScalar.val] at hval
        have hbv : bv = (5 : BitVec UScalarTy.U32.numBits) := BitVec.eq_of_toNat_eq hval
        rw [hbv]
        rfl
  have hc10 : (sel &&& 10#u32) = 10#u32 ↔ (sel.val.testBit 1 = true ∧ sel.val.testBit 3 = true) := by
    constructor
    · intro h; exact h10.mp (by rw [h]; rfl)
    · intro h
      have hval : (sel &&& 10#u32).val = 10 := h10.mpr h
      cases hsel : sel &&& 10#u32 with
      | mk bv =>
        rw [hsel] at hval
        simp only [UScalar.val] at hval
        have hbv : bv = (10 : BitVec UScalarTy.U32.numBits) := BitVec.eq_of_toNat_eq hval
        rw [hbv]
        rfl
  by_cases h5c : (sel &&& 5#u32) = 5#u32
  · rw [ite_eq_left h5c]
    rw [ite_eq_left (Or.inl (hc5.mp h5c))]
  · rw [ite_eq_right h5c]
    by_cases h10c : (sel &&& 10#u32) = 10#u32
    · rw [ite_eq_left h10c]
      rw [ite_eq_left (Or.inr (hc10.mp h10c))]
    · rw [ite_eq_right h10c]
      rw [ite_eq_right (by
        intro hor
        rcases hor with h5' | h10'
        · exact h5c (hc5.mpr h5')
        · exact h10c (hc10.mpr h10'))]


theorem rr_val_zero_iff (required : U32) : required.val = 0 ↔ required = 0#u32 := by
  constructor
  · intro h
    cases required with
    | mk bv =>
      have hbv : bv = (0 : BitVec UScalarTy.U32.numBits) := by
        have h2 : bv.toNat = (0 : BitVec UScalarTy.U32.numBits).toNat := by
          show bv.toNat = 0
          exact h
        exact BitVec.eq_of_toNat_eq h2
      rw [hbv]
      rfl
  · intro h
    rw [h]; rfl

noncomputable def sel_of (required : U32) : U32 :=
  Classical.choose (rrLoop_total required)

theorem sel_of_spec (required : U32) :
    pma.requested_routes_loop required 0#u32 0#u32 = ok (sel_of required) :=
  Classical.choose_spec (rrLoop_total required)

theorem requested_routes_conflict_exact (available required : U32) :
    pma.requested_routes available required ⦃ routes =>
      (required.val = 0 → routes.val = available.val) ∧
      (0 < required.val →
        ((sel_of required).val &&& 5 = 5 ∨
          (sel_of required).val &&& 10 = 10 → routes.val = 0) ∧
        ((sel_of required).val &&& 5 ≠ 5 ∧
          (sel_of required).val &&& 10 ≠ 10 →
          routes.val = (sel_of required).val &&& available.val)) ⦄ := by
  have hloop := rr_loop_selected required
  have hsel_eq := sel_of_spec required
  have hbits := hloop (sel_of required) hsel_eq
  have htail : (do
         let i ← lift ((sel_of required) &&& 5#u32)
         if i = 5#u32 then ok 0#u32
         else
           let i1 ← lift ((sel_of required) &&& 10#u32)
           if i1 = 10#u32 then ok 0#u32
           else ok ((sel_of required) &&& available)) =
      (if ((sel_of required).val.testBit 0 = true ∧ (sel_of required).val.testBit 2 = true) ∨
          ((sel_of required).val.testBit 1 = true ∧ (sel_of required).val.testBit 3 = true)
       then ok 0#u32
       else ok ((sel_of required) &&& available)) := rr_tail available (sel_of required)
  unfold pma.requested_routes
  by_cases hreq : required = 0#u32
  · rw [ite_eq_left hreq]
    rw [spec_ok]
    refine ⟨?_, ?_⟩
    · intro h0
      rfl
    · intro hpos
      have h0 : required.val = 0 := (rr_val_zero_iff required).mpr hreq
      omega
  · rw [ite_eq_right hreq]
    rw [hsel_eq]
    simp only [bind_ok]
    rw [htail]
    by_cases hc5 : (sel_of required).val.testBit 0 = true ∧ (sel_of required).val.testBit 2 = true
    · rw [ite_eq_left (Or.inl hc5)]
      rw [spec_ok]
      refine ⟨?_, ?_⟩
      · intro h0
        exact absurd h0 (fun h0' => hreq ((rr_val_zero_iff required).mp h0'))
      · intro hpos
        refine ⟨?_, ?_⟩
        · intro _; rfl
        · intro hne
          have h5 : (sel_of required).val.testBit 0 = true ∧ (sel_of required).val.testBit 2 = true := hc5
          have hmask5 : (sel_of required).val &&& 5 = 5 := (rr_and_eq_five _).mpr h5
          exact absurd hmask5 hne.1
    · by_cases hc10 : (sel_of required).val.testBit 1 = true ∧ (sel_of required).val.testBit 3 = true
      · rw [ite_eq_left (Or.inr hc10)]
        rw [spec_ok]
        refine ⟨?_, ?_⟩
        · intro h0
          exact absurd h0 (fun h0' => hreq ((rr_val_zero_iff required).mp h0'))
        · intro hpos
          refine ⟨?_, ?_⟩
          · intro _; rfl
          · intro hne
            have hmask10 : (sel_of required).val &&& 10 = 10 := (rr_and_eq_ten _).mpr hc10
            exact absurd hmask10 hne.2
      · rw [ite_eq_right (by
          intro hor
          rcases hor with h | h
          · exact hc5 h
          · exact hc10 h)]
        rw [spec_ok]
        refine ⟨?_, ?_⟩
        · intro h0
          exact absurd h0 (fun h0' => hreq ((rr_val_zero_iff required).mp h0'))
        · intro hpos
          refine ⟨?_, ?_⟩
          · intro hor
            rcases hor with h5 | h10
            · exact absurd ((rr_and_eq_five _).mp h5) hc5
            · exact absurd ((rr_and_eq_ten _).mp h10) hc10
          · intro hne
            rfl

theorem sparse_peripherals (a b : U32) :
    pma.available_units 0#u32 a b true = ok 0x100f#u32 ∧
    pma.available_units a b 0#u32 false = ok 0xf#u32 := by
  simp [pma.available_units]
  have h : (1#u32 <<< 12#i32 : RustM U32) = ok 4096#u32 := by rfl
  simp only [h, bind_ok]; congr 1

end PmaProof
