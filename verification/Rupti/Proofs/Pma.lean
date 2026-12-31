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

theorem periodic_tensor_sum_only :
    pma.periodic_metric_slot_mask 4#u32 = ok 2#u32 ∧
    pma.periodic_metric_slot_mask 5#u32 = ok 0#u32 ∧
    pma.periodic_metric_slot_mask 2#u32 = ok 32#u32 := by
  exact ⟨rfl,rfl,rfl⟩

theorem sparse_peripherals (a b : U32) :
    pma.available_units 0#u32 a b true = ok 0x100f#u32 ∧
    pma.available_units a b 0#u32 false = ok 0xf#u32 := by
  simp [pma.available_units]
  have h : (1#u32 <<< 12#i32 : RustM U32) = ok 4096#u32 := by rfl
  simp only [h, bind_ok]; congr 1

end PmaProof
