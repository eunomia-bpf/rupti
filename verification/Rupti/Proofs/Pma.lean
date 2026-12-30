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
  | 2#uscalar => 3072#u32
  | 6#uscalar => 4096#u32
  | _ => if 3#u32 ≤ i then (if i ≤ 5#u32 then 512#u32 else 0#u32) else 0#u32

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
  simp only [bind_ok,
    show 1#u32 <<< 10#i32 = ok 1024#u32 from rfl,
    show 1#u32 <<< 11#i32 = ok 2048#u32 from rfl]
  split <;> try rfl
  split_ifs <;> split <;> first | contradiction | rfl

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
def armedCounters (u : U32) : U32 :=
  let sm := if u &&& 1#u32 != 0#u32 then 81#u32 else 0#u32
  let sm := if u &&& 2#u32 != 0#u32 then sm ||| 32#u32 else sm
  let sm := if u &&& 4#u32 != 0#u32 then sm ||| 128#u32 else sm
  let sm := if u &&& 8#u32 != 0#u32 then sm ||| 2#u32 else sm
  let stalls : U32 := ⟨(u.bv &&& 496#32) <<< 11⟩
  let c := sm ||| stalls
  let c := if u &&& 512#u32 != 0#u32 then c ||| 1544#u32 else c
  let c := if u &&& 1024#u32 != 0#u32 then
    let total := c ||| 4#u32
    if u &&& 2048#u32 != 0#u32 then total ||| 256#u32 else total
    else c
  if u &&& 4096#u32 != 0#u32 then c ||| 30720#u32 else c

private theorem select_ok (p : Prop) [Decidable p] (a b : U32) :
    (if p then ok a else ok b) = ok (if p then a else b) := by split <;> rfl

theorem pmm_armed_counter_mask_exact (u : U32) :
    pma.pmm_armed_counter_mask u = ok (armedCounters u) := by
  simp only [pma.pmm_armed_counter_mask, lift, bind_ok, select_ok,
    show ∀ x : U32, x <<< 11#i32 = ok (⟨x.bv <<< 11⟩ : U32) from fun _ => rfl,
    show 1#u32 <<< 0#i32 = ok 1#u32 from rfl,
    show 1#u32 <<< 1#i32 = ok 2#u32 from rfl,
    show 1#u32 <<< 2#i32 = ok 4#u32 from rfl,
    show 1#u32 <<< 3#i32 = ok 8#u32 from rfl,
    show 1#u32 <<< 4#i32 = ok 16#u32 from rfl,
    show 1#u32 <<< 5#i32 = ok 32#u32 from rfl,
    show 1#u32 <<< 6#i32 = ok 64#u32 from rfl,
    show 1#u32 <<< 7#i32 = ok 128#u32 from rfl,
    show 1#u32 <<< 8#i32 = ok 256#u32 from rfl,
    show 1#u32 <<< 9#i32 = ok 512#u32 from rfl,
    show 1#u32 <<< 10#i32 = ok 1024#u32 from rfl,
    show 1#u32 <<< 12#i32 = ok 4096#u32 from rfl,
    show 1#u32 <<< 13#i32 = ok 8192#u32 from rfl,
    show 1#u32 <<< 14#i32 = ok 16384#u32 from rfl]
  rfl

theorem all_metrics_exact : cupti_ops.PM_ALL_METRICS = ok 1048575#u32 := by
  have h : cupti_ops.PM_ALL_METRICS ⦃ r => r = 1048575#u32 ⦄ := by
    unfold cupti_ops.PM_ALL_METRICS cupti_ops.PM_COUNTER_SLOTS
    step*
  obtain ⟨_, he, rfl⟩ := spec_imp_exists h
  exact he

theorem pmm_armed_counter_mask_limits :
    pma.pmm_armed_counter_mask 0#u32 = ok 0#u32 ∧
    pma.pmm_armed_counter_mask 8191#u32 = cupti_ops.PM_ALL_METRICS := by
  rw [pmm_armed_counter_mask_exact, pmm_armed_counter_mask_exact, all_metrics_exact]
  constructor <;> rfl

def unitCounters (slot : U32) : U32 :=
  match slot with
  | 0#uscalar => 81#u32
  | 1#uscalar => 32#u32
  | 2#uscalar => 128#u32
  | 3#uscalar => 2#u32
  | 4#uscalar => 32768#u32
  | 5#uscalar => 65536#u32
  | 6#uscalar => 131072#u32
  | 7#uscalar => 262144#u32
  | 8#uscalar => 524288#u32
  | 9#uscalar => 1544#u32
  | 10#uscalar => 260#u32
  | 11#uscalar => 256#u32
  | 12#uscalar => 30720#u32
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
    show 1#u32 <<< 8#i32 = ok 256#u32 from rfl,
    show 1#u32 <<< 11#i32 = ok 2048#u32 from rfl,
    show 1#u32 <<< 12#i32 = ok 4096#u32 from rfl,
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

end PmaProof
