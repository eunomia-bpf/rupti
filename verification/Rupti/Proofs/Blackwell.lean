import Rupti.Extraction
open Aeneas Aeneas.Std RustM WP rupti CoreModels
namespace BlackwellProof

-- Normalize the scalar patterns emitted by the extractor before splitting indices.
private theorem word_0 : (0#32#uscalar : U32).val = 0 := rfl
private theorem word_1 : (1#32#uscalar : U32).val = 1 := rfl
private theorem word_2 : (2#32#uscalar : U32).val = 2 := rfl
private theorem word_3 : (3#32#uscalar : U32).val = 3 := rfl
private theorem word_4 : (4#32#uscalar : U32).val = 4 := rfl
private theorem word_5 : (5#32#uscalar : U32).val = 5 := rfl
private theorem word_6 : (6#32#uscalar : U32).val = 6 := rfl
private theorem word_7 : (7#32#uscalar : U32).val = 7 := rfl
private theorem word_8 : (8#32#uscalar : U32).val = 8 := rfl
private theorem word_9 : (9#32#uscalar : U32).val = 9 := rfl
private theorem word_10 : (10#32#uscalar : U32).val = 10 := rfl
private theorem word_11 : (11#32#uscalar : U32).val = 11 := rfl
private theorem word_12 : (12#32#uscalar : U32).val = 12 := rfl
private theorem word_13 : (13#32#uscalar : U32).val = 13 := rfl
private theorem word_14 : (14#32#uscalar : U32).val = 14 := rfl
private theorem word_15 : (15#32#uscalar : U32).val = 15 := rfl
private theorem word_16 : (16#32#uscalar : U32).val = 16 := rfl
private theorem word_17 : (17#32#uscalar : U32).val = 17 := rfl
private theorem word_18 : (18#32#uscalar : U32).val = 18 := rfl
private theorem word_19 : (19#32#uscalar : U32).val = 19 := rfl
private theorem word_20 : (20#32#uscalar : U32).val = 20 := rfl
attribute [local simp] word_0 word_1 word_2 word_3 word_4 word_5 word_6 word_7 word_8 word_9 word_10 word_11 word_12 word_13 word_14 word_15 word_16 word_17 word_18 word_19 word_20

def registers (r : core.option.Option (U32 × U32)) : Option (Nat × Nat) :=
  match r with
  | .None => none
  | .Some (a,v) => some (a.val,v.val)


def chip (a i : U32) : core.option.Option pma.Variant :=
  if a.val = 0x140 then .Some .Volta
  else if a.val = 0x160 then .Some .Turing
  else if a.val = 0x170 then .Some (if i.val = 0 then .Ampere else if i.val = 11 then .Ga10b else .Ga10x)
  else if a.val = 0x180 then .Some .Hopper
  else if a.val = 0x190 then .Some .Ada
  else if a.val = 0x1a0 then .Some .Gb100
  else if a.val = 0x1b0 then .Some (if i.val = 0xb then .Gb20b else .Gb202)
  else .None

theorem variant (a i : U32) : pma.variant a i ⦃ r => r = chip a i ⦄ := by
  unfold pma.variant
  split <;> simp_all [chip,global_simps,
    show (320#32#uscalar : U32).val = 320 by rfl,
    show (352#32#uscalar : U32).val = 352 by rfl,
    show (368#32#uscalar : U32).val = 368 by rfl,
    show (384#32#uscalar : U32).val = 384 by rfl,
    show (400#32#uscalar : U32).val = 400 by rfl,
    show (416#32#uscalar : U32).val = 416 by rfl,
    show (432#32#uscalar : U32).val = 432 by rfl]
  all_goals split_ifs <;> simp_all [global_simps]

def smAddress (v : pma.Variant) (g t s count limit : Nat) : Nat :=
  match v with
  | .Legacy | .Volta | .Turing | .Ampere | .Ga10x | .Ga10b | .Ada => 0x180000 + g*0x4000 + (limit-count+t)*0x200 + if s = 0 then 0x400 else 0x1000
  | .Hopper => 0x180000 + g*0x8000 + (if s = 0 then 0xa00 else 0x1c00) + t*0x200
  | .Gb202 => 0x200000 + g*0x4000 + 0x800 + (t*2+s)*0x200
  | .Gb100 => 0x180000 + g*0x8000 + (if s = 0 then 0xa00 else 0x1e00) + t*0x200
  | .Gb20b => 0x180000 + g*0x4000 + (if s = 0 then 0x400 else 0x1000) + t*0x200

-- The planner rejects limits above a bank's capacity before writing any SM.
def bankCapacity : pma.Variant → Nat
  | .Legacy | .Volta | .Turing | .Ampere | .Ga10x | .Ga10b | .Ada => 6
  | .Hopper => 9
  | .Gb202 => 16
  | .Gb100 => 10
  | .Gb20b => 6

theorem bank_capacity_exact (v : pma.Variant) :
    pma.bank_capacity v ⦃ n => n.val = bankCapacity v ⦄ := by
  cases v <;> simp [pma.bank_capacity,bankCapacity,global_simps]

theorem stream_capacity (v : pma.Variant) (g t : U32) :
    pma.stream_topology_valid v g t ⦃ b => b = true →
      0 < g.val ∧ g.val ≤ 32 ∧ 0 < t.val ∧ t.val ≤ bankCapacity v ∧
      (v = .Gb202 → t.val ≤ 8 ∧ g.val ≤ 24) ∧
      (v = .Gb100 ∨ v = .Hopper → g.val ≤ 16) ⦄ := by
  cases v <;> simp [pma.stream_topology_valid,pma.bank_capacity,bankCapacity,global_simps] <;>
    split_ifs <;> simp_all [global_simps] <;> omega

-- A sparse physical selector can exceed the active count on Hopper and Blackwell.
def selectorLimit (v : pma.Variant) (count limit : Nat) : Nat :=
  match v with
  | .Hopper | .Gb202 | .Gb100 | .Gb20b => limit
  | _ => count

theorem sm_disjoint (v : pma.Variant) (g h t u sm other count limit : Nat)
    (capacity : limit ≤ bankCapacity v) (active : count ≤ limit)
    (a : t < selectorLimit v count limit) (b : u < selectorLimit v count limit) (c : sm < 2) (d : other < 2)
    (distinct : g ≠ h ∨ t ≠ u ∨ sm ≠ other) :
    smAddress v g t sm count limit + 0x128 < smAddress v h u other count limit ∨
      smAddress v h u other count limit + 0x128 < smAddress v g t sm count limit := by
  cases v <;> simp only [smAddress,bankCapacity,selectorLimit] at *
  all_goals try split_ifs
  all_goals omega

theorem sm_base (v : pma.Variant) (g t s count limit : U32) :
    pma.sm_base_for v g t s count limit ⦃ r => ∀ a, r = .Some a →
      g.val < 63 ∧ t.val < 16 ∧ s.val < 2 ∧ count.val ≤ limit.val ∧ limit.val ≤ 16 ∧
      t.val < selectorLimit v count.val limit.val ∧ limit.val ≤ bankCapacity v ∧
      a.val = smAddress v g.val t.val s.val count.val limit.val ∧
      a.val % 512 = 0 ∧ a.val + 0x128 < 0x400000 ⦄ := by
  cases v <;> unfold pma.sm_base_for pma.bank_capacity pma.sm_base smAddress bankCapacity selectorLimit <;> step*
  all_goals try (split <;> step*)
  all_goals simp_all [global_simps]
  all_goals omega

theorem gb10_registers (g t s count limit : U32) (topology : g.val < 32) :
    pma.sm_base_for .Gb20b g t s count limit ⦃ r =>
      ∀ a, r = .Some a → a.val + 0x128 < 0x204a00 ⦄ := by
  apply spec_mono (sm_base .Gb20b g t s count limit)
  intro r h a ha
  have facts := h a ha
  simp only [smAddress] at facts
  split at facts <;> omega

def domainList : pma.Variant → List U32
  | .Legacy => []
  | .Hopper => [0x180a00#u32,0x181c00#u32,0x200800#u32,0x260000#u32]
  | .Gb202 => [0x200800#u32, 0x201800#u32, 0x180400#u32, 0x263000#u32]
  | .Gb100 => [0x180a00#u32, 0x181e00#u32, 0x201800#u32, 0x24c000#u32]
  | .Volta | .Turing | .Ampere | .Ga10x | .Ga10b | .Ada | .Gb20b => [0x180400#u32, 0x181000#u32, 0x200200#u32, 0x240000#u32]

theorem domains (v : pma.Variant) :
    pma.pmm_domains v ⦃ r => (r = .None ↔ v = .Legacy) ∧
      ∀ a, r = .Some a → a.val = domainList v ⦄ := by
  cases v <;> simp [pma.pmm_domains,domainList]

theorem domains_disjoint (v : pma.Variant) :
    (domainList v).Pairwise (fun a b => a.val + 0xec < b.val ∨ b.val + 0xec < a.val) := by
  cases v <;> decide

def profileList : pma.Variant → List U32
  | .Legacy => []
  | .Hopper => [0x180a9c#u32,5#u32,0x180a9c#u32,0#u32,0x180a78#u32,0x181c78#u32,
      0x200878#u32,0x260078#u32,0x180abc#u32]
  | .Gb202 => [0x20089c#u32,5#u32,0x20089c#u32,0#u32,0x200878#u32,0x201878#u32,
      0x180478#u32,0x263078#u32,0x2008bc#u32]
  | .Gb100 => [0x180a9c#u32,5#u32,0x180a9c#u32,0#u32,0x180a78#u32,0x181e78#u32,
      0x201878#u32,0x24c078#u32,0x180abc#u32]
  | .Volta | .Turing | .Ampere | .Ga10x | .Ga10b | .Ada | .Gb20b => [0x18049c#u32,5#u32,0x18049c#u32,0#u32,0x180478#u32,0x181078#u32,
      0x200278#u32,0x240078#u32,0x1804bc#u32]

theorem profile (v : pma.Variant) :
    pma.pmm_counter_profile v ⦃ r => (r = .None ↔ v = .Legacy) ∧
      ∀ a, r = .Some a → a.val = profileList v ⦄ := by
  cases v <;> simp [pma.pmm_counter_profile,pma.pmm_counter_profile_at,pma.pmm_domains,profileList,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
    Array.index_usize,Array.make]
  all_goals (step*; simp_all [global_simps]; scalar_tac)

theorem probe_counter_offsets (a b f s : U32)
    (ha : a.val ≤ 0x1fffffff) (hb : b.val ≤ 0x1fffffff)
    (hf : f.val ≤ 0x1fffffff) (hs : s.val ≤ 0x1fffffff) :
    pma.pmm_counter_profile_at (Array.make 4#usize [a,b,f,s]) ⦃ r =>
      ∀ p, r = .Some p →
        (p.val.drop 4 |>.take 4).map (fun x => x.val - 0x78 + 0x9c) =
        [a.val + 0x9c, b.val + 0x9c, f.val + 0x9c, s.val + 0x9c] ⦄ := by
  simp [pma.pmm_counter_profile_at, Array.index_usize, Array.make]
  step*
  simp_all [global_simps]

theorem gb202_initial_matches_periodic (groups limit g t idx a b p q x y : U32)
    (masks : Array U32 32#usize)
    (sel : pma.pmm_stream_tpc_slot groups limit masks 0#u32 = ok (.Some (g, t, idx)))
    (sm0 : pma.pmm_stream_unit .Gb202 g t 0#u32 = ok (.Some (a, p, x)))
    (sm1 : pma.pmm_stream_unit .Gb202 g t 1#u32 = ok (.Some (b, q, y))) :
    pma.initial_domains .Gb202 groups limit masks =
      ok (.Some (Array.make 4#usize [a, b, 0x180400#u32, 0x263000#u32])) := by
  simp [pma.initial_domains, pma.pmm_domains, sel, sm0, sm1,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    Array.index_usize, Array.make]

def pmmStep (i : Nat) : Option (Nat × Nat) :=
  match i with
  | 0 => some (0x9c,0)
  | 1 => some (0xec,1)
  | 2 => some (0x50,0x1b1a1918)
  | 3 => some (0x40,0x1d1c)
  | 4 => some (0x20,0x0c10003f)
  | 5 => some (0x30,0x08000000)
  | 6 => some (0x34,0x0a000000)
  | 7 => some (0x6c,2)
  | 8 => some (0x9c,5)
  | _ => none

theorem pmm_program (base i : U32) :
    pma.pmm_program_write base i ⦃ r =>
      registers r = if base.val % 4 = 0 ∧ base.val + 0xec < 2^32 then
        (pmmStep i.val).map (fun (off,value) => (base.val+off,value)) else none ⦄ := by
  unfold pma.pmm_program_write
  rw [show core.num.U32.MAX = 0xffffffff#u32 by rfl]
  have subtract : ((0xffffffff#u32 - 236#u32) : RustM U32) = ok 0xffffff13#u32 := by
    rfl
  rw [subtract]
  simp only [Aeneas.Std.lift,bind_ok,pmmStep,Option.map]
  repeat' (first
    | (solve | simp_all [global_simps,registers,
        show ∀ x : Nat, x &&& 3 = x % 4 from fun x => Nat.and_two_pow_sub_one_eq_mod x 2])
    | split)
  all_goals step*
  all_goals simp_all [global_simps,registers]
  all_goals grind

 theorem pmm_step_bounds (i off value : Nat) (h : pmmStep i = some (off,value)) :
    i < 9 ∧ off % 4 = 0 ∧ off ≤ 0xec := by
  unfold pmmStep at h
  split at h <;> simp_all

theorem router (v : pma.Variant) (g i : U32) :
    pma.gpc_router_reset v g i ⦃ r => ∀ a value, r = .Some (a,value) →
      g.val < 63 ∧ a.val % 4 = 0 ∧
      ((v = .Gb100 ∧ i.val < 5 ∧
        0x180600 + g.val*0x8000 ≤ a.val ∧
        a.val ≤ 0x180600 + g.val*0x8000 + 0x120) ∨
       (v = .Gb20b ∧ i.val < 10 ∧
        0x180000 + g.val*0x4000 ≤ a.val ∧
        a.val ≤ 0x180000 + g.val*0x4000 + 0x320)) ⦄ := by
  cases v <;> simp only [pma.gpc_router_reset]
  all_goals try (solve | split <;> simp [global_simps])
  · split
    · simp [global_simps]
    · split
      · simp [global_simps]
      · step
        step
        split <;> (try step) <;> simp_all [global_simps] <;> omega
  · split
    · simp [global_simps]
    · split
      · simp [global_simps]
      · step
        step
        by_cases h5 : i < 5#u32
        · simp only [h5, ↓reduceIte, bind_ok]
          step
          split <;> (try step) <;> simp_all [global_simps] <;> omega
        · simp only [h5, ↓reduceIte, bind_ok]
          step
          step
          split <;> (try step) <;> simp_all [global_simps] <;> omega

private theorem global_program_Gb100 (i n : U32) :
    pma.global_write_for .Gb100 i n ⦃ r => ∀ a value, r = .Some (a,value) →
      0 < n.val ∧ n.val ≤ 63 ∧ a.val % 4 = 0 ∧ a.val + 4 < 0x500000 ∧ i.val < 15 ⦄ := by
  simp only [pma.global_write_for,Aeneas.Std.lift,bind_ok]
  repeat' (first | (solve | simp [global_simps]) | split)
  all_goals (step*; simp_all [global_simps]; scalar_tac)

private theorem global_program_Gb20b (i n : U32) :
    pma.global_write_for .Gb20b i n ⦃ r => ∀ a value, r = .Some (a,value) →
      0 < n.val ∧ n.val ≤ 63 ∧ a.val % 4 = 0 ∧ a.val + 4 < 0x500000 ∧ i.val < 15 ⦄ := by
  simp only [pma.global_write_for,Aeneas.Std.lift,bind_ok]
  repeat' (first | (solve | simp [global_simps]) | split)
  all_goals (step*; simp_all [global_simps]; scalar_tac)

private theorem global_program_Hopper (i n : U32) :
    pma.global_write_for .Hopper i n ⦃ r => ∀ a value, r = .Some (a,value) →
      0 < n.val ∧ n.val ≤ 63 ∧ a.val % 4 = 0 ∧ a.val + 4 < 0x500000 ∧ i.val < 15 ⦄ := by
  simp only [pma.global_write_for,Aeneas.Std.lift,bind_ok]
  repeat' (first | (solve | simp [global_simps]) | split)
  all_goals (step*; simp_all [global_simps]; scalar_tac)

theorem global_program (v : pma.Variant) (i n : U32) (modern : v = .Gb100 ∨ v = .Gb20b ∨ v = .Hopper) :
    pma.global_write_for v i n ⦃ r => ∀ a value, r = .Some (a,value) →
      0 < n.val ∧ n.val ≤ 63 ∧ a.val % 4 = 0 ∧ a.val + 4 < 0x500000 ∧ i.val < 15 ⦄ := by
  rcases modern with rfl | rfl | rfl
  · exact global_program_Gb100 i n
  · exact global_program_Gb20b i n
  · exact global_program_Hopper i n

private theorem sm_program_Gb100 (g t sm i : U32) :
    pma.sm_write_for .Gb100 g t sm i ⦃ r => ∀ a value, r = .Some (a,value) →
      g.val < 63 ∧ t.val < 16 ∧ sm.val < 2 ∧ a.val % 4 = 0 ∧ a.val ≤ 0x128 ∧ i.val < 21 ⦄ := by
  simp only [pma.sm_write_for,Aeneas.Std.lift,bind_ok]
  repeat' (first | (solve | simp [global_simps]) | split)
  all_goals step*
  all_goals simp_all [global_simps]
  all_goals scalar_tac

private theorem sm_program_Gb20b (g t sm i : U32) :
    pma.sm_write_for .Gb20b g t sm i ⦃ r => ∀ a value, r = .Some (a,value) →
      g.val < 63 ∧ t.val < 16 ∧ sm.val < 2 ∧ a.val % 4 = 0 ∧ a.val ≤ 0x128 ∧ i.val < 21 ⦄ := by
  simp only [pma.sm_write_for,Aeneas.Std.lift,bind_ok]
  repeat' (first | (solve | simp [global_simps]) | split)
  all_goals step*
  all_goals simp_all [global_simps]
  all_goals scalar_tac

theorem sm_program (v : pma.Variant) (g t sm i : U32) (modern : v = .Gb100 ∨ v = .Gb20b) :
    pma.sm_write_for v g t sm i ⦃ r => ∀ a value, r = .Some (a,value) →
      g.val < 63 ∧ t.val < 16 ∧ sm.val < 2 ∧ a.val % 4 = 0 ∧ a.val ≤ 0x128 ∧ i.val < 21 ⦄ := by
  rcases modern with rfl | rfl
  · exact sm_program_Gb100 g t sm i
  · exact sm_program_Gb20b g t sm i

def legacyGr : pma.Variant → Bool
  | .Hopper | .Gb100 | .Gb202 | .Gb20b => false
  | _ => true

theorem legacy_gr_exact (v : pma.Variant) :
    profiler_ops.legacy_gr v = ok (legacyGr v) := by
  cases v <;> simp [profiler_ops.legacy_gr, profiler_ops.pre_blackwell, legacyGr]

theorem global_legacy (v : pma.Variant) (h : legacyGr v) (i n : U32) :
    pma.global_write_for v i n = pma.global_write false i n := by
  cases v <;> simp_all [legacyGr]
  all_goals simp [pma.global_write_for,pma.global_write]
  all_goals simp_all [global_simps]

theorem global_gb202 (i n : U32) :
    pma.global_write_for .Gb202 i n = pma.global_write true i n := by
  simp [pma.global_write_for,pma.global_write]
  simp_all [global_simps]

theorem sm_legacy (v : pma.Variant) (h : legacyGr v ∨ v = .Hopper) (g t sm i : U32) :
    pma.sm_write_for v g t sm i = pma.sm_write false g t sm i := by
  cases v <;> simp_all [legacyGr]
  all_goals simp [pma.sm_write_for,pma.sm_write]
  all_goals simp_all [global_simps]

theorem sm_gb202 (g t sm i : U32) :
    pma.sm_write_for .Gb202 g t sm i = pma.sm_write true g t sm i := by
  simp [pma.sm_write_for,pma.sm_write]
  simp_all [global_simps]

/-- At 100 ms the low timer word is exact and the high word is zero. -/
theorem periodic_registers_100ms :
    (pma.pm_periodic_setup_write .Gb100 100000000#u64 (16#32#uscalar)
      ⦃ r => r = .Some (0x2b1120#u32, 10800000#u32, 0xffffffff#u32) ⦄) ∧
    (pma.pm_periodic_setup_write .Gb100 100000000#u64 (17#32#uscalar)
      ⦃ r => r = .Some (0x2b1124#u32, 0#u32, 0xffffffff#u32) ⦄) ∧
    (pma.pm_periodic_setup_write .Hopper 100000000#u64 (16#32#uscalar)
      ⦃ r => r = .Some (0x24ab00#u32, 10800000#u32, 0xffffffff#u32) ⦄) ∧
    (pma.pm_periodic_setup_write .Ada 100000000#u64 (21#32#uscalar)
      ⦃ r => r = .Some (0x24a698#u32, 10800000#u32, 0xffffffff#u32) ⦄) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp [pma.pm_periodic_setup_write, pma.pm_periodic_ticks, pma.pm_interval_valid,
      core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch, global_simps]
    step*
    have hx : x = 10800000#u64 := by scalar_tac
    subst_vars
    try rfl
  have hz : i1 = 0#u64 := by apply UScalar.eq_of_val_eq; rw [i1_post]; rfl
  rw [hz]; rfl

theorem trigger (v : pma.Variant) (i : U32) :
    pma.pm_stream_enable_write v i ⦃ r =>
      (r ≠ .None ↔ i.val < (if legacyGr v then 1 else 3)) ∧
      ∀ a value, r = .Some (a,value) → a.val % 4 = 0 ∧ a.val < 0x300000 ⦄ := by
  cases v <;> simp only [pma.pm_stream_enable_write,legacyGr]
  all_goals split <;> simp_all [global_simps]
  all_goals omega


theorem hopper_nine_tpc_accepted (g t s count limit : U32)
    (hg : g.val < 63) (hs : s.val < 2) (ht : t.val < limit.val)
    (hc : count.val ≤ limit.val) (hl : limit.val ≤ 9) :
    pma.sm_base_for .Hopper g t s count limit ⦃ r =>
      ∃ a, r = .Some a ∧ a.val = smAddress .Hopper g.val t.val s.val count.val limit.val ⦄ := by
  unfold pma.sm_base_for pma.bank_capacity smAddress
  step*
  by_cases hs0 : s = 0#u32
  · simp only [hs0, ite_true, bind_ok]
    step*
  · simp only [hs0, ite_false, bind_ok]
    step*
    have hne : s.val ≠ 0 := fun h => hs0 (by scalar_tac)
    exact ⟨_, rfl, by simp_all [global_simps]⟩

theorem hopper_above_nine_rejected (g t s count limit : U32) (hl : 9 < limit.val) :
    pma.sm_base_for .Hopper g t s count limit ⦃ r => r = .None ⦄ := by
  unfold pma.sm_base_for pma.bank_capacity
  step*


/-- Cross-consistency: for every supported architecture, `pmm_domains` SM0 and SM1 bases match
    the PC layout except on GB202, whose stream banks are split. -/
theorem domains_match_sm_base (v : pma.Variant) (hne : v ≠ .Legacy) :
    (domainList v)[0]?.map UScalar.val = some (smAddress v 0 0 0 (bankCapacity v) (bankCapacity v)) ∧
    (domainList v)[1]?.map UScalar.val = some (match v with | .Gb202 => 0x201800 | _ => smAddress v 0 0 1 (bankCapacity v) (bankCapacity v)) := by
  cases v <;> simp_all [domainList, smAddress, bankCapacity]; contradiction

end BlackwellProof
