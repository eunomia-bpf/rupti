import Rupti.Proofs.Storage
import Rupti.Proofs.Activity
open Aeneas Aeneas.Std RustM WP rupti CoreModels
set_option maxHeartbeats 32000000
set_option maxRecDepth 4096
namespace RecordProof

theorem region (base n : Usize) :
    activity.region base n ⦃ b => b → base.val ≠ 0 ∧ base.val % 8 = 0 ∧ base.val+n.val < Usize.size ⦄ := by
  unfold activity.region
  step*
  simp_all [global_simps,show ∀ x : Nat, x &&& 7 = x % 8 from fun x => Nat.and_two_pow_sub_one_eq_mod x 3]
  scalar_tac

theorem metadata (n w : activity.Work) (id stream : U32) :
    activity.graph_work n w id stream ⦃ r => r.id = id ∧ r.stream = stream ∧ r.graph = w.graph ∧
      r.node = n.node ∧ r.name = n.name ∧ r.grid = n.grid ∧ r.block = n.block ⦄ := by
  simp [activity.graph_work]

theorem mask (k : U64) (d a c g : Bool) :
    activity.site_mask k d a c g ⦃ m => ¬a → ¬c → ¬g → m = k &&& (~~~48#u64) ⦄ := by
  unfold activity.site_mask
  cases a <;> cases c <;> cases g <;> cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> step*

theorem select (w : activity.Work) (m : U64) (id s : U32) (r t : Bool) :
    activity.select w m id r s t ⦃ out => out.2.id = id ∧ (out.1 → out.2.graph.val = 0) ⦄ := by
  unfold activity.select
  step*
  split_ifs <;> step*
  all_goals repeat
    split <;> step*

theorem copy (x : U32) :
    activity.copy_detail x ⦃ r => x = 1#u32 → r.val = 0x1030101 ⦄ := by
  unfold activity.copy_detail activity.copy_detail_mem
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all <;> step*
  intro hx; subst x; contradiction

@[step] theorem pair (lo hi : U32) :
    activity.pair lo hi ⦃ x => x.val % 4294967296 = lo.val ∧ x.val / 4294967296 = hi.val ⦄ := by
  unfold activity.pair
  step*
  simp_all [global_simps,Nat.shiftLeft_eq]
  constructor
  · rw [show (4294967296 : Nat) = 2^32 from rfl,Nat.or_mod_two_pow]
    simp [Nat.mod_eq_of_lt (show hi.val * 4294967296 < U64.size by scalar_tac), Nat.mod_eq_of_lt (show lo.val < 4294967296 by scalar_tac)]
  · rw [Nat.mod_eq_of_lt (show hi.val * 4294967296 < U64.size by scalar_tac)]
    rw [show (4294967296 : Nat) = 2^32 from rfl, ← Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_or_distrib]
    simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (show lo.val < 4294967296 by scalar_tac)]

def scale (n d : Nat) := min 18446744073709551615 (n*d)

def volume (d : Array U32 3#usize) (n : Nat) :=
  scale (scale (scale n (d.val[0]'(by simp)).val) (d.val[1]'(by simp)).val) (d.val[2]'(by simp)).val

@[step] theorem scaled (x y : U64) :
    core.num.U64.saturating_mul x y ⦃ r => r.val = scale x.val y.val ⦄ := by
  unfold core.num.U64.saturating_mul rust_primitives.arithmetic.saturating_mul_u64
  simp only [spec_ok, usaturating_mul, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
  change (BitVec.ofNat 64 (scale x.val y.val)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold scale; omega)]

@[step] theorem volume_exact (d : Array U32 3#usize) (n : U64) :
    activity.volume d n ⦃ r => r.val = volume d n.val ⦄ := by
  unfold activity.volume volume
  step*

theorem external (d id : U32) (v : U64) :
    activity.external d v id ⦃ r => r.val[1]? = some v ∧ (r.val[2]'(by simp)).val = id.val ⦄ := by
  unfold activity.external
  step*; simp_all [Array.make,global_simps]

theorem update (r : Array U64 28#usize) (i : Usize) (v : U64) (h : i.val < 28) :
    r.update i v = ok (r.set i v) := by
  have hs : r.update i v ⦃ t => t = r.set i v ⦄ := by
    step*
  obtain ⟨t,e,rfl⟩ := spec_imp_exists hs
  exact e

theorem first (r : Array U64 28#usize) :
    r.index_mut_usize 0#usize = ok (r.val[0]'(by simp),r.set 0#usize) := by
  have hs : r.index_mut_usize 0#usize ⦃ t => t = (r.val[0]'(by simp),r.set 0#usize) ⦄ := by
    unfold Array.index_mut_usize; step*
  obtain ⟨t,e,rfl⟩ := spec_imp_exists hs
  exact e

end RecordProof

namespace RecordProof
theorem mask_exact (k : U64) (d a c g : Bool) :
    activity.site_mask k d a c g ⦃ m => m.val =
      ((k &&& (~~~48#u64)).val ||| (if a then if d then 16 else 32 else 0) |||
        (if c then 2^63 else 0) ||| (if g then 2^62 else 0)) ⦄ := by
  unfold activity.site_mask
  cases a <;> cases c <;> cases g <;> cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> step*
  all_goals simp only [UScalar.val_or, Nat.or_zero] at *
  all_goals simp_all only [show U64.size = 18446744073709551616 by scalar_tac, Nat.shiftLeft_eq]; rfl

theorem copy_exact (x : U32) :
    activity.copy_detail x ⦃ r => r.val = (x.val |||
      (if x.val = 1 ∨ x.val = 9 then 256 else if x.val = 2 ∨ x.val = 8 ∨ x.val = 10 then 768 else 0) |||
      (if x.val = 2 ∨ x.val = 9 then 65536 else if x.val = 1 ∨ x.val = 8 ∨ x.val = 10 then 196608 else 0) |||
      16777216) ⦄ := by
  unfold activity.copy_detail activity.copy_detail_mem
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all <;> step*
  all_goals split
  all_goals simp_all [global_simps,show U32.size = 4294967296 by scalar_tac,show (1#32#uscalar : U32).val = 1 by rfl, show (2#32#uscalar : U32).val = 2 by rfl, show (8#32#uscalar : U32).val = 8 by rfl, show (9#32#uscalar : U32).val = 9 by rfl, show (10#32#uscalar : U32).val = 10 by rfl]

def fallback (k : U32) (m : U64) :=
  if k = 10#u32 ∧ m.val &&& 1024 = 0 then 3#u32 else k

def filtered (k : U32) (m : Nat) :=
  if k.val ≥ 64 ∨ m &&& ((1 <<< k.val) % U64.size) = 0 then 0#u32 else k

theorem select_exact (w : activity.Work) (m : U64) (id s : U32) (r t : Bool) :
    activity.select w m id r s t ⦃ out =>
      out.2.kind = filtered (fallback w.kind m) m.val ∧
      out.2.id = id ∧ out.2.runtime.val = r.toNat ∧
      out.2.stream = (if w.kind = 38#u32 ∧ (w.detail = 1#u32 ∨ w.detail = 4#u32)
        then core.num.U32.MAX else s) ∧
      out.2.sequence.val = (if w.kind = 36#u32 then id.val else w.sequence.val) ∧
      (out.1 ↔ out.2.kind ≠ 0#u32 ∧ w.graph = 0#u32 ∧ out.2.kind ≠ 38#u32 ∧
        (out.2.kind ≠ 36#u32 ∨ t)) ⦄ := by
  have width : U64.size = 18446744073709551616 := by scalar_tac
  have stream : (if w.kind = 38#u32 then
      if w.detail = 1#u32 then ok core.num.U32.MAX else
      if w.detail = 4#u32 then ok core.num.U32.MAX else ok s else ok s)
      ⦃ u => u = if w.kind = 38#u32 ∧ (w.detail = 1#u32 ∨ w.detail = 4#u32)
        then core.num.U32.MAX else s ⦄ := by split_ifs <;> simp_all
  have kind : (if w.kind = 10#u32 then do
      let bit ← 1#u64 <<< 10#i32
      let x ← lift (m &&& bit)
      if x = 0#u64 then ok 3#u32 else ok w.kind
    else ok w.kind) ⦃ k => k = fallback w.kind m ⦄ := by
    unfold fallback
    step*; simp_all [global_simps]
  unfold activity.select
  apply spec_bind (show lift (UScalar.cast_fromBool .U32 r) ⦃ i => i.val = r.toNat ⦄ by step*)
  intro i hi
  apply spec_bind stream
  intro u hu
  apply spec_bind kind
  intro k hk
  have seq : (if k = 36#u32 then ok (UScalar.cast .U64 id) else ok w.sequence)
      ⦃ v => v.val = (if k = 36#u32 then id.val else w.sequence.val) ⦄ := by
    split_ifs <;> simp_all [global_simps]
  apply spec_bind seq
  intro v hv
  have finalKind : (if k ≥ 64#u32 then ok 0#u32 else do
      let bit ← 1#u64 <<< k
      let x ← lift (m &&& bit)
      if x = 0#u64 then ok 0#u32 else ok k) ⦃ z => z = filtered k m.val ⦄ := by
    unfold filtered
    step*; simp_all [global_simps]
  have same : k = 36#u32 ↔ w.kind = 36#u32 := by rw [hk]; unfold fallback; split <;> simp_all
  apply spec_bind finalKind
  intro z hz
  simp only [same] at hv
  rw [hk] at hz
  split_ifs <;> simp [hz,hu,hv,hi] <;> grind

theorem select_cuda_event_requires_explicit_bit
    (w : activity.Work) (m : U64) (id s : U32) (r t : Bool)
    (hno36 : m.val &&& 68719476736 = 0) :
    activity.select w m id r s t ⦃ out =>
      out.2.kind ≠ 36#u32 ∧
      (w.kind = 36#u32 → out.2.kind = 0#u32 ∧ out.1 = false ∧ out.2.sequence.val = id.val) ⦄ := by
  have width : U64.size = 18446744073709551616 := by scalar_tac
  have h := select_exact w m id s r t
  refine spec_mono h ?_
  intro out ⟨hkind, _, _, _, hseq, htime⟩
  have hbit36 : (1 <<< (36#u32).val) % U64.size = 68719476736 := by
    rw [width]; decide
  constructor
  · intro h36
    rw [h36] at hkind
    unfold filtered at hkind
    split at hkind
    · exact absurd hkind (by decide)
    · rename_i hneg
      have hfb : fallback w.kind m = 36#u32 := hkind.symm
      rw [hfb, hbit36] at hneg
      exact hneg (Or.inr hno36)
  · intro hw36
    have hfb : fallback w.kind m = 36#u32 := by
      unfold fallback; simp [hw36]
    have hzero : out.2.kind = 0#u32 := by
      rw [hkind, hfb]
      unfold filtered
      rw [hbit36]
      simp [hno36]
    have hnot : out.1 = false := by
      cases h1 : out.1
      · rfl
      · exfalso
        have := htime.mp h1
        exact this.1 hzero
    exact ⟨hzero, hnot, by simpa [hw36] using hseq⟩
end RecordProof

namespace RecordProof
def packed (lo hi : U32) := lo.val ||| hi.val <<< 32 % U64.size

@[local step] theorem pair_exact (lo hi : U32) :
    activity.pair lo hi ⦃ r => r.val = packed lo hi ⦄ := by
  unfold activity.pair packed
  step*

theorem resources (w : activity.Work) (k : activity.KernelResources) :
    w.set_kernel k ⦃ r => r.detail = k.static_shared_memory ∧
      r.event = k.local_memory_per_thread ∧
      r.bytes.val = ((((k.registers_per_thread.val <<< 16) % U32.size |||
        (k.shared_memory_config.val <<< 8) % U32.size) ||| k.cache_config.val) |||
        (max k.shared_memory_executed.val
          (min (k.static_shared_memory.val + w.dynamic.val) U32.max) <<< 32) % U64.size) ∧
      r.sequence.val = packed (k.cluster.val[0]'(by simp)) (k.cluster.val[1]'(by simp)) ∧
      r.runtime = k.cluster.val[2]'(by simp) ∧ r.grid = w.grid ∧ r.block = w.block ⦄ := by
  unfold activity.Work.set_kernel CoreModels.core.num.U32.saturating_add
    rust_primitives.arithmetic.saturating_add_u32
  step*
  have hsat : (UScalar.saturating_add k.static_shared_memory w.dynamic).val =
      min (k.static_shared_memory.val + w.dynamic.val) U32.max := by
    simp only [UScalar.saturating_add, UScalar.max_UScalarTy_U32_eq, U32.max_eq]
    change (BitVec.ofNat 32 (min 4294967295 (k.static_shared_memory.val + w.dynamic.val))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  split
  · rename_i hge
    step*
    have hex : max k.shared_memory_executed.val
        (min (k.static_shared_memory.val + w.dynamic.val) U32.max) =
        k.shared_memory_executed.val := by scalar_tac
    rw [hex]; clear hex hsat hge
    simp_all [global_simps, packed]
  · rename_i hge
    step*
    have hex : max k.shared_memory_executed.val
        (min (k.static_shared_memory.val + w.dynamic.val) U32.max) =
        (UScalar.saturating_add k.static_shared_memory w.dynamic).val := by scalar_tac
    rw [hex]; clear hex hsat hge
    simp_all [global_simps, packed]

def layout (w : activity.Work) (a b : U64) (rc : I32) : List Nat :=
  let z := if b < a then a.val else b.val
  let grid := w.grid.val
  let block := w.block.val
  let k := w.kind.val
  if k = 3 ∨ k = 10 then
    let total := volume w.grid (volume w.block w.event.val)
    [packed w.kind (UScalar.cast .U32 w.bytes),0,a.val,z,z,packed w.device w.context,packed w.stream (grid[0]'(by simp [grid])),
     packed (grid[1]'(by simp [grid])) (grid[2]'(by simp [grid])),
     packed (block[0]'(by simp [block])) (block[1]'(by simp [block])),
     packed (block[2]'(by simp [block])) w.detail,packed w.dynamic w.event,
     (total % 4294967296 ||| w.id.val <<< 32 % U64.size),w.id.val,w.name.val,
     0,0,0,w.bytes.val &&& 18446744069414584320,w.node.val,packed 0#u32 w.graph,0,0,
     w.sequence.val,w.runtime.val,total,0,0,0]
  else if k = 1 ∨ k = 2 then
    [packed w.kind w.detail,w.bytes.val,a.val,z,packed w.device w.context,packed w.stream w.id,
     if k = 2 then (if w.event = 0#u32 then 196609 else 196608) else if w.runtime = 0#u32 then 0 else w.id.val,0,0,0,0,
     if w.sequence = 0#u64 then 1 else w.sequence.val] ++ List.replicate 16 0
  else if k = 12 then
    [packed w.kind w.detail,a.val,packed w.id 2#u32,packed w.dynamic w.stream,0,w.name.val] ++
      List.replicate 22 0
  else if k = 17 then
    [packed w.kind 65536#u32,packed 2#u32 w.dynamic,w.stream.val,a.val,z] ++ List.replicate 23 0
  else if k = 22 then
    [packed w.kind w.detail,w.bytes.val,a.val,z,packed w.device w.context,
     packed w.stream (grid[0]'(by simp [grid])),packed (grid[1]'(by simp [grid]))
     (block[0]'(by simp [block])),packed (block[1]'(by simp [block])) w.id] ++ List.replicate 20 0
  else if k = 37 then
    [packed w.kind w.context,packed w.stream w.dynamic,packed w.detail w.id] ++ List.replicate 25 0
  else if k = 45 then
    [packed w.kind w.detail,w.node.val,w.bytes.val,a.val,b.val,0,0,
     packed w.dynamic w.device,w.context.val] ++ List.replicate 19 0
  else if k = 49 then
    [packed w.kind w.event,packed w.detail w.id,w.node.val,w.bytes.val,a.val,0,
     packed w.dynamic w.device,packed w.context w.stream,0,w.sequence.val] ++ List.replicate 18 0
  else if k = 36 then
    [packed w.kind w.id,packed w.context w.stream,w.event.val,w.device.val,0,z,w.sequence.val] ++
      List.replicate 21 0
  else if k = 38 then
    [packed w.kind w.detail,a.val,z,packed w.id w.context,packed w.stream w.event,w.sequence.val,
      (rc.val % 4294967296).toNat] ++ List.replicate 21 0
  else k :: List.replicate 27 0

set_option maxHeartbeats 32000000 in
theorem encode_exact (w : activity.Work) (a b : U64) (rc : I32) :
    activity.encode w a b rc ⦃ r => r.val.map (·.val) = layout w a b rc ⦄ := by
  unfold activity.encode
  apply spec_bind (StorageProof.words _ _)
  intro z hz
  split <;> simp only [first, lift, bind_ok]
  all_goals split <;> (try simp (disch := simp) only [update, bind_ok]) <;> step*
  all_goals try split_ifs <;> step*
  all_goals subst z
  all_goals simp_all [global_simps,layout,packed,show U64.size = 18446744073709551616 by scalar_tac,Array.repeat,List.replicate_succ,
    show (1#32#uscalar : U32).val = 1 by rfl,
    show (2#32#uscalar : U32).val = 2 by rfl,
    show (3#32#uscalar : U32).val = 3 by rfl,
    show (10#32#uscalar : U32).val = 10 by rfl,
    show (12#32#uscalar : U32).val = 12 by rfl,
    show (17#32#uscalar : U32).val = 17 by rfl,
    show (22#32#uscalar : U32).val = 22 by rfl,
    show (37#32#uscalar : U32).val = 37 by rfl,
    show (45#32#uscalar : U32).val = 45 by rfl,
    show (49#32#uscalar : U32).val = 49 by rfl,
    show (36#32#uscalar : U32).val = 36 by rfl,
    show (38#32#uscalar : U32).val = 38 by rfl]

theorem packed_low (lo hi : U32) : packed lo hi % 4294967296 = lo.val := by
  obtain ⟨v,h,hlo,_⟩ := spec_imp_exists (pair lo hi)
  have exactPair := pair_exact lo hi
  simp [h] at exactPair
  rw [← exactPair,hlo]

theorem total_high (n : Nat) (id : U32) :
    (n % 4294967296 ||| id.val <<< 32 % U64.size) / 4294967296 = id.val := by
  simp only [Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show id.val * 2^32 < U64.size by scalar_tac)]
  rw [show (4294967296 : Nat) = 2^32 from rfl, ← Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_or_distrib]
  simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.mod_lt n (by decide : 0 < 4294967296))]

theorem encode (w : activity.Work) (a b : U64) (rc : I32) :
    activity.encode w a b rc ⦃ r => (r.val[0]'(by simp)).val % 4294967296 = w.kind.val ∧
      (w.kind.val = 3 ∨ w.kind.val = 10 → r.val[2]? = some a ∧
       (r.val[3]'(by simp)).val ≥ a.val ∧ (r.val[11]'(by simp)).val / 4294967296 = w.id.val) ⦄ := by
  refine spec_mono (encode_exact w a b rc) ?_
  intro r h
  have at0 := congrArg (fun xs => xs[0]?) h
  have at2 := congrArg (fun xs => xs[2]?) h
  have at3 := congrArg (fun xs => xs[3]?) h
  have at11 := congrArg (fun xs => xs[11]?) h
  simp at at0 at2 at3 at11
  constructor
  · have first_word : ((layout w a b rc)[0]?).map (· % 4294967296) = some w.kind.val := by
      simp only [layout, List.cons_append]
      by_cases k : w.kind.val = 3 ∨ w.kind.val = 10
      · simp [k, packed_low]
      rw [ite_eq_right k]
      repeat' split
      all_goals first | exact congrArg some (packed_low _ _) | exact congrArg some (Nat.mod_eq_of_lt (by scalar_tac))
    rw [← at0] at first_word
    exact Option.some.inj first_word
  · intro kernel
    simp [layout,kernel] at at2 at3 at11
    simp [at3, at11,total_high]
    constructor
    · scalar_tac
    · split <;> scalar_tac

theorem kernel_local_memory_total_spec (lpt : U32) (grid block : Array U32 3#usize)
    (stack_lim max_thr : U64) :
    activity.kernel_local_memory_total lpt grid block stack_lim max_thr ⦃ r =>
      r.val = max (volume grid (volume block lpt.val)) (min (stack_lim.val * max_thr.val) U64.max) ⦄ := by
  unfold activity.kernel_local_memory_total
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨pg, hpg⟩
  apply spec_bind (ActivityProof.sat_mul_u64_spec stack_lim max_thr)
  intro dt hdt
  split <;> simp_all
  omega

@[step] theorem kernel_shmem_limit_config_spec
    (static_smem dynamic_smem max_dynamic_optin default_max_per_block : U32) :
    activity.kernel_shmem_limit_config static_smem dynamic_smem max_dynamic_optin
      default_max_per_block ⦃ r =>
      let limit := if default_max_per_block.val > 0 then default_max_per_block.val else 49152
      (r = 1#u8 ↔ max_dynamic_optin.val > limit ∨ static_smem.val + dynamic_smem.val > limit) ∧
      (r = 0#u8 ∨ r = 1#u8) ⦄ := by
  unfold activity.kernel_shmem_limit_config
  split <;> step*

theorem apply_kernel_extra_exact (w : Array U64 28#usize) (ext : activity.KernelExtra) :
    activity.apply_kernel_extra w ext ⦃ r =>
      (r.val[19]'(by simp)).val % 4294967296 = (ext.shmem_limit_config &&& 1#u8).val ∧
      (r.val[19]'(by simp)).val / 4294967296 = (w.val[19]'(by simp)).val / 4294967296 ∧
      (r.val[21]'(by simp)).val % 4294967296 = ext.channel_id.val ∧
      (r.val[21]'(by simp)).val / 4294967296 = ext.channel_type.val ∧
      (r.val[25]'(by simp)).val % 4294967296 = ext.max_potential_cluster_size.val ∧
      (r.val[25]'(by simp)).val / 4294967296 = ext.max_active_clusters.val ∧
      (r.val[27]'(by simp)).val = (IScalar.hcast .U32 ext.priority).val ∧
      (ext.local_memory_total ≠ 0#u64 → r.val[24]? = some ext.local_memory_total) ⦄ := by
  unfold activity.apply_kernel_extra
  step as ⟨i, _⟩
  step as ⟨i1, _⟩
  step as ⟨cr, _⟩
  step as ⟨i2, _⟩
  step as ⟨cp, _⟩
  step as ⟨i3, _, _⟩
  step as ⟨i4, _⟩
  step as ⟨i5, _⟩
  step as ⟨i6, _⟩
  rw [update w 17#usize i6 (by decide), bind_ok]
  step as ⟨i7, hi7, _⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, _, hi9⟩
  step as ⟨i10, hi10, _⟩
  step as ⟨i11, hi11⟩
  have hi8_val : i8.val = (ext.shmem_limit_config &&& 1#u8).val := by
    rw [hi8, UScalar.cast_val_eq]
    have hlt : i7.val < 2 ^ 32 := by have := i7.hBounds; simp [UScalarTy.numBits] at this; omega
    simpa [UScalarTy.numBits, hi7] using Nat.mod_eq_of_lt hlt
  have hi9_val : i9 = w.val[19]'(by simp) := by
    simpa [Array.set] using hi9
  have hi11_val : i11.val = (w.val[19]'(by simp)).val / 4294967296 := by
    rw [hi11, UScalar.cast_val_eq, hi10, hi9_val, Nat.shiftRight_eq_div_pow]
    have hlt : (w.val[19]'(by simp)).val / 2 ^ 32 < 2 ^ 32 := by
      have := (w.val[19]'(by simp)).hBounds
      simp [UScalarTy.numBits] at this
      omega
    simpa [UScalarTy.numBits] using Nat.mod_eq_of_lt hlt
  apply spec_bind (RecordProof.pair i8 i11)
  intro i12 ⟨hi12_lo, hi12_hi⟩
  rw [update _ 19#usize i12 (by decide), bind_ok]
  apply spec_bind (RecordProof.pair ext.channel_id ext.channel_type)
  intro i13 ⟨hi13_lo, hi13_hi⟩
  have h21 : ((w.set 17#usize i6).set 19#usize i12).index_mut_usize 21#usize =
      ok (((w.set 17#usize i6).set 19#usize i12).val[21]'(by simp),
          ((w.set 17#usize i6).set 19#usize i12).set 21#usize) := by
    have hs : ((w.set 17#usize i6).set 19#usize i12).index_mut_usize 21#usize ⦃ t =>
        t = (((w.set 17#usize i6).set 19#usize i12).val[21]'(by simp),
             ((w.set 17#usize i6).set 19#usize i12).set 21#usize) ⦄ := by
      unfold Array.index_mut_usize; step*
    obtain ⟨t, e, rfl⟩ := spec_imp_exists hs; exact e
  rw [h21, bind_ok]
  split
  · rename_i hne
    step as ⟨i14, _, _⟩
    step as ⟨i15, _⟩
    step as ⟨i16, _⟩
    step as ⟨i17, _⟩
    step as ⟨i18, _⟩
    rw [update _ 11#usize i18 (by decide), bind_ok]
    rw [update _ 24#usize ext.local_memory_total (by decide), bind_ok]
    apply spec_bind (RecordProof.pair ext.max_potential_cluster_size ext.max_active_clusters)
    intro i19 ⟨hi19_lo, hi19_hi⟩
    rw [update _ 25#usize i19 (by decide), bind_ok]
    step as ⟨i20, hi20⟩
    step as ⟨i21, hi21⟩
    rw [update _ 27#usize i21 (by decide)]
    apply (spec_ok _).mpr
    simp_all [global_simps]
  · rename_i heq
    have hzero : ext.local_memory_total = 0#u64 := by
      by_contra hne
      apply heq
      simp [bne, hne]
    simp only [bind_ok]
    apply spec_bind (RecordProof.pair ext.max_potential_cluster_size ext.max_active_clusters)
    intro i19 ⟨hi19_lo, hi19_hi⟩
    rw [update _ 25#usize i19 (by decide), bind_ok]
    step as ⟨i20, hi20⟩
    step as ⟨i21, hi21⟩
    rw [update _ 27#usize i21 (by decide)]
    apply (spec_ok _).mpr
    simp_all [global_simps]

theorem apply_mem_extra_exact (w : Array U64 28#usize) (gnode : U64) (gid cid ctype : U32) :
    activity.apply_mem_extra w gnode gid cid ctype ⦃ r =>
      r.val[8]? = some gnode ∧
      (r.val[9]'(by simp)).val % 4294967296 = gid.val ∧
      (r.val[9]'(by simp)).val / 4294967296 = cid.val ∧
      (r.val[10]'(by simp)).val = ctype.val ⦄ := by
  unfold activity.apply_mem_extra
  rw [update w 8#usize gnode (by decide), bind_ok]
  apply spec_bind (RecordProof.pair gid cid)
  intro i ⟨hi_lo, hi_hi⟩
  rw [update _ 9#usize i (by decide), bind_ok]
  step as ⟨i1, hi1⟩
  rw [update _ 10#usize i1 (by decide)]
  apply (spec_ok _).mpr
  simp_all [global_simps]









theorem encode_work_exact (w : activity.Work) (a b : U64) (rc : I32) (ext : activity.KernelExtra) :
    activity.encode_work w a b rc ext ⦃ r =>
      ((w.kind = 3#u32 ∨ w.kind = 10#u32) →
        (r.val[19]'(by simp)).val % 4294967296 = (ext.shmem_limit_config &&& 1#u8).val ∧
        (r.val[19]'(by simp)).val / 4294967296 = w.graph.val ∧
        (r.val[21]'(by simp)).val % 4294967296 = ext.channel_id.val ∧
        (r.val[21]'(by simp)).val / 4294967296 = ext.channel_type.val ∧
        (r.val[25]'(by simp)).val % 4294967296 = ext.max_potential_cluster_size.val ∧
        (r.val[25]'(by simp)).val / 4294967296 = ext.max_active_clusters.val ∧
        (r.val[27]'(by simp)).val = (IScalar.hcast .U32 ext.priority).val ∧
        (ext.local_memory_total ≠ 0#u64 → r.val[24]? = some ext.local_memory_total)) ∧
      ((w.kind = 1#u32 ∨ w.kind = 2#u32) →
        r.val[8]? = some w.node ∧
        (r.val[9]'(by simp)).val % 4294967296 = w.graph.val ∧
        (r.val[9]'(by simp)).val / 4294967296 = (w.stream &&& 63#u32).val ∧
        (r.val[10]'(by simp)).val =
          if (w.kind = 1#u32 ∧ w.event = 1#u32) ∨ w.kind = 2#u32 then 1 else 2) ∧
      (w.kind ≠ 3#u32 ∧ w.kind ≠ 10#u32 ∧ w.kind ≠ 1#u32 ∧ w.kind ≠ 2#u32 →
        (r.val[0]'(by simp)).val % 4294967296 = w.kind.val) ⦄ := by
  unfold activity.encode_work
  apply spec_bind (encode_exact w a b rc)
  intro words hwords
  have h19_graph : (w.kind = 3#u32 ∨ w.kind = 10#u32) → (words.val[19]'(by simp)).val / 4294967296 = w.graph.val := by
    intro hk
    have hk' : w.kind.val = 3 ∨ w.kind.val = 10 := hk.imp (congrArg UScalar.val) (congrArg UScalar.val)
    have at19 := congrArg (fun xs => xs[19]?) hwords
    simp [layout, hk'] at at19
    rw [at19]
    have hg := w.graph.hBounds; simp [packed, Nat.shiftLeft_eq, U64.size_eq]; simp [UScalarTy.numBits] at hg; omega
  have h0_kind : (words.val[0]'(by simp)).val % 4294967296 = w.kind.val := by
    have at0 := congrArg (fun xs => xs[0]?) hwords
    simp at at0
    have first_word : ((layout w a b rc)[0]?).map (· % 4294967296) = some w.kind.val := by
      simp only [layout, List.cons_append]
      by_cases k : w.kind.val = 3 ∨ w.kind.val = 10
      · simp [k, packed_low]
      rw [ite_eq_right k]
      repeat' split
      all_goals first | exact congrArg some (packed_low _ _) | exact congrArg some (Nat.mod_eq_of_lt (by scalar_tac))
    rw [← at0] at first_word
    exact Option.some.inj first_word
  by_cases h3 : w.kind = 3#u32
  · simp only [h3, ite_true]
    apply spec_mono (apply_kernel_extra_exact words ext)
    intro r hr
    refine ⟨fun _ => ⟨hr.1, hr.2.1.trans (h19_graph (Or.inl h3)), hr.2.2⟩, fun hm => ?_, fun ho => (ho.1 rfl).elim⟩
    rcases hm with h | h <;> cases h
  · simp only [h3, ite_false]
    by_cases h10 : w.kind = 10#u32
    · simp only [h10, ite_true]
      apply spec_mono (apply_kernel_extra_exact words ext)
      intro r hr
      refine ⟨fun _ => ⟨hr.1, hr.2.1.trans (h19_graph (Or.inr h10)), hr.2.2⟩, fun hm => ?_, fun ho => (ho.2.1 rfl).elim⟩
      rcases hm with h | h <;> cases h
    · simp only [h10, ite_false]
      by_cases h1 : w.kind = 1#u32
      · simp only [h1, ite_true]
        have hct : (if w.event = 1#u32 then ok 1#u32 else if (1#u32 : U32) = 2#u32 then ok 1#u32 else ok 2#u32) ⦃ c =>
            c.val = if w.event = 1#u32 then 1 else 2 ⦄ := by
          by_cases he : w.event = 1#u32 <;> simp [he]
        apply spec_bind hct
        intro c hc
        simp only [lift, bind_ok]
        apply spec_mono (apply_mem_extra_exact words w.node w.graph (w.stream &&& 63#u32) c)
        intro r hr
        refine ⟨fun hk => ?_, fun _ => ⟨hr.1, hr.2.1, hr.2.2.1, by simp [hr.2.2.2, hc]⟩, fun ho => (ho.2.2.1 rfl).elim⟩
        rcases hk with h | h <;> cases h
      · simp only [h1, ite_false]
        by_cases h2 : w.kind = 2#u32
        · simp only [h2, ite_true, lift, bind_ok]
          apply spec_mono (apply_mem_extra_exact words w.node w.graph (w.stream &&& 63#u32) 1#u32)
          intro r hr
          refine ⟨fun hk => ?_, fun _ => ⟨hr.1, hr.2.1, hr.2.2.1, by simp [hr.2.2.2]⟩, fun ho => (ho.2.2.2 rfl).elim⟩
          rcases hk with h | h <;> cases h
        · simp only [h2, ite_false, spec_ok]
          exact ⟨by simp, by simp, fun _ => h0_kind⟩

private theorem stack_peek_total (s : correlation.Stack) (k : Usize) :
    s.peek k ⦃ _ => True ⦄ := by
  unfold correlation.Stack.peek correlation.valid
  by_cases hgt : k > 0#usize
  · simp only [hgt, ite_true, bind_ok]
    by_cases hlt : k < 6#usize
    · have hkl : k.val < 6 := by scalar_tac
      simp only [hlt, decide_true, ite_true]
      step as ⟨i, _⟩
      simp only [lift, bind_ok]
      by_cases h0 : (UScalar.cast .Usize i) = 0#usize
      · simp [h0]
      · simp only [h0, ite_false]
        by_cases h64 : (UScalar.cast .Usize i) > 64#usize
        · simp [h64]
        · simp only [h64, ite_false]
          have hil : (UScalar.cast .Usize i).val < 65 := by scalar_tac
          step*
    · simp [hlt]
  · simp [hgt]

private theorem external_total (d : U32) (v : U64) (id : U32) :
    activity.external d v id ⦃ _ => True ⦄ := by
  unfold activity.external
  apply spec_bind (RecordProof.pair 39#u32 d)
  intro _ _
  step*

theorem pack_api_records_loop_spec (api : Array U64 5#usize) (stack : correlation.Stack)
    (buf : Array U64 20#usize) (used count k : Usize)
    (hk1 : 1 ≤ k.val) (hk6 : k.val ≤ 6) (hc1 : 1 ≤ count.val) (hck : count.val ≤ k.val)
    (hu : used.val = 3 * (count.val - 1)) :
    activity.pack_api_records_loop api stack buf used count k ⦃ r =>
      1 ≤ r.2.2.val ∧ r.2.2.val ≤ 6 ∧ r.2.1.val = 3 * (r.2.2.val - 1) ⦄ := by
  unfold activity.pack_api_records_loop
  apply loop.spec_decr_nat
    (fun s => 6 - s.2.2.2.val)
    (fun s => 1 ≤ s.2.2.2.val ∧ s.2.2.2.val ≤ 6 ∧
      1 ≤ s.2.2.1.val ∧ s.2.2.1.val ≤ s.2.2.2.val ∧
      s.2.1.val = 3 * (s.2.2.1.val - 1))
  · rintro ⟨b, u, c, j⟩ ⟨hj1, hj6, hc1', hcj, hu'⟩
    dsimp only at hj1 hj6 hc1' hcj hu' ⊢
    unfold activity.pack_api_records_loop.body
    by_cases hle : j ≤ 5#usize
    · simp only [hle, ite_true]
      have hjle5 : j.val ≤ 5 := by scalar_tac
      apply spec_bind (stack_peek_total stack j)
      intro o _
      have hstep : (match o with
          | none => ok (b, u, c)
          | some v => do
            let i ← lift (UScalar.cast .U32 j)
            let i1 ← Array.index_usize api 4#usize
            let i2 ← lift (UScalar.cast .U32 i1)
            let rec ← activity.external i v i2
            if u <= 12#usize then
              let i3 ← Array.index_usize rec 0#usize
              let buf2 ← Array.update b u i3
              let i4 ← Array.index_usize rec 1#usize
              let i5 ← u + 1#usize
              let buf3 ← Array.update buf2 i5 i4
              let i6 ← Array.index_usize rec 2#usize
              let i7 ← u + 2#usize
              let a ← Array.update buf3 i7 i6
              let used2 ← u + 3#usize
              let count2 ← c + 1#usize
              ok (a, used2, count2)
            else ok (b, u, c)) ⦃ p =>
          1 ≤ p.2.2.val ∧ p.2.2.val ≤ j.val + 1 ∧ p.2.1.val = 3 * (p.2.2.val - 1) ⦄ := by
        cases o with
        | none =>
          apply (spec_ok _).mpr; dsimp only; exact ⟨hc1', by omega, hu'⟩
        | some v =>
          simp only [lift, bind_ok]
          step as ⟨i1, _⟩
          apply spec_bind (external_total (UScalar.cast .U32 j) v (UScalar.cast .U32 i1))
          intro rec _
          have hule12 : u ≤ 12#usize := by scalar_tac
          simp only [hule12, ite_true]
          step as ⟨i3, _⟩
          step as ⟨buf2, _⟩
          step as ⟨i4, _⟩
          step as ⟨i5, hi5⟩
          step as ⟨buf3, _⟩
          step as ⟨i6, _⟩
          step as ⟨i7, hi7⟩
          step as ⟨a, _⟩
          step as ⟨used2, hused2⟩
          step as ⟨count2, hcount2⟩
          exact ⟨by omega, by omega, by omega⟩
      apply spec_bind hstep
      rintro ⟨b1, u1, c1⟩ ⟨hc1'', hcj'', hu''⟩
      dsimp only at hc1'' hcj'' hu'' ⊢
      step as ⟨j1, hj1'⟩
      refine ⟨by omega, by omega, hc1'', by omega, hu'', by omega⟩
    · simp only [hle, ite_false, spec_ok]
      exact ⟨hc1', by omega, hu'⟩
  · exact ⟨hk1, hk6, hc1, hck, hu⟩

theorem pack_api_records_spec (api : Array U64 5#usize) (stack : correlation.Stack) :
    activity.pack_api_records api stack ⦃ r =>
      1 ≤ r.2.2.val ∧ r.2.2.val ≤ 6 ∧
      r.2.1.val = (3 * (r.2.2.val - 1) + 5) * 8 ∧ r.2.1.val ≤ 160 ∧
      r.1.val[3 * (r.2.2.val - 1)]? = api.val[0]? ∧
      r.1.val[3 * (r.2.2.val - 1) + 1]? = api.val[1]? ∧
      r.1.val[3 * (r.2.2.val - 1) + 2]? = api.val[2]? ∧
      r.1.val[3 * (r.2.2.val - 1) + 3]? = api.val[3]? ∧
      r.1.val[3 * (r.2.2.val - 1) + 4]? = api.val[4]? ⦄ := by
  unfold activity.pack_api_records
  have hrep : CoreModels.core.array.repeat 20#usize CoreModels.core.U64.Insts.CoreCloneClone 0#u64 ⦃ a =>
      a = Array.repeat 20#usize 0#u64 ⦄ := by
    apply StorageProof.triple
    apply CoreModels.core.array.repeat_spec
    intro y
    simp [CoreModels.core.U64.Insts.CoreCloneClone.clone,
      Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.apply]
  apply spec_bind hrep
  intro buf _
  apply spec_bind (pack_api_records_loop_spec api stack buf 0#usize 1#usize 1#usize
    (by decide) (by decide) (by decide) (by decide) (by decide))
  rintro ⟨buf1, used, count⟩ ⟨hc1, hc6, hu⟩
  dsimp only at hc1 hc6 hu
  have hbuf2 : (if used ≤ 15#usize then do
      let i ← Array.index_usize api 0#usize
      let buf3 ← Array.update buf1 used i
      let i1 ← Array.index_usize api 1#usize
      let i2 ← used + 1#usize
      let buf4 ← Array.update buf3 i2 i1
      let i3 ← Array.index_usize api 2#usize
      let i4 ← used + 2#usize
      let buf5 ← Array.update buf4 i4 i3
      let i5 ← Array.index_usize api 3#usize
      let i6 ← used + 3#usize
      let buf6 ← Array.update buf5 i6 i5
      let i7 ← Array.index_usize api 4#usize
      let i8 ← used + 4#usize
      Array.update buf6 i8 i7
    else ok buf1) ⦃ buf2 =>
      buf2.val[used.val]? = api.val[0]? ∧
      buf2.val[used.val + 1]? = api.val[1]? ∧
      buf2.val[used.val + 2]? = api.val[2]? ∧
      buf2.val[used.val + 3]? = api.val[3]? ∧
      buf2.val[used.val + 4]? = api.val[4]? ⦄ := by
    split
    · rename_i hule
      step as ⟨i0, _, hi0⟩
      step as ⟨buf3, hbuf3⟩
      step as ⟨i1, _, hi1⟩
      step as ⟨u1, hu1⟩
      step as ⟨buf4, hbuf4⟩
      step as ⟨i2, _, hi2⟩
      step as ⟨u2, hu2⟩
      step as ⟨buf5, hbuf5⟩
      step as ⟨i3, _, hi3⟩
      step as ⟨u3, hu3⟩
      step as ⟨buf6, hbuf6⟩
      step as ⟨i4, _, hi4⟩
      step as ⟨u4, hu4⟩
      step as ⟨buf7, hbuf7⟩
      subst hbuf3 hbuf4 hbuf5 hbuf6 hbuf7
      have hlen : buf1.val.length = 20 := by scalar_tac
      have hal : api.val.length = 5 := by scalar_tac
      have ha0 : api.val[0]? = some i0 := by rw [List.getElem?_eq_getElem (by omega), hi0]
      have ha1 : api.val[1]? = some i1 := by rw [List.getElem?_eq_getElem (by omega), hi1]
      have ha2 : api.val[2]? = some i2 := by rw [List.getElem?_eq_getElem (by omega), hi2]
      have ha3 : api.val[3]? = some i3 := by rw [List.getElem?_eq_getElem (by omega), hi3]
      have ha4 : api.val[4]? = some i4 := by rw [List.getElem?_eq_getElem (by omega), hi4]
      have hset_ne : ∀ (xs : List U64) (p q : Nat) (v : U64), p ≠ q → (xs.set p v)[q]? = xs[q]? :=
        fun xs p q v h => List.getElem?_set_ne h
      have hset_eq : ∀ (xs : List U64) (p : Nat) (v : U64), p < xs.length → (xs.set p v)[p]? = some v :=
        fun xs p v h => List.getElem?_set_self h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Array.set_val_eq, hu, hu1, hu2, hu3, hu4, ha0]
        rw [hset_ne _ _ _ _ (by omega), hset_ne _ _ _ _ (by omega),
          hset_ne _ _ _ _ (by omega), hset_ne _ _ _ _ (by omega),
          hset_eq _ _ _ (by omega)]
      · simp only [Array.set_val_eq, hu, hu1, hu2, hu3, hu4, ha1]
        rw [hset_ne _ _ _ _ (by omega), hset_ne _ _ _ _ (by omega),
          hset_ne _ _ _ _ (by omega), hset_eq _ _ _ (by simp [hlen]; omega)]
      · simp only [Array.set_val_eq, hu, hu1, hu2, hu3, hu4, ha2]
        rw [hset_ne _ _ _ _ (by omega), hset_ne _ _ _ _ (by omega),
          hset_eq _ _ _ (by simp [hlen]; omega)]
      · simp only [Array.set_val_eq, hu, hu1, hu2, hu3, hu4, ha3]
        rw [hset_ne _ _ _ _ (by omega), hset_eq _ _ _ (by simp [hlen]; omega)]
      · simp only [Array.set_val_eq, hu, hu1, hu2, hu3, hu4, ha4]
        rw [hset_eq _ _ _ (by simp [hlen]; omega)]
    · rename_i hgt
      exfalso; apply hgt; scalar_tac
  apply spec_bind hbuf2
  rintro buf2 ⟨hb0, hb1, hb2, hb3, hb4⟩
  step as ⟨wcnt, hwcnt⟩
  step as ⟨bytes, hbytes⟩
  refine ⟨hc1, hc6, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hu] using hb0
  · simpa [hu] using hb1
  · simpa [hu] using hb2
  · simpa [hu] using hb3
  · simpa [hu] using hb4

end RecordProof
