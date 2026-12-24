import Rupti.Extraction
import Rupti.Proofs.Activity
open Aeneas Aeneas.Std RustM WP rupti
namespace GraphBoundary

theorem share (i o : Usize) (e : U64) :
    graph.boundary i o e ⦃ r => r = if i.val = 1 ∧ o.val = 1 then e else 0#u64 ⦄ := by
  unfold graph.boundary
  step*

theorem release (s e : U64) :
    graph.owned_start s e ⦃ r => (s = e → r.val = 0) ∧ (s ≠ e → r = s) ⦄ := by
  unfold graph.owned_start
  step*

theorem noDoubleDestroy (e : U64) :
    (do let start ← graph.boundary 1#usize 1#usize e
        graph.owned_start start e) = ok 0#u64 := by
  simp [graph.boundary, graph.owned_start]

theorem completion (sinks : Usize) (e : U64) :
    graph.terminal sinks e ⦃ r => r = if sinks.val = 1 then e else 0#u64 ⦄ := by
  unfold graph.terminal
  step*

theorem graphs (n : Usize) :
    graph.capacity n ⦃ r => 0 < r.val ∧ r.val ≤ 256 ∧
      (0 < n.val → n.val ≤ 256 → r = n) ⦄ := by
  unfold graph.capacity
  step*

theorem lanes (n : Usize) :
    timeline.lane_limit n ⦃ r => 0 < r.val ∧ r.val ≤ 64 ∧
      (0 < n.val → n.val ≤ 64 → r = n) ⦄ := by
  unfold timeline.lane_limit
  step*

theorem architecture (a : U32) :
    pma.register_family a ⦃ r =>
      (r = .Some false ↔ a.val = 368 ∨ a.val = 384 ∨ a.val = 400) ∧
      (r = .Some true ↔ a.val = 416 ∨ a.val = 432) ⦄ := by
  unfold pma.register_family
  split <;> simp_all [global_simps,
    show (368#32#uscalar : U32).val = 368 by rfl,
    show (384#32#uscalar : U32).val = 384 by rfl,
    show (400#32#uscalar : U32).val = 400 by rfl,
    show (416#32#uscalar : U32).val = 416 by rfl,
    show (432#32#uscalar : U32).val = 432 by rfl]
end GraphBoundary

namespace Shadow
set_option maxHeartbeats 3000000

theorem bounds (i o : Usize) (p n : U64) :
    graph.shadow i o p n ⦃ r => ∀ a b m block, r = .Some (a,b,m,block) →
      a.val < b.val ∧ a.val < m.val ∧ b.val < m.val ∧ n.val < m.val ∧ m.val ≤ 64 ∧
      (i.val = 1 → o.val = 1 → p.val ≠ 0 → a = p ∧ block = false) ⦄ := by
  unfold graph.shadow
  step*
  simp_all [global_simps]
  scalar_tac

def chain : Nat → U64 → U64 → Nat → RustM (U64 × Nat)
  | 0, _, n, k => ok (n,k)
  | count+1, p, n, k => do
    let result ← graph.shadow (if p = 0#u64 then 0#usize else 1#usize)
      1#usize p n
    match result with
    | .None => ok (0#u64,k)
    | .Some (_,b,m,block) => chain count b m (if block then k+1 else k)

@[step] theorem linear (p n : U64) (hp : p.val < n.val) (hn : n.val < 64) :
    graph.shadow (if p = 0#u64 then 0#usize else 1#usize) 1#usize p n
    ⦃ r => ∃ m, r = .Some (p,n,m,false) ∧ m.val = n.val + 1 ⦄ := by
  unfold graph.shadow
  split_ifs <;> step*
  simp_all [global_simps]

theorem countChain (len : Nat) (p n : U64) (hp : p.val < n.val)
    (hn : n.val + len ≤ 64) :
    chain len p n 0 ⦃ r => r.1.val = n.val + len ∧ r.2 = 0 ⦄ := by
  induction len generalizing p n with
  | zero => simp [chain]
  | succ len ih =>
    rw [chain]
    apply spec_bind (linear p n hp (by omega))
    rintro _ ⟨m,rfl,hm⟩
    simp only [Bool.false_eq_true,ite_false]
    have h := ih n m (by omega) (by omega)
    rw [show n.val + (len + 1) = m.val + len by omega]
    exact h

theorem eight : chain 8 0#u64 1#u64 0 ⦃ r => r.1.val = 9 ∧ r.2 = 0 ⦄ := by
  exact countChain 8 0#u64 1#u64 (by decide) (by decide)

def valid (q : graph.StampRing) : Prop :=
  q.head.val < 64 ∧ q.pending.val ≤ 64 ∧
    q.drained.val + q.pending.val + q.lost.val = q.submitted.val

theorem empty : valid ⟨0#u64,0#u64,0#u64,0#u64,0#u64⟩ := by unfold valid; decide

theorem conservation (q : graph.StampRing) (submit : Bool) (h : valid q) :
    graph.transition q submit ⦃ r => valid r ⦄ := by
  have sat (x y : U64) : (UScalar.saturating_add x y).val = min (2^64-1) (x.val+y.val) := by
    simp only [UScalar.saturating_add, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
    change (BitVec.ofNat 64 (min 18446744073709551615 (x.val+y.val))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  unfold valid at *
  unfold graph.transition CoreModels.core.num.U64.saturating_add
    CoreModels.rust_primitives.arithmetic.saturating_add_u64
  step*
  simp_all [global_simps,U64.rMax]
  scalar_tac

@[step] theorem offsetSafe (raw : U64) (offset : I64) :
    graph.host_stamp raw offset ⦃ t => t.val ≤ U64.max ⦄ := by
  unfold graph.host_stamp CoreModels.core.num.I64.unsigned_abs
    CoreModels.core.num.U64.saturating_add CoreModels.core.num.U64.saturating_sub
    CoreModels.rust_primitives.arithmetic.saturating_add_u64
    CoreModels.rust_primitives.arithmetic.saturating_sub_u64
  step*
  scalar_tac

theorem monotone (raw : Array U64 64#usize) (a b : Usize) (offset : I64) :
    graph.decode_slot raw a b offset ⦃ r => ∀ x y, r = .Some (x,y) → x.val ≤ y.val ⦄ := by
  unfold graph.decode_slot
  step*
end Shadow

namespace GraphScale
set_option maxHeartbeats 3000000

theorem eligible (n budget : Usize) :
    graph.scale.per_node n budget ⦃ b => b = true ↔
      0 < n.val ∧ n.val ≤ budget.val ∧ n.val ≤ 4096 ⦄ := by
  unfold graph.scale.per_node graph.MAX_GRAPH_NODES
  step*

theorem bracket (i n u b : Usize) :
    graph.scale.bracket i n u b ⦃ r =>
      (r ≠ .None ↔ i.val < n.val ∧ n.val ≤ 4096 ∧ u.val < b.val ∧ u.val < n.val) ∧
      ∀ x y z, r = .Some (x,y,z) → x.val = 3*i.val ∧ y.val = x.val+1 ∧
        z.val = x.val+2 ∧ z.val < 3*n.val ∧ z.val < 12288 ⦄ := by
  unfold graph.scale.bracket graph.MAX_GRAPH_NODES
  step*; simp_all [global_simps]; scalar_tac

theorem disjoint (i j n u v b : Usize) (lt : i < j) :
    (do let a ← graph.scale.bracket i n u b
        let c ← graph.scale.bracket j n v b
        ok (a,c)) ⦃ r => ∀ x y z p q t,
          r = (.Some (x,y,z), .Some (p,q,t)) → z < p ⦄ := by
  apply spec_bind (bracket i n u b)
  intro a ha
  apply spec_bind (bracket j n v b)
  intro c hc
  simp only [spec_ok]
  rintro x y z p q t h
  cases h
  obtain ⟨_,_,_,_⟩ := ha.2 x y z rfl
  obtain ⟨_,_,_,_⟩ := hc.2 p q t rfl
  scalar_tac

theorem forward (i j n : Usize) (l r : Bool) :
    graph.bridge i j n l r ⦃ v => ∀ a b, v = .Some (a,b) →
      i.val < j.val ∧ j.val < n.val ∧ 3*i.val+1 ≤ a.val ∧ a.val < b.val ∧
      b.val ≤ 3*j.val+1 ∧ 3*j.val+1 < 3*n.val ∧ n.val ≤ 4096 ⦄ := by
  unfold graph.bridge
  cases l <;> cases r <;> step* <;> simp_all [global_simps] <;> scalar_tac

theorem ready (s : Slice U32) :
    graph.ready_words s ⦃ r => ∀ i, r = .Some i →
      ∃ h : i.val < s.val.length, s.val.length ≤ 4096 ∧ s.val[i.val]'h = 0#u32 ⦄ := by
  have scan : graph.ready_words_loop s 0#usize ⦃ i =>
      ∀ h : i.val < s.val.length, s.val[i.val]'h = 0#u32 ⦄ := by
    unfold graph.ready_words_loop
    apply loop.spec_decr_nat (fun i => s.val.length - i.val) (fun _ => True)
    · intro i _
      unfold graph.ready_words_loop.body CoreModels.core.slice.Slice.len
        CoreModels.rust_primitives.slice.slice_length
      step*
    · trivial
  unfold graph.ready_words graph.MAX_GRAPH_NODES CoreModels.core.slice.Slice.len
    CoreModels.rust_primitives.slice.slice_length
  simp only [bind_ok]
  split
  · simp
  · apply spec_bind scan
    intro i hi
    step*

private theorem i64_hcast_u64_val (x : I64) (hx : 0 ≤ x.val) :
    ((IScalar.hcast .U64 x).val : Int) = x.val := by
  have hse : BitVec.signExtend 64 x.bv = x.bv := by simp
  change ((BitVec.signExtend 64 x.bv).toNat : Int) = x.bv.toInt
  rw [hse, BitVec.toInt_eq_toNat_cond]
  have hint : 0 ≤ x.bv.toInt := hx
  have hcond := BitVec.toInt_eq_toNat_cond x.bv
  have hlt := x.bv.isLt
  split_ifs at hcond ⊢ <;> omega

private theorem u64_hcast_i64_val (x : U64) (hx : x.val ≤ 9223372036854775807) :
    (UScalar.hcast .I64 x).val = (x.val : Int) := by
  have hsw : BitVec.setWidth 64 x.bv = x.bv := by simp
  change (BitVec.setWidth 64 x.bv).toInt = (x.bv.toNat : Int)
  rw [hsw, BitVec.toInt_eq_toNat_cond]
  have hnat : x.bv.toNat ≤ 9223372036854775807 := hx
  split_ifs <;> omega

private theorem i64_rmax_val : I64.rMax = 9223372036854775807 := by simp [I64.rMax]

private theorem i64_rmin_val : I64.rMin = -9223372036854775808 := by simp [I64.rMin]

private theorem i64_max_val : core.num.I64.MAX.val = 9223372036854775807 := by
  change (BitVec.ofInt 64 I64.rMax).toInt = 9223372036854775807
  rw [i64_rmax_val]
  simp

private theorem i64_min_val : core.num.I64.MIN.val = -9223372036854775808 := by
  change (BitVec.ofInt 64 I64.rMin).toInt = -9223372036854775808
  rw [i64_rmin_val]
  simp

private theorem i64_max_hcast_val :
    (IScalar.hcast .U64 core.num.I64.MAX).val = 9223372036854775807 := by
  have h1 := i64_hcast_u64_val core.num.I64.MAX (by rw [i64_max_val]; omega)
  rw [i64_max_val] at h1
  omega

private theorem i64_add_ok (a b : I64)
    (hlo : -9223372036854775808 ≤ a.val + b.val) (hhi : a.val + b.val ≤ 9223372036854775807) :
    a + b ⦃ c => c.val = a.val + b.val ⦄ := by
  have himin : I64.min = -9223372036854775808 := by simp [I64.min, I64.numBits]
  have himax : I64.max = 9223372036854775807 := by simp [I64.max, I64.numBits]
  step; omega

private theorem i64_sub_ok (a b : I64)
    (hlo : -9223372036854775808 ≤ a.val - b.val) (hhi : a.val - b.val ≤ 9223372036854775807) :
    a - b ⦃ c => c.val = a.val - b.val ⦄ := by
  have himin : I64.min = -9223372036854775808 := by simp [I64.min, I64.numBits]
  have himax : I64.max = 9223372036854775807 := by simp [I64.max, I64.numBits]
  step; omega

private theorem i64_neg_ok (a : I64)
    (hhi : -a.val ≤ 9223372036854775807) :
    (-.a) ⦃ c => c.val = -a.val ⦄ := by
  have himax : I64.max = 9223372036854775807 := by simp [I64.max, I64.numBits]
  step; omega

theorem dyn_bucket_start_in_bounds (handle : U64) :
    graph.dyn_bucket_start handle ⦃ r => r.val < 8192 ⦄ := by
  unfold graph.dyn_bucket_start graph.MAX_GRAPH_NODES
  step*
  have h : (i3 &&& i5).val ≤ i5.val := by
    change (i3.bv &&& i5.bv).toNat ≤ i5.bv.toNat
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  omega

theorem dyn_memcpy_dir_spec (src_type dst_type : U32) :
    graph.dyn_memcpy_dir src_type dst_type ⦃ r =>
      (src_type = 1#u32 ∧ dst_type = 2#u32 → r = 1#u32) ∧
      (src_type = 2#u32 ∧ dst_type = 1#u32 → r = 2#u32) ∧
      (src_type = 1#u32 ∧ dst_type = 1#u32 → r = 9#u32) ∧
      (¬(src_type = 1#u32 ∧ dst_type = 2#u32) ∧
       ¬(src_type = 2#u32 ∧ dst_type = 1#u32) ∧
       ¬(src_type = 1#u32 ∧ dst_type = 1#u32) → r = 8#u32) ⦄ := by
  unfold graph.dyn_memcpy_dir
  step*

theorem dyn_node_kind_spec (ty : I32) (has_mc has_ms : Bool) :
    graph.dyn_node_kind ty has_mc has_ms ⦃ r =>
      r.val ≤ 4 ∧
      (r = 1#u8 ↔ ty = 0#i32) ∧
      (r = 2#u8 ↔ ty = 1#i32 ∧ has_mc = true) ∧
      (r = 3#u8 ↔ ty = 2#i32 ∧ has_ms = true) ∧
      (r = 4#u8 ↔ ty = 4#i32) ⦄ := by
  unfold graph.dyn_node_kind
  step*

private theorem u64_bne_zero_iff (x : U64) :
    (x != 0#u64) = true ↔ x.bv ≠ 0#64 := by
  simp only [bne_iff_ne, ne_eq]
  constructor <;> intro h h' <;> apply h
  · cases x; cases h'; rfl
  · exact congrArg UScalar.bv h'

theorem dyn_kind_enabled_spec (work_kind launch_kind : U32) (mask : U64) :
    graph.dyn_kind_enabled work_kind launch_kind mask ⦃ b =>
      (work_kind = 1#u32 → (b = true ↔ (mask.bv &&& 4194306#64) ≠ 0#64)) ∧
      (work_kind = 2#u32 → (b = true ↔ (mask.bv &&& 4#64) ≠ 0#64)) ∧
      (work_kind ≠ 1#u32 ∧ work_kind ≠ 2#u32 → (b = true ↔ launch_kind ≠ 0#u32)) ⦄ := by
  unfold graph.dyn_kind_enabled
  split
  · rename_i h1
    step*
    refine ⟨?_, fun h => by scalar_tac, fun h _ => absurd h1 h⟩
    intro _
    rw [u64_bne_zero_iff]
    have hi : i.bv = 2#64 := Eq.trans i_post1 (by decide)
    have hi1 : i1.bv = 4194304#64 := Eq.trans i1_post1 (by decide)
    have hi2 : i2.bv = 4194306#64 := by
      have h : i2.bv = (2#64 ||| 4194304#64) := by
        calc i2.bv = i.bv ||| i1.bv := i2_post1
          _ = 2#64 ||| 4194304#64 := congrArg₂ (· ||| ·) hi hi1
      exact Eq.trans h (by decide)
    have hi3 : i3.bv = mask.bv &&& 4194306#64 :=
      Eq.trans i3_post1 (congrArg (mask.bv &&& ·) hi2)
    rw [hi3]
  · rename_i h1
    split
    · rename_i h2
      step*
      refine ⟨fun h => by scalar_tac, ?_, fun _ h => absurd h2 h⟩
      intro _
      rw [u64_bne_zero_iff]
      have hi : i.bv = 4#64 := Eq.trans i_post1 (by decide)
      have hi1 : i1.bv = mask.bv &&& 4#64 :=
        Eq.trans i1_post1 (congrArg (mask.bv &&& ·) hi)
      rw [hi1]
    · rename_i h2
      simp only [spec_ok]
      refine ⟨fun h => absurd h h1, fun h => absurd h h2, fun _ => by simp [bne_iff_ne]⟩

theorem dyn_memcpy_bytes_spec (width_in_bytes height depth : U64) :
    graph.dyn_memcpy_bytes width_in_bytes height depth ⦃ r =>
      let h := if height = 0#u64 then 1 else height.val
      let d := if depth = 0#u64 then 1 else depth.val
      r.val = min (min (width_in_bytes.val * h) U64.max * d) U64.max ∧
      (width_in_bytes = 0#u64 → r = 0#u64) ∧
      (height = 0#u64 ∧ depth = 0#u64 → r = width_in_bytes) ⦄ := by
  unfold graph.dyn_memcpy_bytes
  by_cases hh : height = 0#u64 <;> by_cases hd : depth = 0#u64 <;>
    simp only [hh, hd, ↓reduceIte, bind_ok] <;>
    apply spec_bind (ActivityProof.sat_mul_u64_spec width_in_bytes _) <;>
    intro i hi <;>
    apply spec_mono (ActivityProof.sat_mul_u64_spec i _) <;>
    intro r hr <;>
    refine ⟨by simp [hr, hi], ?_, ?_⟩
  all_goals
    intro h
    apply UScalar.eq_of_val_eq
    have hw : width_in_bytes.val ≤ U64.max := by scalar_tac
    simp_all [U64.max]

theorem dyn_memset_bytes_spec (elem_size : U32) (width height : U64) :
    graph.dyn_memset_bytes elem_size width height ⦃ r =>
      let h := if height = 0#u64 then 1 else height.val
      r.val = min (min (elem_size.val * width.val) U64.max * h) U64.max ∧
      (elem_size = 0#u32 ∨ width = 0#u64 → r = 0#u64) ⦄ := by
  unfold graph.dyn_memset_bytes
  by_cases hh : height = 0#u64 <;>
    simp only [hh, ↓reduceIte, lift, bind_ok] <;>
    apply spec_bind (ActivityProof.sat_mul_u64_spec (UScalar.cast .U64 elem_size) width) <;>
    intro i hi <;>
    apply spec_mono (ActivityProof.sat_mul_u64_spec i _) <;>
    intro r hr
  all_goals
    have hc : (UScalar.cast .U64 elem_size).val = elem_size.val := by scalar_tac
    refine ⟨by simp [hr, hi, hc], ?_⟩
    intro h
    apply UScalar.eq_of_val_eq
    rcases h with rfl | rfl <;> simp_all [U64.max]

theorem dyn_probe_offset_spec (t0 t1 gpu : U64) :
    graph.dyn_probe_offset t0 t1 gpu ⦃ r =>
      (r ≠ .None ↔ gpu.val ≠ 0 ∧ t0.val ≤ t1.val ∧ t1.val ≤ 9223372036854775807 ∧ gpu.val ≤ 9223372036854775807) ∧
      ∀ off, r = .Some off →
        off.val = (t0.val + (t1.val - t0.val) / 2 : Int) - (gpu.val : Int) ⦄ := by
  unfold graph.dyn_probe_offset
  have hmax : (IScalar.hcast .U64 core.num.I64.MAX).val = 9223372036854775807 := i64_max_hcast_val
  step*
  · have hm : max_i64.val = 9223372036854775807 := by rw [max_i64_post]; exact hmax
    have ht1 : t1.val ≤ 9223372036854775807 := by scalar_tac
    have hgpu : gpu.val ≤ 9223372036854775807 := by scalar_tac
    have hanc : anchor.val ≤ 9223372036854775807 := by omega
    have hi2 : i2.val = (anchor.val : Int) := by rw [i2_post]; exact u64_hcast_i64_val anchor hanc
    have hi3 : i3.val = (gpu.val : Int) := by rw [i3_post]; exact u64_hcast_i64_val gpu hgpu
    have himin : I64.min = -9223372036854775808 := by simp [I64.min, I64.numBits]
    omega
  · have hm : max_i64.val = 9223372036854775807 := by rw [max_i64_post]; exact hmax
    have ht1 : t1.val ≤ 9223372036854775807 := by scalar_tac
    have hgpu : gpu.val ≤ 9223372036854775807 := by scalar_tac
    have hanc : anchor.val ≤ 9223372036854775807 := by omega
    have hi2 : i2.val = (anchor.val : Int) := by rw [i2_post]; exact u64_hcast_i64_val anchor hanc
    have hi3 : i3.val = (gpu.val : Int) := by rw [i3_post]; exact u64_hcast_i64_val gpu hgpu
    have himax : I64.max = 9223372036854775807 := by simp [I64.max, I64.numBits]
    omega
  · have hm : max_i64.val = 9223372036854775807 := by rw [max_i64_post]; exact hmax
    have ht1 : t1.val ≤ 9223372036854775807 := by scalar_tac
    have hgpu : gpu.val ≤ 9223372036854775807 := by scalar_tac
    have hanc : anchor.val ≤ 9223372036854775807 := by omega
    have hi2 : i2.val = (anchor.val : Int) := by rw [i2_post]; exact u64_hcast_i64_val anchor hanc
    have hi3 : i3.val = (gpu.val : Int) := by rw [i3_post]; exact u64_hcast_i64_val gpu hgpu
    refine ⟨by simp; scalar_tac, ?_⟩
    rintro off h
    injection h with h
    subst h
    omega

theorem dyn_resolve_timestamps_spec (s_raw e_raw : U64) (offset : I64) :
    graph.dyn_resolve_timestamps s_raw e_raw offset ⦃ r =>
      (r ≠ .None ↔
        s_raw.val ≠ 0 ∧ e_raw.val ≠ 0 ∧
        s_raw.val ≤ 9223372036854775807 ∧ e_raw.val ≤ 9223372036854775807 ∧
        0 < (s_raw.val : Int) + offset.val ∧
        (max s_raw.val e_raw.val : Int) + offset.val ≤ 9223372036854775807) ∧
      ∀ sa ea, r = .Some (sa, ea) →
        s_raw.val ≠ 0 ∧ e_raw.val ≠ 0 ∧
        s_raw.val ≤ 9223372036854775807 ∧ e_raw.val ≤ 9223372036854775807 ∧
        0 < sa.val ∧ sa.val ≤ ea.val ∧
        (sa.val : Int) = (s_raw.val : Int) + offset.val ∧
        (ea.val : Int) = (max s_raw.val e_raw.val : Int) + offset.val ⦄ := by
  unfold graph.dyn_resolve_timestamps
  have hmax : (IScalar.hcast .U64 core.num.I64.MAX).val = 9223372036854775807 := i64_max_hcast_val
  have hmin : core.num.I64.MIN.val = -9223372036854775808 := i64_min_val
  have hmax_i : core.num.I64.MAX.val = 9223372036854775807 := i64_max_val
  simp only [lift, bind_ok]
  by_cases hs0 : s_raw = 0#u64
  · subst hs0; simp [spec_ok]
  by_cases he0 : e_raw = 0#u64
  · subst he0; simp [hs0, spec_ok]
  by_cases hsmax : s_raw > IScalar.hcast .U64 core.num.I64.MAX
  · have : 9223372036854775807 < s_raw.val := by
      have : (IScalar.hcast .U64 core.num.I64.MAX).val < s_raw.val := hsmax
      omega
    simp only [hs0, he0, hsmax, ↓reduceIte, spec_ok]
    refine ⟨⟨fun h => absurd rfl h, fun h => by omega⟩, fun _ _ h => by cases h⟩
  by_cases hemax : e_raw > IScalar.hcast .U64 core.num.I64.MAX
  · have : 9223372036854775807 < e_raw.val := by
      have : (IScalar.hcast .U64 core.num.I64.MAX).val < e_raw.val := hemax
      omega
    simp only [hs0, he0, hsmax, hemax, ↓reduceIte, spec_ok]
    refine ⟨⟨fun h => absurd rfl h, fun h => by omega⟩, fun _ _ h => by cases h⟩
  simp only [hs0, he0, hsmax, hemax, ↓reduceIte]
  have hs_le : s_raw.val ≤ 9223372036854775807 := by
    have : ¬ (IScalar.hcast .U64 core.num.I64.MAX).val < s_raw.val := hsmax
    omega
  have he_le : e_raw.val ≤ 9223372036854775807 := by
    have : ¬ (IScalar.hcast .U64 core.num.I64.MAX).val < e_raw.val := hemax
    omega
  have hs_pos : 0 < s_raw.val := by
    have : s_raw.val ≠ 0 := fun h => hs0 (UScalar.eq_of_val_eq h)
    omega
  have he_pos : 0 < e_raw.val := by
    have : e_raw.val ≠ 0 := fun h => he0 (UScalar.eq_of_val_eq h)
    omega
  have hsi : (UScalar.hcast .I64 s_raw).val = (s_raw.val : Int) := u64_hcast_i64_val s_raw hs_le
  have hei : (UScalar.hcast .I64 e_raw).val = (e_raw.val : Int) := u64_hcast_i64_val e_raw he_le
  have hoff_b : -9223372036854775808 ≤ offset.val ∧ offset.val ≤ 9223372036854775807 := by
    have hb : -(2 : Int) ^ 63 ≤ offset.val ∧ offset.val < (2 : Int) ^ 63 := offset.hBounds
    omega
  by_cases hlt : e_raw < s_raw <;>
    simp only [hlt, ↓reduceIte, bind_ok] <;>
    by_cases hoff : offset ≥ 0#i64 <;>
    simp only [hoff, ↓reduceIte]
  · have hoff_nn : 0 ≤ offset.val := hoff
    have hlt_n : e_raw.val < s_raw.val := hlt
    apply spec_bind (i64_sub_ok core.num.I64.MAX offset (by omega) (by omega))
    intro lim hlim
    by_cases hov : UScalar.hcast .I64 s_raw > lim
    · have hgt : lim.val < (UScalar.hcast .I64 s_raw).val := hov
      simp only [hov, ↓reduceIte, spec_ok]
      refine ⟨⟨fun h => absurd rfl h, fun h => by omega⟩, fun _ _ h => by cases h⟩
    · simp only [hov, ↓reduceIte]
      have hle_lim : (UScalar.hcast .I64 s_raw).val ≤ lim.val := by
        have : ¬ lim.val < (UScalar.hcast .I64 s_raw).val := hov
        omega
      apply spec_bind (i64_add_ok (UScalar.hcast .I64 s_raw) offset (by omega) (by omega))
      intro s1 hs1
      apply spec_bind (i64_add_ok (UScalar.hcast .I64 s_raw) offset (by omega) (by omega))
      intro e1 he1
      simp only [spec_ok]
      refine ⟨⟨fun _ => by omega, fun _ h => by cases h⟩, ?_⟩
      rintro sa ea h; injection h with h; cases h
      have hsa := i64_hcast_u64_val s1 (by omega)
      have hea := i64_hcast_u64_val e1 (by omega)
      refine ⟨by omega, by omega, hs_le, he_le, by omega, by omega, by omega, by omega⟩
  · have hoff_neg : offset.val < 0 := by
      have : ¬ (0 : Int) ≤ offset.val := hoff
      omega
    have hlt_n : e_raw.val < s_raw.val := hlt
    by_cases hmin_eq : offset = core.num.I64.MIN
    · have hoff_val : offset.val = -9223372036854775808 := by rw [hmin_eq]; exact hmin
      simp only [hmin_eq, ↓reduceIte, spec_ok]
      refine ⟨⟨fun h => absurd rfl h, fun h => by omega⟩, fun _ _ h => by cases h⟩
    · simp only [hmin_eq, ↓reduceIte]
      have hoff_ne_min : offset.val ≠ -9223372036854775808 := by
        intro heq; apply hmin_eq; apply IScalar.eq_of_val_eq; omega
      apply spec_bind (i64_neg_ok offset (by omega))
      intro neg_off hneg
      by_cases hle_off : UScalar.hcast .I64 s_raw ≤ neg_off
      · have hle_v : (UScalar.hcast .I64 s_raw).val ≤ neg_off.val := hle_off
        simp only [hle_off, ↓reduceIte, spec_ok]
        refine ⟨⟨fun h => absurd rfl h, fun h => by omega⟩, fun _ _ h => by cases h⟩
      · simp only [hle_off, ↓reduceIte]
        have hgt_off : neg_off.val < (UScalar.hcast .I64 s_raw).val := by
          have : ¬ (UScalar.hcast .I64 s_raw).val ≤ neg_off.val := hle_off
          omega
        apply spec_bind (i64_add_ok (UScalar.hcast .I64 s_raw) offset (by omega) (by omega))
        intro s1 hs1
        apply spec_bind (i64_add_ok (UScalar.hcast .I64 s_raw) offset (by omega) (by omega))
        intro e1 he1
        simp only [spec_ok]
        refine ⟨⟨fun _ => by omega, fun _ h => by cases h⟩, ?_⟩
        rintro sa ea h; injection h with h; cases h
        have hsa := i64_hcast_u64_val s1 (by omega)
        have hea := i64_hcast_u64_val e1 (by omega)
        refine ⟨by omega, by omega, hs_le, he_le, by omega, by omega, by omega, by omega⟩
  · have hoff_nn : 0 ≤ offset.val := hoff
    have hs_le_e : s_raw.val ≤ e_raw.val := by
      have : ¬ e_raw.val < s_raw.val := hlt
      omega
    apply spec_bind (i64_sub_ok core.num.I64.MAX offset (by omega) (by omega))
    intro lim hlim
    by_cases hov : UScalar.hcast .I64 e_raw > lim
    · have hgt : lim.val < (UScalar.hcast .I64 e_raw).val := hov
      simp only [hov, ↓reduceIte, spec_ok]
      refine ⟨⟨fun h => absurd rfl h, fun h => by omega⟩, fun _ _ h => by cases h⟩
    · simp only [hov, ↓reduceIte]
      have hle_lim : (UScalar.hcast .I64 e_raw).val ≤ lim.val := by
        have : ¬ lim.val < (UScalar.hcast .I64 e_raw).val := hov
        omega
      apply spec_bind (i64_add_ok (UScalar.hcast .I64 s_raw) offset (by omega) (by omega))
      intro s1 hs1
      apply spec_bind (i64_add_ok (UScalar.hcast .I64 e_raw) offset (by omega) (by omega))
      intro e1 he1
      simp only [spec_ok]
      refine ⟨⟨fun _ => by omega, fun _ h => by cases h⟩, ?_⟩
      rintro sa ea h; injection h with h; cases h
      have hsa := i64_hcast_u64_val s1 (by omega)
      have hea := i64_hcast_u64_val e1 (by omega)
      refine ⟨by omega, by omega, hs_le, he_le, by omega, by omega, by omega, by omega⟩
  · have hoff_neg : offset.val < 0 := by
      have : ¬ (0 : Int) ≤ offset.val := hoff
      omega
    have hs_le_e : s_raw.val ≤ e_raw.val := by
      have : ¬ e_raw.val < s_raw.val := hlt
      omega
    by_cases hmin_eq : offset = core.num.I64.MIN
    · have hoff_val : offset.val = -9223372036854775808 := by rw [hmin_eq]; exact hmin
      simp only [hmin_eq, ↓reduceIte, spec_ok]
      refine ⟨⟨fun h => absurd rfl h, fun h => by omega⟩, fun _ _ h => by cases h⟩
    · simp only [hmin_eq, ↓reduceIte]
      have hoff_ne_min : offset.val ≠ -9223372036854775808 := by
        intro heq; apply hmin_eq; apply IScalar.eq_of_val_eq; omega
      apply spec_bind (i64_neg_ok offset (by omega))
      intro neg_off hneg
      by_cases hle_off : UScalar.hcast .I64 s_raw ≤ neg_off
      · have hle_v : (UScalar.hcast .I64 s_raw).val ≤ neg_off.val := hle_off
        simp only [hle_off, ↓reduceIte, spec_ok]
        refine ⟨⟨fun h => absurd rfl h, fun h => by omega⟩, fun _ _ h => by cases h⟩
      · simp only [hle_off, ↓reduceIte]
        have hgt_off : neg_off.val < (UScalar.hcast .I64 s_raw).val := by
          have : ¬ (UScalar.hcast .I64 s_raw).val ≤ neg_off.val := hle_off
          omega
        apply spec_bind (i64_add_ok (UScalar.hcast .I64 s_raw) offset (by omega) (by omega))
        intro s1 hs1
        apply spec_bind (i64_add_ok (UScalar.hcast .I64 e_raw) offset (by omega) (by omega))
        intro e1 he1
        simp only [spec_ok]
        refine ⟨⟨fun _ => by omega, fun _ h => by cases h⟩, ?_⟩
        rintro sa ea h; injection h with h; cases h
        have hsa := i64_hcast_u64_val s1 (by omega)
        have hea := i64_hcast_u64_val e1 (by omega)
        refine ⟨by omega, by omega, hs_le, he_le, by omega, by omega, by omega, by omega⟩

theorem dyn_row_slots_valid_spec (next_slot : U32) :
    graph.dyn_row_slots_valid next_slot ⦃ b =>
      b = true ↔ 0 < next_slot.val ∧ next_slot.val ≤ 8193 ⦄ := by
  unfold graph.dyn_row_slots_valid graph.MAX_GRAPH_NODES
  step*
  have hi2 : i2.val = 8193 := by rw [i2_post]; scalar_tac
  simp only [decide_eq_true_eq]
  scalar_tac

end GraphScale
