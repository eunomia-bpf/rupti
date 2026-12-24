import Rupti.Extraction
import Rupti.Proofs.Storage
import Rupti.Proofs.Activity

open Aeneas Aeneas.Std RustM WP rupti
set_option maxHeartbeats 2000000
namespace CuptiOpsProof
open cupti_ops

private lemma cast_usize_u32 (x : U32) :
    (UScalar.cast UScalarTy.Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hbits : 32 ≤ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits]
  have hpow : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) hbits
  have hx : x.val < 2 ^ 32 := by simpa [U32.size_eq] using x.hBounds
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hx hpow)

private lemma and_mask_lt {ty : UScalarTy} (x m : UScalar ty) (k : Nat) (hm : m.val < k) :
    (x &&& m).val < k := by
  have hle : (x &&& m).val ≤ m.val := by
    change (x.bv &&& m.bv).toNat ≤ m.bv.toNat
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  omega

private lemma and_255_lt (x : Usize) : (x &&& 255#usize).val < 256 :=
  and_mask_lt x 255#usize 256 (by decide)

private lemma numBits_gt_8 : 8 < System.Platform.numBits := by
  cases System.Platform.numBits_eq with
  | inl h => rw [h]; decide
  | inr h => rw [h]; decide

@[step] theorem nvtx_arena_bytes_spec :
    NVTX_ARENA_BYTES ⦃ n => n.val = 33554432 ⦄ := by
  unfold NVTX_ARENA_BYTES
  step*

@[step] theorem scope_slot_spec (uid : U32) (step : Usize) :
    scope_slot uid step ⦃ s => s.val < 64 ⦄ := by
  unfold scope_slot CoreModels.core.num.Usize.wrapping_add
    CoreModels.rust_primitives.arithmetic.wrapping_add_usize
  step*

@[step] theorem apply_scope_mask_spec (mask enabled disabled : U64) :
    apply_scope_mask mask enabled disabled ⦃ r =>
      r = ((mask ||| enabled) &&& ~~~disabled) ∧ (r &&& disabled) = 0#u64 ⦄ := by
  unfold apply_scope_mask
  step*
  have hi : i = mask ||| enabled := by cases i; exact congrArg UScalar.mk i_post1
  rw [hi, i1_post]
  refine ⟨rfl, ?_⟩
  apply congrArg UScalar.mk
  change ((mask.bv ||| enabled.bv) &&& ~~~disabled.bv) &&& disabled.bv = 0#64
  rw [BitVec.and_assoc, BitVec.not_and_self]
  simp

@[step] theorem validate_scope_kind_spec
    (in_fork ctx_null : Bool) (kind : U32) (rec_size : Usize) :
    validate_scope_kind in_fork ctx_null kind rec_size ⦃ rc =>
      (rc = 0#i32 ↔ ¬in_fork ∧ ¬ctx_null ∧ kind.val < 61 ∧ rec_size.val ≠ 0) ∧
      (rc = 0#i32 ∨ rc = 1#i32 ∨ rc = 21#i32) ⦄ := by
  unfold validate_scope_kind
  cases in_fork <;> cases ctx_null <;> step*

@[step] theorem domain_mask_index_spec (domain : U32) :
    domain_mask_index domain ⦃ r =>
      (∀ idx, r = .Some idx → idx.val < 3 ∧ idx.val = domain.val - 3 ∧ 3 ≤ domain.val ∧ domain.val ≤ 5) ∧
      (r = .None ↔ domain.val < 3 ∨ domain.val > 5) ⦄ := by
  unfold domain_mask_index
  step*
  refine ⟨?_, ?_⟩
  · intro idx h; cases h
    have hc := cast_usize_u32 i
    rw [i1_post, hc]
    scalar_tac
  · constructor
    · intro h; cases h
    · intro h; exfalso; scalar_tac

@[step] theorem domain_callback_active_spec (domain_bits : U64) (id : U32) :
    domain_callback_active domain_bits id ⦃ b => b = true → id.val < 64 ⦄ := by
  unfold domain_callback_active
  step*

@[step] theorem domain_update_bits_spec (id : U32) :
    domain_update_bits id ⦃ bits =>
      (id = 0#u32 → bits = core.num.U64.MAX) ∧
      (id.val ≥ 64 → bits = 0#u64) ∧
      (0 < id.val → id.val < 64 → bits.val = 2 ^ id.val) ⦄ := by
  unfold domain_update_bits
  step*
  refine ⟨fun h => by exfalso; scalar_tac, fun h => by exfalso; scalar_tac, fun _ _ => ?_⟩
  have hlt : 2 ^ id.val < 18446744073709551616 :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega)) (by decide)
  rw [bits_post, U64.size_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt]

@[step] theorem cbid_table_index_spec (domain id : U32) :
    cbid_table_index domain id ⦃ r =>
      (∀ d idx, r = .Some (d, idx) →
        ((d = 1#u32 ∧ idx.val < 846) ∨ (d = 2#u32 ∧ idx.val < 559)) ∧
        d = domain ∧ idx.val = id.val) ∧
      (r = .None ↔ ¬((domain = 1#u32 ∧ id.val < 846) ∨ (domain = 2#u32 ∧ id.val < 559))) ⦄ := by
  unfold cbid_table_index DRIVER_CBID_COUNT RUNTIME_CBID_COUNT
  have hc := cast_usize_u32 id
  step*
  · refine ⟨?_, ?_⟩
    · intro d idx' h; cases h
      exact ⟨Or.inl ⟨rfl, by scalar_tac⟩, rfl, by rw [idx_post, hc]⟩
    · constructor
      · intro h; cases h
      · intro h; exfalso
        have hlt : id.val < 846 := by rw [← hc, ← idx_post]; scalar_tac
        exact h (Or.inl hlt)
  · refine ⟨?_, ?_⟩
    · intro d idx' h; cases h
      exact ⟨Or.inr ⟨rfl, by scalar_tac⟩, rfl, by rw [idx_post, hc]⟩
    · constructor
      · intro h; cases h
      · intro h; exfalso
        have hlt : id.val < 559 := by rw [← hc, ← idx_post]; scalar_tac
        exact h (Or.inr hlt)

@[step] theorem chip_query_valid_spec
    (in_fork invalid_ptr : Bool) (size min_size : Usize) (reserved : U64) (index : Usize) :
    chip_query_valid in_fork invalid_ptr size min_size reserved index ⦃ rc =>
      (rc = 0#i32 ↔
        ¬in_fork ∧ ¬invalid_ptr ∧ min_size.val ≤ size.val ∧ reserved = 0#u64 ∧ index.val < 256) ∧
      (rc = 0#i32 ∨ rc = 1#i32) ⦄ := by
  unfold chip_query_valid
  cases in_fork <;> cases invalid_ptr <;> step*

@[step] theorem chip_name_index_spec (id : U32) :
    chip_name_index id ⦃ r =>
      (∀ idx, r = .Some idx → 0 < idx.val ∧ idx.val < 40 ∧ idx.val = id.val) ∧
      (r = .None ↔ id.val = 0 ∨ id.val ≥ 40) ⦄ := by
  unfold chip_name_index CHIP_NAME_COUNT
  have hc := cast_usize_u32 id
  step*
  refine ⟨?_, ?_⟩
  · intro idx' h; cases h
    rw [idx_post, hc]
    have hlt : id.val < 40 := by rw [← hc, ← idx_post]; scalar_tac
    have hne : id.val ≠ 0 := by scalar_tac
    omega
  · constructor
    · intro h; cases h
    · intro h; exfalso
      have hlt : id.val < 40 := by rw [← hc, ← idx_post]; scalar_tac
      have hne : id.val ≠ 0 := by scalar_tac
      omega

@[step] theorem stream_id_route_spec
    (in_fork invalid_out : Bool) (thread_default : U8) (stream : U64)
    (is_default has_ctx : Bool) (ctx_def tid stream_uid : U32) :
    stream_id_route in_fork invalid_out thread_default stream is_default has_ctx
      ctx_def tid stream_uid ⦃ p =>
      (p.1 = 1#i32 ↔ in_fork ∨ invalid_out ∨ thread_default.val > 1) ∧
      (p.1 = 0#i32 ∨ p.1 = 1#i32 ∨ p.1 = 12#i32) ∧
      (p.1 ≠ 0#i32 → p.2 = 0#u32) ∧
      (¬in_fork → ¬invalid_out → thread_default.val ≤ 1 →
        (stream = 2#u64 ∨ (stream = 0#u64 ∧ thread_default ≠ 0#u8)) → p = (0#i32, tid)) ∧
      (¬in_fork → ¬invalid_out → thread_default.val ≤ 1 →
        ¬(stream = 2#u64 ∨ (stream = 0#u64 ∧ thread_default ≠ 0#u8)) →
        (stream.val ≤ 1 ∨ is_default = true) →
        p.1 = 0#i32 ∧ (has_ctx = true → p.2 = ctx_def)) ∧
      (p.1 = 12#i32 ↔
        ¬in_fork ∧ ¬invalid_out ∧ thread_default.val ≤ 1 ∧
        stream.val > 2 ∧ is_default = false ∧ stream_uid = 0#u32) ∧
      (¬in_fork → ¬invalid_out → thread_default.val ≤ 1 →
        stream.val > 2 → is_default = false → stream_uid ≠ 0#u32 →
        p = (0#i32, stream_uid)) ⦄ := by
  unfold stream_id_route
  cases in_fork <;> cases invalid_out <;> cases is_default <;> cases has_ctx <;> step*

@[step] theorem metadata_handle_status_spec
    (in_fork null_handle invalid_out : Bool) (resolved_uid : U32) :
    metadata_handle_status in_fork null_handle invalid_out resolved_uid ⦃ rc =>
      (rc = 0#i32 ↔ ¬in_fork ∧ ¬null_handle ∧ ¬invalid_out ∧ resolved_uid ≠ 0#u32) ∧
      (rc = 1#i32 ↔ in_fork ∨ null_handle ∨ invalid_out) ∧
      (rc = 12#i32 ↔ ¬in_fork ∧ ¬null_handle ∧ ¬invalid_out ∧ resolved_uid = 0#u32) ⦄ := by
  unfold metadata_handle_status
  cases in_fork <;> cases null_handle <;> cases invalid_out <;> step*

@[step] theorem alloc_probe_slot_spec (hash step : Usize) :
    alloc_probe_slot hash step ⦃ s => s.val < 65536 ⦄ := by
  unfold alloc_probe_slot ALLOC_CAP CoreModels.core.num.Usize.wrapping_add
    CoreModels.rust_primitives.arithmetic.wrapping_add_usize
  step*
  exact and_mask_lt _ i1 65536 (by omega)

@[step] theorem alloc_match_entry_spec
    (alloc : Bool) (entry_addr : U64) (entry_kind entry_ctx : U32)
    (addr : U64) (kind ctx : U32) :
    alloc_match_entry alloc entry_addr entry_kind entry_ctx addr kind ctx ⦃ a =>
      a.val ≤ 3 ∧
      (a = 1#u32 ↔ alloc = true ∧ entry_addr = 0#u64) ∧
      (a = 2#u32 ↔ alloc = false ∧ entry_addr = addr ∧
        ((kind = 2#u32 ∧ entry_kind = 2#u32) ∨ (kind ≠ 2#u32 ∧ entry_ctx = ctx))) ∧
      (a = 3#u32 ↔
        ¬(alloc = true ∧ entry_addr = 0#u64) ∧
        ¬(alloc = false ∧ entry_addr = addr ∧
          ((kind = 2#u32 ∧ entry_kind = 2#u32) ∨ (kind ≠ 2#u32 ∧ entry_ctx = ctx))) ∧
        entry_addr = 0#u64 ∧ entry_kind = 0#u32) ⦄ := by
  unfold alloc_match_entry
  cases alloc <;> step*

@[step] theorem stream_work_detail_spec (flags : U32) (create : Bool) :
    stream_work_detail flags create ⦃ d =>
      d.val ≤ 2 ∧
      (create = false → d = 0#u32) ∧
      (create = true → d = 1#u32 ∨ d = 2#u32) ⦄ := by
  unfold stream_work_detail
  cases create <;> step*

@[step] theorem should_emit_memory_record_spec (mask : U64) (tracked alloc : Bool) :
    should_emit_memory_record mask tracked alloc ⦃ p =>
      (p.2 = true → tracked = false ∨ alloc = false) ∧
      (mask = 0#u64 → p = (false, false)) ⦄ := by
  unfold should_emit_memory_record
  cases tracked <;> cases alloc <;> step*

@[step] theorem peer_copy_detail_spec (base_detail : U32) (async_op : Bool) :
    peer_copy_detail base_detail async_op ⦃ d =>
      (async_op = true → d = base_detail) ∧
      (async_op = false → d.val < 16777216) ⦄ := by
  unfold peer_copy_detail
  cases async_op <;> step*

@[step] theorem nvtx_live_tag_spec (gen : U32) :
    nvtx_live_tag gen ⦃ t => t.val ≥ 2 ∧ t.val % 2 = 0 ∧ t ≠ 0#u32 ∧ t ≠ 1#u32 ⦄ := by
  unfold nvtx_live_tag
  step*
  have hg_le : g.val ≤ 1073741823 := by
    rw [g_post]
    have hlt := and_mask_lt gen 1073741823#u32 1073741824 (by decide)
    omega
  have hg_pos : 0 < g.val := by scalar_tac
  have ht_val : t.val = g.val * 2 := by
    rw [t_post, U32.size_eq, Nat.shiftLeft_eq]
    have hlt : g.val * 2 ^ 1 < 2 ^ 32 := by omega
    simpa using Nat.mod_eq_of_lt hlt
  refine ⟨by omega, by omega, ?_, ?_⟩ <;> intro heq <;>
    have := congrArg UScalar.val heq <;> scalar_tac

@[step] theorem nvtx_start_gen_spec (raw : U32) :
    nvtx_start_gen raw ⦃ g => g.val ≥ 1 ∧ g ≠ 0#u32 ⦄ := by
  unfold nvtx_start_gen
  step*
  refine ⟨by scalar_tac, ?_⟩
  intro heq; scalar_tac

@[step] theorem nvtx_range_hash_spec (range_id : U64) :
    nvtx_range_hash range_id ⦃ _ => True ⦄ := by
  unfold nvtx_range_hash CoreModels.core.num.U32.wrapping_mul
    CoreModels.rust_primitives.arithmetic.wrapping_mul_u32
  step*

@[step] theorem nvtx_range_shard_home_spec (range_id : U64) :
    nvtx_range_shard_home range_id ⦃ p => p.1.val < 256 ∧ p.2.val < 256 ⦄ := by
  unfold nvtx_range_shard_home
  have hb := numBits_gt_8
  step*
  rw [i1_post, i3_post]
  exact ⟨and_255_lt _, and_255_lt _⟩

@[step] theorem nvtx_start_record_shard_loop_spec
    (slots : Slice NvtxStartSlot) (gen : U32) (range_id : U64)
    (home step : Usize) (done1 : Bool)
    (hlen : 256 ≤ slots.val.length) (hstep : step.val ≤ 256) :
    nvtx_start_record_shard_loop slots gen range_id home step done1 ⦃ out =>
      out.val.length = slots.val.length ⦄ := by
  unfold nvtx_start_record_shard_loop
  apply loop.spec_decr_nat
    (fun s => 256 - s.2.1.val)
    (fun s => s.1.val.length = slots.val.length ∧ s.2.1.val ≤ 256)
  · rintro ⟨s, st, dn⟩ ⟨hsl, hst⟩
    dsimp only at hsl hst
    unfold nvtx_start_record_shard_loop.body NVTX_START_SHARD_CAP
      CoreModels.core.num.Usize.wrapping_add
      CoreModels.rust_primitives.arithmetic.wrapping_add_usize
    cases dn
    · step*
      have hp : pos.val < s.val.length := by
        rw [pos_post]; exact lt_of_lt_of_le (and_255_lt _) (by omega)
      split <;> step*
    · step*
  · exact ⟨rfl, hstep⟩

@[step] theorem nvtx_start_record_shard_spec
    (slots : Slice NvtxStartSlot) (gen : U32) (range_id : U64) :
    nvtx_start_record_shard slots gen range_id ⦃ out =>
      out.val.length = slots.val.length ⦄ := by
  unfold nvtx_start_record_shard NVTX_START_SHARD_CAP
    CoreModels.core.slice.Slice.len CoreModels.rust_primitives.slice.slice_length
  step*

@[step] theorem nvtx_start_consume_shard_loop0_spec
    (slots : Slice NvtxStartSlot) (gen : U32) (range_id : U64)
    (home step : Usize) (found stop : Bool) (pos : Usize)
    (hlen : 256 ≤ slots.val.length) (hstep : step.val ≤ 256) (hpos : pos.val < 256) :
    nvtx_start_consume_shard_loop0 slots gen range_id home step found stop pos ⦃ out =>
      out.2.val < 256 ⦄ := by
  unfold nvtx_start_consume_shard_loop0
  apply loop.spec_decr_nat
    (fun s => 256 - s.1.val)
    (fun s => s.1.val ≤ 256 ∧ s.2.2.2.val < 256)
  · rintro ⟨st, fd, sp, ps⟩ ⟨hst, hps⟩
    dsimp only at hst hps
    unfold nvtx_start_consume_shard_loop0.body NVTX_START_SHARD_CAP
      CoreModels.core.num.Usize.wrapping_add
      CoreModels.rust_primitives.arithmetic.wrapping_add_usize
    cases sp
    · step*
      have hp : p.val < 256 := by rw [p_post]; exact and_255_lt _
      have hp_len : p.val < slots.val.length := lt_of_lt_of_le hp hlen
      split
      · step*
      · split <;> step*
    · step*
  · exact ⟨hstep, hpos⟩

@[step] theorem nvtx_start_consume_shard_loop1_spec
    (slots : Slice NvtxStartSlot) (gen : U32) (pos cur k : Usize) (shifting : Bool)
    (hlen : 256 ≤ slots.val.length) (hk : k.val ≤ 256) :
    nvtx_start_consume_shard_loop1 slots gen pos cur k shifting ⦃ out =>
      out.1.val.length = slots.val.length ⦄ := by
  unfold nvtx_start_consume_shard_loop1
  apply loop.spec_decr_nat
    (fun s => 256 - s.2.2.2.1.val)
    (fun s => s.1.val.length = slots.val.length ∧ s.2.2.2.1.val ≤ 256)
  · rintro ⟨s, ps, cr, kk, sh⟩ ⟨hsl, hkk⟩
    dsimp only at hsl hkk
    unfold nvtx_start_consume_shard_loop1.body NVTX_START_SHARD_CAP
      CoreModels.core.num.Usize.wrapping_add
      CoreModels.rust_primitives.arithmetic.wrapping_add_usize
    cases sh
    · step*
    · step*
      have hcr : i.val < s.val.length := by
        rw [i_post]; exact lt_of_lt_of_le (and_255_lt _) (by omega)
      have hshift := ActivityProof.nvtx_should_shift_spec i1 i2 i3 i4
      apply spec_bind hshift
      intro b _
      cases b <;> step*
  · exact ⟨rfl, hk⟩

@[step] theorem nvtx_start_consume_shard_spec
    (slots : Slice NvtxStartSlot) (gen : U32) (range_id : U64) :
    nvtx_start_consume_shard slots gen range_id ⦃ out =>
      out.2.val.length = slots.val.length ∧
      (slots.val.length < 256 → out = (false, slots)) ⦄ := by
  unfold nvtx_start_consume_shard NVTX_START_SHARD_CAP
    CoreModels.core.slice.Slice.len CoreModels.rust_primitives.slice.slice_length
    CoreModels.core.num.Usize.wrapping_add
    CoreModels.rust_primitives.arithmetic.wrapping_add_usize
  step*

@[step] theorem nvtx_stack_push_spec
    (frames : Slice NvtxFrame) (depth : U32) (domain : U64) (key : U32) :
    nvtx_stack_push frames depth domain key ⦃ out =>
      out.2.val.length = frames.val.length ∧
      (depth ≠ core.num.U32.MAX → out.1.1.val = depth.val + 1) ∧
      (depth = core.num.U32.MAX → out.1.1 = core.num.U32.MAX) ∧
      (depth.val < 64 ∧ depth.val < frames.val.length →
        out.1.2.1 = key ∧ out.1.2.2 = false ∧
        out.2.val[depth.val]? = some ⟨domain, key⟩) ∧
      (¬(depth.val < 64 ∧ depth.val < frames.val.length) →
        out.1.2.1 = 0#u32 ∧ out.1.2.2 = true ∧ out.2 = frames) ⦄ := by
  unfold nvtx_stack_push NVTX_STACK_CAP
    CoreModels.core.slice.Slice.len CoreModels.rust_primitives.slice.slice_length
  have hc := cast_usize_u32 depth
  have hmax : (core.num.U32.MAX).val = U32.max := by rw [U32.max_eq]; decide
  split <;> step*
  refine ⟨by rw [frames1_post1]; simp [Slice.set], fun _ => next_depth_post,
    fun h => by exfalso; scalar_tac, ?_, ?_⟩
  · intro _ hlt
    rw [frames1_post1]
    simp [Slice.set, i3_post, hc, hlt]
  · intro h; exfalso; apply h
    have h1 : depth.val < 64 := by rw [← hc, ← i_post]; scalar_tac
    have h2 : depth.val < frames.val.length := by rw [← hc, ← i1_post]; scalar_tac
    exact ⟨h1, h2⟩

@[step] theorem nvtx_stack_find_loop_spec
    (frames : Slice NvtxFrame) (d : Usize) (domain : U64) (m k : Usize)
    (hm : m.val ≤ d.val) (hk : k.val ≤ d.val) (hk_len : k.val ≤ frames.val.length)
    (hkm : m.val < d.val → k.val = m.val)
    (hm_ok : m.val < d.val → m.val < frames.val.length ∧
      (frames.val[m.val]?).map (·.domain) = some domain)
    (hm_lifo : ∀ j, k.val ≤ j → j < min d.val frames.val.length →
      (frames.val[j]?).map (·.domain) = some domain → m.val < d.val ∧ j ≤ m.val) :
    nvtx_stack_find_loop frames d domain m k ⦃ out =>
      out.val ≤ d.val ∧
      (out.val < d.val → out.val < frames.val.length ∧
        (frames.val[out.val]?).map (·.domain) = some domain) ∧
      (∀ j, j < min d.val frames.val.length →
        (frames.val[j]?).map (·.domain) = some domain → out.val < d.val ∧ j ≤ out.val) ⦄ := by
  unfold nvtx_stack_find_loop
  apply loop.spec_decr_nat
    (fun s => s.2.val)
    (fun s => s.1.val ≤ d.val ∧ s.2.val ≤ d.val ∧ s.2.val ≤ frames.val.length ∧
      (s.1.val < d.val → s.2.val = s.1.val) ∧
      (s.1.val < d.val → s.1.val < frames.val.length ∧
        (frames.val[s.1.val]?).map (·.domain) = some domain) ∧
      (∀ j, s.2.val ≤ j → j < min d.val frames.val.length →
        (frames.val[j]?).map (·.domain) = some domain → s.1.val < d.val ∧ j ≤ s.1.val))
  · rintro ⟨m1, k1⟩ ⟨hm1, hk1, hk1_len, hkm1, hok1, hlifo1⟩
    dsimp only at hm1 hk1 hk1_len hkm1 hok1 hlifo1
    unfold nvtx_stack_find_loop.body
      CoreModels.core.slice.Slice.len CoreModels.rust_primitives.slice.slice_length
    step*
    · refine ⟨by omega, by omega, by omega, fun _ => trivial, ?_, ?_, by omega⟩
      · intro _
        refine ⟨by omega, ?_⟩
        rw [List.getElem?_eq_getElem (by omega : prev.val < frames.val.length)]
        simp only [Option.map_some, Option.some.injEq]
        rw [← nf_post1]
        exact ‹nf.domain = domain›
      · intro j hj_ge hj_lt hdom
        by_cases hjeq : j = prev.val
        · exact ⟨by omega, by omega⟩
        · have hge : k1.val ≤ j := by omega
          have ⟨hlt, _⟩ := hlifo1 j hge hj_lt hdom
          exact absurd ‹m1 = d› (by intro heq; rw [heq] at hlt; omega)
    · refine ⟨Nat.le_refl _, by omega, by omega, fun hlt => by omega, fun hlt => by omega, ?_, by omega⟩
      intro j hj_ge hj_lt hdom
      by_cases hjeq : j = prev.val
      · subst hjeq
        rw [List.getElem?_eq_getElem (by omega : prev.val < frames.val.length)] at hdom
        simp only [Option.map_some, Option.some.injEq] at hdom
        rw [← nf_post1] at hdom
        exact absurd hdom ‹¬nf.domain = domain›
      · have ⟨hlt, _⟩ := hlifo1 j (by omega) hj_lt hdom
        rw [‹m1 = d›] at hlt
        omega
    · refine ⟨hm1, hok1, ?_⟩
      intro j hj_lt hdom
      have hm_lt : m1.val < d.val := by
        have : m1.val ≠ d.val := fun heq => ‹¬m1 = d› (UScalar.eq_of_val_eq heq)
        omega
      have hk_eq : k1.val = m1.val := hkm1 hm_lt
      by_cases hj : j < k1.val
      · exact ⟨hm_lt, by omega⟩
      · exact hlifo1 j (by omega) hj_lt hdom
    · refine ⟨hm1, hok1, ?_⟩
      intro j hj_lt hdom
      exact hlifo1 j (by scalar_tac) hj_lt hdom
  · exact ⟨hm, hk, hk_len, hkm, hm_ok, hm_lifo⟩

@[step] theorem nvtx_stack_find_spec
    (frames : Slice NvtxFrame) (d : Usize) (domain : U64) :
    nvtx_stack_find frames d domain ⦃ out =>
      out.val ≤ d.val ∧
      (out.val < d.val → out.val < frames.val.length ∧
        (frames.val[out.val]?).map (·.domain) = some domain) ∧
      (∀ j, j < min d.val frames.val.length →
        (frames.val[j]?).map (·.domain) = some domain → out.val < d.val ∧ j ≤ out.val) ⦄ := by
  unfold nvtx_stack_find
    CoreModels.core.slice.Slice.len CoreModels.rust_primitives.slice.slice_length
  step*
  split <;> (step*; exact ⟨out_post, out_post1, out_post2⟩)

@[step] theorem nvtx_stack_compact_loop_spec
    (frames : Slice NvtxFrame) («end» j : Usize) :
    nvtx_stack_compact_loop frames «end» j ⦃ out =>
      out.val.length = frames.val.length ⦄ := by
  unfold nvtx_stack_compact_loop
  apply loop.spec_decr_nat
    (fun s => «end».val - s.2.val)
    (fun s => s.1.val.length = frames.val.length)
  · rintro ⟨fs, j1⟩ hfl
    dsimp only at hfl
    unfold nvtx_stack_compact_loop.body
      CoreModels.core.slice.Slice.len CoreModels.rust_primitives.slice.slice_length
    step*
  · rfl

@[step] theorem nvtx_stack_compact_spec
    (frames : Slice NvtxFrame) (start «end» : Usize) :
    nvtx_stack_compact frames start «end» ⦃ out =>
      out.val.length = frames.val.length ⦄ := by
  unfold nvtx_stack_compact
  step*

@[step] theorem nvtx_stack_pop_spec
    (frames : Slice NvtxFrame) (depth : U32) (domain : U64) :
    nvtx_stack_pop frames depth domain ⦃ out =>
      out.2.val.length = frames.val.length ∧
      (depth = 0#u32 → out.1 = (0#u32, 0#u32) ∧ out.2 = frames) ∧
      (depth ≠ 0#u32 → out.1.1.val = depth.val - 1) ∧
      (depth.val > 64 ∨ depth.val > frames.val.length → out.1.2 = 0#u32 ∧ out.2 = frames) ⦄ := by
  unfold nvtx_stack_pop NVTX_STACK_CAP
    CoreModels.core.slice.Slice.len CoreModels.rust_primitives.slice.slice_length
  have hc := cast_usize_u32 depth
  step*

@[step] theorem nvtx_intern_fits_spec (offset len : Usize) :
    nvtx_intern_fits offset len ⦃ b =>
      b = true ↔ offset.val + len.val + 1 ≤ 33554432 ⦄ := by
  unfold nvtx_intern_fits
  step*

@[step] theorem nvtx_reg_handle_index_spec (handle : Usize) (used : U32) :
    nvtx_reg_handle_index handle used ⦃ r =>
      (∀ idx, r = .Some idx → idx.val < 4096 ∧ idx.val < used.val ∧ idx.val + 1 = handle.val) ∧
      (r = .None ↔ handle.val = 0 ∨ handle.val > used.val ∨ handle.val > 4096) ⦄ := by
  unfold nvtx_reg_handle_index NVTX_REG_CAP
  have hc := cast_usize_u32 used
  step*
  refine ⟨?_, ?_⟩
  · intro idx h; cases h
    have hu : handle.val ≤ used.val := by rw [← hc, ← i_post]; scalar_tac
    scalar_tac
  · constructor
    · intro h; cases h
    · intro h; exfalso
      have hu : handle.val ≤ used.val := by rw [← hc, ← i_post]; scalar_tac
      scalar_tac

@[step] theorem nvtx_narrow_ascii_spec (ch : U32) :
    nvtx_narrow_ascii ch ⦃ b => 32 ≤ b.val ∧ b.val < 127 ⦄ := by
  unfold nvtx_narrow_ascii
  step*
  rw [UScalar.cast_val_eq]
  have hlt : ch.val < 2 ^ UScalarTy.U8.numBits := by simp [UScalarTy.numBits]; scalar_tac
  rw [Nat.mod_eq_of_lt hlt]
  scalar_tac

@[step] theorem fnv1a_bytes_loop_spec (bytes : Slice U8) (hash : U32) (i : Usize)
    (hi : i.val ≤ bytes.val.length) :
    fnv1a_bytes_loop bytes hash i ⦃ _ => True ⦄ := by
  unfold fnv1a_bytes_loop
  apply loop.spec_decr_nat
    (fun s => bytes.val.length - s.2.val)
    (fun s => s.2.val ≤ bytes.val.length)
  · rintro ⟨h1, i1⟩ hi1
    dsimp only at hi1
    unfold fnv1a_bytes_loop.body
      CoreModels.core.slice.Slice.len CoreModels.rust_primitives.slice.slice_length
      CoreModels.core.num.U32.wrapping_mul
      CoreModels.rust_primitives.arithmetic.wrapping_mul_u32
    step*
  · exact hi

@[step] theorem fnv1a_bytes_spec (bytes : Slice U8) :
    fnv1a_bytes bytes ⦃ _ => True ⦄ := by
  unfold fnv1a_bytes
  step*


@[step] theorem pm_all_metrics_spec :
    PM_ALL_METRICS ⦃ r => r = 2097151#u32 ⦄ := by
  unfold PM_ALL_METRICS PM_METRIC_COUNT
  step*

@[step] theorem profiler_valid_plan_spec (signature mask : U32) :
    profiler_valid_plan signature mask ⦃ b =>
      b = true ↔ signature = PLAN_SIGNATURE ∧ 0 < mask.val ∧ mask.val ≤ 2097151 ⦄ := by
  unfold profiler_valid_plan
  step*

@[step] theorem profiler_image_capacity_spec (bytes : Usize) :
    profiler_image_capacity bytes ⦃ r =>
      (∀ cap, r = .Some cap →
        1 ≤ cap.val ∧ cap.val ≤ 65536 ∧ bytes.val = 16 + cap.val * 104) ∧
      (r = .None ↔
        bytes.val < 16 ∨ (bytes.val - 16) / 104 = 0 ∨
        (bytes.val - 16) / 104 > 65536 ∨ (bytes.val - 16) % 104 ≠ 0) ⦄ := by
  unfold profiler_image_capacity PM_HEADER_SIZE PM_SAMPLE_SIZE PM_MAX_SAMPLES
  step*
  refine ⟨fun cap hc => ?_, ⟨fun h => (by cases h), fun h => (by exfalso; scalar_tac)⟩⟩
  cases hc
  exact ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩

@[step] theorem profiler_image_header_valid_spec
    (signature mask : U32) (count capacity : Usize) :
    profiler_image_header_valid signature mask count capacity ⦃ b =>
      b = true ↔
        signature = PLAN_SIGNATURE ∧ 0 < mask.val ∧ mask.val ≤ 2097151 ∧
        count.val ≤ capacity.val ⦄ := by
  unfold profiler_image_header_valid
  step*

@[step] theorem profiler_data_size_spec (max_samples : U32) :
    profiler_data_size max_samples ⦃ r =>
      (∀ sz, r = .Some sz →
        1 ≤ max_samples.val ∧ max_samples.val ≤ 65536 ∧ sz.val = 16 + max_samples.val * 104) ∧
      (r = .None ↔ max_samples.val = 0 ∨ max_samples.val > 65536) ⦄ := by
  unfold profiler_data_size PM_HEADER_SIZE PM_SAMPLE_SIZE PM_MAX_SAMPLES
  have hc := cast_usize_u32 max_samples
  step*
  refine ⟨fun sz h => ?_, ⟨fun h => (by cases h), fun h => (by exfalso; scalar_tac)⟩⟩
  cases h
  exact ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩

@[step] theorem profiler_sample_offset_spec (index : Usize) :
    profiler_sample_offset index ⦃ r =>
      (∀ off, r = .Some off → index.val < 65536 ∧ off.val = 16 + index.val * 104) ∧
      (r = .None ↔ index.val ≥ 65536) ⦄ := by
  unfold profiler_sample_offset PM_HEADER_SIZE PM_SAMPLE_SIZE PM_MAX_SAMPLES
  step*

@[step] theorem profiler_pm_status_spec (rc : I32) :
    profiler_pm_status rc ⦃ r =>
      r =
        if rc = (-13)#i32 ∨ rc = (-1)#i32 ∨ rc = 27#i32 ∨ rc = 107#i32 then 35#i32
        else if rc = 0#i32 then 0#i32
        else if rc = (-16)#i32 then 12#i32
        else 27#i32 ⦄ := by
  unfold profiler_pm_status
  step*

@[step] private theorem pm_interval_valid_local (ns : U64) :
    pma.pm_interval_valid ns ⦃ b => b = true ↔ 50000 ≤ ns.val ∧ ns.val ≤ 1000000 ⦄ := by
  unfold pma.pm_interval_valid
  step*

@[step] theorem profiler_configure_check_spec
    (running stopped : Bool) (sampling_interval : U64) (hw_buf_bytes : Usize)
    (plan_sig plan_mask trigger_mode available : U32) :
    profiler_configure_check running stopped sampling_interval hw_buf_bytes
      plan_sig plan_mask trigger_mode available ⦃ r =>
      (r.1 = 0#i32 ∨ r.1 = 1#i32 ∨ r.1 = 27#i32) ∧
      (r.1 ≠ 0#i32 → r.2 = 0#u64) ∧
      (r.1 = 0#i32 ↔
        running = false ∧ stopped = false ∧ sampling_interval.val > 0 ∧ hw_buf_bytes.val > 0 ∧
        plan_sig = PLAN_SIGNATURE ∧ 0 < plan_mask.val ∧ plan_mask.val ≤ 2097151 ∧
        trigger_mode.val ≤ 1 ∧ (plan_mask &&& (~~~available)) = 0#u32 ∧
        (trigger_mode = 0#u32 →
          50000 ≤ sampling_interval.val ∧ sampling_interval.val ≤ 1000000 ∧
          hw_buf_bytes.val / 104 > 0)) ∧
      (r.1 = 0#i32 →
        1 ≤ r.2.val ∧ r.2.val ≤ 65536 ∧
        (trigger_mode = 0#u32 → r.2.val = min (hw_buf_bytes.val / 104) 65536) ∧
        (trigger_mode = 1#u32 → r.2.val = 1)) ⦄ := by
  unfold profiler_configure_check PM_SAMPLE_SIZE PM_MAX_SAMPLES
  step*
  · by_cases hgt : cap > 65536#usize
    · simp only [hgt, ite_true, bind_ok]
      step*
      have hval : i2.val = 65536 := by
        rw [i2_post, UScalar.cast_val_eq]; simp [UScalarTy.numBits]
      have hmask0 : plan_mask &&& ~~~available = 0#u32 := by
        have hi0 : i1 = 0#u32 := by scalar_tac
        apply UScalar.eq_of_val_eq; rw [← i_post, ← i1_post, hi0]
      have hplan : plan_sig = PLAN_SIGNATURE ∧ 0 < plan_mask.val ∧ plan_mask.val ≤ 2097151 :=
        b_post.mp ‹b = true›
      have hns : 50000 ≤ sampling_interval.val ∧ sampling_interval.val ≤ 1000000 :=
        b1_post.mp ‹b1 = true›
      refine ⟨Or.inl trivial, fun h => (h rfl).elim,
        ⟨fun _ => ⟨by scalar_tac, by scalar_tac, hplan.1, hplan.2.1, hplan.2.2, by decide, hmask0,
          hns.1, hns.2, by scalar_tac⟩, fun _ => trivial⟩,
        fun _ => ⟨by omega, by omega, by scalar_tac, fun h => by cases h⟩⟩
    · simp only [hgt, ite_false, bind_ok]
      step*
      have hlt : cap.val < 2 ^ UScalarTy.U64.numBits := by simp [UScalarTy.numBits]; scalar_tac
      have hval : i2.val = cap.val := by
        rw [i2_post, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hlt
      have hmask0 : plan_mask &&& ~~~available = 0#u32 := by
        have hi0 : i1 = 0#u32 := by scalar_tac
        apply UScalar.eq_of_val_eq; rw [← i_post, ← i1_post, hi0]
      have hplan : plan_sig = PLAN_SIGNATURE ∧ 0 < plan_mask.val ∧ plan_mask.val ≤ 2097151 :=
        b_post.mp ‹b = true›
      have hns : 50000 ≤ sampling_interval.val ∧ sampling_interval.val ≤ 1000000 :=
        b1_post.mp ‹b1 = true›
      refine ⟨Or.inl trivial, fun h => (h rfl).elim,
        ⟨fun _ => ⟨by scalar_tac, by scalar_tac, hplan.1, hplan.2.1, hplan.2.2, by decide, hmask0,
          hns.1, hns.2, by scalar_tac⟩, fun _ => trivial⟩,
        fun _ => ⟨by scalar_tac, by scalar_tac, by scalar_tac, fun h => by cases h⟩⟩
  · simp only [show ¬(1#usize = 0#usize) by decide, show ¬(1#usize > 65536#usize) by decide,
      ite_false, bind_ok]
    step*
    have hval : i2.val = 1 := by
      rw [i2_post, UScalar.cast_val_eq]; simp [UScalarTy.numBits]
    have hmask0 : plan_mask &&& ~~~available = 0#u32 := by
      have hi0 : i1 = 0#u32 := by scalar_tac
      apply UScalar.eq_of_val_eq; rw [← i_post, ← i1_post, hi0]
    have hplan : plan_sig = PLAN_SIGNATURE ∧ 0 < plan_mask.val ∧ plan_mask.val ≤ 2097151 :=
      b_post.mp ‹b = true›
    refine ⟨Or.inl trivial, fun h => (h rfl).elim,
      ⟨fun _ => ⟨by scalar_tac, by scalar_tac, hplan.1, hplan.2.1, hplan.2.2, by scalar_tac, hmask0,
        fun h => h.elim⟩, fun _ => trivial⟩,
      fun _ => ⟨by omega, by omega, fun h => h.elim, fun _ => hval⟩⟩

@[step] theorem profiler_decode_stop_reason_spec (count capacity : Usize) :
    profiler_decode_stop_reason count capacity ⦃ r =>
      r = if count = capacity then 1#u32 else 2#u32 ⦄ := by
  unfold profiler_decode_stop_reason
  step*

private theorem repeat_u32_spec (n : Usize) (x : U32) :
    CoreModels.core.array.repeat n CoreModels.core.U32.Insts.CoreCloneClone x ⦃ a =>
      a = Array.repeat n x ⦄ := by
  apply StorageProof.triple
  apply CoreModels.core.array.repeat_spec
  intro y
  simp [CoreModels.core.U32.Insts.CoreCloneClone.clone,
    Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.apply]

@[step] theorem profiler_sample_deltas_loop_spec
    (prev cur out : Array U32 20#usize) (i : Usize) (hi : i.val ≤ 20)
    (hinv : ∀ j (hj : j < 20), j < i.val →
      (out.val[j]'(by simp [hj])).val =
        ((cur.val[j]'(by simp [hj])).val + 4294967296 - (prev.val[j]'(by simp [hj])).val) % 4294967296) :
    profiler_sample_deltas_loop prev cur out i ⦃ r =>
      ∀ j (hj : j < 20),
        (r.val[j]'(by simp [hj])).val =
          ((cur.val[j]'(by simp [hj])).val + 4294967296 - (prev.val[j]'(by simp [hj])).val) % 4294967296 ⦄ := by
  unfold profiler_sample_deltas_loop
  apply loop.spec_decr_nat
    (fun s => 20 - s.2.val)
    (fun s => s.2.val ≤ 20 ∧
      ∀ j (hj : j < 20), j < s.2.val →
        (s.1.val[j]'(by simp [hj])).val =
          ((cur.val[j]'(by simp [hj])).val + 4294967296 - (prev.val[j]'(by simp [hj])).val) % 4294967296)
  · rintro ⟨out1, idx⟩ ⟨hi1, ho1⟩
    dsimp only at hi1 ho1
    unfold profiler_sample_deltas_loop.body
      CoreModels.core.num.U32.wrapping_sub
      CoreModels.rust_primitives.arithmetic.wrapping_sub_u32
    step*
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    intro j hj hjlt
    by_cases hji : j = idx.val
    · subst hji
      have hget : (a.val[idx.val]'(by simp [hj])) = U32.wrapping_sub i1 i2 := by
        simp [a_post]
      rw [hget]
      have hsub : (U32.wrapping_sub i1 i2).val = (i1.val + 4294967296 - i2.val) % 4294967296 := by
        simp [U32.wrapping_sub_val_eq, U32.size_eq]
        have h1 := i1.hBounds
        have h2 := i2.hBounds
        simp [UScalarTy.numBits] at h1 h2
        omega
      rw [hsub, i1_post1, i2_post1]
    · have hjold : j < idx.val := by scalar_tac
      have hne : idx.val ≠ j := Ne.symm hji
      have hget : (a.val[j]'(by simp [hj])) = (out1.val[j]'(by simp [hj])) := by
        simp [a_post, List.getElem_set_ne hne]
      rw [hget]
      exact ho1 j hj hjold
  · exact ⟨hi, hinv⟩

@[step] theorem profiler_sample_deltas_spec (prev cur : Array U32 20#usize) :
    profiler_sample_deltas prev cur ⦃ r =>
      ∀ j (hj : j < 20),
        (r.val[j]'(by simp [hj])).val =
          ((cur.val[j]'(by simp [hj])).val + 4294967296 - (prev.val[j]'(by simp [hj])).val) % 4294967296 ⦄ := by
  unfold profiler_sample_deltas
  apply spec_bind (repeat_u32_spec 20#usize 0#u32)
  intro out _
  exact profiler_sample_deltas_loop_spec prev cur out 0#usize (by decide) (fun _ _ h => by simp at h)

@[step] theorem profiler_deadline_catchup_spec (deadline now interval : U64) :
    profiler_deadline_catchup deadline now interval ⦃ r =>
      if interval.val ≠ 0 ∧ now.val > deadline.val then
        deadline.val ≤ r.val ∧ r.val ≤ now.val ∧
        r.val = deadline.val + (now.val - deadline.val) / interval.val * interval.val
      else r = deadline ⦄ := by
  unfold profiler_deadline_catchup
    CoreModels.core.num.U64.wrapping_mul CoreModels.rust_primitives.arithmetic.wrapping_mul_u64
    CoreModels.core.num.U64.wrapping_add CoreModels.rust_primitives.arithmetic.wrapping_add_u64
  step*
  have hmul_le : (now.val - deadline.val) / interval.val * interval.val ≤ now.val - deadline.val :=
    Nat.div_mul_le_self (now.val - deadline.val) interval.val
  have hnow := now.hBounds
  have hdl := deadline.hBounds
  simp [UScalarTy.numBits] at hnow hdl
  have hm : (i1.wrapping_mul interval).val = (now.val - deadline.val) / interval.val * interval.val := by
    simp [U64.wrapping_mul_val_eq, U64.size_eq, i1_post, i_post]
    omega
  have ha : (deadline.wrapping_add (i1.wrapping_mul interval)).val =
      deadline.val + (now.val - deadline.val) / interval.val * interval.val := by
    simp [U64.wrapping_add_val_eq, U64.size_eq, hm]
    omega
  split_ifs with hif
  · rw [ha]; omega
  · exfalso; exact hif (by scalar_tac)

end CuptiOpsProof
