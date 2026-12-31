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
    scope_slot uid step ⦃ s => s.val < 256 ⦄ := by
  unfold scope_slot SCOPE_CAP CoreModels.core.num.Usize.wrapping_add
    CoreModels.rust_primitives.arithmetic.wrapping_add_usize
  step*
  have h : (i.wrapping_add step &&& i2).val ≤ i2.val := by
    change ((i.wrapping_add step).bv &&& i2.bv).toNat ≤ i2.bv.toNat
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  omega

@[step] theorem scope_probe_action_spec (slot_key target : Usize) :
    scope_probe_action slot_key target ⦃ a =>
      (a = 0#u8 ↔ slot_key = 0#usize) ∧
      (a = 1#u8 ↔ slot_key ≠ 0#usize ∧ slot_key = target ∧ target ≠ SCOPE_TOMBSTONE) ∧
      (a = 2#u8 ↔ slot_key = SCOPE_TOMBSTONE) ∧
      (a = 3#u8 ↔ slot_key ≠ 0#usize ∧ slot_key ≠ SCOPE_TOMBSTONE ∧ slot_key ≠ target) ⦄ := by
  have htomb_nz : SCOPE_TOMBSTONE ≠ 0#usize := by
    intro h
    have hv : SCOPE_TOMBSTONE.val = 0 := congrArg UScalar.val h
    have hm : SCOPE_TOMBSTONE.val = Usize.max := by
      unfold SCOPE_TOMBSTONE
      simp [core.num.Usize.MAX, Usize.max]
    scalar_tac
  unfold scope_probe_action
  by_cases h0 : slot_key = 0#usize
  · subst h0
    simp [spec_ok, htomb_nz.symm]
  · by_cases heq : slot_key = target
    · subst heq
      by_cases ht : slot_key = SCOPE_TOMBSTONE
      · subst ht
        simp [h0, spec_ok]
      · simp [h0, ht, spec_ok]
    · by_cases ht : slot_key = SCOPE_TOMBSTONE
      · subst ht
        simp [h0, heq, spec_ok]
      · simp [h0, heq, ht, spec_ok]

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
        (has_ctx = false → p.1 = 0#i32) ∧
        (has_ctx = true → ctx_def ≠ 0#u32 → p = (0#i32, ctx_def)) ∧
        (has_ctx = true → ctx_def = 0#u32 → p = (12#i32, 0#u32))) ∧
      (p.1 = 12#i32 ↔
        ¬in_fork ∧ ¬invalid_out ∧ thread_default.val ≤ 1 ∧
        ((stream.val > 2 ∧ is_default = false ∧ stream_uid = 0#u32) ∨
         (¬(stream = 2#u64 ∨ (stream = 0#u64 ∧ thread_default ≠ 0#u8)) ∧
          (stream.val ≤ 1 ∨ is_default = true) ∧ has_ctx = true ∧ ctx_def = 0#u32))) ∧
      (¬in_fork → ¬invalid_out → thread_default.val ≤ 1 →
        stream.val > 2 → is_default = false → stream_uid ≠ 0#u32 →
        p = (0#i32, stream_uid)) ⦄ := by
  unfold stream_id_route
  cases in_fork <;> cases invalid_out <;> cases is_default <;> cases has_ctx <;> step*
  all_goals simp_all [global_simps]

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
    PM_ALL_METRICS ⦃ r => r = 1048575#u32 ⦄ := by
  unfold PM_ALL_METRICS PM_COUNTER_SLOTS
  step*

@[step] theorem pm_basic_metrics_spec :
    PM_BASIC_METRICS ⦃ r => r = 31#u32 ⦄ := by
  unfold PM_BASIC_METRICS
  step*

@[step] theorem profiler_valid_plan_spec (signature mask : U32) :
    profiler_valid_plan signature mask ⦃ b =>
      b = true ↔ signature = PLAN_SIGNATURE ∧ 0 < mask.val ∧ mask.val ≤ 1048575 ⦄ := by
  unfold profiler_valid_plan
  step*

@[step] theorem profiler_image_capacity_spec (bytes : Usize) :
    profiler_image_capacity bytes ⦃ r =>
      (∀ cap, r = .Some cap →
        1 ≤ cap.val ∧ cap.val ≤ 4294967294 ∧ bytes.val = 32 + cap.val * 104) ∧
      (r = .None ↔
        bytes.val < 32 ∨ (bytes.val - 32) / 104 = 0 ∨
        (bytes.val - 32) / 104 > 4294967294 ∨ (bytes.val - 32) % 104 ≠ 0) ⦄ := by
  unfold profiler_image_capacity PM_HEADER_SIZE PM_SAMPLE_SIZE PM_COUNT_LIMIT
  step*
  refine ⟨fun cap hc => ?_, ⟨fun h => (by cases h), fun h => (by exfalso; scalar_tac)⟩⟩
  cases hc
  exact ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩

theorem profiler_image_sizes_disjoint (a b : Nat) :
    32 + a * 104 ≠ 16 + b * 104 := by omega

@[step] theorem profiler_image_layout_spec (bytes : Usize) :
    profiler_image_layout bytes ⦃ r =>
      (∀ h c, r = .Some (h, c) →
        (h.val = 32 ∨ h.val = 16) ∧ 1 ≤ c.val ∧ c.val ≤ 4294967294 ∧
        bytes.val = h.val + c.val * 104) ∧
      (r = .None ↔ bytes.val / 104 = 0 ∨ bytes.val / 104 > 4294967294 ∨
        (bytes.val % 104 ≠ 32 ∧ bytes.val % 104 ≠ 16)) ∧
      (∀ a b : Nat, bytes.val = 32 + a * 104 → bytes.val ≠ 16 + b * 104) ⦄ := by
  unfold profiler_image_layout PM_HEADER_SIZE PM_HEADER_SIZE_V1 PM_SAMPLE_SIZE PM_COUNT_LIMIT
  step*
  all_goals simp_all [global_simps, profiler_image_sizes_disjoint]
  all_goals omega

@[step] theorem profiler_sample_offset_in_spec (header index : Usize) :
    profiler_sample_offset_in header index ⦃ r =>
      (∀ off, r = .Some off → off.val = header.val + index.val * 104) ∧
      (r ≠ .None ↔ (header.val = 32 ∨ header.val = 16) ∧ index.val < 4294967294 ∧ 32 + index.val * 104 ≤ Usize.max) ⦄ := by
  have hmax : CoreModels.core.num.Usize.MAX.val = Usize.max := by scalar_tac
  unfold profiler_sample_offset_in PM_HEADER_SIZE PM_HEADER_SIZE_V1 PM_SAMPLE_SIZE PM_COUNT_LIMIT
  step*
  all_goals simp_all [global_simps]; omega

@[step] theorem profiler_image_header_valid_for_spec
    (size : Usize) (signature mask : U32) (count capacity : Usize) :
    profiler_image_header_valid_for size signature mask count capacity ⦃ b =>
      b = true ↔ 0 < mask.val ∧ mask.val ≤ 1048575 ∧ count.val ≤ capacity.val ∧
        ((size = PM_HEADER_SIZE ∧ signature = IMAGE_SIGNATURE_V2) ∨
         (size = PM_HEADER_SIZE_V1 ∧ signature = PLAN_SIGNATURE)) ⦄ := by
  unfold profiler_image_header_valid_for
  step*

@[step] theorem profiler_image_header_valid_spec
    (signature mask : U32) (count capacity : Usize) :
    profiler_image_header_valid signature mask count capacity ⦃ b =>
      b = true ↔
        signature = IMAGE_SIGNATURE_V2 ∧ 0 < mask.val ∧ mask.val ≤ 1048575 ∧
        count.val ≤ capacity.val ⦄ := by
  unfold profiler_image_header_valid
  apply spec_mono (profiler_image_header_valid_for_spec _ _ _ _ _)
  intro b hb
  simpa [PM_HEADER_SIZE, PM_HEADER_SIZE_V1, global_simps, and_comm, and_left_comm, and_assoc] using hb

theorem truncated_v2_rejected (mask : U32) (count capacity : Usize) :
    profiler_image_header_valid_for PM_HEADER_SIZE_V1 IMAGE_SIGNATURE_V2 mask count capacity
      ⦃ b => b = false ⦄ := by
  apply spec_mono (profiler_image_header_valid_for_spec _ _ _ _ _)
  intro b hb
  simp [PM_HEADER_SIZE_V1, PM_HEADER_SIZE, IMAGE_SIGNATURE_V2, PLAN_SIGNATURE, global_simps] at hb
  exact hb

@[step] theorem profiler_data_size_spec (max_samples : U32) :
    profiler_data_size max_samples ⦃ r =>
      (∀ sz, r = .Some sz →
        1 ≤ max_samples.val ∧ max_samples.val ≤ 4294967294 ∧ sz.val = 32 + max_samples.val * 104) ∧
      (r = .None ↔ max_samples.val = 0 ∨ max_samples.val > 4294967294 ∨ 32 + max_samples.val * 104 > Usize.max) ⦄ := by
  have hmax : CoreModels.core.num.Usize.MAX.val = Usize.max := by scalar_tac
  unfold profiler_data_size PM_HEADER_SIZE PM_SAMPLE_SIZE PM_COUNT_LIMIT
  have hc := cast_usize_u32 max_samples
  step*
  refine ⟨fun sz h => ?_, ⟨fun h => (by cases h), fun h => (by exfalso; scalar_tac)⟩⟩
  cases h
  exact ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩

@[step] theorem profiler_sample_offset_spec (index : Usize) :
    profiler_sample_offset index ⦃ r =>
      (∀ off, r = .Some off → index.val < 4294967294 ∧ off.val = 32 + index.val * 104) ∧
      (r = .None ↔ index.val ≥ 4294967294 ∨ 32 + index.val * 104 > Usize.max) ⦄ := by
  unfold profiler_sample_offset
  apply spec_mono (profiler_sample_offset_in_spec _ _)
  intro r hr
  simp [PM_HEADER_SIZE, global_simps] at hr
  cases r <;> simp_all ; omega

theorem image_index_roundtrip (h c i : Nat) (inRange : i < c) :
    let pos := h + i * 104
    (pos - h) / 104 = i ∧ pos + 104 ≤ h + c * 104 ∧
    ∀ j : Nat, h + j * 104 = pos ↔ j = i := by
  dsimp
  refine ⟨by omega, by omega, fun j => by omega⟩

theorem host_pool_bounds (i : Usize) (h : i < PM_MAX_HOSTS) :
    i.val < 256 ∧ i.val + PM_MAX_GPUS.val < 272 := by
  unfold PM_MAX_HOSTS at h
  unfold PM_MAX_GPUS
  scalar_tac

/-- A slot is accessed under the busy exchange in reserve_host or
    claim_object. The serial supplied by the caller must be fresh. -/
abbrev HostPool := Fin 256 → Option Nat

def uniqueHosts (slots : HostPool) :=
  ∀ i j h, slots i = some h → slots j = some h → i = j

def hostClaim (slots : HostPool) (i : Fin 256) (h : Nat) : Option HostPool :=
  if slots i = none then some (Function.update slots i (some h)) else none

def hostRelease (slots : HostPool) (i : Fin 256) : HostPool :=
  Function.update slots i none

theorem host_claim_release (slots : HostPool) (i : Fin 256) (h : Nat)
    (unique : uniqueHosts slots) (free : slots i = none) (fresh : ∀ j, slots j ≠ some h) :
    ∃ next, hostClaim slots i h = some next ∧ uniqueHosts next ∧ next i = some h ∧
      (∀ other, hostClaim next i other = none) ∧
      (∀ j, j ≠ i → next j = slots j) ∧ hostRelease next i = slots := by
  refine ⟨Function.update slots i (some h), by simp [hostClaim, free], ?_,
    by simp, by simp [hostClaim], fun j ne => Function.update_of_ne ne _ _, ?_⟩
  · intro j k obj left right
    unfold uniqueHosts at unique
    by_cases a : j = i <;> by_cases b : k = i <;>
      simp [a,b,Function.update_of_ne] at left right <;> grind
  · funext j
    by_cases a : j = i <;> simp [hostRelease,a,free]

theorem host_disjoint (slots : HostPool) (i j : Fin 256) (ne : i ≠ j)
    (a b : Option Nat) :
    i.val < PM_MAX_HOSTS.val ∧ j.val < PM_MAX_HOSTS.val ∧
    Function.update (Function.update slots i a) j b =
      Function.update (Function.update slots j b) i a ∧
    hostRelease slots i j = slots j := by
  unfold PM_MAX_HOSTS
  refine ⟨i.isLt, j.isLt, ?_, Function.update_of_ne ne.symm _ _⟩
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all

@[step] theorem profiler_pm_status_spec (rc : I32) :
    profiler_pm_status rc ⦃ r =>
      r =
        if rc = (-13)#i32 ∨ rc = (-1)#i32 ∨ rc = 27#i32 ∨ rc = 107#i32 then 35#i32
        else if rc = 0#i32 then 0#i32
        else if rc = (-16)#i32 ∨ rc = (-11)#i32 then 13#i32
        else 27#i32 ⦄ := by
  unfold profiler_pm_status
  step*

@[step] private theorem pm_interval_valid_local (ns : U64) :
    pma.pm_interval_valid ns ⦃ b => b = true ↔ 50000 ≤ ns.val ∧ ns.val ≤ 100000000 ⦄ := by
  unfold pma.pm_interval_valid
  step*

theorem profiler_continuous_iff (mode : U32) :
    profiler_continuous mode ⦃ b => b = true ↔ mode.val = 0 ∨ mode.val = 1 ⦄ := by
  unfold profiler_continuous
  step*

theorem profiler_backend_status_spec (owned dma : Bool) :
    profiler_backend_status owned dma = ok (if owned && !dma then 27#i32 else 0#i32) := by
  cases owned <;> cases dma <;> rfl

theorem profiler_stop_snapshot_spec (owned dma : Bool) (published : U64) :
    profiler_stop_snapshot owned dma published ⦃ b =>
      b = true ↔ owned = false ∧ dma = false ∧ published = 0#u64 ⦄ := by
  cases owned <;> cases dma <;> simp [profiler_stop_snapshot, global_simps]

theorem profiler_invalid_trigger (running stopped : Bool) (ns : U64) (bytes : Usize)
    (sig mask mode available : U32) (invalid : mode.val > 1) :
    profiler_configure_check running stopped ns bytes sig mask mode available =
      ok (1#i32, 0#u64) := by
  have h : ¬mode ≤ 1#u32 := by scalar_tac
  simp [profiler_configure_check, profiler_continuous, h]

@[step] theorem profiler_configure_check_spec
    (running stopped : Bool) (sampling_interval : U64) (hw_buf_bytes : Usize)
    (plan_sig plan_mask trigger_mode available : U32) :
    profiler_configure_check running stopped sampling_interval hw_buf_bytes
      plan_sig plan_mask trigger_mode available ⦃ r =>
      (r.1 = 0#i32 ∨ r.1 = 1#i32 ∨ r.1 = 27#i32) ∧
      (r.1 ≠ 0#i32 → r.2 = 0#u64) ∧
      (r.1 = 0#i32 ↔
        running = false ∧ stopped = false ∧ sampling_interval.val > 0 ∧ hw_buf_bytes.val > 0 ∧
        plan_sig = PLAN_SIGNATURE ∧ 0 < plan_mask.val ∧ plan_mask.val ≤ 1048575 ∧
        trigger_mode.val ≤ 1 ∧ (plan_mask &&& (~~~available)) = 0#u32 ∧
        50000 ≤ sampling_interval.val ∧ sampling_interval.val ≤ 100000000 ∧
        hw_buf_bytes.val / 104 > 0) ∧
      (r.1 = 0#i32 →
        1 ≤ r.2.val ∧ r.2.val ≤ 65536 ∧
        r.2.val = min (hw_buf_bytes.val / 104) 65536) ⦄ := by
  unfold profiler_configure_check profiler_continuous PM_SAMPLE_SIZE PM_RING_MAX_SAMPLES
  step*
  have hmask : plan_mask &&& ~~~available = 0#u32 := by
    have hi0 : i1 = 0#u32 := by scalar_tac
    apply UScalar.eq_of_val_eq; rw [← i_post, ← i1_post, hi0]
  have hplan := b2_post.mp ‹b2 = true›
  have hns := b1_post.mp ‹b1 = true›
  have hmode := of_decide_eq_true ‹decide (trigger_mode ≤ 1#u32) = true›
  split <;> step*
  all_goals
    rw [i2_post, UScalar.cast_val_eq]
    simp [UScalarTy.numBits, hmask, hplan.1]
    scalar_tac

theorem profiler_dma_limit_spec (capacity published consumed : U64) (primed : Bool) :
    profiler_dma_limit capacity published consumed primed ⦃ limit =>
      let unread := published.val - consumed.val
      let free := capacity.val - unread
      limit.val = if published.val < consumed.val ∨ free = 0 then 0
                  else min 256 (free + (!primed).toNat) ⦄ := by
  unfold profiler_dma_limit DMA_DRAIN_BATCH
  have hsize : 256 < 2 ^ System.Platform.numBits := by
    cases System.Platform.numBits_eq with
    | inl h => rw [h]; decide
    | inr h => rw [h]; decide
  have hmax : 256 < Usize.max := by scalar_tac
  cases primed <;> step* <;> simp_all [global_simps]
  all_goals try rw [Nat.mod_eq_of_lt (by omega)]
  all_goals try split_ifs
  all_goals omega

-- Re-priming on overflow can only reduce the number of intervals published.
theorem profiler_dma_preserves_unread (capacity published consumed : U64) (primed : Bool)
    (fits : published.val - consumed.val ≤ capacity.val) :
    profiler_dma_limit capacity published consumed primed ⦃ limit =>
      limit.val ≤ 256 ∧ ∀ count : Nat,
        published.val + (min count limit.val - (!primed).toNat) ≤ consumed.val + capacity.val ⦄ := by
  apply spec_mono (profiler_dma_limit_spec capacity published consumed primed)
  intro limit h
  simp only [h]
  split <;> constructor <;> omega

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


private lemma ok_spec {α : Type} {v : α} {P : α → Prop} (h : P v) : ok v ⦃ r => P r ⦄ := by
  simpa using h

private def parseEnvModel (bs : List U8) (pre_limit clamp_max acc : U32) (i : Nat) :
    CoreModels.core.option.Option U32 :=
  if h : i < bs.length then
    let b := bs[i]
    if b < 48#u8 then .None
    else if b > 57#u8 then .None
    else
      let digit : U32 := UScalar.cast .U32 (b.wrapping_sub 48#u8)
      if clamp_max = 0#u32 then
        if acc > pre_limit then .None
        else
          let next := (CoreModels.usaturating_mul acc 10#u32).saturating_add digit
          parseEnvModel bs pre_limit clamp_max next (i + 1)
      else
        let next := (CoreModels.usaturating_mul acc 10#u32).saturating_add digit
        let acc1 := if next > clamp_max then clamp_max else next
        parseEnvModel bs pre_limit clamp_max acc1 (i + 1)
  else .Some acc
termination_by bs.length - i

private lemma parseEnvModel_clamp_le (bs : List U8) (pre_limit clamp_max acc : U32) (i : Nat)
    (hc : clamp_max ≠ 0#u32) (hacc : acc.val ≤ clamp_max.val)
    {v : U32} (hv : parseEnvModel bs pre_limit clamp_max acc i = .Some v) :
    v.val ≤ clamp_max.val := by
  unfold parseEnvModel at hv
  by_cases hlt : i < bs.length
  · simp only [hlt, ↓reduceDIte] at hv
    by_cases hlo : bs[i] < 48#u8
    · simp [hlo] at hv
    · simp only [hlo, ↓reduceIte] at hv
      by_cases hhi : bs[i] > 57#u8
      · simp [hhi] at hv
      · simp only [hhi, ↓reduceIte, hc] at hv
        apply parseEnvModel_clamp_le bs pre_limit clamp_max _ (i + 1) hc _ hv
        split_ifs with hgt
        · exact le_refl _
        · scalar_tac
  · simp only [hlt, ↓reduceDIte] at hv
    cases hv
    exact hacc
termination_by bs.length - i

private lemma parseEnvModel_digits (bs : List U8) (pre_limit clamp_max acc : U32) (i : Nat)
    {v : U32} (hv : parseEnvModel bs pre_limit clamp_max acc i = .Some v) :
    ∀ j (hj : j < bs.length), i ≤ j → 48 ≤ (bs[j]'hj).val ∧ (bs[j]'hj).val ≤ 57 := by
  unfold parseEnvModel at hv
  by_cases hlt : i < bs.length
  · simp only [hlt, ↓reduceDIte] at hv
    by_cases hlo : bs[i] < 48#u8
    · simp [hlo] at hv
    · simp only [hlo, ↓reduceIte] at hv
      by_cases hhi : bs[i] > 57#u8
      · simp [hhi] at hv
      · simp only [hhi, ↓reduceIte] at hv
        intro j hj hij
        by_cases hji : j = i
        · subst hji; scalar_tac
        · by_cases hc : clamp_max = 0#u32
          · subst hc
            simp only [↓reduceIte] at hv
            by_cases hpre : acc > pre_limit
            · simp [hpre] at hv
            · simp only [hpre, ↓reduceIte] at hv
              exact parseEnvModel_digits bs pre_limit 0#u32 _ (i + 1) hv j hj (by omega)
          · simp only [hc, ↓reduceIte] at hv
            exact parseEnvModel_digits bs pre_limit clamp_max _ (i + 1) hv j hj (by omega)
  · intro j hj hij; omega
termination_by bs.length - i

private lemma u8_sub_eq_wrapping (b i2 : U8) (hge : 48 ≤ b.val) (hval : i2.val = b.val - 48) :
    i2 = b.wrapping_sub 48#u8 := by
  apply UScalar.eq_of_val_eq
  rw [hval]
  simp only [U8.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits]
  have hb := b.hBounds
  simp only [UScalarTy.numBits] at hb
  have h48 : (48#u8).val = 48 := rfl
  rw [h48]
  omega

@[step] theorem parse_env_u32_loop_spec
    (bytes : Slice U8) (pre_limit clamp_max result : U32) (i : Usize)
    (hi : i.val ≤ bytes.val.length) :
    parse_env_u32_loop bytes pre_limit clamp_max result i ⦃ r =>
      r = parseEnvModel bytes.val pre_limit clamp_max result i.val ⦄ := by
  unfold parse_env_u32_loop
  apply loop.spec_decr_nat
    (fun s => bytes.val.length - s.2.val)
    (fun s => s.2.val ≤ bytes.val.length ∧
      parseEnvModel bytes.val pre_limit clamp_max s.1 s.2.val =
        parseEnvModel bytes.val pre_limit clamp_max result i.val)
  · rintro ⟨acc, idx⟩ ⟨hidx, heq⟩
    dsimp only at hidx heq
    unfold parse_env_u32_loop.body
      CoreModels.core.slice.Slice.len CoreModels.rust_primitives.slice.slice_length
      CoreModels.core.num.U32.saturating_mul CoreModels.rust_primitives.arithmetic.saturating_mul_u32
      CoreModels.core.num.U32.saturating_add CoreModels.rust_primitives.arithmetic.saturating_add_u32
    step*
    · rw [← heq]; conv_rhs => unfold parseEnvModel
      have hlt : idx.val < bytes.val.length := by scalar_tac
      simp [hlt, ← b_post1, ‹b < 48#u8›]
    · rw [← heq]; conv_rhs => unfold parseEnvModel
      have hlt : idx.val < bytes.val.length := by scalar_tac
      have h1 : ¬(b < 48#u8) := by assumption
      simp [hlt, ← b_post1, h1, ‹b > 57#u8›]
    · have hcz : clamp_max = 0#u32 := by assumption
      rw [hcz] at heq; rw [← heq]; conv_rhs => unfold parseEnvModel
      have hlt : idx.val < bytes.val.length := by scalar_tac
      have h1 : ¬(b < 48#u8) := by assumption
      have h2 : ¬(b > 57#u8) := by assumption
      simp [hlt, ← b_post1, h1, h2, ‹acc > pre_limit›]
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hcz : clamp_max = 0#u32 := by assumption
      rw [hcz] at heq; rw [← heq]; conv_rhs => unfold parseEnvModel
      have hlt : idx.val < bytes.val.length := by scalar_tac
      have h1 : ¬(b < 48#u8) := by assumption
      have h2 : ¬(b > 57#u8) := by assumption
      have h3 : ¬(acc > pre_limit) := by assumption
      have hdig : digit = UScalar.cast .U32 (b.wrapping_sub 48#u8) := by
        rw [digit_post, u8_sub_eq_wrapping b i2 i2_post1 i2_post]
      have hi4 : i4.val = idx.val + 1 := by scalar_tac
      simp only [hlt, ↓reduceDIte, ← b_post1, h1, h2, ↓reduceIte, h3, hi4, hdig]
    · by_cases hgt : (CoreModels.usaturating_mul acc 10#u32).saturating_add digit > clamp_max
      · simp only [hgt, ↓reduceIte]
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [← heq]; conv_rhs => unfold parseEnvModel
        have hlt : idx.val < bytes.val.length := by scalar_tac
        have h1 : ¬(b < 48#u8) := by assumption
        have h2 : ¬(b > 57#u8) := by assumption
        have h3 : ¬(clamp_max = 0#u32) := by assumption
        have hdig : digit = UScalar.cast .U32 (b.wrapping_sub 48#u8) := by
          rw [digit_post, u8_sub_eq_wrapping b i2 i2_post1 i2_post]
        have hi4 : i4.val = idx.val + 1 := by scalar_tac
        simp only [hlt, ↓reduceDIte, ← b_post1, h1, h2, h3, ↓reduceIte, hi4, ← hdig, hgt]
      · simp only [hgt, ↓reduceIte]
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [← heq]; conv_rhs => unfold parseEnvModel
        have hlt : idx.val < bytes.val.length := by scalar_tac
        have h1 : ¬(b < 48#u8) := by assumption
        have h2 : ¬(b > 57#u8) := by assumption
        have h3 : ¬(clamp_max = 0#u32) := by assumption
        have hdig : digit = UScalar.cast .U32 (b.wrapping_sub 48#u8) := by
          rw [digit_post, u8_sub_eq_wrapping b i2 i2_post1 i2_post]
        have hi4 : i4.val = idx.val + 1 := by scalar_tac
        simp only [hlt, ↓reduceDIte, ← b_post1, h1, h2, h3, ↓reduceIte, hi4, ← hdig, hgt]
    · rw [← heq]; conv_rhs => unfold parseEnvModel
      have hnlt : ¬(idx.val < bytes.val.length) := by scalar_tac
      simp [hnlt]
  · exact ⟨hi, rfl⟩

@[step] theorem parse_env_u32_spec
    (bytes : Slice U8) (pre_limit clamp_max : U32) :
    parse_env_u32 bytes pre_limit clamp_max ⦃ r =>
      r = parseEnvModel bytes.val pre_limit clamp_max 0#u32 0 ∧
      (∀ v, r = .Some v →
        (clamp_max ≠ 0#u32 → v.val ≤ clamp_max.val) ∧
        (∀ j (hj : j < bytes.val.length), 48 ≤ (bytes.val[j]'hj).val ∧ (bytes.val[j]'hj).val ≤ 57)) ⦄ := by
  unfold parse_env_u32
  step with parse_env_u32_loop_spec
  refine ⟨by assumption, fun v hv => ⟨?_, ?_⟩⟩
  · intro hc
    exact parseEnvModel_clamp_le bytes.val pre_limit clamp_max 0#u32 0 hc (Nat.zero_le _)
      (by subst_vars; exact hv)
  · intro j hj
    exact parseEnvModel_digits bytes.val pre_limit clamp_max 0#u32 0
      (by subst_vars; exact hv) j hj (Nat.zero_le _)

@[step] theorem handle_hash_spec (key : U64) :
    handle_hash key ⦃ r =>
      let k1 : U64 := ⟨key.bv ^^^ (key.bv >>> 33)⟩
      let k2 : U64 := k1.wrapping_mul 18397679294719823053#u64
      r = UScalar.cast .U32 (⟨k2.bv ^^^ (k2.bv >>> 33)⟩ : U64) ⦄ := by
  unfold handle_hash CoreModels.core.num.U64.wrapping_mul
    CoreModels.rust_primitives.arithmetic.wrapping_mul_u64
  step*
  have hk1 : k1 = ⟨key.bv ^^^ (key.bv >>> 33)⟩ := by
    cases k1
    exact congrArg UScalar.mk (by simpa [i_post1] using k1_post1)
  have hi2 : i2 = ⟨(k1.wrapping_mul 18397679294719823053#u64).bv ^^^
      ((k1.wrapping_mul 18397679294719823053#u64).bv >>> 33)⟩ := by
    cases i2
    exact congrArg UScalar.mk (by simpa [i1_post1] using i2_post1)
  rw [hi2, hk1]

@[step] theorem callback_query_valid_spec (domain id : U32) :
    callback_query_valid domain id ⦃ b => b = true ↔
      0 < domain.val ∧ domain.val ≤ 5 ∧ 0 < id.val ∧
      ((domain.val ≤ 2 ∧ id.val < 1024) ∨ (2 < domain.val ∧ id.val < 64)) ⦄ := by
  unfold callback_query_valid
  by_cases h : domain ≤ 2#u32 <;> simp only [h, ↓reduceIte] <;> step* <;> scalar_tac

private theorem attr_literal (x : BitVec 32) : (UScalar.mk (ty := .U32) x).val = x.toNat := rfl

private theorem attr_eq (a b : U32) : a = b ↔ a.val = b.val :=
  ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩

@[step] theorem activity_attr_size_spec (attr : U32) :
    activity_attr_size attr ⦃ r =>
      r = if attr.val = 0 ∨ attr.val = 2 then .Some 8#usize
          else if attr.val = 5 ∨ attr.val = 9 ∨ (15 ≤ attr.val ∧ attr.val ≤ 18)
            then .Some 1#usize
          else if attr.val = 21 then .Some 4#usize else .None ⦄ := by
  unfold activity_attr_size
  split <;> try (apply ok_spec; decide)
  simp [attr_eq, attr_literal] at *
  split_ifs <;> apply ok_spec <;> first | rfl | exfalso; scalar_tac

@[step] theorem activity_attr_valid_spec (attr : U32) (v lim : Usize) :
    activity_attr_valid attr v lim ⦃ b => b = true ↔
      (attr.val = 0 ∧ 8 ≤ v.val ∧
        v ≤ IScalar.hcast .Usize core.num.Isize.MAX) ∨
      (attr.val = 2 ∧ v.val ≠ 0 ∧ v.val ≤ lim.val) ∨
      ((attr.val = 5 ∨ attr.val = 9 ∨ (15 ≤ attr.val ∧ attr.val ≤ 18) ∨
        attr.val = 21) ∧ v.val ≤ 1) ⦄ := by
  unfold activity_attr_valid
  split <;> step* <;> simp_all [attr_eq, attr_literal, global_simps]

@[step] theorem activity_thread_id_spec (kind pthread system : U32) :
    activity_thread_id kind pthread system ⦃ t =>
      t = if kind = 0#u32 then pthread else system ⦄ := by
  unfold activity_thread_id
  split <;> simp

@[step] theorem flush_due_spec (p g current : U32) (now deadline : U64) :
    flush_due p g current now deadline ⦃ b => b = true ↔
      p ≠ 0#u32 ∧ g = current ∧ deadline.val ≤ now.val ⦄ := by
  unfold flush_due
  step*

@[step] theorem compute_capability_supported_spec (major minor : I32) :
    compute_capability_supported major minor ⦃ b => b = true ↔ 6 ≤ major.val ⦄ := by
  unfold compute_capability_supported
  step*

@[step] theorem thread_id_type_valid_spec (kind : U32) :
    thread_id_type_valid kind ⦃ b => b = true ↔ kind.val < 2 ⦄ := by
  unfold thread_id_type_valid
  step*

@[step] theorem profiler_type_valid_spec (kind : U32) :
    profiler_type_valid kind ⦃ b => b = true ↔ kind.val < 2 ⦄ := by
  unfold profiler_type_valid
  step*

@[step] theorem activity_flag_valid_spec (enable : U8) :
    activity_flag_valid enable ⦃ b => b = true ↔ enable.val ≤ 1 ⦄ := by
  unfold activity_flag_valid
  step*

@[step] theorem cupti_result_index_spec (rc : I32) :
    cupti_result_index rc ⦃ r =>
      (∀ idx, r = .Some idx → idx.val < 18) ∧
      (r = .Some 0#usize ↔ rc = 0#i32) ∧
      (r = .Some 1#usize ↔ rc = 1#i32) ∧
      (r = .Some 2#usize ↔ rc = 3#i32) ∧
      (r = .Some 3#usize ↔ rc = 12#i32) ∧
      (r = .Some 4#usize ↔ rc = 18#i32) ∧
      (r = .Some 5#usize ↔ rc = 19#i32) ∧
      (r = .Some 6#usize ↔ rc = 21#i32) ∧
      (r = .Some 7#usize ↔ rc = 27#i32) ∧
      (r = .Some 8#usize ↔ rc = 35#i32) ∧
      (r = .Some 9#usize ↔ rc = 39#i32) ∧
      (r = .Some 10#usize ↔ rc = 2#i32) ∧
      (r = .Some 11#usize ↔ rc = 7#i32) ∧
      (r = .Some 12#usize ↔ rc = 10#i32) ∧
      (r = .Some 13#usize ↔ rc = 13#i32) ∧
      (r = .Some 14#usize ↔ rc = 15#i32) ∧
      (r = .Some 15#usize ↔ rc = 17#i32) ∧
      (r = .Some 16#usize ↔ rc = 46#i32) ∧
      (r = .Some 17#usize ↔ rc = 8#i32) ⦄ := by
  unfold cupti_result_index
  split <;> apply ok_spec
  all_goals first
    | (refine ⟨(fun idx h => by cases h; decide), ?_⟩; decide)
    | (rename_i _ h0 h1 h3 h12 h18 h19 h21 h27 h35 h39 h2 h7 h10 h13 h15 h17 h46 h8
       refine ⟨(fun idx h => by cases h),
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h0⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h1⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h3⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h12⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h18⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h19⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h21⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h27⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h35⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h39⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h2⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h7⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h10⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h13⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h15⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h17⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h46⟩,
         ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ by decide) h8⟩⟩)

@[step] theorem stream_lifecycle_kind_spec (domain id : U32) :
    stream_lifecycle_kind domain id ⦃ r =>
      r.val ≤ 2 ∧
      (r = 1#u8 ↔ (domain = 1#u32 ∧ (id = 124#u32 ∨ id = 367#u32)) ∨
                   (domain = 2#u32 ∧ (id = 129#u32 ∨ id = 198#u32 ∨ id = 202#u32))) ∧
      (r = 2#u8 ↔ (domain = 1#u32 ∧ (id = 127#u32 ∨ id = 326#u32)) ∨
                   (domain = 2#u32 ∧ (id = 130#u32 ∨ id = 201#u32))) ⦄ := by
  unfold stream_lifecycle_kind
  by_cases hd1 : domain = 1#u32
  · subst hd1; simp only [↓reduceIte]
    split <;> apply ok_spec
    all_goals first
      | decide
      | (rename_i _ h124 h367 h127 h326
         refine ⟨by decide,
           ⟨fun h => absurd h (by decide), fun h => by
             rcases h with ⟨_, rfl | rfl⟩ | ⟨h, _⟩
             · exact absurd (by decide) h124
             · exact absurd (by decide) h367
             · exact absurd h (by decide)⟩,
           ⟨fun h => absurd h (by decide), fun h => by
             rcases h with ⟨_, rfl | rfl⟩ | ⟨h, _⟩
             · exact absurd (by decide) h127
             · exact absurd (by decide) h326
             · exact absurd h (by decide)⟩⟩)
  · simp only [hd1, ↓reduceIte]
    by_cases hd2 : domain = 2#u32
    · subst hd2; simp only [↓reduceIte]; clear hd1
      split <;> apply ok_spec
      all_goals first
        | decide
        | (rename_i _ h129 h198 h202 h130 h201
           refine ⟨by decide,
             ⟨fun h => absurd h (by decide), fun h => by
               rcases h with ⟨h, _⟩ | ⟨_, rfl | rfl | rfl⟩
               · exact absurd h (by decide)
               · exact absurd (by decide) h129
               · exact absurd (by decide) h198
               · exact absurd (by decide) h202⟩,
             ⟨fun h => absurd h (by decide), fun h => by
               rcases h with ⟨h, _⟩ | ⟨_, rfl | rfl⟩
               · exact absurd h (by decide)
               · exact absurd (by decide) h130
               · exact absurd (by decide) h201⟩⟩)
    · simp only [hd2, ↓reduceIte]
      apply ok_spec
      refine ⟨by decide,
        ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.elim⟩,
        ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.elim⟩⟩

@[step] theorem async_alloc_flags_spec (domain id : U32) :
    async_alloc_flags domain id ⦃ r =>
      r.val ≤ 15 ∧
      (r = 0#u8 ∨ r = 1#u8 ∨ r = 3#u8 ∨ r = 7#u8 ∨ r = 9#u8 ∨ r = 11#u8 ∨ r = 15#u8) ∧
      (r ≠ 0#u8 → r.val % 2 = 1) ∧
      (domain ≠ 1#u32 ∧ domain ≠ 2#u32 → r = 0#u8) ∧
      (r = 3#u8 ↔ (domain = 1#u32 ∧ id = 598#u32) ∨ (domain = 2#u32 ∧ id = 373#u32)) ∧
      (r = 11#u8 ↔ (domain = 1#u32 ∧ id = 599#u32) ∨ (domain = 2#u32 ∧ id = 374#u32)) ∧
      (r = 1#u8 ↔ (domain = 1#u32 ∧ id = 600#u32) ∨ (domain = 2#u32 ∧ id = 375#u32)) ∧
      (r = 9#u8 ↔ (domain = 1#u32 ∧ id = 601#u32) ∨ (domain = 2#u32 ∧ id = 376#u32)) ∧
      (r = 7#u8 ↔ (domain = 1#u32 ∧ id = 611#u32) ∨ (domain = 2#u32 ∧ id = 391#u32)) ∧
      (r = 15#u8 ↔ (domain = 1#u32 ∧ id = 612#u32) ∨ (domain = 2#u32 ∧ id = 392#u32)) ⦄ := by
  unfold async_alloc_flags
  by_cases hd1 : domain = 1#u32
  · subst hd1; simp only [↓reduceIte]
    split <;> apply ok_spec
    all_goals first
      | decide
      | (rename_i _ h598 h599 h600 h601 h611 h612
         refine ⟨by decide, by decide, fun h => absurd rfl h, fun _ => rfl,
           ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨_, rfl⟩ | ⟨h, _⟩; exact absurd (by decide) h598; exact absurd h (by decide)⟩,
           ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨_, rfl⟩ | ⟨h, _⟩; exact absurd (by decide) h599; exact absurd h (by decide)⟩,
           ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨_, rfl⟩ | ⟨h, _⟩; exact absurd (by decide) h600; exact absurd h (by decide)⟩,
           ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨_, rfl⟩ | ⟨h, _⟩; exact absurd (by decide) h601; exact absurd h (by decide)⟩,
           ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨_, rfl⟩ | ⟨h, _⟩; exact absurd (by decide) h611; exact absurd h (by decide)⟩,
           ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨_, rfl⟩ | ⟨h, _⟩; exact absurd (by decide) h612; exact absurd h (by decide)⟩⟩)
  · simp only [hd1, ↓reduceIte]
    by_cases hd2 : domain = 2#u32
    · subst hd2; simp only [↓reduceIte]; clear hd1
      split <;> apply ok_spec
      all_goals first
        | decide
        | (rename_i _ h373 h374 h375 h376 h391 h392
           refine ⟨by decide, by decide, fun h => absurd rfl h, fun _ => rfl,
             ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨h, _⟩ | ⟨_, rfl⟩; exact absurd h (by decide); exact absurd (by decide) h373⟩,
             ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨h, _⟩ | ⟨_, rfl⟩; exact absurd h (by decide); exact absurd (by decide) h374⟩,
             ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨h, _⟩ | ⟨_, rfl⟩; exact absurd h (by decide); exact absurd (by decide) h375⟩,
             ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨h, _⟩ | ⟨_, rfl⟩; exact absurd h (by decide); exact absurd (by decide) h376⟩,
             ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨h, _⟩ | ⟨_, rfl⟩; exact absurd h (by decide); exact absurd (by decide) h391⟩,
             ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨h, _⟩ | ⟨_, rfl⟩; exact absurd h (by decide); exact absurd (by decide) h392⟩⟩)
    · simp only [hd2, ↓reduceIte]
      apply ok_spec
      refine ⟨by decide, by decide, fun h => absurd rfl h, fun _ => rfl, ?_⟩
      repeat' (first | constructor | (intro h; exact absurd h (by decide)) | (intro h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.elim))

@[step] theorem sync_transfer_id_spec (domain id : U32) :
    sync_transfer_id domain id ⦃ b =>
      b = true ↔
        (domain = 1#u32 ∧
          ((249 ≤ id.val ∧ id.val ≤ 251) ∨
           id.val = 276 ∨ id.val = 278 ∨ id.val = 280 ∨
           (397 ≤ id.val ∧ id.val ≤ 399) ∨
           (411 ≤ id.val ∧ id.val ≤ 413))) ∨
        (domain = 2#u32 ∧ (id.val = 31 ∨ id.val = 49 ∨ id.val = 215 ∨ id.val = 233)) ⦄ := by
  unfold sync_transfer_id
  step*

@[step] theorem launch_dims_kind_spec (domain id : U32) :
    launch_dims_kind domain id ⦃ r =>
      r.val ≤ 4 ∧
      (r = 1#u8 ↔ domain = 6#u32 ∧ (id = 652#u32 ∨ id = 653#u32)) ∧
      (r = 2#u8 ↔ domain = 7#u32 ∧ (id = 430#u32 ∨ id = 431#u32)) ∧
      (r = 3#u8 ↔ domain = 6#u32 ∧ (id = 307#u32 ∨ id = 442#u32 ∨ id = 477#u32 ∨ id = 478#u32)) ∧
      (r = 4#u8 ↔ domain = 7#u32 ∧ (id = 211#u32 ∨ id = 214#u32 ∨ id = 269#u32 ∨ id = 270#u32 ∨ id = 505#u32 ∨ id = 506#u32)) ⦄ := by
  unfold launch_dims_kind
  by_cases hd6 : domain = 6#u32
  · subst hd6; simp only [↓reduceIte]
    split <;> apply ok_spec
    all_goals first
      | decide
      | (rename_i _ h652 h653 h307 h442 h477 h478
         refine ⟨by decide,
           ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨_, rfl | rfl⟩; exact absurd (by decide) h652; exact absurd (by decide) h653⟩,
           ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by decide)⟩,
           ⟨fun h => absurd h (by decide), fun h => by
             rcases h with ⟨_, rfl | rfl | rfl | rfl⟩
             · exact absurd (by decide) h307
             · exact absurd (by decide) h442
             · exact absurd (by decide) h477
             · exact absurd (by decide) h478⟩,
           ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by decide)⟩⟩)
  · simp only [hd6, ↓reduceIte]
    by_cases hd7 : domain = 7#u32
    · subst hd7; simp only [↓reduceIte]; clear hd6
      split <;> apply ok_spec
      all_goals first
        | decide
        | (rename_i _ h430 h431 h211 h214 h269 h270 h505 h506
           refine ⟨by decide,
             ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by decide)⟩,
             ⟨fun h => absurd h (by decide), fun h => by rcases h with ⟨_, rfl | rfl⟩; exact absurd (by decide) h430; exact absurd (by decide) h431⟩,
             ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by decide)⟩,
             ⟨fun h => absurd h (by decide), fun h => by
               rcases h with ⟨_, rfl | rfl | rfl | rfl | rfl | rfl⟩
               · exact absurd (by decide) h211
               · exact absurd (by decide) h214
               · exact absurd (by decide) h269
               · exact absurd (by decide) h270
               · exact absurd (by decide) h505
               · exact absurd (by decide) h506⟩⟩)
    · simp only [hd7, ↓reduceIte]
      apply ok_spec
      refine ⟨by decide, ?_⟩
      repeat' (first | constructor | (intro h; exact absurd h (by decide)) | (intro h; exact h.1.elim))

@[step] theorem driver_meta_action_spec (id : U32) :
    driver_meta_action id ⦃ r =>
      r.val ≤ 6 ∧
      (r = 1#u8 ↔ id = 11#u32 ∨ id = 322#u32) ∧
      (r = 2#u8 ↔ id = 22#u32 ∨ id = 680#u32) ∧
      (r = 3#u8 ↔ id = 122#u32 ∨ id = 127#u32 ∨ id = 325#u32 ∨ id = 326#u32 ∨ id = 516#u32 ∨ id = 517#u32) ∧
      (r = 4#u8 ↔ id = 389#u32 ∨ id = 545#u32) ∧
      (r = 5#u8 ↔ id = 386#u32) ∧
      (r = 6#u8 ↔ id = 10#u32 ∨ id = 14#u32 ∨ id = 15#u32 ∨ id = 235#u32 ∨ id = 303#u32 ∨
                  id = 323#u32 ∨ id = 324#u32 ∨ id = 645#u32 ∨ id = 757#u32) ⦄ := by
  unfold driver_meta_action
  split <;> apply ok_spec
  all_goals first
    | decide
    | (rename_i _ h11 h322 h22 h680 h122 h127 h325 h326 h516 h517 h389 h545 h386 h10 h14 h15 h235 h303 h323 h324 h645 h757
       refine ⟨by decide,
         ⟨fun h => absurd h (by decide), fun h => by rcases h with rfl | rfl; exact absurd (by decide) h11; exact absurd (by decide) h322⟩,
         ⟨fun h => absurd h (by decide), fun h => by rcases h with rfl | rfl; exact absurd (by decide) h22; exact absurd (by decide) h680⟩,
         ⟨fun h => absurd h (by decide), fun h => by
           rcases h with rfl | rfl | rfl | rfl | rfl | rfl
           · exact absurd (by decide) h122
           · exact absurd (by decide) h127
           · exact absurd (by decide) h325
           · exact absurd (by decide) h326
           · exact absurd (by decide) h516
           · exact absurd (by decide) h517⟩,
         ⟨fun h => absurd h (by decide), fun h => by rcases h with rfl | rfl; exact absurd (by decide) h389; exact absurd (by decide) h545⟩,
         ⟨fun h => absurd h (by decide), fun h => by subst h; exact absurd (by decide) h386⟩,
         ⟨fun h => absurd h (by decide), fun h => by
           rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
           · exact absurd (by decide) h10
           · exact absurd (by decide) h14
           · exact absurd (by decide) h15
           · exact absurd (by decide) h235
           · exact absurd (by decide) h303
           · exact absurd (by decide) h323
           · exact absurd (by decide) h324
           · exact absurd (by decide) h645
           · exact absurd (by decide) h757⟩⟩)

private def ptrMemTail (rc_t : I32) (mtype : U32) : RustM U32 :=
  if rc_t = 1#i32 then ok 1#u32
  else if rc_t != 0#i32 then ok 0#u32
  else match mtype with
    | 1#uscalar => ok 2#u32
    | 2#uscalar => ok 3#u32
    | 3#uscalar => ok 4#u32
    | 4#uscalar => ok 5#u32
    | _ => ok 0#u32

private lemma ptr_mem_kind_tail (rc_m : I32) (is_managed : U32) (rc_t : I32) (mtype : U32)
    (hm : ¬(rc_m = 0#i32 ∧ is_managed ≠ 0#u32)) :
    ptrMemTail rc_t mtype ⦃ r =>
      r.val ≤ 5 ∧
      (rc_m = 0#i32 ∧ is_managed ≠ 0#u32 → r = 5#u32) ∧
      (¬(rc_m = 0#i32 ∧ is_managed ≠ 0#u32) →
        (rc_t = 1#i32 → r = 1#u32) ∧
        (rc_t ≠ 0#i32 ∧ rc_t ≠ 1#i32 → r = 0#u32) ∧
        (rc_t = 0#i32 →
          (mtype = 1#u32 → r = 2#u32) ∧
          (mtype = 2#u32 → r = 3#u32) ∧
          (mtype = 3#u32 → r = 4#u32) ∧
          (mtype = 4#u32 → r = 5#u32) ∧
          (mtype ≠ 1#u32 ∧ mtype ≠ 2#u32 ∧ mtype ≠ 3#u32 ∧ mtype ≠ 4#u32 → r = 0#u32))) ⦄ := by
  unfold ptrMemTail
  by_cases ht1 : rc_t = 1#i32
  · subst ht1; simp only [↓reduceIte]; apply ok_spec
    refine ⟨by decide, fun h => absurd h hm, fun _ => ⟨fun _ => rfl, fun h => absurd rfl h.2, fun h => absurd h (by decide)⟩⟩
  · by_cases ht0 : rc_t = 0#i32
    · subst ht0
      have hne1 : ¬(0#i32 = 1#i32) := by decide
      simp only [hne1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      clear ht1 hne1
      split <;> apply ok_spec
      all_goals first
        | (refine ⟨by decide, fun h => absurd h hm, fun _ => ⟨fun h => h.elim, fun h => absurd rfl h.1, fun _ => ?_⟩⟩; decide)
        | (rename_i _ hm1 hm2 hm3 hm4
           refine ⟨by decide, fun h => absurd h hm, fun _ => ⟨fun h => h.elim, fun h => absurd rfl h.1, fun _ =>
            ⟨fun h => absurd (h ▸ by decide) hm1,
             fun h => absurd (h ▸ by decide) hm2,
             fun h => absurd (h ▸ by decide) hm3,
             fun h => absurd (h ▸ by decide) hm4,
             fun _ => rfl⟩⟩⟩)
    · have hne : (rc_t != 0#i32) = true := by simp [ht0]
      simp only [ht1, hne, ↓reduceIte]; apply ok_spec
      refine ⟨by decide, fun h => absurd h hm, fun _ => ⟨fun h => h.elim, fun _ => rfl, fun h => absurd h ht0⟩⟩

@[step] theorem ptr_mem_kind_spec (rc_m : I32) (is_managed : U32) (rc_t : I32) (mtype : U32) :
    ptr_mem_kind rc_m is_managed rc_t mtype ⦃ r =>
      r.val ≤ 5 ∧
      (rc_m = 0#i32 ∧ is_managed ≠ 0#u32 → r = 5#u32) ∧
      (¬(rc_m = 0#i32 ∧ is_managed ≠ 0#u32) →
        (rc_t = 1#i32 → r = 1#u32) ∧
        (rc_t ≠ 0#i32 ∧ rc_t ≠ 1#i32 → r = 0#u32) ∧
        (rc_t = 0#i32 →
          (mtype = 1#u32 → r = 2#u32) ∧
          (mtype = 2#u32 → r = 3#u32) ∧
          (mtype = 3#u32 → r = 4#u32) ∧
          (mtype = 4#u32 → r = 5#u32) ∧
          (mtype ≠ 1#u32 ∧ mtype ≠ 2#u32 ∧ mtype ≠ 3#u32 ∧ mtype ≠ 4#u32 → r = 0#u32))) ⦄ := by
  unfold ptr_mem_kind
  by_cases h1 : rc_m = 0#i32
  · by_cases h2 : is_managed = 0#u32
    · have hm : ¬(rc_m = 0#i32 ∧ is_managed ≠ 0#u32) := fun h => h.2 h2
      have h2f : (is_managed != 0#u32) = false := by simp [h2]
      have h_eq : (if rc_m = 0#i32 then if (is_managed != 0#u32) = true then ok 5#u32 else ptrMemTail rc_t mtype else ptrMemTail rc_t mtype) = ptrMemTail rc_t mtype := by
        simp [h1, h2f]
      change (if rc_m = 0#i32 then if (is_managed != 0#u32) = true then ok 5#u32 else ptrMemTail rc_t mtype else ptrMemTail rc_t mtype) ⦃ _ ⦄
      rw [h_eq]
      exact ptr_mem_kind_tail rc_m is_managed rc_t mtype hm
    · have h2t : (is_managed != 0#u32) = true := by simp [h2]
      have h_eq : (if rc_m = 0#i32 then if (is_managed != 0#u32) = true then ok 5#u32 else ptrMemTail rc_t mtype else ptrMemTail rc_t mtype) = ok 5#u32 := by
        simp [h1, h2t]
      change (if rc_m = 0#i32 then if (is_managed != 0#u32) = true then ok 5#u32 else ptrMemTail rc_t mtype else ptrMemTail rc_t mtype) ⦃ _ ⦄
      rw [h_eq]
      apply ok_spec
      refine ⟨by decide, fun _ => rfl, fun hn => absurd ⟨h1, h2⟩ hn⟩
  · have h_eq : (if rc_m = 0#i32 then if (is_managed != 0#u32) = true then ok 5#u32 else ptrMemTail rc_t mtype else ptrMemTail rc_t mtype) = ptrMemTail rc_t mtype := by
      simp [h1]
    change (if rc_m = 0#i32 then if (is_managed != 0#u32) = true then ok 5#u32 else ptrMemTail rc_t mtype else ptrMemTail rc_t mtype) ⦃ _ ⦄
    rw [h_eq]
    exact ptr_mem_kind_tail rc_m is_managed rc_t mtype (fun h => h1 h.1)

@[step] theorem cga_cache_key_spec
    (cu_func : U64) (dev : U32) (bsz : U64) (dyn_smem : U32) (csz : U64) :
    cga_cache_key cu_func dev bsz dyn_smem csz ⦃ r =>
      let d : U64 := UScalar.cast .U64 dev
      let m : U64 := d.wrapping_mul 11400714819323198485#u64
      let s : U64 := UScalar.cast .U64 dyn_smem
      let k : U64 := ⟨cu_func.bv ^^^ m.bv ^^^ bsz.bv <<< 17 ^^^ s.bv <<< 33 ^^^ csz.bv <<< 50⟩
      r = (if k = 0#u64 then 1#u64 else k) ∧ r ≠ 0#u64 ⦄ := by
  unfold cga_cache_key CoreModels.core.num.U64.wrapping_mul
    CoreModels.rust_primitives.arithmetic.wrapping_mul_u64
  step; step; step; step; step; step; step; step; step
  let d : U64 := UScalar.cast .U64 dev
  let m : U64 := d.wrapping_mul 11400714819323198485#u64
  let s : U64 := UScalar.cast .U64 dyn_smem
  have hk : k = (⟨cu_func.bv ^^^ m.bv ^^^ bsz.bv <<< 17 ^^^ s.bv <<< 33 ^^^ csz.bv <<< 50⟩ : U64) := by
    cases k
    exact congrArg UScalar.mk (by
      simpa only [i7_post1, i8_post1, i4_post1, i6_post1, i2_post1, i3_post1, i_post, i5_post] using k_post1)
  change (if k = 0#u64 then ok 1#u64 else ok k) ⦃ r =>
    let k0 : U64 := ⟨cu_func.bv ^^^ m.bv ^^^ bsz.bv <<< 17 ^^^ s.bv <<< 33 ^^^ csz.bv <<< 50⟩
    r = (if k0 = 0#u64 then 1#u64 else k0) ∧ r ≠ 0#u64 ⦄
  by_cases h0 : k = 0#u64
  · simp only [h0, ↓reduceIte]
    apply ok_spec
    exact ⟨by simp only [← hk, h0, ↓reduceIte], by decide⟩
  · simp only [h0, ↓reduceIte]
    apply ok_spec
    exact ⟨by simp only [← hk, h0, ↓reduceIte], h0⟩

@[step] theorem hook_suffix_valid_spec (suffix : Slice U8) :
    hook_suffix_valid suffix ⦃ b =>
      b = true ↔
        suffix.val = [] ∨
        suffix.val = [95#u8, 118#u8, 50#u8] ∨
        suffix.val = [95#u8, 118#u8, 51#u8] ∨
        suffix.val = [95#u8, 118#u8, 52#u8] ∨
        suffix.val = [95#u8, 112#u8, 116#u8, 115#u8, 122#u8] ∨
        suffix.val = [95#u8, 118#u8, 50#u8, 95#u8, 112#u8, 116#u8, 115#u8, 122#u8] ⦄ := by
  unfold hook_suffix_valid
    CoreModels.core.slice.Slice.len CoreModels.rust_primitives.slice.slice_length
  rcases h : suffix.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, t9⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals step* <;> simp_all

@[step] theorem sync_callback_event_spec (detail site_id : U32) :
    sync_callback_event detail site_id ⦃ r =>
      r.val ≤ 2 ∧
      (r = 1#u32 ↔ detail = 3#u32 ∧
        (site_id = 17#u32 ∨ site_id = 800#u32 ∨ site_id = 126#u32 ∨
         site_id = 440#u32 ∨ site_id = 131#u32 ∨ site_id = 239#u32 ∨ site_id = 165#u32)) ∧
      (r = 2#u32 ↔ detail = 4#u32 ∧
        (site_id = 17#u32 ∨ site_id = 800#u32 ∨ site_id = 126#u32 ∨
         site_id = 440#u32 ∨ site_id = 131#u32 ∨ site_id = 239#u32 ∨ site_id = 165#u32)) ⦄ := by
  unfold sync_callback_event
  step*


private theorem cupti_spec_ite_pos {α : Type} {c : Prop} [Decidable c] {t e : RustM α} {P : α → Prop}
    (hc : c) (h : t ⦃ P ⦄) : (if c then t else e) ⦃ P ⦄ := by simp [hc, h]

private theorem cupti_spec_ite_neg {α : Type} {c : Prop} [Decidable c] {t e : RustM α} {P : α → Prop}
    (hc : ¬ c) (h : e ⦃ P ⦄) : (if c then t else e) ⦃ P ⦄ := by simp [hc, h]

private theorem cupti_spec_bind_ok {α β : Type} {x : α} {f : α → RustM β} {P : β → Prop}
    (h : f x ⦃ P ⦄) : (ok x >>= f) ⦃ P ⦄ := by simpa using h

private theorem valid_sibling_name_loop_spec (sibling : Slice U8) :
    ∀ k (ok1 : Bool) (i : Usize), i.val ≤ sibling.val.length → sibling.val.length - i.val = k →
      valid_sibling_name_loop sibling ok1 i ⦃ b =>
        b = true ↔ ok1 = true ∧ ∀ j (hj : i.val ≤ j ∧ j < sibling.val.length),
          let c := sibling.val[j]'(by omega)
          c ≠ 0#u8 ∧ c ≠ 47#u8 ⦄ := by
  intro k
  induction k with
  | zero =>
    intro ok1 i hle hk
    unfold valid_sibling_name_loop; rw [loop.eq_def]
    cases ok1
    · simp [valid_sibling_name_loop.body]
    · have hge : ¬ (i < sibling.len) := by
        have hlen : sibling.len.val = sibling.val.length := Slice.len_val sibling
        scalar_tac
      simp only [valid_sibling_name_loop.body, ite_true,
        CoreModels.core.slice.Slice.len, CoreModels.rust_primitives.slice.slice_length,
        bind_ok, hge, ite_false]
      apply (spec_ok _).mpr
      exact ⟨fun _ => ⟨trivial, fun j ⟨h1, h2⟩ => by omega⟩, fun _ => rfl⟩
  | succ k ih =>
    intro ok1 i hle hk
    unfold valid_sibling_name_loop; rw [loop.eq_def]
    cases ok1
    · simp [valid_sibling_name_loop.body]
    · have hbody : valid_sibling_name_loop.body sibling true i ⦃ cf =>
          ∃ ok2 i2, cf = .cont (ok2, i2) ∧ i2.val = i.val + 1 ∧
            (ok2 = true ↔ (sibling.val[i.val]'(by omega)) ≠ 0#u8 ∧
              (sibling.val[i.val]'(by omega)) ≠ 47#u8) ⦄ := by
        have hlt : i < sibling.len := by
          have hlen : sibling.len.val = sibling.val.length := Slice.len_val sibling
          scalar_tac
        simp only [valid_sibling_name_loop.body, ite_true,
          CoreModels.core.slice.Slice.len, CoreModels.rust_primitives.slice.slice_length,
          bind_ok, hlt]
        step as ⟨c, _, hc⟩
        by_cases h0 : c = 0#u8
        · simp only [h0, ite_true, bind_ok]
          step as ⟨i2, hi2⟩
          exact ⟨false, i2, rfl, by omega, by
            constructor
            · intro hf; cases hf
            · rintro ⟨hneq, _⟩; rw [← hc] at hneq; exact absurd h0 hneq⟩
        · simp only [h0, ite_false]
          by_cases h47 : c = 47#u8
          · simp only [h47, ite_true, bind_ok]
            step as ⟨i2, hi2⟩
            exact ⟨false, i2, rfl, by omega, by
              constructor
              · intro hf; cases hf
              · rintro ⟨_, hneq⟩; rw [← hc] at hneq; exact absurd h47 hneq⟩
          · simp only [h47, ite_false, bind_ok]
            step as ⟨i2, hi2⟩
            exact ⟨true, i2, rfl, by omega, by
              rw [← hc]; exact ⟨fun _ => ⟨h0, h47⟩, fun _ => rfl⟩⟩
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

@[step] theorem is_dot_entry_spec (sibling : Slice U8) :
    is_dot_entry sibling ⦃ b =>
      b = true ↔ sibling.val = [46#u8] ∨ sibling.val = [46#u8, 46#u8] ⦄ := by
  unfold is_dot_entry CoreModels.core.slice.Slice.len CoreModels.rust_primitives.slice.slice_length
  rcases h : sibling.val with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, t⟩⟩⟩
  all_goals step* <;> simp_all

@[step] theorem valid_sibling_name_spec (sibling : Slice U8) :
    valid_sibling_name sibling ⦃ b =>
      b = true ↔
        0 < sibling.val.length ∧
        sibling.val ≠ [46#u8] ∧
        sibling.val ≠ [46#u8, 46#u8] ∧
        ∀ j (hj : j < sibling.val.length),
          let c := sibling.val[j]'hj
          c ≠ 0#u8 ∧ c ≠ 47#u8 ⦄ := by
  have hlen : sibling.len.val = sibling.val.length := Slice.len_val sibling
  unfold valid_sibling_name CoreModels.core.slice.Slice.is_empty
    CoreModels.core.slice.Slice.len CoreModels.rust_primitives.slice.slice_length
  simp only [bind_ok]
  by_cases hempty : sibling.len = 0#usize
  · have hl0 : sibling.val.length = 0 := by scalar_tac
    simp only [hempty, decide_true, ite_true]
    apply (spec_ok _).mpr
    constructor
    · intro hf; cases hf
    · rintro ⟨hpos, _⟩; omega
  · have hpos : 0 < sibling.val.length := by scalar_tac
    simp only [hempty, decide_false, Bool.false_eq_true, ite_false]
    apply spec_bind (is_dot_entry_spec sibling)
    intro b1 hb1
    by_cases hdot : b1 = true
    · apply cupti_spec_ite_pos hdot
      have hd := hb1.mp hdot
      apply (spec_ok _).mpr
      constructor
      · intro hf; cases hf
      · rintro ⟨_, h1, h2, _⟩
        rcases hd with hd1 | hd2
        · exact absurd hd1 h1
        · exact absurd hd2 h2
    · apply cupti_spec_ite_neg hdot
      have hnd1 : sibling.val ≠ [46#u8] := fun h => hdot (hb1.mpr (Or.inl h))
      have hnd2 : sibling.val ≠ [46#u8, 46#u8] := fun h => hdot (hb1.mpr (Or.inr h))
      apply spec_mono (valid_sibling_name_loop_spec sibling sibling.val.length true 0#usize (by scalar_tac) (by simp))
      intro b hb; rw [hb]
      constructor
      · rintro ⟨_, hall⟩; exact ⟨hpos, hnd1, hnd2, fun j hj => hall j ⟨by scalar_tac, hj⟩⟩
      · rintro ⟨_, _, _, hall⟩; exact ⟨rfl, fun j ⟨_, hj⟩ => hall j hj⟩

private theorem sibling_dir_len_loop_spec (self_path : Slice U8) :
    ∀ k (dir_len i : Usize),
      i.val ≤ self_path.val.length →
      self_path.val.length - i.val = k →
      dir_len.val ≤ i.val →
      (dir_len.val > 0 → self_path.val[dir_len.val - 1]? = some 47#u8) →
      (∀ m < i.val, self_path.val[m]? ≠ some 0#u8) →
      sibling_dir_len_loop self_path dir_len i ⦃ d =>
        d.val ≤ self_path.val.length ∧
        (d.val > 0 → self_path.val[d.val - 1]? = some 47#u8) ∧
        (∀ m < d.val, self_path.val[m]? ≠ some 0#u8) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro dir_len i hle hk hdi hslash hnonul
    unfold sibling_dir_len_loop; rw [loop.eq_def]
    have hge : ¬ (i < self_path.len) := by
      have hlen : self_path.len.val = self_path.val.length := Slice.len_val self_path
      scalar_tac
    simp only [sibling_dir_len_loop.body,
      CoreModels.core.slice.Slice.len, CoreModels.rust_primitives.slice.slice_length,
      bind_ok, hge, ite_false]
    apply (spec_ok _).mpr
    exact ⟨by omega, hslash, fun m hm => hnonul m (by omega)⟩
  | succ k ih =>
    intro dir_len i hle hk hdi hslash hnonul
    unfold sibling_dir_len_loop; rw [loop.eq_def]
    have hbody : sibling_dir_len_loop.body self_path dir_len i ⦃ cf =>
        cf = .done dir_len ∨
        (∃ d' i', cf = .cont (d', i') ∧ i'.val = i.val + 1 ∧ d'.val ≤ i'.val ∧
          (d'.val > 0 → self_path.val[d'.val - 1]? = some 47#u8) ∧
          (∀ m < i'.val, self_path.val[m]? ≠ some 0#u8)) ⦄ := by
      have hlt : i < self_path.len := by
        have hlen : self_path.len.val = self_path.val.length := Slice.len_val self_path
        scalar_tac
      simp only [sibling_dir_len_loop.body,
        CoreModels.core.slice.Slice.len, CoreModels.rust_primitives.slice.slice_length,
        bind_ok, hlt, ite_true]
      step as ⟨c, _, hc⟩
      by_cases h0 : c = 0#u8
      · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ite_false]
        apply (spec_ok _).mpr
        exact Or.inl rfl
      · have hne0 : (c != 0#u8) = true := bne_iff_ne.mpr h0
        simp only [hne0, ite_true]
        have hnonul' : ∀ m < i.val + 1, self_path.val[m]? ≠ some 0#u8 := by
          intro m hm
          by_cases hmi : m = i.val
          · subst hmi
            rw [List.getElem?_eq_getElem (by omega)]
            intro hsome
            have heq : self_path.val[i.val]'(by omega) = 0#u8 := Option.some.inj hsome
            exact h0 (hc.trans heq)
          · exact hnonul m (by omega)
        by_cases h47 : c = 47#u8
        · simp only [h47, ite_true]
          step as ⟨d', hd'⟩
          step as ⟨i', hi'⟩
          refine Or.inr ⟨d', i', rfl, by omega, by omega, ?_, by simpa [hi'] using hnonul'⟩
          intro _
          have hidx : d'.val - 1 = i.val := by omega
          rw [hidx, List.getElem?_eq_getElem (by omega)]
          exact congrArg some (hc.symm.trans h47)
        · simp only [h47, ite_false, bind_ok]
          step as ⟨i', hi'⟩
          exact Or.inr ⟨dir_len, i', rfl, by omega, by omega, hslash, by simpa [hi'] using hnonul'⟩
    apply spec_bind hbody
    rintro cf (rfl | ⟨d', i', rfl, hi', hdi', hslash', hnonul'⟩)
    · apply (spec_ok _).mpr
      exact ⟨by omega, hslash, fun m hm => hnonul m (by omega)⟩
    · exact ih d' i' (by omega) (by omega) hdi' hslash' hnonul'

@[step] theorem sibling_dir_len_spec (self_path : Slice U8) :
    sibling_dir_len self_path ⦃ o =>
      ∀ d, o = some d →
        0 < d.val ∧ d.val ≤ self_path.val.length ∧
        self_path.val[d.val - 1]? = some 47#u8 ∧
        (∀ m < d.val, self_path.val[m]? ≠ some 0#u8) ⦄ := by
  unfold sibling_dir_len
  apply spec_bind (sibling_dir_len_loop_spec self_path self_path.val.length 0#usize 0#usize
    (by scalar_tac) (by simp) (Nat.le_refl _) (by scalar_tac) (by intro m hm; scalar_tac))
  intro d ⟨hle, hslash, hnonul⟩
  by_cases h0 : d = 0#usize
  · simp only [h0, ite_true]
    apply (spec_ok _).mpr
    intro d' hd'; cases hd'
  · have hpos : 0 < d.val := by scalar_tac
    simp only [h0, ite_false]
    apply (spec_ok _).mpr
    intro d' hd'; cases hd'
    exact ⟨hpos, hle, hslash hpos, hnonul⟩

private theorem format_sibling_path_loop0_spec
    (self_path : Slice U8) (dir_len out_len : Usize)
    (hd_self : dir_len.val ≤ self_path.val.length)
    (hd_out : dir_len.val ≤ out_len.val) :
    ∀ k (out : Slice U8) (j : Usize),
      out.val.length = out_len.val →
      j.val ≤ dir_len.val →
      dir_len.val - j.val = k →
      (∀ m < j.val, out.val[m]? = self_path.val[m]?) →
      format_sibling_path_loop0 self_path out dir_len out_len j ⦃ out' =>
        out'.val.length = out_len.val ∧
        (∀ m < dir_len.val, out'.val[m]? = self_path.val[m]?) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro out j hlen hj hk hpref
    unfold format_sibling_path_loop0; rw [loop.eq_def]
    have hge : ¬ (j < dir_len) := by scalar_tac
    simp only [format_sibling_path_loop0.body, hge, ite_false, bind_ok]
    apply (spec_ok _).mpr
    exact ⟨hlen, fun m hm => hpref m (by omega)⟩
  | succ k ih =>
    intro out j hlen hj hk hpref
    unfold format_sibling_path_loop0; rw [loop.eq_def]
    have hbody : format_sibling_path_loop0.body self_path dir_len out_len out j ⦃ cf =>
        ∃ s j1, cf = .cont (s, j1) ∧ s.val.length = out_len.val ∧ j1.val = j.val + 1 ∧
          (∀ m < j1.val, s.val[m]? = self_path.val[m]?) ⦄ := by
      have hlt_d : j < dir_len := by scalar_tac
      have hlt_s : j < self_path.len := by
        have hsl : self_path.len.val = self_path.val.length := Slice.len_val self_path
        scalar_tac
      have hlt_o : j < out_len := by scalar_tac
      simp only [format_sibling_path_loop0.body, hlt_d, ite_true,
        CoreModels.core.slice.Slice.len, CoreModels.rust_primitives.slice.slice_length,
        bind_ok, hlt_s, hlt_o]
      step as ⟨b, _, hb⟩
      step as ⟨s, _, hs_eq⟩
      step as ⟨j1, hj1⟩
      have hslen : s.val.length = out_len.val := by
        rw [hs_eq, Slice.set_val_eq, List.length_set, hlen]
      refine ⟨s, j1, rfl, hslen, by omega, ?_⟩
      intro m hm
      rw [hs_eq, Slice.set_val_eq]
      by_cases hmj : m = j.val
      · subst hmj
        rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem (by omega)]
        exact congrArg some hb
      · rw [List.getElem?_set_ne (by omega)]
        exact hpref m (by omega)
    apply spec_bind hbody
    rintro _ ⟨s, j1, rfl, hslen, hj1, hpref1⟩
    exact ih s j1 hslen (by omega) (by omega) hpref1

private theorem format_sibling_path_loop1_spec
    (sibling : Slice U8) (dir_len sib_len out_len : Usize)
    (hsib : sib_len.val = sibling.val.length)
    (hsum : dir_len.val + sib_len.val < out_len.val) :
    ∀ k (out : Slice U8) (idx : Usize),
      out.val.length = out_len.val →
      idx.val ≤ sib_len.val →
      sib_len.val - idx.val = k →
      (∀ m < idx.val, out.val[dir_len.val + m]? = sibling.val[m]?) →
      format_sibling_path_loop1 sibling out dir_len sib_len out_len idx ⦃ out' =>
        out'.val.length = out_len.val ∧
        (∀ m < dir_len.val, out'.val[m]? = out.val[m]?) ∧
        (∀ m < sib_len.val, out'.val[dir_len.val + m]? = sibling.val[m]?) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro out idx hlen hidx hk hpref
    unfold format_sibling_path_loop1; rw [loop.eq_def]
    have hge : ¬ (idx < sib_len) := by scalar_tac
    simp only [format_sibling_path_loop1.body, hge, ite_false, bind_ok]
    apply (spec_ok _).mpr
    exact ⟨hlen, fun _ _ => rfl, fun m hm => hpref m (by omega)⟩
  | succ k ih =>
    intro out idx hlen hidx hk hpref
    unfold format_sibling_path_loop1; rw [loop.eq_def]
    have hbody : format_sibling_path_loop1.body sibling dir_len sib_len out_len out idx ⦃ cf =>
        ∃ s idx1, cf = .cont (s, idx1) ∧ s.val.length = out_len.val ∧ idx1.val = idx.val + 1 ∧
          (∀ m < dir_len.val, s.val[m]? = out.val[m]?) ∧
          (∀ m < idx1.val, s.val[dir_len.val + m]? = sibling.val[m]?) ⦄ := by
      have hlt_k : idx < sib_len := by scalar_tac
      simp only [format_sibling_path_loop1.body, hlt_k, ite_true]
      step as ⟨pos, hpos⟩
      have hlt_o : pos < out_len := by scalar_tac
      simp only [hlt_o, ite_true]
      step as ⟨b, _, hb⟩
      step as ⟨s, _, hs_eq⟩
      step as ⟨idx1, hidx1⟩
      have hslen : s.val.length = out_len.val := by
        rw [hs_eq, Slice.set_val_eq, List.length_set, hlen]
      refine ⟨s, idx1, rfl, hslen, by omega, ?_, ?_⟩
      · intro m hm
        rw [hs_eq, Slice.set_val_eq, List.getElem?_set_ne (by omega)]
      · intro m hm
        rw [hs_eq, Slice.set_val_eq]
        by_cases hmi : m = idx.val
        · subst hmi
          have hpeq : pos.val = dir_len.val + idx.val := by omega
          rw [← hpeq, List.getElem?_set_self (by omega), List.getElem?_eq_getElem (by omega)]
          exact congrArg some hb
        · rw [List.getElem?_set_ne (by omega)]
          exact hpref m (by omega)
    apply spec_bind hbody
    rintro _ ⟨s, idx1, rfl, hslen, hidx1, hpres, hpref1⟩
    apply spec_mono (ih s idx1 hslen (by omega) (by omega) hpref1)
    intro out' ⟨hlen', hpres', hpref'⟩
    exact ⟨hlen', fun m hm => (hpres' m hm).trans (hpres m hm), hpref'⟩

@[step] theorem format_sibling_path_spec (self_path sibling out : Slice U8) :
    format_sibling_path self_path sibling out ⦃ res =>
      res.2.val.length = out.val.length ∧
      ∀ total, res.1 = some total →
        0 < total.val ∧ total.val < res.2.val.length ∧
        res.2.val[total.val]? = some 0#u8 ∧
        (∀ m < total.val, res.2.val[m]? ≠ some 0#u8) ∧
        (∃ dir_len, 0 < dir_len ∧ dir_len + sibling.val.length = total.val ∧
          self_path.val[dir_len - 1]? = some 47#u8 ∧
          (∀ m < dir_len, res.2.val[m]? = self_path.val[m]?) ∧
          (∀ m < sibling.val.length, res.2.val[dir_len + m]? = sibling.val[m]?)) ⦄ := by
  unfold format_sibling_path
  apply spec_bind (valid_sibling_name_spec sibling)
  intro b hb
  by_cases hbt : b = true
  · apply cupti_spec_ite_pos hbt
    have ⟨hsib_pos, _, _, hsib_valid⟩ := hb.mp hbt
    apply spec_bind (sibling_dir_len_spec self_path)
    intro o ho
    cases o with
    | none =>
      apply cupti_spec_bind_ok
      apply cupti_spec_bind_ok
      apply (spec_ok _).mpr
      exact ⟨rfl, fun _ h => by cases h⟩
    | some dir_len =>
      have ⟨hd_pos, hd_self, hd_slash, hd_nonul⟩ := ho dir_len rfl
      have hsib_len : sibling.len.val = sibling.val.length := Slice.len_val sibling
      have hout_len : out.len.val = out.val.length := Slice.len_val out
      have hself_len : self_path.len.val = self_path.val.length := Slice.len_val self_path
      apply cupti_spec_bind_ok
      apply cupti_spec_bind_ok
      apply cupti_spec_bind_ok
      apply cupti_spec_bind_ok
      have hng_self : ¬ (dir_len > self_path.len) := by scalar_tac
      apply cupti_spec_ite_neg hng_self
      by_cases hgt_out : dir_len > out.len
      · apply cupti_spec_ite_pos hgt_out
        apply (spec_ok _).mpr; exact ⟨rfl, fun _ h => by cases h⟩
      · apply cupti_spec_ite_neg hgt_out
        step as ⟨rem, hrem⟩
        by_cases hfit : sibling.len >= rem
        · apply cupti_spec_ite_pos hfit
          apply (spec_ok _).mpr; exact ⟨rfl, fun _ h => by cases h⟩
        · apply cupti_spec_ite_neg hfit
          have hsum_lt : dir_len.val + sibling.len.val < out.len.val := by scalar_tac
          step as ⟨total, htotal⟩
          apply spec_bind (format_sibling_path_loop0_spec self_path dir_len out.len hd_self (by scalar_tac)
            dir_len.val out 0#usize hout_len.symm (by scalar_tac) (by simp) (by intro m hm; scalar_tac))
          intro out1 ⟨hout1_len, hout1_pref⟩
          apply spec_bind (format_sibling_path_loop1_spec sibling dir_len sibling.len out.len hsib_len hsum_lt
            sibling.len.val out1 0#usize hout1_len (by scalar_tac) (by simp) (by intro m hm; scalar_tac))
          intro out2 ⟨hout2_len, hout2_pres, hout2_sib⟩
          have htot_lt : total < out.len := by scalar_tac
          apply cupti_spec_ite_pos htot_lt
          step as ⟨out3, _, hout3_eq⟩
          have hout3_len : out3.val.length = out.val.length := by
            rw [hout3_eq, Slice.set_val_eq, List.length_set, hout2_len, hout_len]
          refine ⟨hout3_len, ?_⟩
          intro t ht; cases ht
          have hdir_eq : ∀ m < dir_len.val, out3.val[m]? = self_path.val[m]? := by
            intro m hm
            rw [hout3_eq, Slice.set_val_eq, List.getElem?_set_ne (by omega)]
            exact (hout2_pres m hm).trans (hout1_pref m hm)
          have hsib_eq : ∀ m < sibling.val.length, out3.val[dir_len.val + m]? = sibling.val[m]? := by
            intro m hm
            rw [hout3_eq, Slice.set_val_eq, List.getElem?_set_ne (by omega)]
            exact hout2_sib m (by omega)
          refine ⟨by omega, by omega, ?_, ?_, dir_len.val, hd_pos, by omega, hd_slash, hdir_eq, hsib_eq⟩
          · rw [hout3_eq, Slice.set_val_eq, List.getElem?_set_self (by omega)]
          · intro m hm
            by_cases hmd : m < dir_len.val
            · rw [hdir_eq m hmd]; exact hd_nonul m hmd
            · have hm_sub : m - dir_len.val < sibling.val.length := by omega
              have hm_eq : m = dir_len.val + (m - dir_len.val) := by omega
              rw [hm_eq, hsib_eq (m - dir_len.val) hm_sub, List.getElem?_eq_getElem hm_sub]
              intro hsome
              exact (hsib_valid (m - dir_len.val) hm_sub).1 (Option.some.inj hsome)
  · apply cupti_spec_ite_neg hbt
    apply (spec_ok _).mpr
    exact ⟨rfl, fun _ h => by cases h⟩

def visibleResult : CoreModels.core.option.Option U32 → Option Nat
  | .None => none
  | .Some v => some v.val

/-- Decimal entries through the first malformed or out-of-range token, exclusive. -/
def visiblePrefix (limit : Nat) : List U8 → Nat → U8 → List Nat
  | [], v, p => if p = 0#u8 ∨ v ≥ limit then [] else [v]
  | c :: cs, v, p =>
    if c = 44#u8 then
      if p = 0#u8 ∨ v ≥ limit then [] else v :: visiblePrefix limit cs 0 0#u8
    else if c = 32#u8 ∨ c = 9#u8 then
      visiblePrefix limit cs v (if p = 1#u8 then 2#u8 else p)
    else if p = 2#u8 ∨ c.val < 48 ∨ 57 < c.val then []
    else
      let next := 10 * v + (c.val - 48)
      if next > 4294967295 then [] else visiblePrefix limit cs next 1#u8

@[step] theorem mark_visible_spec (seen : U64) (v : U32) :
    mark_visible seen v ⦃ o => match o with
      | .None => v.val ≥ 64 ∨ seen.val.testBit v.val
      | .Some w => v.val < 64 ∧ seen.val.testBit v.val = false ∧ w.val = seen.val ||| 2^v.val ⦄ := by
  unfold mark_visible
  step*
  all_goals
    have bit : i1.val = seen.val / 2^v.val % 2 := by
      simp [i1_post, i_post, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    rw [Nat.testBit_eq_decide_div_mod_eq]
  · right; rw [decide_eq_true_eq]; scalar_tac
  · refine ⟨i_post2, by rw [decide_eq_false_iff_not]; scalar_tac, ?_⟩
    simp [i3_post, i2_post, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (show 2^v.val < U64.size by
      rw [U64.size_eq]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) i_post2)]

private def chooseVisible (seen : Nat) (saved : Option Nat) (n : Nat) (xs : List Nat) :=
  if xs.Nodup ∧ ∀ y ∈ xs, y < 64 ∧ seen.testBit y = false then saved.or xs[n]? else none

private theorem choose_nil (seen n : Nat) (saved : Option Nat) :
    chooseVisible seen saved n [] = saved := by
  cases saved <;> simp [chooseVisible]

private theorem choose_cons (seen n v : Nat) (saved : Option Nat) (xs : List Nat) :
    chooseVisible seen saved n (v :: xs) =
      if v ≥ 64 ∨ seen.testBit v then none
      else if saved = none then
        if n = 0 then chooseVisible (seen ||| 2^v) (some v) 0 xs
        else chooseVisible (seen ||| 2^v) none (n-1) xs
      else chooseVisible (seen ||| 2^v) saved n xs := by
  have fresh : (∀ y ∈ xs, y < 64 ∧ (seen ||| 2^v).testBit y = false) ↔
      v ∉ xs ∧ ∀ y ∈ xs, y < 64 ∧ seen.testBit y = false := by
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    grind
  cases saved <;> cases n <;>
    simp [chooseVisible, List.nodup_cons, Option.or] <;> split_ifs <;> grind

theorem parse_visible_exact (raw : Slice U8) (index : Usize) (count : U32) :
    parse_cuda_visible_ordinal raw index count ⦃ out =>
      visibleResult out = chooseVisible 0 none index.val (visiblePrefix count.val raw.val 0 0#u8) ⦄ := by
  unfold parse_cuda_visible_ordinal parse_cuda_visible_ordinal_loop
  apply loop.spec_decr_nat
    (fun s => raw.val.length - s.2.2.2.2.2.val)
    (fun ⟨n, saved, seen, v, p, i⟩ => i.val ≤ raw.val.length ∧
      chooseVisible seen.val (visibleResult saved) n.val (visiblePrefix count.val (raw.val.drop i.val) v.val p) =
        chooseVisible 0 none index.val (visiblePrefix count.val raw.val 0 0#u8))
  · rintro ⟨n, saved, seen, v, p, i⟩ ⟨hi, he⟩
    unfold parse_cuda_visible_ordinal_loop.body
      CoreModels.core.slice.Slice.len CoreModels.rust_primitives.slice.slice_length
      parse_cuda_visible_ordinal.LEADING parse_cuda_visible_ordinal.DIGITS
      parse_cuda_visible_ordinal.TRAILING
    step*
    all_goals try (
      cases o <;> simp only [CoreModels.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        CoreModels.core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
        CoreModels.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        CoreModels.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
        bind_ok] at * <;> step*)
    all_goals try (cases saved <;>
      simp only [CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some,
        bind_ok, decide_true, Bool.true_eq_false, decide_false, ite_true] <;> step*)
    all_goals try (split <;> step*)
    all_goals
      rw [← he]
      first
      | rw [List.drop_eq_getElem_cons (show i.val < raw.val.length from byte_post), ← byte_post1]
        clear byte_post1
      | rw [List.drop_eq_nil_of_le (by scalar_tac)]
    all_goals try refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    all_goals try have bound : ¬ count.val ≤ v.val := by scalar_tac
    all_goals try have past : count.val ≤ v.val := by scalar_tac
    all_goals try (rcases o_post with h | h)
    all_goals try (obtain ⟨hv,hb,hw⟩ := o_post)
    all_goals simp [visibleResult, visiblePrefix, choose_cons, choose_nil, *]
    all_goals try grind
    all_goals try rw [ite_eq_left (by scalar_tac), choose_nil]
    all_goals
      have hnext : next.val = 10 * v.val + (byte.val - 48) := by
        simp [next_post, i3_post, i2_post, i4_post, digit_post, Nat.mul_comm]
      have hmax : i5.val = 4294967295 := by rw [i5_post]; decide
    · rw [ite_eq_right (by scalar_tac), ite_eq_left (by scalar_tac), choose_nil]
    · rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac), Nat.mod_eq_of_lt (by scalar_tac),
          Nat.mul_comm v.val]
  · simp [parse_cuda_visible_ordinal.LEADING, visibleResult]

/-- Every in-range entry before the first invalid token participates in the
duplicate check, including entries after the requested index. -/
theorem parse_cuda_visible_ordinal_spec (raw : Slice U8) (index : Usize) (count : U32) :
    parse_cuda_visible_ordinal raw index count ⦃ out => ∀ x, visibleResult out = some x ↔
      let xs := visiblePrefix count.val raw.val 0 0#u8
      xs.Nodup ∧ (∀ y ∈ xs, y < 64) ∧ xs[index.val]? = some x ⦄ := by
  apply spec_mono (parse_visible_exact raw index count)
  intro out h x
  simp [h, chooseVisible, Option.or, and_assoc]

theorem implicit_sync_spec (enabled : Bool) (mask : U64) (domain id mem : U32) (transfer : Bool)
    (hm : activity.sync_mem_op_kind domain id = ok mem)
    (ht : sync_transfer_id domain id = ok transfer) :
    implicit_sync enabled mask domain id ⦃ b => b = true ↔
      enabled ∧ mask &&& 274877906944#u64 ≠ 0#u64 ∧ (mem ≠ 0#u32 ∨ transfer) ⦄ := by
  unfold implicit_sync
  rw [show (1#u64 <<< 38#i32) = ok 274877906944#u64 by rfl]
  simp only [lift, bind_ok, hm, ht]
  split_ifs <;> simp_all

theorem implicit_sync_total (enabled : Bool) (mask : U64) (domain id : U32) :
    implicit_sync enabled mask domain id ⦃ b =>
      ∃ mem transfer, activity.sync_mem_op_kind domain id = ok mem ∧
        sync_transfer_id domain id = ok transfer ∧
        (b = true ↔ enabled ∧ mask &&& 274877906944#u64 ≠ 0#u64 ∧
          (mem ≠ 0#u32 ∨ transfer)) ⦄ := by
  obtain ⟨mem, hm, _⟩ := spec_imp_exists (ActivityProof.sync_mem_op_kind_spec domain id)
  obtain ⟨transfer, ht, _⟩ := spec_imp_exists (sync_transfer_id_spec domain id)
  obtain ⟨b, ret, spec⟩ := spec_imp_exists (implicit_sync_spec enabled mask domain id mem transfer hm ht)
  rw [ret]
  exact ok_spec ⟨mem, transfer, hm, ht, spec⟩

end CuptiOpsProof
