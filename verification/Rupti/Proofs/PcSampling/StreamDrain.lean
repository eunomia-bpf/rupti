import Rupti.Proofs.PcSampling.StreamTop
import Rupti.Proofs.PcSampling.PcProofs
import Rupti.Proofs.PcSampling.Drain
import Rupti.Proofs.Storage
open Aeneas Aeneas.Std RustM WP rupti CoreModels PcSamplingProof
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
namespace PcSamplingProof
open pc pc_stream

/-! ### `pma.span` -/

theorem span_some_spec (get available size : U64)
    (hget : get.val < size.val) (hav : available.val ≤ size.val) :
    pma.span get available size false ⦃ r =>
      ∃ first second third, r = core.option.Option.Some (first, second, third) ∧
        first.val + second.val = available.val ∧ first.val ≤ available.val ∧
        first.val ≤ size.val - get.val ∧
        (first.val = available.val ∨ first.val = size.val - get.val) ⦄ := by
  unfold pma.span
  step*
  all_goals
    first
    | (exact absurd ‹get ≥ size› (by
        have h := (UScalar.le_equiv get size).not.mp ‹¬get ≥ size›; omega))
    | (exact absurd ‹available > size› (by omega))
    | (refine ⟨available, 0#u64, _, rfl, ?_, Nat.le_refl _, ?_, Or.inl rfl⟩ <;>
        (have h := ‹available < size - get›; omega))
    | (refine ⟨size - get, _, _, rfl, ?_, ?_, ?_, Or.inr rfl⟩ <;>
        (have h := ‹¬available < size - get›; omega))

theorem span_overflow_none (get available size : U64) :
    pma.span get available size true ⦃ r => r = core.option.Option.None ⦄ := by
  unfold pma.span
  simp only [ite_true]
  exact (spec_ok _).mpr rfl

theorem span_get_ge_none (get available size : U64) (h : get.val ≥ size.val) :
    pma.span get available size false ⦃ r => r = core.option.Option.None ⦄ := by
  unfold pma.span
  have h' : get ≥ size := by
    have h2 : size.val ≤ get.val := h
    exact (UScalar.le_equiv size get).mpr h2
  simp only [h', ite_true]
  exact (spec_ok _).mpr rfl

theorem span_avail_gt_none (get available size : U64)
    (hget : get.val < size.val) (h : available.val > size.val) :
    pma.span get available size false ⦃ r => r = core.option.Option.None ⦄ := by
  unfold pma.span
  have hget' : ¬ (get ≥ size) := by
    intro hh; have h2 : size.val ≤ get.val := (UScalar.le_equiv size get).mp hh; omega
  have h' : available > size := by
    have h2 : size.val < available.val := h
    exact (UScalar.lt_equiv size available).mpr h2
  simp only [hget', ite_false, h', ite_true]
  exact (spec_ok _).mpr rfl

/-! ### drain snapshot loop (loop0) and restore loop (loop1) -/

theorem drain_loop0_body_spec (partials : Slice pc.Partial) (n : Usize)
    (saved : Slice pc.Partial) (i : Usize)
    (hi : i.val ≤ n.val) (hplen : n.val ≤ partials.length)
    (hlen : n.val ≤ saved.length) :
    pc_stream_drain_ops_loop0.body partials n saved i ⦃ r =>
      match r with
      | .done y => y = saved ∧ n.val ≤ i.val
      | .cont y => ∃ h : i.val < partials.length, y.1 = saved.set i ((partials.val[i.val]'h)) ∧ y.2.val = i.val + 1 ∧ i.val < n.val ⦄ := by
  unfold pc_stream_drain_ops_loop0.body
  by_cases hik : i.val < n.val
  · have hik' : i < n := (UScalar.lt_equiv _ _).mpr (by simpa using hik)
    simp only [hik', ite_true]
    have hpli : i.val < partials.length := by omega
    step as ⟨p, hp_bound, hp⟩ <;> first | exact hpli | skip
    have hlen_i : i.val < saved.length := by omega
    step as ⟨s, hs⟩ <;> first | exact hlen_i | skip
    step as ⟨i1, hi1⟩
    refine ⟨hp_bound, ?_, ?_, ?_⟩
    · rw [show s = saved.set i p from by assumption, hp]
    · rw [hi1]
    · exact hik
  · have hik' : ¬ (i < n) := fun hh => hik (by
      have := (UScalar.lt_equiv _ _).mp hh; simpa using this)
    simp only [hik', ite_false]
    exact (spec_ok (ControlFlow.done saved)).mpr ⟨rfl, by omega⟩

theorem drain_loop0_spec (partials : Slice pc.Partial) (n : Usize)
    (saved : Slice pc.Partial)
    (hplen : n.val ≤ partials.length) (hlen : n.val ≤ saved.length) :
    pc_stream_drain_ops_loop0 partials saved n 0#usize ⦃ r =>
      r.length = saved.length ∧
      ∀ j : Usize, j.val < n.val → r.val[j.val]? = partials.val[j.val]? ⦄ := by
  unfold pc_stream_drain_ops_loop0
  apply loop.spec_decr_nat (fun s => n.val - s.2.val)
    (fun s => s.2.val ≤ n.val ∧ s.1.length = saved.length ∧
      ∀ j : Usize, j.val < s.2.val → s.1.val[j.val]? = partials.val[j.val]?)
  · rintro ⟨sv, kk⟩ ⟨hkn0, hlen0, hprops⟩
    have hkn : kk.val ≤ n.val := by simpa using hkn0
    apply spec_mono (drain_loop0_body_spec partials n sv kk hkn hplen
      (by rw [hlen0]; exact hlen)) ?_
    intro r hr
    cases r with
    | done y =>
      dsimp only at hr ⊢
      obtain ⟨hr_eq, hge⟩ := hr
      subst hr_eq
      have hge' : n.val ≤ kk.val := hge
      exact ⟨hlen0, fun j hj => hprops j (by dsimp only; omega)⟩
    | cont y =>
      dsimp only at hr ⊢
      obtain ⟨hbound, hset, hkk, hik⟩ := hr
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hkk]; omega
      · rw [hset, Slice.set_length]; exact hlen0
      · intro j hj
        rw [hkk] at hj
        rw [hset, Slice.set_val_eq]
        have hik' : kk.val < n.val := hik
        have hlen0' : sv.length = saved.length := hlen0
        by_cases hjeq : j.val = kk.val
        · have hjk : j = kk := by
            unfold UScalar.val at hjeq
            have hbv : j.bv = kk.bv := BitVec.toNat_inj.mp hjeq
            cases j <;> cases kk <;> simp_all
          subst hjk
          rw [List.getElem?_set_self (by omega : j.val < sv.length)]
          simp
        · rw [List.getElem?_set_ne (fun hh => hjeq hh.symm)]
          exact hprops j (by
            have hjk : j.val < (sv, kk).2.val := by
              show j.val < kk.val; omega
            exact hjk)
      · rw [hkk]; omega
  · exact ⟨Nat.zero_le _, rfl, fun j hj => by simp at hj⟩

theorem drain_loop1_body_spec (saved_partials : Slice pc.Partial)
    (partials : Slice pc.Partial) (n : Usize) (i : Usize)
    (hi : i.val ≤ n.val) (hplen : n.val ≤ partials.length)
    (hlen : n.val ≤ saved_partials.length) :
    pc_stream_drain_ops_loop1.body saved_partials n partials i ⦃ r =>
      match r with
      | .done y => y = partials ∧ n.val ≤ i.val
      | .cont y => ∃ h : i.val < saved_partials.length,
          y.1 = partials.set i ((saved_partials.val[i.val]'h)) ∧ y.2.val = i.val + 1 ∧ i.val < n.val ⦄ := by
  unfold pc_stream_drain_ops_loop1.body
  by_cases hik : i.val < n.val
  · have hik' : i < n := (UScalar.lt_equiv _ _).mpr (by simpa using hik)
    simp only [hik', ite_true]
    have hlen_i : i.val < saved_partials.length := by omega
    step as ⟨p, hp_bound, hp⟩ <;> first | exact hlen_i | skip
    have hpli : i.val < partials.length := by omega
    step as ⟨s, hs⟩ <;> first | exact hpli | skip
    step as ⟨i1, hi1⟩
    refine ⟨hp_bound, ?_, ?_, ?_⟩
    · rw [show s = partials.set i p from by assumption, hp]
    · rw [hi1]
    · exact hik
  · have hik' : ¬ (i < n) := fun hh => hik (by
      have := (UScalar.lt_equiv _ _).mp hh; simpa using this)
    simp only [hik', ite_false]
    exact (spec_ok (ControlFlow.done partials)).mpr ⟨rfl, by omega⟩

theorem drain_loop1_restore_spec (partials : Slice pc.Partial)
    (saved_partials : Slice pc.Partial) (n : Usize)
    (hplen : n.val ≤ partials.length) (hlen : n.val ≤ saved_partials.length) :
    pc_stream_drain_ops_loop1 partials saved_partials n 0#usize ⦃ r =>
      r.length = partials.length ∧
      ∀ j : Usize, j.val < n.val → r.val[j.val]? = saved_partials.val[j.val]? ⦄ := by
  unfold pc_stream_drain_ops_loop1
  apply loop.spec_decr_nat (fun s => n.val - s.2.val)
    (fun s => s.2.val ≤ n.val ∧ s.1.length = partials.length ∧
      (∀ j : Usize, j.val < s.2.val → j.val < n.val →
        s.1.val[j.val]? = saved_partials.val[j.val]?) ∧
      (∀ j : Usize, s.2.val ≤ j.val → j.val < partials.length →
        s.1.val[j.val]? = partials.val[j.val]?))
  · rintro ⟨ps, kk⟩ ⟨hkn0, hlen0, hdone, htail⟩
    have hkn : kk.val ≤ n.val := by simpa using hkn0
    apply spec_mono (drain_loop1_body_spec saved_partials ps n kk hkn
      (by rw [hlen0]; exact hplen) (by exact hlen)) ?_
    intro r hr
    cases r with
    | done y =>
      dsimp only at hr ⊢
      obtain ⟨hr_eq, hge⟩ := hr
      subst hr_eq
      refine ⟨hlen0, fun j hj => hdone j (by show j.val < kk.val; omega) hj⟩
    | cont y =>
      dsimp only at hr ⊢
      obtain ⟨hbound, hset, hkk, hik⟩ := hr
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hkk]; omega
      · rw [hset, Slice.set_length]; exact hlen0
      · intro j hj hjn
        rw [hkk] at hj
        rw [hset, Slice.set_val_eq]
        by_cases hjeq : j.val = kk.val
        · have hjk : j = kk := by
            unfold UScalar.val at hjeq
            have hbv : j.bv = kk.bv := BitVec.toNat_inj.mp hjeq
            cases j <;> cases kk <;> simp_all
          have hlt : j.val < ps.length := by
            rw [hjeq, hlen0]
            omega
          subst hjk
          rw [List.getElem?_set_self hlt, List.getElem?_eq_getElem hbound]
        · rw [List.getElem?_set_ne (fun hh => hjeq hh.symm)]
          exact hdone j (by
            show j.val < kk.val
            omega) hjn
      · intro j hj hjl
        rw [hkk] at hj
        rw [hset, Slice.set_val_eq]
        by_cases hjeq : j.val = kk.val
        · exfalso
          have h1 : kk.val + 1 ≤ j.val := hj
          omega
        · rw [List.getElem?_set_ne (fun hh => hjeq hh.symm)]
          exact htail j (by
            show kk.val ≤ j.val
            omega) hjl
      · rw [hkk]; omega
  · refine ⟨Nat.zero_le _, rfl, fun j hj _ => by simp at hj, ?_⟩
    intro j _ _
    rfl

theorem drain_loop1_len (saved_partials : Slice pc.Partial)
    (partials : Slice pc.Partial) (n : Usize)
    (hplen : n.val ≤ partials.length) (hlen : n.val ≤ saved_partials.length) :
    pc_stream_drain_ops_loop1 partials saved_partials n 0#usize ⦃ r =>
      r.length = partials.length ⦄ := by
  unfold pc_stream_drain_ops_loop1
  apply loop.spec_decr_nat (fun s => n.val - s.2.val)
    (fun s => s.2.val ≤ n.val ∧ s.1.length = partials.length)
  · rintro ⟨ps, kk⟩ ⟨hkn0, hlen0⟩
    have hkn : kk.val ≤ n.val := by simpa using hkn0
    apply spec_mono (drain_loop1_body_spec saved_partials ps n kk hkn
      (by rw [hlen0]; exact hplen) (by exact hlen)) ?_
    intro r hr
    cases r with
    | done y =>
      dsimp only at hr ⊢
      obtain ⟨hr_eq, _⟩ := hr
      subst hr_eq
      exact hlen0
    | cont y =>
      dsimp only at hr ⊢
      obtain ⟨hbound, hset, hkk, hik⟩ := hr
      exact ⟨⟨by rw [hkk]; omega, by rw [hset, Slice.set_length]; exact hlen0⟩,
        by rw [hkk]; omega⟩
  · refine ⟨Nat.zero_le _, rfl⟩

/-! ### Concrete profiler / cursor equality specs -/

theorem client_profiler_eq (root : profiler_ops.RmIds) :
    counter_ops.client_profiler root ⦃ r =>
      r = { fd := root.fd, client := root.client, parent := counter_ops.SUB,
            object := counter_ops.PROFILER_OBJ } ⦄ := by
  unfold counter_ops.client_profiler
  exact (spec_ok _).mpr rfl

theorem cursor_empty_eq :
    rm_proto.Cursor.empty ⦃ r =>
      r = { consumed := 0#u64, update := 0#u8, wait := 0#u8, available := 0#u64,
            request := 0#u8, put := 0#u64, channel := 0#u32, overflow := 0#u8 } ⦄ := by
  unfold rm_proto.Cursor.empty
  exact (spec_ok _).mpr rfl

/-! ### `pc_stream_drain_ops`: error paths -/

theorem drain_no_channel {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial)
    (saved_partials : Slice pc.Partial) (out : Slice pc.Sample)
    (hc : st.channel = .None) :
    pc_stream_drain_ops inst os st partials saved_partials out ⦃ r =>
      r.1 = ((-19)#i32, 0#usize, 0#u64, false) ∧ r.2.1 = os ∧ r.2.2.1 = st ∧
        r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧ r.2.2.2.2.2 = out ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem drain_no_variant {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial)
    (saved_partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (hc : st.channel = .Some ch) (hv : st.variant = .None) :
    pc_stream_drain_ops inst os st partials saved_partials out ⦃ r =>
      r.1 = ((-19)#i32, 0#usize, 0#u64, false) ∧ r.2.1 = os ∧ r.2.2.1 = st ∧
        r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧ r.2.2.2.2.2 = out ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc, hv]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem drain_no_mapping {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial)
    (saved_partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (hc : st.channel = .Some ch)
    (hv : st.variant = .Some v) (haddr : st.mapping.address = 0#usize) :
    pc_stream_drain_ops inst os st partials saved_partials out ⦃ r =>
      r.1 = ((-19)#i32, 0#usize, 0#u64, false) ∧ r.2.1 = os ∧ r.2.2.1 = st ∧
        r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧ r.2.2.2.2.2 = out ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc, hv, haddr]
  simp only [reduceCtorEq, ite_true]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem drain_small_buf {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial)
    (saved_partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (hc : st.channel = .Some ch)
    (hv : st.variant = .Some v) (haddr : st.mapping.address ≠ 0#usize)
    (hbs : st.buf_size.val < 32) :
    pc_stream_drain_ops inst os st partials saved_partials out ⦃ r =>
      r.1 = ((-19)#i32, 0#usize, 0#u64, false) ∧ r.2.1 = os ∧ r.2.2.1 = st ∧
        r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧ r.2.2.2.2.2 = out ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc, hv]
  have hne : (st.mapping.address = 0#usize) = false := by
    by_cases h : st.mapping.address = 0#usize
    · exact absurd h haddr
    · simp [h]
  simp only [hne, ite_false]
  have hlt : st.buf_size < 32#u64 := (UScalar.lt_equiv _ _).mpr (by simpa using hbs)
  simp only [hlt, ite_true]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem drain_pm_update_err {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial)
    (saved_partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (err : I32)
    (hc : st.channel = .Some ch) (hv : st.variant = .Some v)
    (haddr : st.mapping.address ≠ 0#usize) (hbs : ¬ st.buf_size < 32#u64)
    (herr : err ≠ 0#i32)
    (hpm : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_update o prof
        { consumed := 0#u64, update := 1#u8, wait := 1#u8, available := 0#u64,
          request := 1#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = err ⦄) :
    pc_stream_drain_ops inst os st partials saved_partials out ⦃ r =>
      r.1.1 = err ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧
        r.2.2.2.2.2 = out ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc, hv]
  have hne : (st.mapping.address = 0#usize) = false := by
    by_cases h : st.mapping.address = 0#usize
    · exact absurd h haddr
    · simp [h]
  simp only [hne, ite_false, hbs, ite_false]
  apply spec_bind (client_profiler_eq st.root) ?_
  intro _ hp
  subst hp
  apply spec_bind cursor_empty_eq ?_
  intro _ hcur
  subst hcur
  apply spec_bind (hpm os (profiler_ops.RmIds.mk st.root.fd st.root.client
    counter_ops.SUB counter_ops.PROFILER_OBJ)) ?_
  intro y hrc
  obtain ⟨rc, os1, cursor1⟩ := y
  have hrc' : rc = err := hrc
  show (if (rc != 0#i32) = true then
      ok ((rc, 0#usize, 0#u64, false), os1, st, partials, saved_partials, out)
      else _) ⦃ r =>
    r.1.1 = err ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
      r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧
      r.2.2.2.2.2 = out ⦄
  rw [show (rc != 0#i32) = true from by rw [hrc']; exact bne_iff_ne.mpr herr]
  simp only [ite_true]
  exact (spec_ok _).mpr ⟨hrc', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem drain_overflow_ack {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial)
    (saved_partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (avail0 : U64)
    (hc : st.channel = .Some ch) (hv : st.variant = .Some v)
    (haddr : st.mapping.address ≠ 0#usize) (hbs : ¬ st.buf_size < 32#u64)
    (hpm_probe : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_update o prof
        { consumed := 0#u64, update := 1#u8, wait := 1#u8, available := 0#u64,
          request := 1#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ∧ r.2.2.overflow = 1#u8 ∧ r.2.2.available = avail0 ⦄)
    (hpm_ack : ∀ (o : O) (a1 : U64),
      inst.pm_update o (profiler_ops.RmIds.mk st.root.fd st.root.client
        counter_ops.SUB counter_ops.PROFILER_OBJ)
        { consumed := a1, update := 0#u8, wait := 0#u8, available := 0#u64,
          request := 0#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ⦄) :
    pc_stream_drain_ops inst os st partials saved_partials out ⦃ r =>
      r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 1#u64 ∧ r.1.2.2.2 = true ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc, hv]
  have hne : (st.mapping.address = 0#usize) = false := by
    by_cases h : st.mapping.address = 0#usize
    · exact absurd h haddr
    · simp [h]
  simp only [hne, ite_false, hbs, ite_false]
  apply spec_bind (client_profiler_eq st.root) ?_
  intro _ hp
  subst hp
  apply spec_bind cursor_empty_eq ?_
  intro _ hcur
  subst hcur
  apply spec_bind (hpm_probe os (profiler_ops.RmIds.mk st.root.fd st.root.client
    counter_ops.SUB counter_ops.PROFILER_OBJ)) ?_
  intro y hprobe
  obtain ⟨rc, os1, cursor1⟩ := y
  have hrc0 : rc = 0#i32 := hprobe.1
  have hover : cursor1.overflow = 1#u8 := hprobe.2.1
  have havail : cursor1.available = avail0 := hprobe.2.2
  show ((if (rc != 0#i32) = true then _ else
      if (cursor1.overflow != 0#u8) = true then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 1#u64 ∧ r.1.2.2.2 = true ⦄
  rw [show (rc != 0#i32) = false from by rw [hrc0]; decide]
  simp only [ite_false]
  rw [show (cursor1.overflow != 0#u8) = true from by rw [hover]; decide]
  simp only [ite_true]
  apply spec_bind (reset_partials_len partials) ?_
  intro partials1 _
  by_cases hav : cursor1.available > st.buf_size
  · simp only [hav, ite_true, bind_ok]
    apply spec_bind (u64_mod_spec st.buf_size 32#u64 (by decide)) ?_
    intro i hi
    apply spec_bind (u64_sub_spec st.buf_size i (by rw [hi.1]; exact Nat.mod_le _ _)) ?_
    intro avail1 hsub
    by_cases hnz : (avail1 != 0#u64) = true
    · rw [hnz]
      simp only [ite_true]
      apply spec_bind (hpm_ack os1 avail1) ?_
      intro y hark
      obtain ⟨arc, os2, _⟩ := y
      have harc0 : arc = 0#i32 := hark
      show ((if (arc != 0#i32) = true then _ else _) :
        RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
          (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
        r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 1#u64 ∧ r.1.2.2.2 = true ⦄
      rw [show (arc != 0#i32) = false from by rw [harc0]; decide]
      first
        | simp only [ite_false]
        | skip
      apply spec_bind (advance_get_spec st.get avail1 st.buf_size) ?_
      intro _ _
      exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl⟩
    · have hzero : avail1 = 0#u64 := by
        by_cases hh : avail1 = 0#u64
        · exact hh
        · exfalso; exact hnz (by simp [hh])
      rw [hzero]
      simp only [show ((0#u64 : U64) != 0#u64) = false from by decide, ite_false]
      exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hav, ite_false, bind_ok]
    apply spec_bind (u64_mod_spec cursor1.available 32#u64 (by decide)) ?_
    intro i hi
    apply spec_bind (u64_sub_spec cursor1.available i (by rw [hi.1]; exact Nat.mod_le _ _)) ?_
    intro avail1 hsub
    by_cases hnz : (avail1 != 0#u64) = true
    · rw [hnz]
      simp only [ite_true]
      apply spec_bind (hpm_ack os1 avail1) ?_
      intro y hark
      obtain ⟨arc, os2, _⟩ := y
      have harc0 : arc = 0#i32 := hark
      show ((if (arc != 0#i32) = true then _ else _) :
        RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
          (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
        r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 1#u64 ∧ r.1.2.2.2 = true ⦄
      rw [show (arc != 0#i32) = false from by rw [harc0]; decide]
      first
        | simp only [ite_false]
        | skip
      apply spec_bind (advance_get_spec st.get avail1 st.buf_size) ?_
      intro _ _
      exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl⟩
    · have hzero : avail1 = 0#u64 := by
        by_cases hh : avail1 = 0#u64
        · exact hh
        · exfalso; exact hnz (by simp [hh])
      rw [hzero]
      simp only [show ((0#u64 : U64) != 0#u64) = false from by decide, ite_false]
      exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl⟩

theorem drain_overflow_ack_err {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial)
    (saved_partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (avail0 : U64) (arc0 : I32)
    (hc : st.channel = .Some ch) (hv : st.variant = .Some v)
    (haddr : st.mapping.address ≠ 0#usize) (hbs : ¬ st.buf_size < 32#u64)
    (herr : arc0 ≠ 0#i32) (h32 : 32 ≤ avail0.val)
    (hpm_probe : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_update o prof
        { consumed := 0#u64, update := 1#u8, wait := 1#u8, available := 0#u64,
          request := 1#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ∧ r.2.2.overflow = 1#u8 ∧ r.2.2.available = avail0 ⦄)
    (hpm_ack : ∀ (o : O) (a1 : U64),
      inst.pm_update o (profiler_ops.RmIds.mk st.root.fd st.root.client
        counter_ops.SUB counter_ops.PROFILER_OBJ)
        { consumed := a1, update := 0#u8, wait := 0#u8, available := 0#u64,
          request := 0#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = arc0 ⦄) :
    pc_stream_drain_ops inst os st partials saved_partials out ⦃ r =>
      r.1.1 = arc0 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 1#u64 ∧ r.1.2.2.2 = true ∧
        r.2.2.1.get = st.get ∧ r.2.2.1.overflow_seen = true ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc, hv]
  have hne : (st.mapping.address = 0#usize) = false := by
    by_cases h : st.mapping.address = 0#usize
    · exact absurd h haddr
    · simp [h]
  simp only [hne, ite_false, hbs, ite_false]
  apply spec_bind (client_profiler_eq st.root) ?_
  intro _ hp
  subst hp
  apply spec_bind cursor_empty_eq ?_
  intro _ hcur
  subst hcur
  apply spec_bind (hpm_probe os (profiler_ops.RmIds.mk st.root.fd st.root.client
    counter_ops.SUB counter_ops.PROFILER_OBJ)) ?_
  intro y hprobe
  obtain ⟨rc, os1, cursor1⟩ := y
  have hrc0 : rc = 0#i32 := hprobe.1
  have hover : cursor1.overflow = 1#u8 := hprobe.2.1
  have havail : cursor1.available = avail0 := hprobe.2.2
  show ((if (rc != 0#i32) = true then _ else
      if (cursor1.overflow != 0#u8) = true then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = arc0 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 1#u64 ∧ r.1.2.2.2 = true ∧
      r.2.2.1.get = st.get ∧ r.2.2.1.overflow_seen = true ⦄
  rw [show (rc != 0#i32) = false from by rw [hrc0]; decide]
  simp only [ite_false]
  rw [show (cursor1.overflow != 0#u8) = true from by rw [hover]; decide]
  simp only [ite_true]
  apply spec_bind (reset_partials_len partials) ?_
  intro partials1 _
  by_cases hav : cursor1.available > st.buf_size
  · simp only [hav, ite_true, bind_ok]
    apply spec_bind (u64_mod_spec st.buf_size 32#u64 (by decide)) ?_
    intro i hi
    apply spec_bind (u64_sub_spec st.buf_size i (by rw [hi.1]; exact Nat.mod_le _ _)) ?_
    intro avail1 hsub
    by_cases hnz : (avail1 != 0#u64) = true
    · rw [hnz]
      simp only [ite_true]
      apply spec_bind (hpm_ack os1 avail1) ?_
      intro y hark
      obtain ⟨arc, os2, _⟩ := y
      have harc0 : arc = arc0 := hark
      show ((if (arc != 0#i32) = true then _ else _) :
        RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
          (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
        r.1.1 = arc0 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 1#u64 ∧ r.1.2.2.2 = true ∧
          r.2.2.1.get = st.get ∧ r.2.2.1.overflow_seen = true ⦄
      rw [show (arc != 0#i32) = true from by rw [harc0]; exact bne_iff_ne.mpr herr]
      first
        | simp only [ite_true]
        | skip
      exact (spec_ok _).mpr ⟨harc0, rfl, rfl, rfl, rfl, rfl⟩
    · exfalso
      have hav1 : avail1.val = st.buf_size.val - i.val := hsub
      have hi1 : i.val = st.buf_size.val % 32 := hi.1
      rw [hi1] at hav1
      have hbs32 : 32 ≤ st.buf_size.val := by
        by_contra hlt
        rw [not_le] at hlt
        exact hbs hlt
      have hne : avail1 ≠ 0#u64 := by
        intro h
        have hv := congrArg (fun x : U64 => x.val) h
        rw [hav1] at hv
        have hlt : st.buf_size.val % 32 < 32 := Nat.mod_lt _ (by decide)
        have hv0 : (0#u64 : U64).val = 0 := rfl
        rw [hv0] at hv
        omega
      exact hnz (bne_iff_ne.mpr hne)
  · simp only [hav, ite_false, bind_ok]
    apply spec_bind (u64_mod_spec cursor1.available 32#u64 (by decide)) ?_
    intro i hi
    apply spec_bind (u64_sub_spec cursor1.available i (by rw [hi.1]; exact Nat.mod_le _ _)) ?_
    intro avail1 hsub
    by_cases hnz : (avail1 != 0#u64) = true
    · rw [hnz]
      simp only [ite_true]
      apply spec_bind (hpm_ack os1 avail1) ?_
      intro y hark
      obtain ⟨arc, os2, _⟩ := y
      have harc0 : arc = arc0 := hark
      show ((if (arc != 0#i32) = true then _ else _) :
        RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
          (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
        r.1.1 = arc0 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 1#u64 ∧ r.1.2.2.2 = true ∧
          r.2.2.1.get = st.get ∧ r.2.2.1.overflow_seen = true ⦄
      rw [show (arc != 0#i32) = true from by rw [harc0]; exact bne_iff_ne.mpr herr]
      first
        | simp only [ite_true]
        | skip
      exact (spec_ok _).mpr ⟨harc0, rfl, rfl, rfl, rfl, rfl⟩
    · exfalso
      have hav1 : avail1.val = cursor1.available.val - i.val := hsub
      have hi1 : i.val = cursor1.available.val % 32 := hi.1
      rw [hi1, havail] at hav1
      have hne : avail1 ≠ 0#u64 := by
        intro h
        have hv := congrArg (fun x : U64 => x.val) h
        rw [hav1] at hv
        have hlt : avail0.val % 32 < 32 := Nat.mod_lt _ (by decide)
        have hv0 : (0#u64 : U64).val = 0 := rfl
        rw [hv0] at hv
        omega
      exact hnz (bne_iff_ne.mpr hne)

theorem disarm_block_spec {O : Type} (inst : PcStreamOs O) (os : O)
    (prof : profiler_ops.RmIds) (v : pma.Variant)
    (hdisarm : ∀ (o : O) (prof : profiler_ops.RmIds) (i : U32),
      inst.pc_disarm o prof counter_ops.BOUNDS i ⦃ r => r.1 = 0#i32 ⦄) :
    (do let i ← pc_disarm_gr_offset v
        let (rc, os2) ← inst.pc_disarm os prof counter_ops.BOUNDS i
        let i1 ← if 0#i32 = 0#i32 then ok rc else ok 0#i32
        ok (os2, i1)) ⦃ r => r.2 = 0#i32 ⦄ := by
  apply spec_bind (disarm_spec v) ?_
  intro i _
  apply spec_bind (hdisarm os prof i) ?_
  intro y hrc
  obtain ⟨rc, os2⟩ := y
  have hrc0 : rc = 0#i32 := hrc
  subst hrc0
  show ((let (rc, os2) := (0#i32, os2)
    do
    let i1 ← if (0#i32 = 0#i32) then ok rc else ok 0#i32
    ok (os2, i1)) : RustM (O × I32)) ⦃ r => r.2 = 0#i32 ⦄
  simp only [show ((0#i32 : I32) = 0#i32) = true from by decide, ite_true, bind_ok]
  exact (spec_ok _).mpr rfl

theorem stop_block_spec {O : Type} (inst : PcStreamOs O) (os1 : O)
    (prof : profiler_ops.RmIds) (ch : U32) (err : I32) (herr : err = 0#i32)
    (hstop : ∀ (o : O) (prof : profiler_ops.RmIds) (c : U32),
      inst.pm_stop_pc o prof c ⦃ r => r.1 = 0#i32 ⦄) :
    (do let (rc, os3) ← inst.pm_stop_pc os1 prof ch
        let i ← if err = 0#i32 then ok rc else ok err
        ok (os3, i)) ⦃ r => r.2 = 0#i32 ⦄ := by
  apply spec_bind (hstop os1 prof ch) ?_
  intro y hrc
  obtain ⟨rc, os3⟩ := y
  have hrc0 : rc = 0#i32 := hrc
  subst hrc0
  subst herr
  show ((let (rc, os3) := (0#i32, os3)
    do
    let i ← if (0#i32 = 0#i32) then ok rc else ok 0#i32
    ok (os3, i)) : RustM (O × I32)) ⦃ r => r.2 = 0#i32 ⦄
  simp only [show ((0#i32 : I32) = 0#i32) = true from by decide, ite_true, bind_ok]
  exact (spec_ok _).mpr rfl

theorem unmap_block_spec {O : Type} (inst : PcStreamOs O) (os2 : O)
    (root : profiler_ops.RmIds) (fd : I32) (m : profiler_ops.MapState)
    (err1 : I32) (herr1 : err1 = 0#i32)
    (hunmap : ∀ (o : O) (root : profiler_ops.RmIds) (fd : I32) (m : profiler_ops.MapState),
      inst.rm_unmap o root fd m ⦃ r => r.1 = 0#i32 ⦄) :
    (do let (rc, os4, _) ← inst.rm_unmap os2 root fd m
        let i ← if err1 = 0#i32 then ok rc else ok err1
        ok (os4, i)) ⦃ r => r.2 = 0#i32 ⦄ := by
  apply spec_bind (hunmap os2 root fd m) ?_
  intro y hrc
  obtain ⟨rc, os4, cursor2⟩ := y
  have hrc0 : rc = 0#i32 := hrc
  subst hrc0
  subst herr1
  show ((let (rc, os4, _) := (0#i32, os4, cursor2)
    do
    let i ← if (0#i32 = 0#i32) then ok rc else ok 0#i32
    ok (os4, i)) : RustM (O × I32)) ⦃ r => r.2 = 0#i32 ⦄
  simp only [show ((0#i32 : I32) = 0#i32) = true from by decide, ite_true, bind_ok]
  exact (spec_ok _).mpr rfl

theorem free_block_spec {O : Type} (inst : PcStreamOs O) (os3 : O)
    (root : profiler_ops.RmIds) (err2 : I32) (herr2 : err2 = 0#i32)
    (hfree : ∀ (o : O) (root : profiler_ops.RmIds),
      inst.rm_free o root ⦃ r => r.1 = 0#i32 ⦄) :
    (do let (rc, os5) ← inst.rm_free os3 root
        let i ← if err2 = 0#i32 then ok rc else ok err2
        ok (os5, i)) ⦃ r => r.2 = 0#i32 ⦄ := by
  apply spec_bind (hfree os3 root) ?_
  intro y hrc
  obtain ⟨rc, os5⟩ := y
  have hrc0 : rc = 0#i32 := hrc
  subst hrc0
  subst herr2
  show ((let (rc, os5) := (0#i32, os5)
    do
    let i ← if (0#i32 = 0#i32) then ok rc else ok 0#i32
    ok (os5, i)) : RustM (O × I32)) ⦃ r => r.2 = 0#i32 ⦄
  simp only [show ((0#i32 : I32) = 0#i32) = true from by decide, ite_true, bind_ok]
  exact (spec_ok _).mpr rfl

theorem close_streaming_some {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (v : pma.Variant) (ch : U32)
    (hstream : st.streaming = true) (hvar : st.variant = .Some v)
    (hch : st.channel = .Some ch)
    (hdisarm : ∀ (o : O) (prof : profiler_ops.RmIds) (i : U32),
      inst.pc_disarm o prof counter_ops.BOUNDS i ⦃ r => r.1 = 0#i32 ⦄)
    (hstop : ∀ (o : O) (prof : profiler_ops.RmIds) (c : U32),
      inst.pm_stop_pc o prof c ⦃ r => r.1 = 0#i32 ⦄)
    (hunmap : ∀ (o : O) (root : profiler_ops.RmIds) (fd : I32) (m : profiler_ops.MapState),
      inst.rm_unmap o root fd m ⦃ r => r.1 = 0#i32 ⦄)
    (hfree : ∀ (o : O) (root : profiler_ops.RmIds),
      inst.rm_free o root ⦃ r => r.1 = 0#i32 ⦄)
    (hclose : ∀ (o : O) (fd gpu mfd : I32), inst.close_fds o fd gpu mfd ⦃ _ => True ⦄) :
    pc_stream_close_ops inst os st ⦃ r =>
      r.2.2.streaming = false ∧ r.2.2.buf_size = 0#u64 ∧
        r.2.2.channel = .None ∧ r.2.2.variant = .None ∧ r.2.2.get = 0#u64 ⦄ := by
  unfold pc_stream_close_ops
  apply spec_bind (client_profiler_eq st.root) ?_
  intro prof hp
  subst hp
  rw [hstream, hvar]
  split
  · split
    · exfalso; simp at ‹core.option.Option.Some v = none›
    · rename_i x hv
      obtain rfl : v = x := by injection hv
      apply spec_bind (disarm_block_spec inst os (profiler_ops.RmIds.mk st.root.fd st.root.client counter_ops.SUB counter_ops.PROFILER_OBJ) v hdisarm) ?_
      intro y herr
      obtain ⟨os1, err⟩ := y
      have herr0 : err = 0#i32 := herr
      rw [hch]
      split
      · exfalso; simp at ‹core.option.Option.Some ch = none›
      · rename_i x hv
        obtain rfl : ch = x := by injection hv
        apply spec_bind (stop_block_spec inst os1 (profiler_ops.RmIds.mk st.root.fd st.root.client counter_ops.SUB counter_ops.PROFILER_OBJ) ch err herr0 hstop) ?_
        intro y herr1
        obtain ⟨os2, err1⟩ := y
        have herr1' : err1 = 0#i32 := herr1
        by_cases hadd : (st.mapping.address != 0#usize) = true
        · simp only [hadd, ite_true, bind_ok]
          apply spec_bind (unmap_block_spec inst os2 st.root st.map_fd st.mapping err1 herr1' hunmap) ?_
          intro y herr2
          obtain ⟨os3, err2⟩ := y
          have herr2' : err2 = 0#i32 := herr2
          by_cases hfd : st.root.fd ≥ 3#i32
          · simp only [hfd, ite_true, bind_ok]
            by_cases hcl : (st.root.client != 0#u32) = true
            · simp only [hcl, eq_self_iff_true, ite_true, bind_ok]
              apply spec_bind (free_block_spec inst os3 st.root err2 herr2' hfree) ?_
              intro y herr3
              obtain ⟨os4, err3⟩ := y
              apply spec_bind (hclose os4 st.root.fd st.gpu st.map_fd) ?_
              intro os5 _
              apply spec_bind empty_spec_full ?_
              intro state1 hs
              exact (spec_ok _).mpr ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
            · simp only [hcl, Bool.false_eq_true, ite_false, bind_ok]
              apply spec_bind (hclose os3 st.root.fd st.gpu st.map_fd) ?_
              intro os5 _
              apply spec_bind empty_spec_full ?_
              intro state1 hs
              exact (spec_ok _).mpr ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          · simp only [hfd, ite_false, bind_ok]
            apply spec_bind (hclose os3 st.root.fd st.gpu st.map_fd) ?_
            intro os5 _
            apply spec_bind empty_spec_full ?_
            intro state1 hs
            exact (spec_ok _).mpr ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
        · simp only [hadd, Bool.false_eq_true, ite_false, bind_ok]
          by_cases hfd : st.root.fd ≥ 3#i32
          · simp only [hfd, ite_true, bind_ok]
            by_cases hcl : (st.root.client != 0#u32) = true
            · simp only [hcl, eq_self_iff_true, ite_true, bind_ok]
              apply spec_bind (free_block_spec inst os2 st.root err1 herr1' hfree) ?_
              intro y herr3
              obtain ⟨os4, err3⟩ := y
              apply spec_bind (hclose os4 st.root.fd st.gpu st.map_fd) ?_
              intro os5 _
              apply spec_bind empty_spec_full ?_
              intro state1 hs
              exact (spec_ok _).mpr ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
            · simp only [hcl, Bool.false_eq_true, ite_false, bind_ok]
              apply spec_bind (hclose os2 st.root.fd st.gpu st.map_fd) ?_
              intro os5 _
              apply spec_bind empty_spec_full ?_
              intro state1 hs
              exact (spec_ok _).mpr ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          · simp only [hfd, ite_false, bind_ok]
            apply spec_bind (hclose os2 st.root.fd st.gpu st.map_fd) ?_
            intro os5 _
            apply spec_bind empty_spec_full ?_
            intro state1 hs
            exact (spec_ok _).mpr ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · exfalso; exact absurd rfl ‹¬true = true›

theorem close_already_closed {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState)
    (hstream : st.streaming = false) (hch : st.channel = .None)
    (hunmap : ∀ (o : O) (root : profiler_ops.RmIds) (fd : I32) (m : profiler_ops.MapState),
      inst.rm_unmap o root fd m ⦃ r => r.1 = 0#i32 ⦄)
    (hfree : ∀ (o : O) (root : profiler_ops.RmIds),
      inst.rm_free o root ⦃ r => r.1 = 0#i32 ⦄)
    (hclose : ∀ (o : O) (fd gpu mfd : I32), inst.close_fds o fd gpu mfd ⦃ _ => True ⦄) :
    pc_stream_close_ops inst os st ⦃ r =>
      r.2.2.streaming = false ∧ r.2.2.buf_size = 0#u64 ∧
        r.2.2.channel = .None ∧ r.2.2.variant = .None ∧ r.2.2.get = 0#u64 ⦄ := by
  unfold pc_stream_close_ops
  apply spec_bind (client_profiler_eq st.root) ?_
  intro _ hp
  subst hp
  rw [hstream, hch]
  simp only [Bool.false_eq_true, ite_false, bind_ok]
  show ((do
    let (os3, err2) ←
      if (st.mapping.address != 0#usize) = true then
        do
        let (rc, os4, _) ← inst.rm_unmap os st.root st.map_fd st.mapping
        let i ← if 0#i32 = 0#i32 then ok rc else ok 0#i32
        ok (os4, i)
      else ok (os, 0#i32)
    let (os4, err3) ←
      if st.root.fd ≥ 3#i32 then
          if (st.root.client != 0#u32) = true then do
            let (rc, os5) ← inst.rm_free os3 st.root
            let i ← if err2 = 0#i32 then ok rc else ok err2
            ok (os5, i)
          else ok (os3, err2)
        else ok (os3, err2)
    let os5 ← inst.close_fds os4 st.root.fd st.gpu st.map_fd
    let state1 ← PcStreamState.empty
    ok (err3, os5, state1)) :
    RustM (I32 × O × PcStreamState)) ⦃ r =>
    r.2.2.streaming = false ∧ r.2.2.buf_size = 0#u64 ∧
      r.2.2.channel = .None ∧ r.2.2.variant = .None ∧ r.2.2.get = 0#u64 ⦄
  by_cases hadd : (st.mapping.address != 0#usize) = true
  · simp only [hadd, ite_true]
    apply spec_bind (unmap_block_spec inst os st.root st.map_fd st.mapping 0#i32 rfl hunmap) ?_
    intro y herr2
    obtain ⟨os3, err2⟩ := y
    have herr2' : err2 = 0#i32 := herr2
    by_cases hfd : st.root.fd ≥ 3#i32
    · simp only [hfd, ite_true, bind_ok]
      by_cases hcl : (st.root.client != 0#u32) = true
      · simp only [hcl, eq_self_iff_true, ite_true, bind_ok]
        apply spec_bind (free_block_spec inst os3 st.root err2 herr2' hfree) ?_
        intro y herr3
        obtain ⟨os4, err3⟩ := y
        apply spec_bind (hclose os4 st.root.fd st.gpu st.map_fd) ?_
        intro os5 _
        apply spec_bind empty_spec_full ?_
        intro state1 hs
        exact (spec_ok _).mpr ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      · simp only [hcl, Bool.false_eq_true, ite_false, bind_ok]
        apply spec_bind (hclose os3 st.root.fd st.gpu st.map_fd) ?_
        intro os5 _
        apply spec_bind empty_spec_full ?_
        intro state1 hs
        exact (spec_ok _).mpr ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · simp only [hfd, ite_false, bind_ok]
      apply spec_bind (hclose os3 st.root.fd st.gpu st.map_fd) ?_
      intro os5 _
      apply spec_bind empty_spec_full ?_
      intro state1 hs
      exact (spec_ok _).mpr ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · simp only [hadd, Bool.false_eq_true, ite_false]
    show ((do
      let (os3, err2) ← ok (os, 0#i32)
      let (os4, err3) ←
        if st.root.fd ≥ 3#i32 then
            if (st.root.client != 0#u32) = true then do
              let (rc, os5) ← inst.rm_free os3 st.root
              let i ← if err2 = 0#i32 then ok rc else ok err2
              ok (os5, i)
            else ok (os3, err2)
          else ok (os3, err2)
      let os5 ← inst.close_fds os4 st.root.fd st.gpu st.map_fd
      let state1 ← PcStreamState.empty
      ok (err3, os5, state1)) :
      RustM (I32 × O × PcStreamState)) ⦃ r =>
      r.2.2.streaming = false ∧ r.2.2.buf_size = 0#u64 ∧
        r.2.2.channel = .None ∧ r.2.2.variant = .None ∧ r.2.2.get = 0#u64 ⦄
    by_cases hfd : st.root.fd ≥ 3#i32
    · simp only [hfd, ite_true, bind_ok]
      by_cases hcl : (st.root.client != 0#u32) = true
      · simp only [hcl, eq_self_iff_true, ite_true, bind_ok]
        apply spec_bind (free_block_spec inst os st.root 0#i32 rfl hfree) ?_
        intro y herr3
        obtain ⟨os4, err3⟩ := y
        apply spec_bind (hclose os4 st.root.fd st.gpu st.map_fd) ?_
        intro os5 _
        apply spec_bind empty_spec_full ?_
        intro state1 hs
        exact (spec_ok _).mpr ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      · simp only [hcl, Bool.false_eq_true, ite_false, bind_ok]
        apply spec_bind (hclose os st.root.fd st.gpu st.map_fd) ?_
        intro os5 _
        apply spec_bind empty_spec_full ?_
        intro state1 hs
        exact (spec_ok _).mpr ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · simp only [hfd, ite_false, bind_ok]
      apply spec_bind (hclose os st.root.fd st.gpu st.map_fd) ?_
      intro os5 _
      apply spec_bind empty_spec_full ?_
      intro state1 hs
      exact (spec_ok _).mpr ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
theorem drain_avail_zero {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial)
    (saved_partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (avail0 : U64)
    (hc : st.channel = .Some ch) (hv : st.variant = .Some v)
    (haddr : st.mapping.address ≠ 0#usize) (hbs : ¬ st.buf_size < 32#u64)
    (hpm : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_update o prof
        { consumed := 0#u64, update := 1#u8, wait := 1#u8, available := 0#u64,
          request := 1#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ∧ r.2.2.overflow = 0#u8 ∧ r.2.2.available = avail0 ⦄)
    (h32 : avail0.val < 32) :
    pc_stream_drain_ops inst os st partials saved_partials out ⦃ r =>
      r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧
        r.2.2.2.2.2 = out ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc, hv]
  have hne : (st.mapping.address = 0#usize) = false := by
    by_cases h : st.mapping.address = 0#usize
    · exact absurd h haddr
    · simp [h]
  simp only [hne, ite_false, hbs, ite_false]
  apply spec_bind (client_profiler_eq st.root) ?_
  intro _ hp
  subst hp
  apply spec_bind cursor_empty_eq ?_
  intro _ hcur
  subst hcur
  apply spec_bind (hpm os (profiler_ops.RmIds.mk st.root.fd st.root.client
    counter_ops.SUB counter_ops.PROFILER_OBJ)) ?_
  intro y hprobe
  obtain ⟨rc, os1, cursor1⟩ := y
  have hrc0 : rc = 0#i32 := hprobe.1
  have hover0 : cursor1.overflow = 0#u8 := hprobe.2.1
  have havail : cursor1.available = avail0 := hprobe.2.2
  show ((if (rc != 0#i32) = true then _ else
      if (cursor1.overflow != 0#u8) = true then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
      r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧
      r.2.2.2.2.2 = out ⦄
  rw [show (rc != 0#i32) = false from by rw [hrc0]; decide]
  first
    | simp only [ite_false]
    | skip
  rw [show (cursor1.overflow != 0#u8) = false from by rw [hover0]; decide]
  first
    | simp only [ite_false]
    | skip
  apply spec_bind (u64_mod_spec cursor1.available 32#u64 (by decide)) ?_
  intro i hi
  have hi_eq : i = avail0 := by
    apply UScalar.val_eq_imp_iff.mpr
    rw [hi.1, havail]
    exact Nat.mod_eq_of_lt h32
  apply spec_bind (u64_sub_spec cursor1.available i (by rw [hi.1]; exact Nat.mod_le _ _)) ?_
  intro avail hsub
  have hav0 : avail = 0#u64 := by
    apply UScalar.val_eq_imp_iff.mpr
    rw [hsub, hi_eq, havail]
    simp
  show ((if avail = 0#u64 then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
      r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧
      r.2.2.2.2.2 = out ⦄
  rw [hav0]
  simp only [show ((0#u64 : U64) = 0#u64) = true from by decide, ite_true]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem drain_small_out {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial)
    (saved_partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (avail0 : U64)
    (hc : st.channel = .Some ch) (hv : st.variant = .Some v)
    (haddr : st.mapping.address ≠ 0#usize) (hbs : ¬ st.buf_size < 32#u64)
    (hpm : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_update o prof
        { consumed := 0#u64, update := 1#u8, wait := 1#u8, available := 0#u64,
          request := 1#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ∧ r.2.2.overflow = 0#u8 ∧ r.2.2.available = avail0 ⦄)
    (h32 : 32 ≤ avail0.val) (hout : out.len < 4#usize) :
    pc_stream_drain_ops inst os st partials saved_partials out ⦃ r =>
      r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧
        r.2.2.2.2.2 = out ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc, hv]
  have hne : (st.mapping.address = 0#usize) = false := by
    by_cases h : st.mapping.address = 0#usize
    · exact absurd h haddr
    · simp [h]
  simp only [hne, ite_false, hbs, ite_false]
  apply spec_bind (client_profiler_eq st.root) ?_
  intro _ hp
  subst hp
  apply spec_bind cursor_empty_eq ?_
  intro _ hcur
  subst hcur
  apply spec_bind (hpm os (profiler_ops.RmIds.mk st.root.fd st.root.client
    counter_ops.SUB counter_ops.PROFILER_OBJ)) ?_
  intro y hprobe
  obtain ⟨rc, os1, cursor1⟩ := y
  have hrc0 : rc = 0#i32 := hprobe.1
  have hover0 : cursor1.overflow = 0#u8 := hprobe.2.1
  have havail : cursor1.available = avail0 := hprobe.2.2
  show ((if (rc != 0#i32) = true then _ else
      if (cursor1.overflow != 0#u8) = true then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
      r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧
      r.2.2.2.2.2 = out ⦄
  rw [show (rc != 0#i32) = false from by rw [hrc0]; decide]
  first
    | simp only [ite_false]
    | skip
  rw [show (cursor1.overflow != 0#u8) = false from by rw [hover0]; decide]
  first
    | simp only [ite_false]
    | skip
  apply spec_bind (u64_mod_spec cursor1.available 32#u64 (by decide)) ?_
  intro i hi
  apply spec_bind (u64_sub_spec cursor1.available i (by rw [hi.1]; exact Nat.mod_le _ _)) ?_
  intro avail hsub
  have hav_ne : avail ≠ 0#u64 := by
    intro h
    have hv : avail.val = (0#u64).val := congrArg (fun x : U64 => x.val) h
    have hvv : avail.val = avail0.val - avail0.val % (32#u64).val := by rw [hsub, hi.1, havail]
    rw [hvv] at hv
    have hlt : avail0.val % (32#u64).val < (32#u64).val := Nat.mod_lt _ (by decide)
    have hz : (0#u64 : U64).val = 0 := rfl
    have h32v : (32#u64 : U64).val = 32 := rfl
    rw [hz] at hv
    rw [h32v] at hv hlt
    omega
  show ((if avail = 0#u64 then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
      r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧
      r.2.2.2.2.2 = out ⦄
  simp only [show (avail = 0#u64) = false from by simp [hav_ne], ite_false]
  rw [show core.slice.Slice.len out = ok out.len from rfl]
  simp only [bind_ok]
  have hlt : out.len.val < (4#usize).val := by
    have h2 : (4#usize : Usize).val = 4 := rfl
    rw [h2]
    have := (UScalar.lt_equiv _ _).mp hout
    rw [h2] at this
    exact this
  have hlt' : out.len < 4#usize := (UScalar.lt_equiv _ _).mpr hlt
  show ((if out.len < 4#usize then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
      r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧
      r.2.2.2.2.2 = out ⦄
  simp only [hlt', ite_true]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem drain_span_none {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial)
    (saved_partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (avail0 : U64)
    (hc : st.channel = .Some ch) (hv : st.variant = .Some v)
    (haddr : st.mapping.address ≠ 0#usize) (hbs : ¬ st.buf_size < 32#u64)
    (hpm : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_update o prof
        { consumed := 0#u64, update := 1#u8, wait := 1#u8, available := 0#u64,
          request := 1#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ∧ r.2.2.overflow = 0#u8 ∧ r.2.2.available = avail0 ⦄)
    (h32 : 32 ≤ avail0.val) (hout : 4#usize ≤ out.len)
    (hget : st.get.val ≥ st.buf_size.val) :
    pc_stream_drain_ops inst os st partials saved_partials out ⦃ r =>
      r.1.1 = (-71)#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧
        r.2.2.2.2.2 = out ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc, hv]
  have hne : (st.mapping.address = 0#usize) = false := by
    by_cases h : st.mapping.address = 0#usize
    · exact absurd h haddr
    · simp [h]
  simp only [hne, ite_false, hbs, ite_false]
  apply spec_bind (client_profiler_eq st.root) ?_
  intro _ hp
  subst hp
  apply spec_bind cursor_empty_eq ?_
  intro _ hcur
  subst hcur
  apply spec_bind (hpm os (profiler_ops.RmIds.mk st.root.fd st.root.client
    counter_ops.SUB counter_ops.PROFILER_OBJ)) ?_
  intro y hprobe
  obtain ⟨rc, os1, cursor1⟩ := y
  have hrc0 : rc = 0#i32 := hprobe.1
  have hover0 : cursor1.overflow = 0#u8 := hprobe.2.1
  have havail : cursor1.available = avail0 := hprobe.2.2
  show ((if (rc != 0#i32) = true then _ else
      if (cursor1.overflow != 0#u8) = true then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = (-71)#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
      r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧
      r.2.2.2.2.2 = out ⦄
  rw [show (rc != 0#i32) = false from by rw [hrc0]; decide]
  first
    | simp only [ite_false]
    | skip
  rw [show (cursor1.overflow != 0#u8) = false from by rw [hover0]; decide]
  first
    | simp only [ite_false]
    | skip
  apply spec_bind (u64_mod_spec cursor1.available 32#u64 (by decide)) ?_
  intro i hi
  apply spec_bind (u64_sub_spec cursor1.available i (by rw [hi.1]; exact Nat.mod_le _ _)) ?_
  intro avail hsub
  have hav_ne : avail ≠ 0#u64 := by
    intro h
    have hv : avail.val = (0#u64).val := congrArg (fun x : U64 => x.val) h
    have hvv : avail.val = avail0.val - avail0.val % (32#u64).val := by rw [hsub, hi.1, havail]
    rw [hvv] at hv
    have hlt : avail0.val % (32#u64).val < (32#u64).val := Nat.mod_lt _ (by decide)
    have hz : (0#u64 : U64).val = 0 := rfl
    have h32v : (32#u64 : U64).val = 32 := rfl
    rw [hz] at hv
    rw [h32v] at hv hlt
    omega
  show ((if avail = 0#u64 then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = (-71)#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
      r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧
      r.2.2.2.2.2 = out ⦄
  simp only [show (avail = 0#u64) = false from by simp [hav_ne], ite_false]
  rw [show core.slice.Slice.len out = ok out.len from rfl]
  simp only [bind_ok]
  have hge : (4#usize).val ≤ out.len.val := (UScalar.le_equiv _ _).mp hout
  have hnot : ¬ (out.len < 4#usize) := fun hh => by
    have h1 : out.len.val < (4#usize).val := (UScalar.lt_equiv _ _).mp hh
    omega
  show ((if out.len < 4#usize then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = (-71)#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
      r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2.1 = saved_partials ∧
      r.2.2.2.2.2 = out ⦄
  simp only [hnot, ite_false]
  apply spec_bind (span_get_ge_none st.get avail st.buf_size hget) ?_
  intro o ho
  rw [ho]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem drain_normal_ack_ok {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial)
    (saved_partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (avail0 : U64)
    (hc : st.channel = .Some ch) (hv : st.variant = .Some v)
    (haddr : st.mapping.address ≠ 0#usize) (hbs : ¬ st.buf_size < 32#u64)
    (hpm : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_update o prof
        { consumed := 0#u64, update := 1#u8, wait := 1#u8, available := 0#u64,
          request := 1#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ∧ r.2.2.overflow = 0#u8 ∧ r.2.2.available = avail0 ⦄)
    (h32 : 32 ≤ avail0.val) (hout : 4#usize ≤ out.len)
    (hget : st.get.val < st.buf_size.val) (hav : avail0.val ≤ st.buf_size.val)
    (hsecond : avail0.val - (st.buf_size.val - st.get.val) < 32)
    (hget32 : st.get.val + 32 ≤ st.buf_size.val)
    (hfence : ∀ (o : O), inst.acquire_fence o ⦃ _ => True ⦄)
    (hpm_ack : ∀ (o : O) (a1 : U64),
      inst.pm_update o (profiler_ops.RmIds.mk st.root.fd st.root.client
        counter_ops.SUB counter_ops.PROFILER_OBJ)
        { consumed := a1, update := 0#u8, wait := 0#u8, available := 0#u64,
          request := 0#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ⦄)
    (hread : ∀ (o : O) (b : Usize) (a : U64), inst.read_packet o b a ⦃ _ => True ⦄)
    (hpacket : ∀ (pkt : Array U8 32#usize) (ps : Slice pc.Partial) (b : Bool)
      (t : Array pc.Sample 4#usize),
      pc.packet pkt ps b t ⦃ r => r.2.1.length = ps.length ∧ r.2.2.length = t.length ∧
        (∀ h n, r.1 = .Some (h, n) → n.val ≤ 4) ⦄)
    (hcapmax : out.length + 4 ≤ Usize.max)
    (hso : st.get.val + avail0.val ≤ U64.max)
    (hlen : saved_partials.length = partials.length) :
    pc_stream_drain_ops inst os st partials saved_partials out ⦃ r =>
      r.1.1 = 0#i32 ∧ r.1.2.2.2 = false ∧
        r.2.2.1.get.val < st.buf_size.val ∧
        r.1.2.1.val ≤ out.length ∧
        r.2.2.2.1.length = partials.length ∧ r.2.2.2.2.2.length = out.length ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc, hv]
  have hne : (st.mapping.address = 0#usize) = false := by
    by_cases h : st.mapping.address = 0#usize
    · exact absurd h haddr
    · simp [h]
  simp only [hne, ite_false, hbs, ite_false]
  apply spec_bind (client_profiler_eq st.root) ?_
  intro _ hp
  subst hp
  apply spec_bind cursor_empty_eq ?_
  intro _ hcur
  subst hcur
  apply spec_bind (hpm os (profiler_ops.RmIds.mk st.root.fd st.root.client
    counter_ops.SUB counter_ops.PROFILER_OBJ)) ?_
  intro y hprobe
  obtain ⟨rc, os1, cursor1⟩ := y
  have hrc0 : rc = 0#i32 := hprobe.1
  have hover0 : cursor1.overflow = 0#u8 := hprobe.2.1
  have havail : cursor1.available = avail0 := hprobe.2.2
  show ((if (rc != 0#i32) = true then _ else
      if (cursor1.overflow != 0#u8) = true then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = 0#i32 ∧ r.1.2.2.2 = false ∧
      r.2.2.1.get.val < st.buf_size.val ∧
      r.1.2.1.val ≤ out.length ∧
      r.2.2.2.1.length = partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
  rw [show (rc != 0#i32) = false from by rw [hrc0]; decide]
  first
    | simp only [ite_false]
    | skip
  rw [show (cursor1.overflow != 0#u8) = false from by rw [hover0]; decide]
  first
    | simp only [ite_false]
    | skip
  apply spec_bind (u64_mod_spec cursor1.available 32#u64 (by decide)) ?_
  intro i hi
  apply spec_bind (u64_sub_spec cursor1.available i (by rw [hi.1]; exact Nat.mod_le _ _)) ?_
  intro avail hsub
  have hav_ne : avail ≠ 0#u64 := by
    intro h
    have hv : avail.val = (0#u64).val := congrArg (fun x : U64 => x.val) h
    have hvv : avail.val = avail0.val - avail0.val % (32#u64).val := by rw [hsub, hi.1, havail]
    rw [hvv] at hv
    have hlt : avail0.val % (32#u64).val < (32#u64).val := Nat.mod_lt _ (by decide)
    have hz : (0#u64 : U64).val = 0 := rfl
    have h32v : (32#u64 : U64).val = 32 := rfl
    rw [hz] at hv
    rw [h32v] at hv hlt
    omega
  show ((if avail = 0#u64 then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = 0#i32 ∧ r.1.2.2.2 = false ∧
      r.2.2.1.get.val < st.buf_size.val ∧
      r.1.2.1.val ≤ out.length ∧
      r.2.2.2.1.length = partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
  simp only [show (avail = 0#u64) = false from by simp [hav_ne], ite_false]
  rw [show core.slice.Slice.len out = ok out.len from rfl]
  simp only [bind_ok]
  have hge : (4#usize).val ≤ out.len.val := (UScalar.le_equiv _ _).mp hout
  have hnot : ¬ (out.len < 4#usize) := fun hh => by
    have h1 : out.len.val < (4#usize).val := (UScalar.lt_equiv _ _).mp hh
    omega
  show ((if out.len < 4#usize then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = 0#i32 ∧ r.1.2.2.2 = false ∧
      r.2.2.1.get.val < st.buf_size.val ∧
      r.1.2.1.val ≤ out.length ∧
      r.2.2.2.1.length = partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
  simp only [hnot, ite_false]
  have hav32 : avail.val = avail0.val - avail0.val % 32 := by
    rw [hsub, hi.1, havail]
    have h32v : (32#u64 : U64).val = 32 := rfl
    rw [h32v]
  have hget' : st.get.val < st.buf_size.val := hget
  have hso' : st.get.val + avail.val ≤ U64.max := by omega
  apply spec_bind (span_some_spec st.get avail st.buf_size hget' (by omega)) ?_
  intro o hspan
  obtain ⟨first, second, third, ho, hfs, hfle, hfls, hfo⟩ := hspan
  rw [ho]
  apply spec_bind (hfence os1) ?_
  intro os2 _
  apply spec_bind (is_blackwell_spec v) ?_
  intro bw _
  rw [show core.slice.Slice.len saved_partials = ok saved_partials.len from rfl,
      show core.slice.Slice.len partials = ok partials.len from rfl]
  simp only [bind_ok]
  have hlen' : saved_partials.len = partials.len := by
    apply UScalar.val_eq_imp_iff.mpr
    rw [Slice.len_val, Slice.len_val]; exact hlen
  simp only [massert_ok, hlen', bind_ok, massert_True]
  -- n = min of the two equal lengths; both branches give partials.len
  simp only [show ¬ (partials.len < partials.len) from lt_irrefl _, ite_false, bind_ok]
  -- loop0: snapshot partials into saved_partials (n = partials.len)
  have hplen : partials.len.val ≤ partials.length := by rw [Slice.len_val]
  have hlen1 : partials.len.val ≤ saved_partials.length := by
    rw [Slice.len_val]
    have : partials.length = saved_partials.length := by
      rw [← Slice.len_val, ← Slice.len_val, hlen']
    omega
  apply spec_bind (drain_loop0_spec partials partials.len saved_partials hplen hlen1) ?_
  intro saved1 hsaved1
  have hsaved_len : saved1.length = saved_partials.length := hsaved1.1
  have hsaved_pt : ∀ j : Usize, j.val < partials.len.val →
      saved1.val[j.val]? = partials.val[j.val]? := hsaved1.2
  -- first span: drain_span_packets over `first`
  have hem0 : (0#usize : Usize).val ≤ out.length := Nat.zero_le _
  have hso1 : st.get.val + first.val ≤ U64.max := by omega
  apply spec_bind (drain_span_packets_spec inst os2 st.mapping.address st.get first bw
    partials out 0#usize 0#u64 PC_DRAIN_MAX_PACKETS hread hpacket hem0 hcapmax hso1) ?_
  intro y1 h1
  obtain ⟨c1, partials1, out1, emitted, dropped, budget⟩ := y1
  obtain ⟨hpl_len, hout_len, hem1, hc1mod, hc1le⟩ := h1
  -- second-span is always skipped: second < 32 in both span cases
  have hav_le : avail.val ≤ avail0.val := by rw [hav32]; omega
  have hsecond' : second.val < 32 := by
    have hsv : second.val = avail.val - first.val := by omega
    rcases hfo with hfirst | hfirst
    · rw [hsv, hfirst]; omega
    · rw [hsv, hfirst]; omega
  have hsecond_ge : ¬ (second ≥ 32#u64) := fun hh => by
    have h2 : (32#u64 : U64).val ≤ second.val := (UScalar.le_equiv _ _).mp hh
    have h32v : (32#u64 : U64).val = 32 := rfl
    rw [h32v] at h2; omega
  have hfirst_ge : 32 ≤ first.val := by
    rcases hfo with hfirst | hfirst
    · rw [hfirst]; omega
    · rw [hfirst]; omega
  by_cases hc1 : c1 = first
  · simp only [hc1, eq_self_iff_true, ite_true, hsecond_ge, ite_false, bind_ok]
    show ((let (c1, partials1, out1, emitted, dropped, budget) := (first, partials1, out1, emitted, dropped, budget)
        do
        let (partials2, out2, emitted1, dropped1, c2) ←
          if c1 = first then ok (partials1, out1, emitted, dropped, 0#u64)
            else ok (partials1, out1, emitted, dropped, 0#u64)
        let consumed ← c1 + c2
        if (consumed != 0#u64) = true then do
            let (arc, os3, _) ←
              inst.pm_update os2
                  { fd := st.root.fd, client := st.root.client, parent := counter_ops.SUB,
                    object := counter_ops.PROFILER_OBJ }
                  { consumed := consumed, update := 0#u8, wait := 0#u8, available := 0#u64, request := 0#u8,
                    put := 0#u64, channel := ch, overflow := 0#u8 }
            if (arc != 0#i32) = true then do
                let i2 ← core.slice.Slice.len partials2
                let i3 ← core.slice.Slice.len saved1
                let n1 ← if i2 < i3 then ok i2 else ok i3
                let partials3 ← pc_stream_drain_ops_loop1 partials2 saved1 n1 0#usize
                ok ((arc, 0#usize, 0#u64, false), os3, st, partials3, saved1, out2)
              else do
                let i2 ← advance_get st.get consumed st.buf_size
                ok
                    ((0#i32, emitted1, dropped1, false), os3,
                      { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                        channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                        topology := st.topology, buf_size := st.buf_size, get := i2, streaming := st.streaming,
                        overflow_seen := st.overflow_seen },
                      partials2, saved1, out2)
        else ok ((0#i32, emitted1, dropped1, false), os2, st, partials2, saved1, out2)) :
      RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
        (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
      r.1.1 = 0#i32 ∧ r.1.2.2.2 = false ∧
        r.2.2.1.get.val < st.buf_size.val ∧
        r.1.2.1.val ≤ out.length ∧
        r.2.2.2.1.length = partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
    simp only [eq_self_iff_true, ite_true, bind_ok]
    apply spec_bind (U64.add_bv_spec (x := first) (y := 0#u64) (by
      have h1 : first.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max first
      have h2 : (0#u64 : U64).val = 0 := rfl
      rw [h2]; omega)) ?_
    intro consumed hcons
    have hcons_eq : consumed.val = first.val := by rw [hcons.1]; simp
    have hc1z : c1 ≠ 0#u64 := by
      intro h
      have hv : c1.val = (0#u64).val := congrArg (fun x : U64 => x.val) h
      rw [show (0#u64 : U64).val = 0 from rfl] at hv
      have hle : c1.val ≤ first.val := hc1le
      have hfg : 32 ≤ first.val := hfirst_ge
      rw [hc1] at hv
      omega
    first
      | simp only [show (consumed != 0#u64) = true from by
          simp [show consumed ≠ 0#u64 from by
            intro h
            have hv : consumed.val = (0#u64).val := congrArg (fun x : U64 => x.val) h
            rw [show (0#u64 : U64).val = 0 from rfl] at hv
            omega]
        , ite_true]
      | skip
    apply spec_bind (hpm_ack os2 consumed) ?_
    intro y hpmack
    obtain ⟨arc, os3, _⟩ := y
    have harcs : arc = 0#i32 := hpmack
    show ((if arc != 0#i32 then _ else _) :
      RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
        (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
      r.1.1 = 0#i32 ∧ r.1.2.2.2 = false ∧
        r.2.2.1.get.val < st.buf_size.val ∧
        r.1.2.1.val ≤ out.length ∧
        r.2.2.2.1.length = partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
    rw [harcs]
    simp only [show ¬ ((0#i32 : I32) != 0#i32) from by decide, ite_false]
    apply spec_bind (advance_get_spec st.get consumed st.buf_size) ?_
    intro i2 hi2
    have hbne : st.buf_size ≠ 0#u64 := by
      intro h
      have hv : st.buf_size.val = (0#u64).val := congrArg (fun x : U64 => x.val) h
      rw [show (0#u64 : U64).val = 0 from rfl] at hv
      omega
    exact (spec_ok _).mpr ⟨rfl, rfl, (hi2.2 hbne).1, hem1, hpl_len, hout_len⟩
  · show ((let (c1, partials1, out1, emitted, dropped, budget) := (c1, partials1, out1, emitted, dropped, budget)
        do
        let (partials2, out2, emitted1, dropped1, c2) ←
          if c1 = first then
              if second ≥ 32#u64 then do
                let (c21, partials3, out3, emitted2, dropped2, _) ←
                  drain_span_packets inst os2 st.mapping.address 0#u64 second bw partials1 out1 emitted dropped budget
                ok (partials3, out3, emitted2, dropped2, c21)
              else ok (partials1, out1, emitted, dropped, 0#u64)
            else ok (partials1, out1, emitted, dropped, 0#u64)
        let consumed ← c1 + c2
        if (consumed != 0#u64) = true then do
            let (arc, os3, _) ←
              inst.pm_update os2
                  { fd := st.root.fd, client := st.root.client, parent := counter_ops.SUB,
                    object := counter_ops.PROFILER_OBJ }
                  { consumed := consumed, update := 0#u8, wait := 0#u8, available := 0#u64, request := 0#u8,
                    put := 0#u64, channel := ch, overflow := 0#u8 }
            if (arc != 0#i32) = true then do
                let i2 ← core.slice.Slice.len partials2
                let i3 ← core.slice.Slice.len saved1
                let n1 ← if i2 < i3 then ok i2 else ok i3
                let partials3 ← pc_stream_drain_ops_loop1 partials2 saved1 n1 0#usize
                ok ((arc, 0#usize, 0#u64, false), os3, st, partials3, saved1, out2)
              else do
                let i2 ← advance_get st.get consumed st.buf_size
                ok
                    ((0#i32, emitted1, dropped1, false), os3,
                      { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                        channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                        topology := st.topology, buf_size := st.buf_size, get := i2, streaming := st.streaming,
                        overflow_seen := st.overflow_seen },
                      partials2, saved1, out2)
        else ok ((0#i32, emitted1, dropped1, false), os2, st, partials2, saved1, out2)) :
      RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
        (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
      r.1.1 = 0#i32 ∧ r.1.2.2.2 = false ∧
        r.2.2.1.get.val < st.buf_size.val ∧
        r.1.2.1.val ≤ out.length ∧
        r.2.2.2.1.length = partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
    simp only [hc1, ite_false, bind_ok]
    apply spec_bind (U64.add_bv_spec (x := c1) (y := 0#u64) (by
      have h1 : c1.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max c1
      have h2 : (0#u64 : U64).val = 0 := rfl
      rw [h2]; omega)) ?_
    intro consumed hcons
    have hcons_eq : consumed.val = c1.val := by rw [hcons.1]; simp
    by_cases hc1z : c1 = 0#u64
    · have hcons0 : consumed = 0#u64 := by
        apply UScalar.val_eq_imp_iff.mpr
        rw [hcons_eq, hc1z]
      show ((if consumed != 0#u64 then _ else _) :
        RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
          (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
        r.1.1 = 0#i32 ∧ r.1.2.2.2 = false ∧
          r.2.2.1.get.val < st.buf_size.val ∧
          r.1.2.1.val ≤ out.length ∧
          r.2.2.2.1.length = partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
      rw [hcons0]
      simp only [show ¬ ((0#u64 : U64) != 0#u64) from by decide, ite_false]
      exact (spec_ok _).mpr ⟨rfl, rfl, hget, hem1, hpl_len, hout_len⟩
    · show ((if consumed != 0#u64 then _ else _) :
        RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
          (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
        r.1.1 = 0#i32 ∧ r.1.2.2.2 = false ∧
          r.2.2.1.get.val < st.buf_size.val ∧
          r.1.2.1.val ≤ out.length ∧
          r.2.2.2.1.length = partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
      have hcons_ne : consumed ≠ 0#u64 := by
        intro h
        apply hc1z
        apply UScalar.val_eq_imp_iff.mpr
        rw [← hcons_eq]
        exact congrArg (fun x : U64 => x.val) h
      simp only [show (consumed != 0#u64) = true from by simp [hcons_ne], ite_true]
      apply spec_bind (hpm_ack os2 consumed) ?_
      intro y hpmack
      obtain ⟨arc, os3, _⟩ := y
      have harcs : arc = 0#i32 := hpmack
      show ((if arc != 0#i32 then _ else _) :
        RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
          (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
        r.1.1 = 0#i32 ∧ r.1.2.2.2 = false ∧
          r.2.2.1.get.val < st.buf_size.val ∧
          r.1.2.1.val ≤ out.length ∧
          r.2.2.2.1.length = partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
      rw [harcs]
      simp only [show ¬ ((0#i32 : I32) != 0#i32) from by decide, ite_false]
      apply spec_bind (advance_get_spec st.get consumed st.buf_size) ?_
      intro i2 hi2
      have hbne : st.buf_size ≠ 0#u64 := by
        intro h
        have hv : st.buf_size.val = (0#u64).val := congrArg (fun x : U64 => x.val) h
        rw [show (0#u64 : U64).val = 0 from rfl] at hv
        omega
      exact (spec_ok _).mpr ⟨rfl, rfl, (hi2.2 hbne).1, hem1, hpl_len, hout_len⟩

theorem drain_span_packets_first_progress {O : Type} (inst : PcStreamOs O)
    (os : O) (base : Usize) (start : U64) (span_bytes : U64) (bw : Bool)
    (partials : Slice pc.Partial) (out : Slice pc.Sample) (emitted : Usize)
    (dropped : U64) (budget : Usize)
    (hread : ∀ (os : O) (b : Usize) (a : U64), inst.read_packet os b a ⦃ _ => True ⦄)
    (hpacket : ∀ (pkt : Array U8 32#usize) (ps : Slice pc.Partial) (b : Bool)
      (t : Array pc.Sample 4#usize),
      pc.packet pkt ps b t ⦃ r => r.2.1.length = ps.length ∧ r.2.2.length = t.length ∧
        (∀ h n, r.1 = .Some (h, n) → n.val ≤ 4) ⦄)
    (hem : emitted.val ≤ out.length) (hcapmax : out.length + 4 ≤ Usize.max)
    (hso : start.val + span_bytes.val ≤ U64.max)
    (hfirst : 32 ≤ span_bytes.val) (hbud : 0 < budget.val)
    (hout : emitted.val + 4 ≤ out.length) :
    pc_stream.drain_span_packets inst os base start span_bytes bw partials out emitted
      dropped budget ⦃ r => r.1.val % 32 = 0 ∧ r.1.val ≤ span_bytes.val ∧ 32 ≤ r.1.val ∧
        r.2.1.length = partials.length ∧ r.2.2.1.length = out.length ⦄ := by
  unfold pc_stream.drain_span_packets
  apply spec_bind (sample_default_spec) ?_
  intro s _
  apply spec_bind (repeat_tmp s) ?_
  intro tmp _
  -- First body call at off = 0 must continue with off = 32.
  have hfirst_step : pc_stream.drain_span_packets_loop.body inst os base start span_bytes bw
      partials out emitted dropped budget 0#u64 tmp ⦃ r =>
      ∃ y : (Slice pc.Partial) × (Slice pc.Sample) × Usize × U64 × Usize × U64 ×
          (Array pc.Sample 4#usize),
        r = .cont y ∧ y.2.2.2.2.2.1.val = 32 ∧ y.1.length = partials.length ∧
          y.2.1.length = out.length ∧ y.2.2.1.val ≤ out.length ∧
          y.2.2.2.2.2.1.val ≤ span_bytes.val ∧ y.2.2.2.2.1.val < budget.val ⦄ := by
    unfold pc_stream.drain_span_packets_loop.body
    have hoff'' : (0#u64 : U64) ≤ span_bytes := (UScalar.le_equiv _ _).mpr (by
      have h0 : (0#u64 : U64).val = 0 := rfl; rw [h0]; omega)
    simp only [hoff'', ite_true]
    step as ⟨i, hi⟩
    have hrem' : i ≥ 32#u64 := by
      show i.val ≥ (32#u64 : U64).val
      have hv : (32#u64 : U64).val = 32 := rfl
      rw [hv]
      have hi0 : (0#u64 : U64).val = 0 := rfl
      rw [hi]
      show span_bytes.val - (0#u64 : U64).val ≥ 32
      rw [hi0]; omega
    simp only [hrem', ite_true]
    have hbud' : budget > 0#usize := by
      show budget.val > (0#usize : Usize).val
      have hv : (0#usize : Usize).val = 0 := rfl
      rw [hv]; omega
    simp only [hbud', ite_true]
    have ho : emitted.val + 4 ≤ Usize.max := by omega
    step as ⟨i1, hi1⟩ <;> first | exact ho | skip
    rw [show core.slice.Slice.len out = ok out.len from rfl, bind_ok]
    have hcap' : i1 ≤ out.len := (UScalar.le_equiv _ _).mpr (by rw [hi1]; simpa using hout)
    simp only [hcap', ite_true]
    have hso2 : start.val + (0#u64 : U64).val ≤ U64.max := by simp; omega
    step as ⟨i3, hi3⟩ <;> first | exact hso2 | skip
    have hmx : (0#u64 : U64).val + 32 ≤ U64.max := by
      have h0 : (0#u64 : U64).val = 0 := rfl
      rw [h0]
      have hmax : (32#u64 : U64).val ≤ U64.max := by
        rw [U64.max_eq]; exact U64.le_max (32#u64 : U64)
      omega
    apply spec_bind (hread os base i3) ?_
    intro pkt _
    apply spec_bind (hpacket pkt partials bw tmp) ?_
    intro ⟨o, partials1, tmp1⟩ hpr
    obtain ⟨hp1, hp2, hpn⟩ := hpr
    cases ho : o with
    | none =>
      step as ⟨off1, hoff1⟩ <;> first | exact hmx | skip
      step as ⟨budget1, hbud1⟩
      have h32 : off1.val = 32 := by rw [hoff1]
      have hle : off1.val ≤ span_bytes.val := by rw [h32]; omega
      exact ⟨(partials1, out, emitted, dropped, budget1, off1, tmp1), rfl, h32, hp1, rfl, hem, hle, by rw [hbud1]; omega⟩
    | some p =>
      obtain ⟨hdr, n⟩ := p
      have hn4 : n.val ≤ 4 := hpn hdr n (by rw [ho])
      show (do
        let (partials2, out1, emitted1, dropped1, tmp2) ←
          (do
            let dropped2 ← if hdr.dropped = true then CoreModels.core.num.U64.saturating_add dropped 1#u64 else ok dropped
            let (out2, emitted2) ← pc_stream.emit_samples out tmp1 n emitted
            ok (partials1, out2, emitted2, dropped2, tmp1))
        let off1 ← 0#u64 + 32#u64
        let budget1 ← budget - 1#usize
        ok (ControlFlow.cont (partials2, out1, emitted1, dropped1, budget1, off1, tmp2))) ⦃ r =>
        ∃ y : (Slice pc.Partial) × (Slice pc.Sample) × Usize × U64 × Usize × U64 ×
            (Array pc.Sample 4#usize),
          r = .cont y ∧ y.2.2.2.2.2.1.val = 32 ∧ y.1.length = partials.length ∧
            y.2.1.length = out.length ∧ y.2.2.1.val ≤ out.length ∧
            y.2.2.2.2.2.1.val ≤ span_bytes.val ∧ y.2.2.2.2.1.val < budget.val ⦄
      by_cases hd : hdr.dropped = true
      · rw [ite_eq_left hd]
        rw [show (CoreModels.core.num.U64.saturating_add dropped 1#u64) = ok (UScalar.saturating_add dropped 1#u64) from rfl]
        rw [bind_ok]
        refine spec_bind (Pₘ := fun r => r.1.length = partials.length ∧ r.2.1.length = out.length ∧ r.2.2.1.val ≤ out.length) ?_ ?_
        · refine spec_bind (emit_samples_spec tmp1 n out emitted hem) ?_
          rintro ⟨out2, emitted2⟩ hem2
          exact (spec_ok _).mpr ⟨hp1, hem2.2.1, hem2.1⟩
        · rintro ⟨partials2, out2, emitted2, dropped2, tmp2⟩ ⟨h1, h2, h3⟩
          step as ⟨off1, hoff1⟩ <;> first | exact hmx | skip
          step as ⟨budget1, hbud1⟩
          have h32 : off1.val = 32 := by rw [hoff1]
          have hle : off1.val ≤ span_bytes.val := by rw [h32]; omega
          exact ⟨(partials2, out2, emitted2, dropped2, budget1, off1, tmp2), rfl, h32, h1, h2, h3, hle, by rw [hbud1]; omega⟩
      · rw [ite_eq_right hd]
        rw [bind_ok]
        refine spec_bind (Pₘ := fun r => r.1.length = partials.length ∧ r.2.1.length = out.length ∧ r.2.2.1.val ≤ out.length) ?_ ?_
        · refine spec_bind (emit_samples_spec tmp1 n out emitted hem) ?_
          rintro ⟨out2, emitted2⟩ hem2
          exact (spec_ok _).mpr ⟨hp1, hem2.2.1, hem2.1⟩
        · rintro ⟨partials2, out2, emitted2, dropped2, tmp2⟩ ⟨h1, h2, h3⟩
          step as ⟨off1, hoff1⟩ <;> first | exact hmx | skip
          step as ⟨budget1, hbud1⟩
          have h32 : off1.val = 32 := by rw [hoff1]
          have hle : off1.val ≤ span_bytes.val := by rw [h32]; omega
          exact ⟨(partials2, out2, emitted2, dropped2, budget1, off1, tmp2), rfl, h32, h1, h2, h3, hle, by rw [hbud1]; omega⟩
  unfold pc_stream.drain_span_packets_loop
  apply loop.spec_decr_nat (fun s => span_bytes.val - s.2.2.2.2.2.1.val)
    (fun s => s.2.2.2.2.2.1.val ≤ span_bytes.val ∧ s.2.2.2.2.2.1.val % 32 = 0 ∧
      s.2.2.1.val ≤ s.2.1.length ∧ s.1.length = partials.length ∧
      s.2.1.length = out.length ∧ s.2.1.length + 4 ≤ Usize.max ∧
      start.val + span_bytes.val ≤ U64.max ∧
      (s.2.2.2.2.2.1.val = 0 ∨ 32 ≤ s.2.2.2.2.2.1.val) ∧
      (s.2.2.2.2.2.1.val = 0 → s = (partials, out, emitted, dropped, budget, 0#u64, tmp)))
  · rintro ⟨ps, o, e, d, b, of, t⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, hinit⟩
    rcases h8 with hzero | hge
    · have hsi : (ps, o, e, d, b, of, t) = (partials, out, emitted, dropped, budget, 0#u64, tmp) :=
        hinit hzero
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hsi
      apply spec_mono (hfirst_step) ?_
      intro r hr
      obtain ⟨y, hy, h32, h1y, h2y, h3y, h4y, h5y⟩ := hr
      subst hy
      refine ⟨⟨h4y, by simp [h32], by rw [h2y]; exact h3y, h1y, h2y,
        by rw [h2y]; exact h6, h7, Or.inr (by omega), fun h0 => by omega⟩, by omega⟩
    · apply spec_mono (drain_span_packets_loop_body_spec inst os base start span_bytes bw
        ps o e d b of t hread hpacket h1 h2 h3 h6 h7) ?_
      intro r hr
      cases r with
      | done y =>
        dsimp only at hr ⊢
        obtain ⟨h_off, h_em, h_ps, h_out, h_32, h_eq⟩ := hr
        refine ⟨h_32, h_off, by rw [h_eq]; omega, by rw [h_ps, h4], by rw [h_out, h5]⟩
      | cont y =>
        dsimp only at hr ⊢
        obtain ⟨h1c, h2c, h3c, h4c, h5c, h6c, h7c⟩ := hr
        refine ⟨⟨h4c, h6c, by rw [h2c]; exact h3c, by rw [h1c, h4], by rw [h2c, h5],
          by rw [h2c]; exact h6, h7, Or.inr (by omega), fun h0 => by omega⟩, by omega⟩
  · exact ⟨by simp, by simp, hem, rfl, rfl, hcapmax, hso, Or.inl (by simp), fun _ => rfl⟩

theorem drain_normal_ack_err {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial)
    (saved_partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (avail0 : U64) (err : I32)
    (hc : st.channel = .Some ch) (hv : st.variant = .Some v)
    (haddr : st.mapping.address ≠ 0#usize) (hbs : ¬ st.buf_size < 32#u64)
    (hpm : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_update o prof
        { consumed := 0#u64, update := 1#u8, wait := 1#u8, available := 0#u64,
          request := 1#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ∧ r.2.2.overflow = 0#u8 ∧ r.2.2.available = avail0 ⦄)
    (h32 : 32 ≤ avail0.val) (hout : 4#usize ≤ out.len)
    (hget : st.get.val < st.buf_size.val) (hav : avail0.val ≤ st.buf_size.val)
    (hsecond : avail0.val - (st.buf_size.val - st.get.val) < 32)
    (hget32 : st.get.val + 32 ≤ st.buf_size.val)
    (herr : err ≠ 0#i32)
    (hfence : ∀ (o : O), inst.acquire_fence o ⦃ _ => True ⦄)
    (hpm_ack : ∀ (o : O) (a1 : U64),
      inst.pm_update o (profiler_ops.RmIds.mk st.root.fd st.root.client
        counter_ops.SUB counter_ops.PROFILER_OBJ)
        { consumed := a1, update := 0#u8, wait := 0#u8, available := 0#u64,
          request := 0#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = err ⦄)
    (hread : ∀ (o : O) (b : Usize) (a : U64), inst.read_packet o b a ⦃ _ => True ⦄)
    (hpacket : ∀ (pkt : Array U8 32#usize) (ps : Slice pc.Partial) (b : Bool)
      (t : Array pc.Sample 4#usize),
      pc.packet pkt ps b t ⦃ r => r.2.1.length = ps.length ∧ r.2.2.length = t.length ∧
        (∀ h n, r.1 = .Some (h, n) → n.val ≤ 4) ⦄)
    (hcapmax : out.length + 4 ≤ Usize.max)
    (hso : st.get.val + avail0.val ≤ U64.max)
    (hlen : saved_partials.length = partials.length) :
    pc_stream_drain_ops inst os st partials saved_partials out ⦃ r =>
      r.1.1 = err ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1.length = partials.length ∧
        (∀ j : Usize, j.val < partials.length → r.2.2.2.1.val[j.val]? = partials.val[j.val]?) ∧
        r.2.2.2.2.1.length = saved_partials.length ∧ r.2.2.2.2.2.length = out.length ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc, hv]
  have hne : (st.mapping.address = 0#usize) = false := by
    by_cases h : st.mapping.address = 0#usize
    · exact absurd h haddr
    · simp [h]
  simp only [hne, ite_false, hbs, ite_false]
  apply spec_bind (client_profiler_eq st.root) ?_
  intro _ hp
  subst hp
  apply spec_bind cursor_empty_eq ?_
  intro _ hcur
  subst hcur
  apply spec_bind (hpm os (profiler_ops.RmIds.mk st.root.fd st.root.client
    counter_ops.SUB counter_ops.PROFILER_OBJ)) ?_
  intro y hprobe
  obtain ⟨rc, os1, cursor1⟩ := y
  have hrc0 : rc = 0#i32 := hprobe.1
  have hover0 : cursor1.overflow = 0#u8 := hprobe.2.1
  have havail : cursor1.available = avail0 := hprobe.2.2
  show ((if (rc != 0#i32) = true then _ else
      if (cursor1.overflow != 0#u8) = true then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = err ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1.length = partials.length ∧
        (∀ j : Usize, j.val < partials.length → r.2.2.2.1.val[j.val]? = partials.val[j.val]?) ∧
        r.2.2.2.2.1.length = saved_partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
  rw [show (rc != 0#i32) = false from by rw [hrc0]; decide]
  first
    | simp only [ite_false]
    | skip
  rw [show (cursor1.overflow != 0#u8) = false from by rw [hover0]; decide]
  first
    | simp only [ite_false]
    | skip
  apply spec_bind (u64_mod_spec cursor1.available 32#u64 (by decide)) ?_
  intro i hi
  apply spec_bind (u64_sub_spec cursor1.available i (by rw [hi.1]; exact Nat.mod_le _ _)) ?_
  intro avail hsub
  have hav_ne : avail ≠ 0#u64 := by
    intro h
    have hv : avail.val = (0#u64).val := congrArg (fun x : U64 => x.val) h
    have hvv : avail.val = avail0.val - avail0.val % (32#u64).val := by rw [hsub, hi.1, havail]
    rw [hvv] at hv
    have hlt : avail0.val % (32#u64).val < (32#u64).val := Nat.mod_lt _ (by decide)
    have hz : (0#u64 : U64).val = 0 := rfl
    have h32v : (32#u64 : U64).val = 32 := rfl
    rw [hz] at hv
    rw [h32v] at hv hlt
    omega
  show ((if avail = 0#u64 then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = err ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1.length = partials.length ∧
        (∀ j : Usize, j.val < partials.length → r.2.2.2.1.val[j.val]? = partials.val[j.val]?) ∧
        r.2.2.2.2.1.length = saved_partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
  simp only [show (avail = 0#u64) = false from by simp [hav_ne], ite_false]
  rw [show core.slice.Slice.len out = ok out.len from rfl]
  simp only [bind_ok]
  have hge : (4#usize).val ≤ out.len.val := (UScalar.le_equiv _ _).mp hout
  have hnot : ¬ (out.len < 4#usize) := fun hh => by
    have h1 : out.len.val < (4#usize).val := (UScalar.lt_equiv _ _).mp hh
    omega
  show ((if out.len < 4#usize then _ else _) :
    RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
      (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = err ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1.length = partials.length ∧
        (∀ j : Usize, j.val < partials.length → r.2.2.2.1.val[j.val]? = partials.val[j.val]?) ∧
        r.2.2.2.2.1.length = saved_partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
  simp only [hnot, ite_false]
  have hav32 : avail.val = avail0.val - avail0.val % 32 := by
    rw [hsub, hi.1, havail]
    have h32v : (32#u64 : U64).val = 32 := rfl
    rw [h32v]
  have hget' : st.get.val < st.buf_size.val := hget
  have hso' : st.get.val + avail.val ≤ U64.max := by omega
  apply spec_bind (span_some_spec st.get avail st.buf_size hget' (by omega)) ?_
  intro o hspan
  obtain ⟨first, second, third, ho, hfs, hfle, hfls, hfo⟩ := hspan
  rw [ho]
  apply spec_bind (hfence os1) ?_
  intro os2 _
  apply spec_bind (is_blackwell_spec v) ?_
  intro bw _
  rw [show core.slice.Slice.len saved_partials = ok saved_partials.len from rfl,
      show core.slice.Slice.len partials = ok partials.len from rfl]
  simp only [bind_ok]
  have hlen' : saved_partials.len = partials.len := by
    apply UScalar.val_eq_imp_iff.mpr
    rw [Slice.len_val, Slice.len_val]; exact hlen
  simp only [massert_ok, hlen', bind_ok, massert_True]
  -- n = min of the two equal lengths; both branches give partials.len
  simp only [show ¬ (partials.len < partials.len) from lt_irrefl _, ite_false, bind_ok]
  -- loop0: snapshot partials into saved_partials (n = partials.len)
  have hplen : partials.len.val ≤ partials.length := by rw [Slice.len_val]
  have hlen1 : partials.len.val ≤ saved_partials.length := by
    rw [Slice.len_val]
    have : partials.length = saved_partials.length := by
      rw [← Slice.len_val, ← Slice.len_val, hlen']
    omega
  apply spec_bind (drain_loop0_spec partials partials.len saved_partials hplen hlen1) ?_
  intro saved1 hsaved1
  have hsaved_len : saved1.length = saved_partials.length := hsaved1.1
  have hsaved_pt : ∀ j : Usize, j.val < partials.len.val →
      saved1.val[j.val]? = partials.val[j.val]? := hsaved1.2
  -- first span: drain_span_packets over `first`
  have hem0 : (0#usize : Usize).val ≤ out.length := Nat.zero_le _
  have hso1 : st.get.val + first.val ≤ U64.max := by omega

  have hav_ge32 : 32 ≤ avail.val := by
    have hz : (32#u64 : U64).val = 32 := rfl
    have hge : avail.val = avail0.val - avail0.val % 32 := hav32
    have hdiv : 32 * (avail0.val / 32) + avail0.val % 32 = avail0.val := Nat.div_add_mod _ _
    have hpos : 1 ≤ avail0.val / 32 := Nat.one_le_div_iff (by decide) |>.mpr h32
    have hrem : avail0.val % 32 < 32 := Nat.mod_lt _ (by decide)
    omega
  have hfirst_ge : 32 ≤ first.val := by
    rcases hfo with hfirst | hfirst
    · rw [hfirst]; exact hav_ge32
    · rw [hfirst]; omega
  have hbud4096 : 0 < PC_DRAIN_MAX_PACKETS.val := by
    have hv : PC_DRAIN_MAX_PACKETS = 4096#usize := by
      unfold PC_DRAIN_MAX_PACKETS; rfl
    rw [hv]
    have hv2 : (4096#usize : Usize).val = 4096 := rfl
    rw [hv2]; omega
  have hout0 : (0#usize : Usize).val + 4 ≤ out.length := by
    have h0 : (0#usize : Usize).val = 0 := rfl
    have h4 : (4#usize : Usize).val = 4 := rfl
    have h1 : (4#usize : Usize).val ≤ out.len.val := (UScalar.le_equiv _ _).mp hout
    have h2 : out.len.val = out.length := Slice.len_val out
    rw [h0, h4] at *
    omega
  have hcapmax0 : out.length + 4 ≤ Usize.max := hcapmax
  apply spec_bind (drain_span_packets_first_progress inst os2 st.mapping.address st.get first bw
    partials out 0#usize 0#u64 PC_DRAIN_MAX_PACKETS hread hpacket hem0 hcapmax0 hso1
    hfirst_ge hbud4096 hout0) ?_
  intro y1 h1
  obtain ⟨c1, partials1, out1, emitted, dropped, budget⟩ := y1
  obtain ⟨hc1mod, hc1le, hc1ge, hpl_len0, hout_len0⟩ := h1
  have hav_le : avail.val ≤ avail0.val := by rw [hav32]; omega
  have hsecond' : second.val < 32 := by
    have hsv : second.val = avail.val - first.val := by omega
    rcases hfo with hfirst | hfirst
    · rw [hsv, hfirst]; omega
    · rw [hsv, hfirst]; omega
  have hsecond_ge : ¬ (second ≥ 32#u64) := fun hh => by
    have h2 : (32#u64 : U64).val ≤ second.val := (UScalar.le_equiv _ _).mp hh
    have h32v : (32#u64 : U64).val = 32 := rfl
    rw [h32v] at h2; omega
  have hpl_len : partials1.length = partials.length := hpl_len0
  have hout_len : out1.length = out.length := hout_len0
  -- Restore helper: from the ack-error state (partials2, saved1, out2) back to
  -- (partials.length, saved_partials.length, out.length). Uses loop1 with
  -- n = min(len partials2, len saved1) = partials.len (lengths all equal).
  have restore : ∀ (os3 : O) (partials2 : Slice pc.Partial) (out2 : Slice pc.Sample),
      partials2.length = partials.length → out2.length = out.length →
      (do
        let i2 ← core.slice.Slice.len partials2
        let i3 ← core.slice.Slice.len saved1
        let n1 ← if i2 < i3 then ok i2 else ok i3
        let partials3 ← pc_stream_drain_ops_loop1 partials2 saved1 n1 0#usize
        ok ((err, 0#usize, 0#u64, false), os3, st, partials3, saved1, out2)) ⦃ r =>
        r.1.1 = err ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
          r.2.2.1 = st ∧ r.2.2.2.1.length = partials.length ∧
          (∀ j : Usize, j.val < partials.length → r.2.2.2.1.val[j.val]? = partials.val[j.val]?) ∧
          r.2.2.2.2.1.length = saved_partials.length ∧ r.2.2.2.2.2.length = out.length ⦄ := by
    intro os3 partials2 out2 hpl2 hout2
    rw [show core.slice.Slice.len partials2 = ok partials2.len from rfl,
        show core.slice.Slice.len saved1 = ok saved1.len from rfl]
    simp only [bind_ok]
    have hplen2 : partials2.len.val ≤ partials2.length := by rw [Slice.len_val]
    have hlen_s1 : saved1.len.val ≤ saved1.length := by rw [Slice.len_val]
    have hlen2 : partials2.len = saved1.len := by
      apply UScalar.val_eq_imp_iff.mpr
      rw [Slice.len_val, Slice.len_val, hpl2, hsaved_len]
      exact hlen.symm
    simp only [hlen2, show ¬ (saved1.len < saved1.len) from lt_irrefl _, ite_false, bind_ok]
    apply spec_bind (drain_loop1_restore_spec partials2 saved1 saved1.len (by
      rw [Slice.len_val, hsaved_len, hpl2, hlen]) (by rw [Slice.len_val])) ?_
    intro partials3 h3
    refine (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, by rw [h3.1]; exact hpl2, ?_, hsaved_len, hout2⟩
    intro j hj
    have hj2 : j.val < saved1.len.val := by
      rw [Slice.len_val, hsaved_len, hlen]
      exact hj
    have hpt := h3.2 j hj2
    rw [hpt]
    exact hsaved_pt j (by
      rw [Slice.len_val] at hj2 ⊢
      rw [hsaved_len, hlen] at hj2
      exact hj2)
  by_cases hc1 : c1 = first
  · simp only [hc1, eq_self_iff_true, ite_true, hsecond_ge, ite_false, bind_ok]
    show ((let (c1, partials1, out1, emitted, dropped, budget) := (first, partials1, out1, emitted, dropped, budget)
        do
        let (partials2, out2, emitted1, dropped1, c2) ←
          if c1 = first then ok (partials1, out1, emitted, dropped, 0#u64)
            else ok (partials1, out1, emitted, dropped, 0#u64)
        let consumed ← c1 + c2
        if (consumed != 0#u64) = true then do
            let (arc, os3, _) ←
              inst.pm_update os2
                  { fd := st.root.fd, client := st.root.client, parent := counter_ops.SUB,
                    object := counter_ops.PROFILER_OBJ }
                  { consumed := consumed, update := 0#u8, wait := 0#u8, available := 0#u64, request := 0#u8,
                    put := 0#u64, channel := ch, overflow := 0#u8 }
            if (arc != 0#i32) = true then do
                let i2 ← core.slice.Slice.len partials2
                let i3 ← core.slice.Slice.len saved1
                let n1 ← if i2 < i3 then ok i2 else ok i3
                let partials3 ← pc_stream_drain_ops_loop1 partials2 saved1 n1 0#usize
                ok ((arc, 0#usize, 0#u64, false), os3, st, partials3, saved1, out2)
              else do
                let i2 ← advance_get st.get consumed st.buf_size
                ok
                    ((0#i32, emitted1, dropped1, false), os3,
                      { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                        channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                        topology := st.topology, buf_size := st.buf_size, get := i2, streaming := st.streaming,
                        overflow_seen := st.overflow_seen },
                      partials2, saved1, out2)
        else ok ((0#i32, emitted1, dropped1, false), os2, st, partials2, saved1, out2)) :
      RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
        (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
      r.1.1 = err ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1.length = partials.length ∧
        (∀ j : Usize, j.val < partials.length → r.2.2.2.1.val[j.val]? = partials.val[j.val]?) ∧
        r.2.2.2.2.1.length = saved_partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
    simp only [eq_self_iff_true, ite_true, bind_ok]
    apply spec_bind (U64.add_bv_spec (x := first) (y := 0#u64) (by
      have h1 : first.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max first
      have h2 : (0#u64 : U64).val = 0 := rfl
      rw [h2]; omega)) ?_
    intro consumed hcons
    have hcons_eq : consumed.val = first.val := by rw [hcons.1]; simp
    have hfirst_ge' : 32 ≤ first.val := hfirst_ge
    have hcons_ne : consumed ≠ 0#u64 := by
      intro h
      have hv : consumed.val = (0#u64).val := congrArg (fun x : U64 => x.val) h
      rw [show (0#u64 : U64).val = 0 from rfl] at hv
      rw [hcons_eq] at hv
      omega
    first
      | simp only [show (consumed != 0#u64) = true from by simp [hcons_ne], ite_true]
      | skip
    apply spec_bind (hpm_ack os2 consumed) ?_
    intro y hpmack
    obtain ⟨arc, os3, _⟩ := y
    have harcs : arc = err := hpmack
    show ((if arc != 0#i32 then _ else _) :
      RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
        (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
      r.1.1 = err ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1.length = partials.length ∧
        (∀ j : Usize, j.val < partials.length → r.2.2.2.1.val[j.val]? = partials.val[j.val]?) ∧
        r.2.2.2.2.1.length = saved_partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
    rw [harcs]
    rw [show (err != 0#i32) = true from bne_iff_ne.mpr herr]
    first
      | simp only [ite_true]
      | skip
    exact restore os3 partials1 out1 hpl_len hout_len
  · show ((let (c1, partials1, out1, emitted, dropped, budget) := (c1, partials1, out1, emitted, dropped, budget)
        do
        let (partials2, out2, emitted1, dropped1, c2) ←
          if c1 = first then
              if second ≥ 32#u64 then do
                let (c21, partials3, out3, emitted2, dropped2, _) ←
                  drain_span_packets inst os2 st.mapping.address 0#u64 second bw partials1 out1 emitted dropped budget
                ok (partials3, out3, emitted2, dropped2, c21)
              else ok (partials1, out1, emitted, dropped, 0#u64)
            else ok (partials1, out1, emitted, dropped, 0#u64)
        let consumed ← c1 + c2
        if (consumed != 0#u64) = true then do
            let (arc, os3, _) ←
              inst.pm_update os2
                  { fd := st.root.fd, client := st.root.client, parent := counter_ops.SUB,
                    object := counter_ops.PROFILER_OBJ }
                  { consumed := consumed, update := 0#u8, wait := 0#u8, available := 0#u64, request := 0#u8,
                    put := 0#u64, channel := ch, overflow := 0#u8 }
            if (arc != 0#i32) = true then do
                let i2 ← core.slice.Slice.len partials2
                let i3 ← core.slice.Slice.len saved1
                let n1 ← if i2 < i3 then ok i2 else ok i3
                let partials3 ← pc_stream_drain_ops_loop1 partials2 saved1 n1 0#usize
                ok ((arc, 0#usize, 0#u64, false), os3, st, partials3, saved1, out2)
              else do
                let i2 ← advance_get st.get consumed st.buf_size
                ok
                    ((0#i32, emitted1, dropped1, false), os3,
                      { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                        channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                        topology := st.topology, buf_size := st.buf_size, get := i2, streaming := st.streaming,
                        overflow_seen := st.overflow_seen },
                      partials2, saved1, out2)
        else ok ((0#i32, emitted1, dropped1, false), os2, st, partials2, saved1, out2)) :
      RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
        (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
      r.1.1 = err ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1.length = partials.length ∧
        (∀ j : Usize, j.val < partials.length → r.2.2.2.1.val[j.val]? = partials.val[j.val]?) ∧
        r.2.2.2.2.1.length = saved_partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
    simp only [hc1, ite_false, bind_ok]
    apply spec_bind (U64.add_bv_spec (x := c1) (y := 0#u64) (by
      have h1 : c1.val ≤ U64.max := by rw [U64.max_eq]; exact U64.le_max c1
      have h2 : (0#u64 : U64).val = 0 := rfl
      rw [h2]; omega)) ?_
    intro consumed hcons
    have hcons_eq : consumed.val = c1.val := by rw [hcons.1]; simp
    have hc1ge' : 32 ≤ c1.val := hc1ge
    have hcons_ne : consumed ≠ 0#u64 := by
      intro h
      have hv : consumed.val = (0#u64).val := congrArg (fun x : U64 => x.val) h
      rw [show (0#u64 : U64).val = 0 from rfl] at hv
      rw [hcons_eq] at hv
      omega
    first
      | simp only [show (consumed != 0#u64) = true from by simp [hcons_ne], ite_true]
      | skip
    apply spec_bind (hpm_ack os2 consumed) ?_
    intro y hpmack
    obtain ⟨arc, os3, _⟩ := y
    have harcs : arc = err := hpmack
    show ((if arc != 0#i32 then _ else _) :
      RustM ((Std.I32 × Std.Usize × Std.U64 × Bool) × O × PcStreamState ×
        (Slice pc.Partial) × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
      r.1.1 = err ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1.length = partials.length ∧
        (∀ j : Usize, j.val < partials.length → r.2.2.2.1.val[j.val]? = partials.val[j.val]?) ∧
        r.2.2.2.2.1.length = saved_partials.length ∧ r.2.2.2.2.2.length = out.length ⦄
    rw [harcs]
    rw [show (err != 0#i32) = true from bne_iff_ne.mpr herr]
    first
      | simp only [ite_true]
      | skip
    exact restore os3 partials1 out1 hpl_len hout_len

end PcSamplingProof
