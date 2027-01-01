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

/-! ### drain restore loop (loop1) length -/

theorem drain_loop1_body_spec (saved_partials : Array pc.Partial 2048#usize)
    (partials : Slice pc.Partial) (n : Usize) (i : Usize)
    (hi : i.val ≤ n.val) (hn : n.val ≤ 2048) (hplen : n.val ≤ partials.length) :
    pc_stream_drain_ops_loop1.body saved_partials n partials i ⦃ r =>
      match r with
      | .done y => y.length = partials.length
      | .cont y => y.1.length = partials.length ∧ y.2.val = i.val + 1 ∧ i.val < n.val ⦄ := by
  unfold pc_stream_drain_ops_loop1.body
  by_cases hik : i.val < n.val
  · have hik' : i < n := (UScalar.lt_equiv _ _).mpr (by simpa using hik)
    simp only [hik', ite_true]
    have hlen : i.val < saved_partials.length := by
      have h2048 : saved_partials.length = 2048 := by simp [Array.length_eq]
      omega
    step as ⟨p, hp⟩ <;> first | exact hlen | skip
    have hpli : i.val < partials.length := by omega
    step as ⟨s, hs⟩ <;> first | exact hpli | skip
    step as ⟨i1, hi1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [show s = partials.set i p from by assumption]; exact Slice.set_length _ _ _
    · rw [hi1]
    · exact hik
  · have hik' : ¬ (i < n) := fun hh => hik (by
      have := (UScalar.lt_equiv _ _).mp hh; simpa using this)
    simp only [hik', ite_false]
    exact (spec_ok (ControlFlow.done partials)).mpr rfl

theorem drain_loop1_len (saved_partials : Array pc.Partial 2048#usize)
    (partials : Slice pc.Partial) (n : Usize) (hn : n.val ≤ 2048)
    (hplen : n.val ≤ partials.length) :
    pc_stream_drain_ops_loop1 partials saved_partials n 0#usize ⦃ r =>
      r.length = partials.length ⦄ := by
  unfold pc_stream_drain_ops_loop1
  apply loop.spec_decr_nat (fun s => n.val - s.2.val)
    (fun s => s.2.val ≤ n.val ∧ s.1.length = partials.length)
  · rintro ⟨ps, kk⟩ ⟨hkn0, hlen0⟩
    have hkn : kk.val ≤ n.val := by simpa using hkn0
    have hlen : ps.length = partials.length := by simpa using hlen0
    have hplen' : n.val ≤ ps.length := by rw [hlen]; exact hplen
    apply spec_mono (drain_loop1_body_spec saved_partials ps n kk hkn hn hplen') ?_
    intro r hr
    cases r with
    | done y =>
      dsimp only at hr ⊢
      exact hr.trans hlen
    | cont y =>
      dsimp only at hr ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hr.2.1]; omega
      · rw [hr.1]; exact hlen
      · rw [hr.2.1]; omega
  · exact ⟨by simp, rfl⟩

theorem repeat_2048_eq (s : pc.Partial) :
    core.array.repeat 2048#usize pc.Partial.Insts.CoreCloneClone s
      ⦃ a => a = Array.repeat 2048#usize s ⦄ := by
  apply StorageProof.triple
  apply CoreModels.core.array.repeat_spec
  intro y
  simp [pc.Partial.Insts.CoreCloneClone.clone, Std.Do.Triple, Std.Do.WP.wp,
    Std.Do.PredTrans.apply]

theorem repeat_2048_true (s : pc.Partial) :
    core.array.repeat 2048#usize pc.Partial.Insts.CoreCloneClone s ⦃ _ => True ⦄ := by
  refine spec_mono (repeat_2048_eq s) ?_
  intro _ _; trivial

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

theorem is_blackwell_true_spec (v : pma.Variant) :
    pc.pc_is_blackwell v ⦃ _ => True ⦄ := by
  unfold pc.pc_is_blackwell
  cases v <;> exact (spec_ok _).mpr trivial

theorem acquire_fence_true {O : Type} (inst : PcStreamOs O) (os : O)
    (h : inst.acquire_fence os ⦃ _ => True ⦄) :
    inst.acquire_fence os ⦃ _ => True ⦄ := h

/-! ### `pc_stream_drain_ops`: error paths -/

theorem drain_no_channel {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial) (out : Slice pc.Sample)
    (hc : st.channel = .None) :
    pc_stream_drain_ops inst os st partials out ⦃ r =>
      r.1 = ((-19)#i32, 0#usize, 0#u64, false) ∧ r.2.1 = os ∧ r.2.2.1 = st ∧
        r.2.2.2.1 = partials ∧ r.2.2.2.2 = out ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem drain_no_variant {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (hc : st.channel = .Some ch) (hv : st.variant = .None) :
    pc_stream_drain_ops inst os st partials out ⦃ r =>
      r.1 = ((-19)#i32, 0#usize, 0#u64, false) ∧ r.2.1 = os ∧ r.2.2.1 = st ∧
        r.2.2.2.1 = partials ∧ r.2.2.2.2 = out ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc, hv]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem drain_no_mapping {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (hc : st.channel = .Some ch)
    (hv : st.variant = .Some v) (haddr : st.mapping.address = 0#usize) :
    pc_stream_drain_ops inst os st partials out ⦃ r =>
      r.1 = ((-19)#i32, 0#usize, 0#u64, false) ∧ r.2.1 = os ∧ r.2.2.1 = st ∧
        r.2.2.2.1 = partials ∧ r.2.2.2.2 = out ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc, hv, haddr]
  simp only [reduceCtorEq, ite_true]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem drain_small_buf {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (hc : st.channel = .Some ch)
    (hv : st.variant = .Some v) (haddr : st.mapping.address ≠ 0#usize)
    (hbs : st.buf_size.val < 32) :
    pc_stream_drain_ops inst os st partials out ⦃ r =>
      r.1 = ((-19)#i32, 0#usize, 0#u64, false) ∧ r.2.1 = os ∧ r.2.2.1 = st ∧
        r.2.2.2.1 = partials ∧ r.2.2.2.2 = out ⦄ := by
  unfold pc_stream_drain_ops
  rw [hc, hv]
  have hne : (st.mapping.address = 0#usize) = false := by
    by_cases h : st.mapping.address = 0#usize
    · exact absurd h haddr
    · simp [h]
  simp only [hne, ite_false]
  have hlt : st.buf_size < 32#u64 := (UScalar.lt_equiv _ _).mpr (by simpa using hbs)
  simp only [hlt, ite_true]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem drain_pm_update_err {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (err : I32)
    (hc : st.channel = .Some ch) (hv : st.variant = .Some v)
    (haddr : st.mapping.address ≠ 0#usize) (hbs : ¬ st.buf_size < 32#u64)
    (herr : err ≠ 0#i32)
    (hpm : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_update o prof
        { consumed := 0#u64, update := 1#u8, wait := 1#u8, available := 0#u64,
          request := 1#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = err ⦄) :
    pc_stream_drain_ops inst os st partials out ⦃ r =>
      r.1.1 = err ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2 = out ⦄ := by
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
  have hne2 : (rc != 0#i32) = true := by rw [hrc']; exact bne_iff_ne.mpr herr
  simp only [hne2, ite_true]
  show ((let (rc, os1, cursor1) := (rc, os1, cursor1)
      if (rc != 0#i32) = true then ok ((rc, 0#usize, 0#u64, false), os1, st, partials, out)
      else
        if (cursor1.overflow != 0#u8) = true then do
          let partials1 ← reset_partials partials
          let avail ← if cursor1.available > st.buf_size then ok st.buf_size else ok cursor1.available
          let i ← avail % 32#u64
          let avail1 ← avail - i
          if (avail1 != 0#u64) = true then do
              let (arc, os2, _) ←
                inst.pm_update os1
                    { fd := st.root.fd, client := st.root.client, parent := counter_ops.SUB,
                      object := counter_ops.PROFILER_OBJ }
                    { consumed := avail1, update := 0#u8, wait := 0#u8, available := 0#u64, request := 0#u8, put := 0#u64,
                      channel := ch, overflow := 0#u8 }
              if (arc != 0#i32) = true then
                  ok
                    ((arc, 0#usize, 1#u64, true), os2,
                      { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                        channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                        topology := st.topology, buf_size := st.buf_size, get := st.get, streaming := st.streaming,
                        overflow_seen := true },
                      partials1, out)
                else do
                  let i1 ← advance_get st.get avail1 st.buf_size
                  ok
                      ((0#i32, 0#usize, 1#u64, true), os2,
                        { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                          channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                          topology := st.topology, buf_size := st.buf_size, get := i1, streaming := st.streaming,
                          overflow_seen := true },
                        partials1, out)
            else
              ok
                ((0#i32, 0#usize, 1#u64, true), os1,
                  { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                    channel := core.option.Option.Some ch, variant := core.option.Option.Some v, topology := st.topology,
                    buf_size := st.buf_size, get := st.get, streaming := st.streaming, overflow_seen := true },
                  partials1, out)
        else do
          let i ← cursor1.available % 32#u64
          let avail ← cursor1.available - i
          if avail = 0#u64 then ok ((0#i32, 0#usize, 0#u64, false), os1, st, partials, out)
            else do
              let i1 ← core.slice.Slice.len out
              if i1 < 4#usize then ok ((0#i32, 0#usize, 0#u64, false), os1, st, partials, out)
                else do
                  let o ← pma.span st.get avail st.buf_size false
                  match o with
                    | none => ok (((-71)#i32, 0#usize, 0#u64, false), os1, st, partials, out)
                    | some t =>
                      let (first, second, _) := t
                      do
                      let os2 ← inst.acquire_fence os1
                      let bw ← pc_is_blackwell v
                      let saved ←
                        core.array.repeat 2048#usize Partial.Insts.CoreCloneClone { bits := 0#u64, used := 0#u8 }
                      let i2 ← core.slice.Slice.len partials
                      let n ← if i2 < 2048#usize then ok i2 else ok 2048#usize
                      let saved_partials ← pc_stream_drain_ops_loop0 partials saved n 0#usize
                      let (c1, partials1, out1, emitted, dropped, budget) ←
                        drain_span_packets inst os2 st.mapping.address st.get first bw partials out 0#usize 0#u64
                            PC_DRAIN_MAX_PACKETS
                      let (partials2, out2, emitted1, dropped1, c2) ←
                        if c1 = first then
                            if second ≥ 32#u64 then do
                              let (c21, partials3, out3, emitted2, dropped2, _) ←
                                drain_span_packets inst os2 st.mapping.address 0#u64 second bw partials1 out1 emitted
                                    dropped budget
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
                              let i3 ← core.slice.Slice.len partials2
                              let n1 ← if i3 < 2048#usize then ok i3 else ok 2048#usize
                              let partials3 ← pc_stream_drain_ops_loop1 partials2 saved_partials n1 0#usize
                              ok ((arc, emitted1, dropped1, false), os3, st, partials3, out2)
                            else do
                              let i3 ← advance_get st.get consumed st.buf_size
                              ok
                                  ((0#i32, emitted1, dropped1, false), os3,
                                    { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                                      channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                                      topology := st.topology, buf_size := st.buf_size, get := i3,
                                      streaming := st.streaming, overflow_seen := st.overflow_seen },
                                    partials2, out2)
                      else ok ((0#i32, emitted1, dropped1, false), os2, st, partials2, out2)) :
    RustM ((I32 × Usize × U64 × Bool) × O × PcStreamState × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = err ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
      r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2 = out ⦄
  simp only [show (rc != 0#i32) = true from by rw [hrc']; exact bne_iff_ne.mpr herr, ite_true]
  exact (spec_ok _).mpr ⟨hrc', rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem reset_partials_true (partials : Slice pc.Partial) :
    reset_partials partials ⦃ _ => True ⦄ := by
  apply spec_mono (reset_partials_len partials) ?_
  intro _ _; trivial

theorem drain_overflow_ack {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (avail0 : U64)
    (hc : st.channel = .Some ch) (hv : st.variant = .Some v)
    (haddr : st.mapping.address ≠ 0#usize) (hbs : ¬ st.buf_size < 32#u64)
    (hbsmax : st.buf_size.val ≤ 536870912)
    (hpm_probe : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_update o prof
        { consumed := 0#u64, update := 1#u8, wait := 1#u8, available := 0#u64,
          request := 1#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ∧ r.2.2.overflow = 1#u8 ∧ r.2.2.available = avail0 ⦄)
    (hpm_ack : ∀ (o : O) (a1 : U64) (arc : I32),
      inst.pm_update o (profiler_ops.RmIds.mk st.root.fd st.root.client
        counter_ops.SUB counter_ops.PROFILER_OBJ)
        { consumed := a1, update := 0#u8, wait := 0#u8, available := 0#u64,
          request := 0#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = arc ⦄) :
    pc_stream_drain_ops inst os st partials out ⦃ r =>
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
  show ((let (rc, os1, cursor1) := (rc, os1, cursor1)
      if (rc != 0#i32) = true then ok ((rc, 0#usize, 0#u64, false), os1, st, partials, out)
      else
        if (cursor1.overflow != 0#u8) = true then do
          let partials1 ← reset_partials partials
          let avail ← if cursor1.available > st.buf_size then ok st.buf_size else ok cursor1.available
          let i ← avail % 32#u64
          let avail1 ← avail - i
          if (avail1 != 0#u64) = true then do
              let (arc, os2, _) ←
                inst.pm_update os1
                    { fd := st.root.fd, client := st.root.client, parent := counter_ops.SUB,
                      object := counter_ops.PROFILER_OBJ }
                    { consumed := avail1, update := 0#u8, wait := 0#u8, available := 0#u64, request := 0#u8, put := 0#u64,
                      channel := ch, overflow := 0#u8 }
              if (arc != 0#i32) = true then
                  ok
                    ((arc, 0#usize, 1#u64, true), os2,
                      { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                        channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                        topology := st.topology, buf_size := st.buf_size, get := st.get, streaming := st.streaming,
                        overflow_seen := true },
                      partials1, out)
                else do
                  let i1 ← advance_get st.get avail1 st.buf_size
                  ok
                      ((0#i32, 0#usize, 1#u64, true), os2,
                        { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                          channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                          topology := st.topology, buf_size := st.buf_size, get := i1, streaming := st.streaming,
                          overflow_seen := true },
                        partials1, out)
            else
              ok
                ((0#i32, 0#usize, 1#u64, true), os1,
                  { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                    channel := core.option.Option.Some ch, variant := core.option.Option.Some v, topology := st.topology,
                    buf_size := st.buf_size, get := st.get, streaming := st.streaming, overflow_seen := true },
                  partials1, out)
        else do
          let i ← cursor1.available % 32#u64
          let avail ← cursor1.available - i
          if avail = 0#u64 then ok ((0#i32, 0#usize, 0#u64, false), os1, st, partials, out)
            else do
              let i1 ← core.slice.Slice.len out
              if i1 < 4#usize then ok ((0#i32, 0#usize, 0#u64, false), os1, st, partials, out)
                else do
                  let o ← pma.span st.get avail st.buf_size false
                  match o with
                    | none => ok (((-71)#i32, 0#usize, 0#u64, false), os1, st, partials, out)
                    | some t =>
                      let (first, second, _) := t
                      do
                      let os2 ← inst.acquire_fence os1
                      let bw ← pc_is_blackwell v
                      let saved ←
                        core.array.repeat 2048#usize Partial.Insts.CoreCloneClone { bits := 0#u64, used := 0#u8 }
                      let i2 ← core.slice.Slice.len partials
                      let n ← if i2 < 2048#usize then ok i2 else ok 2048#usize
                      let saved_partials ← pc_stream_drain_ops_loop0 partials saved n 0#usize
                      let (c1, partials1, out1, emitted, dropped, budget) ←
                        drain_span_packets inst os2 st.mapping.address st.get first bw partials out 0#usize 0#u64
                            PC_DRAIN_MAX_PACKETS
                      let (partials2, out2, emitted1, dropped1, c2) ←
                        if c1 = first then
                            if second ≥ 32#u64 then do
                              let (c21, partials3, out3, emitted2, dropped2, _) ←
                                drain_span_packets inst os2 st.mapping.address 0#u64 second bw partials1 out1 emitted
                                    dropped budget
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
                              let i3 ← core.slice.Slice.len partials2
                              let n1 ← if i3 < 2048#usize then ok i3 else ok 2048#usize
                              let partials3 ← pc_stream_drain_ops_loop1 partials2 saved_partials n1 0#usize
                              ok ((arc, emitted1, dropped1, false), os3, st, partials3, out2)
                            else do
                              let i3 ← advance_get st.get consumed st.buf_size
                              ok
                                  ((0#i32, emitted1, dropped1, false), os3,
                                    { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                                      channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                                      topology := st.topology, buf_size := st.buf_size, get := i3,
                                      streaming := st.streaming, overflow_seen := st.overflow_seen },
                                    partials2, out2)
                        else ok ((0#i32, emitted1, dropped1, false), os2, st, partials2, out2)) :
    RustM ((I32 × Usize × U64 × Bool) × O × PcStreamState × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
      r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 1#u64 ∧ r.1.2.2.2 = true ⦄
  simp only [show (rc != 0#i32) = false from by rw [hrc0]; decide, ite_false]
  simp only [show (cursor1.overflow != 0#u8) = true from by rw [hover]; decide, ite_true]
  apply spec_bind (reset_partials_true partials) ?_
  intro partials1 _
  by_cases hav : cursor1.available > st.buf_size
  · simp only [hav, ite_true, bind_ok]
    apply spec_bind (u64_mod_spec st.buf_size 32#u64 (by decide)) ?_
    intro i hi
    apply spec_bind (u64_sub_spec st.buf_size i (by rw [hi.1]; exact Nat.mod_le _ _)) ?_
    intro avail1 hsub
    by_cases hnz : (avail1 != 0#u64) = true
    · simp only [hnz, ite_true]
      apply spec_bind (hpm_ack os1 avail1 0#i32) ?_
      intro y hark
      obtain ⟨arc, os2, cursor2⟩ := y
      have harc0 : arc = 0#i32 := hark
      show ((let (arc, os2, cursor2) := (arc, os2, cursor2)
        if (arc != 0#i32) = true then
          ok ((arc, 0#usize, 1#u64, true), os2,
            { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
              channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
              topology := st.topology, buf_size := st.buf_size, get := st.get, streaming := st.streaming,
              overflow_seen := true }, partials1, out)
        else do
          let i1 ← advance_get st.get avail1 st.buf_size
          ok ((0#i32, 0#usize, 1#u64, true), os2,
            { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
              channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
              topology := st.topology, buf_size := st.buf_size, get := i1, streaming := st.streaming,
              overflow_seen := true }, partials1, out)) :
        RustM ((I32 × Usize × U64 × Bool) × O × PcStreamState × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
        r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 1#u64 ∧ r.1.2.2.2 = true ⦄
      simp only [show (arc != 0#i32) = false from by rw [harc0]; decide, ite_false]
      apply spec_bind (advance_get_spec st.get avail1 st.buf_size hbsmax) ?_
      intro _ _
      exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl⟩
    · have hzero : avail1 = 0#u64 := by
        by_cases hh : avail1 = 0#u64
        · exact hh
        · exfalso; apply hnz; simp [hh]
      rw [hzero]
      simp only [show ((0#u64 : U64) != 0#u64) = false from by decide, ite_false]
      exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hav, ite_false, bind_ok]
    apply spec_bind (u64_mod_spec cursor1.available 32#u64 (by decide)) ?_
    intro i hi
    apply spec_bind (u64_sub_spec cursor1.available i (by rw [hi.1]; exact Nat.mod_le _ _)) ?_
    intro avail1 hsub
    by_cases hnz : (avail1 != 0#u64) = true
    · simp only [hnz, ite_true]
      apply spec_bind (hpm_ack os1 avail1 0#i32) ?_
      intro y hark
      obtain ⟨arc, os2, cursor2⟩ := y
      have harc0 : arc = 0#i32 := hark
      show ((let (arc, os2, cursor2) := (arc, os2, cursor2)
        if (arc != 0#i32) = true then
          ok ((arc, 0#usize, 1#u64, true), os2,
            { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
              channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
              topology := st.topology, buf_size := st.buf_size, get := st.get, streaming := st.streaming,
              overflow_seen := true }, partials1, out)
        else do
          let i1 ← advance_get st.get avail1 st.buf_size
          ok ((0#i32, 0#usize, 1#u64, true), os2,
            { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
              channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
              topology := st.topology, buf_size := st.buf_size, get := i1, streaming := st.streaming,
              overflow_seen := true }, partials1, out)) :
        RustM ((I32 × Usize × U64 × Bool) × O × PcStreamState × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
        r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 1#u64 ∧ r.1.2.2.2 = true ⦄
      simp only [show (arc != 0#i32) = false from by rw [harc0]; decide, ite_false]
      apply spec_bind (advance_get_spec st.get avail1 st.buf_size hbsmax) ?_
      intro _ _
      exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl⟩
    · have hzero : avail1 = 0#u64 := by
        by_cases hh : avail1 = 0#u64
        · exact hh
        · exfalso; apply hnz; simp [hh]
      rw [hzero]
      simp only [show ((0#u64 : U64) != 0#u64) = false from by decide, ite_false]
      exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl⟩

theorem drain_overflow_ack_err {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial) (out : Slice pc.Sample)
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
    pc_stream_drain_ops inst os st partials out ⦃ r =>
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
  show ((let (rc, os1, cursor1) := (rc, os1, cursor1)
      if (rc != 0#i32) = true then ok ((rc, 0#usize, 0#u64, false), os1, st, partials, out)
      else
        if (cursor1.overflow != 0#u8) = true then do
          let partials1 ← reset_partials partials
          let avail ← if cursor1.available > st.buf_size then ok st.buf_size else ok cursor1.available
          let i ← avail % 32#u64
          let avail1 ← avail - i
          if (avail1 != 0#u64) = true then do
              let (arc, os2, _) ←
                inst.pm_update os1
                    { fd := st.root.fd, client := st.root.client, parent := counter_ops.SUB,
                      object := counter_ops.PROFILER_OBJ }
                    { consumed := avail1, update := 0#u8, wait := 0#u8, available := 0#u64, request := 0#u8, put := 0#u64,
                      channel := ch, overflow := 0#u8 }
              if (arc != 0#i32) = true then
                  ok
                    ((arc, 0#usize, 1#u64, true), os2,
                      { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                        channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                        topology := st.topology, buf_size := st.buf_size, get := st.get, streaming := st.streaming,
                        overflow_seen := true },
                      partials1, out)
                else do
                  let i1 ← advance_get st.get avail1 st.buf_size
                  ok
                      ((0#i32, 0#usize, 1#u64, true), os2,
                        { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                          channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                          topology := st.topology, buf_size := st.buf_size, get := i1, streaming := st.streaming,
                          overflow_seen := true },
                        partials1, out)
            else
              ok
                ((0#i32, 0#usize, 1#u64, true), os1,
                  { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                    channel := core.option.Option.Some ch, variant := core.option.Option.Some v, topology := st.topology,
                    buf_size := st.buf_size, get := st.get, streaming := st.streaming, overflow_seen := true },
                  partials1, out)
        else do
          let i ← cursor1.available % 32#u64
          let avail ← cursor1.available - i
          if avail = 0#u64 then ok ((0#i32, 0#usize, 0#u64, false), os1, st, partials, out)
            else do
              let i1 ← core.slice.Slice.len out
              if i1 < 4#usize then ok ((0#i32, 0#usize, 0#u64, false), os1, st, partials, out)
                else do
                  let o ← pma.span st.get avail st.buf_size false
                  match o with
                    | none => ok (((-71)#i32, 0#usize, 0#u64, false), os1, st, partials, out)
                    | some t =>
                      let (first, second, _) := t
                      do
                      let os2 ← inst.acquire_fence os1
                      let bw ← pc_is_blackwell v
                      let saved ←
                        core.array.repeat 2048#usize Partial.Insts.CoreCloneClone { bits := 0#u64, used := 0#u8 }
                      let i2 ← core.slice.Slice.len partials
                      let n ← if i2 < 2048#usize then ok i2 else ok 2048#usize
                      let saved_partials ← pc_stream_drain_ops_loop0 partials saved n 0#usize
                      let (c1, partials1, out1, emitted, dropped, budget) ←
                        drain_span_packets inst os2 st.mapping.address st.get first bw partials out 0#usize 0#u64
                            PC_DRAIN_MAX_PACKETS
                      let (partials2, out2, emitted1, dropped1, c2) ←
                        if c1 = first then
                            if second ≥ 32#u64 then do
                              let (c21, partials3, out3, emitted2, dropped2, _) ←
                                drain_span_packets inst os2 st.mapping.address 0#u64 second bw partials1 out1 emitted
                                    dropped budget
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
                              let i3 ← core.slice.Slice.len partials2
                              let n1 ← if i3 < 2048#usize then ok i3 else ok 2048#usize
                              let partials3 ← pc_stream_drain_ops_loop1 partials2 saved_partials n1 0#usize
                              ok ((arc, emitted1, dropped1, false), os3, st, partials3, out2)
                            else do
                              let i3 ← advance_get st.get consumed st.buf_size
                              ok
                                  ((0#i32, emitted1, dropped1, false), os3,
                                    { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                                      channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                                      topology := st.topology, buf_size := st.buf_size, get := i3,
                                      streaming := st.streaming, overflow_seen := st.overflow_seen },
                                    partials2, out2)
                      else ok ((0#i32, emitted1, dropped1, false), os2, st, partials2, out2)) :
    RustM ((I32 × Usize × U64 × Bool) × O × PcStreamState × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = arc0 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 1#u64 ∧ r.1.2.2.2 = true ∧
      r.2.2.1.get = st.get ∧ r.2.2.1.overflow_seen = true ⦄
  simp only [show (rc != 0#i32) = false from by rw [hrc0]; decide, ite_false]
  simp only [show (cursor1.overflow != 0#u8) = true from by rw [hover]; decide, ite_true]
  apply spec_bind (reset_partials_true partials) ?_
  intro partials1 _
  by_cases hav : cursor1.available > st.buf_size
  · simp only [hav, ite_true, bind_ok]
    apply spec_bind (u64_mod_spec st.buf_size 32#u64 (by decide)) ?_
    intro i hi
    apply spec_bind (u64_sub_spec st.buf_size i (by rw [hi.1]; exact Nat.mod_le _ _)) ?_
    intro avail1 hsub
    by_cases hnz : (avail1 != 0#u64) = true
    · simp only [hnz, ite_true]
      apply spec_bind (hpm_ack os1 avail1) ?_
      intro y hark
      obtain ⟨arc, os2, cursor2⟩ := y
      have harc0 : arc = arc0 := hark
      show ((let (arc, os2, cursor2) := (arc, os2, cursor2)
        if (arc != 0#i32) = true then
          ok ((arc, 0#usize, 1#u64, true), os2,
            { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
              channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
              topology := st.topology, buf_size := st.buf_size, get := st.get, streaming := st.streaming,
              overflow_seen := true }, partials1, out)
        else do
          let i1 ← advance_get st.get avail1 st.buf_size
          ok ((0#i32, 0#usize, 1#u64, true), os2,
            { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
              channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
              topology := st.topology, buf_size := st.buf_size, get := i1, streaming := st.streaming,
              overflow_seen := true }, partials1, out)) :
        RustM ((I32 × Usize × U64 × Bool) × O × PcStreamState × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
        r.1.1 = arc0 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 1#u64 ∧ r.1.2.2.2 = true ∧
          r.2.2.1.get = st.get ∧ r.2.2.1.overflow_seen = true ⦄
      simp only [show (arc != 0#i32) = true from by rw [harc0]; exact bne_iff_ne.mpr herr, ite_true]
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
    · simp only [hnz, ite_true]
      apply spec_bind (hpm_ack os1 avail1) ?_
      intro y hark
      obtain ⟨arc, os2, cursor2⟩ := y
      have harc0 : arc = arc0 := hark
      show ((let (arc, os2, cursor2) := (arc, os2, cursor2)
        if (arc != 0#i32) = true then
          ok ((arc, 0#usize, 1#u64, true), os2,
            { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
              channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
              topology := st.topology, buf_size := st.buf_size, get := st.get, streaming := st.streaming,
              overflow_seen := true }, partials1, out)
        else do
          let i1 ← advance_get st.get avail1 st.buf_size
          ok ((0#i32, 0#usize, 1#u64, true), os2,
            { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
              channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
              topology := st.topology, buf_size := st.buf_size, get := i1, streaming := st.streaming,
              overflow_seen := true }, partials1, out)) :
        RustM ((I32 × Usize × U64 × Bool) × O × PcStreamState × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
        r.1.1 = arc0 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 1#u64 ∧ r.1.2.2.2 = true ∧
          r.2.2.1.get = st.get ∧ r.2.2.1.overflow_seen = true ⦄
      simp only [show (arc != 0#i32) = true from by rw [harc0]; exact bne_iff_ne.mpr herr, ite_true]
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
    (st : PcStreamState) (partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (avail0 : U64)
    (hc : st.channel = .Some ch) (hv : st.variant = .Some v)
    (haddr : st.mapping.address ≠ 0#usize) (hbs : ¬ st.buf_size < 32#u64)
    (hpm : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_update o prof
        { consumed := 0#u64, update := 1#u8, wait := 1#u8, available := 0#u64,
          request := 1#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ∧ r.2.2.overflow = 0#u8 ∧ r.2.2.available = avail0 ⦄)
    (h32 : avail0.val < 32) :
    pc_stream_drain_ops inst os st partials out ⦃ r =>
      r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2 = out ⦄ := by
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

  show ((let (rc, os1, cursor1) := (rc, os1, cursor1)
      if (rc != 0#i32) = true then ok ((rc, 0#usize, 0#u64, false), os1, st, partials, out)
      else
        if (cursor1.overflow != 0#u8) = true then do
          let partials1 ← reset_partials partials
          let avail ← if cursor1.available > st.buf_size then ok st.buf_size else ok cursor1.available
          let i ← avail % 32#u64
          let avail1 ← avail - i
          if (avail1 != 0#u64) = true then do
              let (arc, os2, _) ←
                inst.pm_update os1
                    { fd := st.root.fd, client := st.root.client, parent := counter_ops.SUB,
                      object := counter_ops.PROFILER_OBJ }
                    { consumed := avail1, update := 0#u8, wait := 0#u8, available := 0#u64, request := 0#u8, put := 0#u64,
                      channel := ch, overflow := 0#u8 }
              if (arc != 0#i32) = true then
                  ok
                    ((arc, 0#usize, 1#u64, true), os2,
                      { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                        channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                        topology := st.topology, buf_size := st.buf_size, get := st.get, streaming := st.streaming,
                        overflow_seen := true },
                      partials1, out)
                else do
                  let i1 ← advance_get st.get avail1 st.buf_size
                  ok
                      ((0#i32, 0#usize, 1#u64, true), os2,
                        { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                          channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                          topology := st.topology, buf_size := st.buf_size, get := i1, streaming := st.streaming,
                          overflow_seen := true },
                        partials1, out)
            else
              ok
                ((0#i32, 0#usize, 1#u64, true), os1,
                  { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                    channel := core.option.Option.Some ch, variant := core.option.Option.Some v, topology := st.topology,
                    buf_size := st.buf_size, get := st.get, streaming := st.streaming, overflow_seen := true },
                  partials1, out)
        else do
          let i ← cursor1.available % 32#u64
          let avail ← cursor1.available - i
          if avail = 0#u64 then ok ((0#i32, 0#usize, 0#u64, false), os1, st, partials, out)
            else do
              let i1 ← core.slice.Slice.len out
              if i1 < 4#usize then ok ((0#i32, 0#usize, 0#u64, false), os1, st, partials, out)
                else do
                  let o ← pma.span st.get avail st.buf_size false
                  match o with
                    | none => ok (((-71)#i32, 0#usize, 0#u64, false), os1, st, partials, out)
                    | some t =>
                      let (first, second, _) := t
                      do
                      let os2 ← inst.acquire_fence os1
                      let bw ← pc_is_blackwell v
                      let saved ←
                        core.array.repeat 2048#usize Partial.Insts.CoreCloneClone { bits := 0#u64, used := 0#u8 }
                      let i2 ← core.slice.Slice.len partials
                      let n ← if i2 < 2048#usize then ok i2 else ok 2048#usize
                      let saved_partials ← pc_stream_drain_ops_loop0 partials saved n 0#usize
                      let (c1, partials1, out1, emitted, dropped, budget) ←
                        drain_span_packets inst os2 st.mapping.address st.get first bw partials out 0#usize 0#u64
                            PC_DRAIN_MAX_PACKETS
                      let (partials2, out2, emitted1, dropped1, c2) ←
                        if c1 = first then
                            if second ≥ 32#u64 then do
                              let (c21, partials3, out3, emitted2, dropped2, _) ←
                                drain_span_packets inst os2 st.mapping.address 0#u64 second bw partials1 out1 emitted
                                    dropped budget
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
                              let i3 ← core.slice.Slice.len partials2
                              let n1 ← if i3 < 2048#usize then ok i3 else ok 2048#usize
                              let partials3 ← pc_stream_drain_ops_loop1 partials2 saved_partials n1 0#usize
                              ok ((arc, emitted1, dropped1, false), os3, st, partials3, out2)
                            else do
                              let i3 ← advance_get st.get consumed st.buf_size
                              ok
                                  ((0#i32, emitted1, dropped1, false), os3,
                                    { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                                      channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                                      topology := st.topology, buf_size := st.buf_size, get := i3,
                                      streaming := st.streaming, overflow_seen := st.overflow_seen },
                                    partials2, out2)
                      else ok ((0#i32, emitted1, dropped1, false), os2, st, partials2, out2)) :
    RustM ((I32 × Usize × U64 × Bool) × O × PcStreamState × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
      r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2 = out ⦄

  simp only [show (rc != 0#i32) = false from by rw [hrc0]; decide, ite_false]
  simp only [show (cursor1.overflow != 0#u8) = false from by rw [hover0]; decide, ite_false, bind_ok]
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
  rw [hav0]
  simp only [show ((0#u64 : U64) = 0#u64) = true from by decide, ite_true]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


theorem drain_small_out {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial) (out : Slice pc.Sample)
    (ch : U32) (v : pma.Variant) (avail0 : U64)
    (hc : st.channel = .Some ch) (hv : st.variant = .Some v)
    (haddr : st.mapping.address ≠ 0#usize) (hbs : ¬ st.buf_size < 32#u64)
    (hpm : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_update o prof
        { consumed := 0#u64, update := 1#u8, wait := 1#u8, available := 0#u64,
          request := 1#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ∧ r.2.2.overflow = 0#u8 ∧ r.2.2.available = avail0 ⦄)
    (h32 : 32 ≤ avail0.val) (hout : out.len < 4#usize) :
    pc_stream_drain_ops inst os st partials out ⦃ r =>
      r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2 = out ⦄ := by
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

  show ((let (rc, os1, cursor1) := (rc, os1, cursor1)
      if (rc != 0#i32) = true then ok ((rc, 0#usize, 0#u64, false), os1, st, partials, out)
      else
        if (cursor1.overflow != 0#u8) = true then do
          let partials1 ← reset_partials partials
          let avail ← if cursor1.available > st.buf_size then ok st.buf_size else ok cursor1.available
          let i ← avail % 32#u64
          let avail1 ← avail - i
          if (avail1 != 0#u64) = true then do
              let (arc, os2, _) ←
                inst.pm_update os1
                    { fd := st.root.fd, client := st.root.client, parent := counter_ops.SUB,
                      object := counter_ops.PROFILER_OBJ }
                    { consumed := avail1, update := 0#u8, wait := 0#u8, available := 0#u64, request := 0#u8, put := 0#u64,
                      channel := ch, overflow := 0#u8 }
              if (arc != 0#i32) = true then
                  ok
                    ((arc, 0#usize, 1#u64, true), os2,
                      { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                        channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                        topology := st.topology, buf_size := st.buf_size, get := st.get, streaming := st.streaming,
                        overflow_seen := true },
                      partials1, out)
                else do
                  let i1 ← advance_get st.get avail1 st.buf_size
                  ok
                      ((0#i32, 0#usize, 1#u64, true), os2,
                        { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                          channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                          topology := st.topology, buf_size := st.buf_size, get := i1, streaming := st.streaming,
                          overflow_seen := true },
                        partials1, out)
            else
              ok
                ((0#i32, 0#usize, 1#u64, true), os1,
                  { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                    channel := core.option.Option.Some ch, variant := core.option.Option.Some v, topology := st.topology,
                    buf_size := st.buf_size, get := st.get, streaming := st.streaming, overflow_seen := true },
                  partials1, out)
        else do
          let i ← cursor1.available % 32#u64
          let avail ← cursor1.available - i
          if avail = 0#u64 then ok ((0#i32, 0#usize, 0#u64, false), os1, st, partials, out)
            else do
              let i1 ← core.slice.Slice.len out
              if i1 < 4#usize then ok ((0#i32, 0#usize, 0#u64, false), os1, st, partials, out)
                else do
                  let o ← pma.span st.get avail st.buf_size false
                  match o with
                    | none => ok (((-71)#i32, 0#usize, 0#u64, false), os1, st, partials, out)
                    | some t =>
                      let (first, second, _) := t
                      do
                      let os2 ← inst.acquire_fence os1
                      let bw ← pc_is_blackwell v
                      let saved ←
                        core.array.repeat 2048#usize Partial.Insts.CoreCloneClone { bits := 0#u64, used := 0#u8 }
                      let i2 ← core.slice.Slice.len partials
                      let n ← if i2 < 2048#usize then ok i2 else ok 2048#usize
                      let saved_partials ← pc_stream_drain_ops_loop0 partials saved n 0#usize
                      let (c1, partials1, out1, emitted, dropped, budget) ←
                        drain_span_packets inst os2 st.mapping.address st.get first bw partials out 0#usize 0#u64
                            PC_DRAIN_MAX_PACKETS
                      let (partials2, out2, emitted1, dropped1, c2) ←
                        if c1 = first then
                            if second ≥ 32#u64 then do
                              let (c21, partials3, out3, emitted2, dropped2, _) ←
                                drain_span_packets inst os2 st.mapping.address 0#u64 second bw partials1 out1 emitted
                                    dropped budget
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
                              let i3 ← core.slice.Slice.len partials2
                              let n1 ← if i3 < 2048#usize then ok i3 else ok 2048#usize
                              let partials3 ← pc_stream_drain_ops_loop1 partials2 saved_partials n1 0#usize
                              ok ((arc, emitted1, dropped1, false), os3, st, partials3, out2)
                            else do
                              let i3 ← advance_get st.get consumed st.buf_size
                              ok
                                  ((0#i32, emitted1, dropped1, false), os3,
                                    { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                                      channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                                      topology := st.topology, buf_size := st.buf_size, get := i3,
                                      streaming := st.streaming, overflow_seen := st.overflow_seen },
                                    partials2, out2)
                      else ok ((0#i32, emitted1, dropped1, false), os2, st, partials2, out2)) :
    RustM ((I32 × Usize × U64 × Bool) × O × PcStreamState × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = 0#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
      r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2 = out ⦄

  simp only [show (rc != 0#i32) = false from by rw [hrc0]; decide, ite_false]
  simp only [show (cursor1.overflow != 0#u8) = false from by rw [hover0]; decide, ite_false, bind_ok]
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
  have hne' : (avail = 0#u64) = false := by
    by_cases h : avail = 0#u64
    · exact absurd h hav_ne
    · simp [h]
  simp only [hne', ite_false]
  rw [show core.slice.Slice.len out = ok out.len from rfl]
  simp only [bind_ok]
  have hlt : out.len.val < (4#usize).val := by
    have h2 : (4#usize : Usize).val = 4 := rfl
    rw [h2]
    have := (UScalar.lt_equiv _ _).mp hout
    rw [h2] at this
    exact this
  have hlt' : out.len < 4#usize := (UScalar.lt_equiv _ _).mpr hlt
  simp only [hlt', ite_true]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem drain_span_none {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial) (out : Slice pc.Sample)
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
    pc_stream_drain_ops inst os st partials out ⦃ r =>
      r.1.1 = (-71)#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
        r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2 = out ⦄ := by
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

  show ((let (rc, os1, cursor1) := (rc, os1, cursor1)
      if (rc != 0#i32) = true then ok ((rc, 0#usize, 0#u64, false), os1, st, partials, out)
      else
        if (cursor1.overflow != 0#u8) = true then do
          let partials1 ← reset_partials partials
          let avail ← if cursor1.available > st.buf_size then ok st.buf_size else ok cursor1.available
          let i ← avail % 32#u64
          let avail1 ← avail - i
          if (avail1 != 0#u64) = true then do
              let (arc, os2, _) ←
                inst.pm_update os1
                    { fd := st.root.fd, client := st.root.client, parent := counter_ops.SUB,
                      object := counter_ops.PROFILER_OBJ }
                    { consumed := avail1, update := 0#u8, wait := 0#u8, available := 0#u64, request := 0#u8, put := 0#u64,
                      channel := ch, overflow := 0#u8 }
              if (arc != 0#i32) = true then
                  ok
                    ((arc, 0#usize, 1#u64, true), os2,
                      { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                        channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                        topology := st.topology, buf_size := st.buf_size, get := st.get, streaming := st.streaming,
                        overflow_seen := true },
                      partials1, out)
                else do
                  let i1 ← advance_get st.get avail1 st.buf_size
                  ok
                      ((0#i32, 0#usize, 1#u64, true), os2,
                        { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                          channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                          topology := st.topology, buf_size := st.buf_size, get := i1, streaming := st.streaming,
                          overflow_seen := true },
                        partials1, out)
            else
              ok
                ((0#i32, 0#usize, 1#u64, true), os1,
                  { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                    channel := core.option.Option.Some ch, variant := core.option.Option.Some v, topology := st.topology,
                    buf_size := st.buf_size, get := st.get, streaming := st.streaming, overflow_seen := true },
                  partials1, out)
        else do
          let i ← cursor1.available % 32#u64
          let avail ← cursor1.available - i
          if avail = 0#u64 then ok ((0#i32, 0#usize, 0#u64, false), os1, st, partials, out)
            else do
              let i1 ← core.slice.Slice.len out
              if i1 < 4#usize then ok ((0#i32, 0#usize, 0#u64, false), os1, st, partials, out)
                else do
                  let o ← pma.span st.get avail st.buf_size false
                  match o with
                    | none => ok (((-71)#i32, 0#usize, 0#u64, false), os1, st, partials, out)
                    | some t =>
                      let (first, second, _) := t
                      do
                      let os2 ← inst.acquire_fence os1
                      let bw ← pc_is_blackwell v
                      let saved ←
                        core.array.repeat 2048#usize Partial.Insts.CoreCloneClone { bits := 0#u64, used := 0#u8 }
                      let i2 ← core.slice.Slice.len partials
                      let n ← if i2 < 2048#usize then ok i2 else ok 2048#usize
                      let saved_partials ← pc_stream_drain_ops_loop0 partials saved n 0#usize
                      let (c1, partials1, out1, emitted, dropped, budget) ←
                        drain_span_packets inst os2 st.mapping.address st.get first bw partials out 0#usize 0#u64
                            PC_DRAIN_MAX_PACKETS
                      let (partials2, out2, emitted1, dropped1, c2) ←
                        if c1 = first then
                            if second ≥ 32#u64 then do
                              let (c21, partials3, out3, emitted2, dropped2, _) ←
                                drain_span_packets inst os2 st.mapping.address 0#u64 second bw partials1 out1 emitted
                                    dropped budget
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
                              let i3 ← core.slice.Slice.len partials2
                              let n1 ← if i3 < 2048#usize then ok i3 else ok 2048#usize
                              let partials3 ← pc_stream_drain_ops_loop1 partials2 saved_partials n1 0#usize
                              ok ((arc, emitted1, dropped1, false), os3, st, partials3, out2)
                            else do
                              let i3 ← advance_get st.get consumed st.buf_size
                              ok
                                  ((0#i32, emitted1, dropped1, false), os3,
                                    { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                                      channel := core.option.Option.Some ch, variant := core.option.Option.Some v,
                                      topology := st.topology, buf_size := st.buf_size, get := i3,
                                      streaming := st.streaming, overflow_seen := st.overflow_seen },
                                    partials2, out2)
                      else ok ((0#i32, emitted1, dropped1, false), os2, st, partials2, out2)) :
    RustM ((I32 × Usize × U64 × Bool) × O × PcStreamState × (Slice pc.Partial) × (Slice pc.Sample))) ⦃ r =>
    r.1.1 = (-71)#i32 ∧ r.1.2.1 = 0#usize ∧ r.1.2.2.1 = 0#u64 ∧ r.1.2.2.2 = false ∧
      r.2.2.1 = st ∧ r.2.2.2.1 = partials ∧ r.2.2.2.2 = out ⦄

  simp only [show (rc != 0#i32) = false from by rw [hrc0]; decide, ite_false]
  simp only [show (cursor1.overflow != 0#u8) = false from by rw [hover0]; decide, ite_false, bind_ok]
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
  have hne' : (avail = 0#u64) = false := by
    by_cases h : avail = 0#u64
    · exact absurd h hav_ne
    · simp [h]
  simp only [hne', ite_false]
  rw [show core.slice.Slice.len out = ok out.len from rfl]
  simp only [bind_ok]
  have hge : (4#usize).val ≤ out.len.val := (UScalar.le_equiv _ _).mp hout
  have hnot : ¬ (out.len < 4#usize) := fun hh => by
    have h1 : out.len.val < (4#usize).val := (UScalar.lt_equiv _ _).mp hh
    omega
  simp only [hnot, ite_false]
  apply spec_bind (span_get_ge_none st.get avail st.buf_size hget) ?_
  intro o ho
  rw [ho]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


theorem drain_loop0_body_spec (partials : Slice pc.Partial) (n : Usize)
    (saved : Array pc.Partial 2048#usize) (i : Usize)
    (hi : i.val ≤ n.val) (hn : n.val ≤ 2048) (hplen : n.val ≤ partials.length) :
    pc_stream_drain_ops_loop0.body partials n saved i ⦃ r =>
      match r with
      | .done y => y.length = 2048
      | .cont y => y.1.length = 2048 ∧ y.2.val = i.val + 1 ∧ i.val < n.val ⦄ := by
  unfold pc_stream_drain_ops_loop0.body
  by_cases hik : i.val < n.val
  · have hik' : i < n := (UScalar.lt_equiv _ _).mpr hik
    simp only [hik', ite_true]
    have hli : i.val < partials.length := by omega
    step as ⟨p, hp⟩ <;> first | exact hli | skip
    step as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [ha, Array.set_length]; simp [Array.length_eq]
    · rw [hi1]
    · exact hik
  · have hik' : ¬ (i < n) := fun hh => hik ((UScalar.lt_equiv _ _).mp hh)
    simp only [hik', ite_false]
    exact (spec_ok (ControlFlow.done saved)).mpr (by simp [Array.length_eq])

theorem drain_loop0_true (partials : Slice pc.Partial)
    (saved : Array pc.Partial 2048#usize) (n : Usize) (i : Usize)
    (hi : i.val ≤ n.val) (hn : n.val ≤ 2048) (hplen : n.val ≤ partials.length) :
    pc_stream_drain_ops_loop0 partials saved n i ⦃ _ => True ⦄ := by
  unfold pc_stream_drain_ops_loop0
  apply loop.spec_decr_nat (fun s => n.val - s.2.val)
    (fun s => s.2.val ≤ n.val ∧ s.1.length = 2048)
  · rintro ⟨ps, kk⟩ ⟨hkn0, hlen0⟩
    have hkn : kk.val ≤ n.val := by simp only [] at hkn0 ⊢; exact hkn0
    have hlen : ps.length = 2048 := by simp only [] at hlen0 ⊢; exact hlen0
    apply spec_mono (drain_loop0_body_spec partials n ps kk hkn hn hplen) ?_
    intro r hr
    cases r with
    | done y =>
      dsimp only at hr ⊢
    | cont y =>
      dsimp only at hr ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hr.2.1]; omega
      · rw [hr.1]
      · rw [hr.2.1]; omega
  · refine ⟨hi, ?_⟩
    simp


end PcSamplingProof
