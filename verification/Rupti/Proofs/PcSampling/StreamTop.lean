import Rupti.Proofs.PcSampling.PcProofs
import Rupti.Proofs.PcSampling.BuildMask
import Rupti.Proofs.PcSampling.Crc
import Rupti.Proofs.PcSampling.Reset
import Rupti.Proofs.PcSampling.Drain
import Rupti.Proofs.PcSampling.Dma
open Aeneas Aeneas.Std RustM WP rupti CoreModels PcSamplingProof
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
namespace PcSamplingProof
open pc pc_stream

/-! ### Shared helpers -/

theorem u64_add_spec (a b : U64) (h : a.val + b.val ≤ U64.max) :
    (a + b) ⦃ r => r.val = a.val + b.val ⦄ := by
  step*

theorem bne_true_of_ne {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a b : α) (h : a ≠ b) :
    (a != b) = true := bne_iff_ne.mpr h

theorem bne_false_of_eq {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a b : α) (h : a = b) :
    (a != b) = false := by
  have hnt : ¬ (a != b) = true := by rw [bne_iff_ne]; exact fun hh => hh h
  cases hb : (a != b) <;> simp_all

theorem u64_mod_spec (a b : U64) (hb : b.val ≠ 0) :
    (a % b) ⦃ r => r.val = a.val % b.val ∧ r.val < b.val ⦄ := by
  step*

theorem u64_sub_spec (a b : U64) (h : b.val ≤ a.val) :
    (a - b) ⦃ r => r.val = a.val - b.val ⦄ := by
  step*

theorem client_profiler_spec (root : profiler_ops.RmIds) :
    counter_ops.client_profiler root ⦃ r =>
      r.fd = root.fd ∧ r.client = root.client ∧ r.parent = counter_ops.SUB ∧
      r.object = counter_ops.PROFILER_OBJ ⦄ := by
  unfold counter_ops.client_profiler
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl⟩

theorem cursor_empty_spec :
    rm_proto.Cursor.empty ⦃ r =>
      r.consumed = 0#u64 ∧ r.update = 0#u8 ∧ r.wait = 0#u8 ∧ r.available = 0#u64 ∧
      r.request = 0#u8 ∧ r.put = 0#u64 ∧ r.channel = 0#u32 ∧ r.overflow = 0#u8 ⦄ := by
  unfold rm_proto.Cursor.empty
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem stream_empty_spec :
    rm_proto.Stream.empty ⦃ r =>
      r.mem = 0#u32 ∧ r.off = 0#u64 ∧ r.size = 0#u64 ∧ r.available = 0#u32 ∧
      r.base = 0#u64 ∧ r.ctx = 0#u8 ∧ r.channel = 0#u32 ∧ r.va = 0#u64 ⦄ := by
  unfold rm_proto.Stream.empty
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem reset_partials_len (partials : Slice pc.Partial) :
    reset_partials partials ⦃ r => r.val.length = partials.val.length ⦄ := by
  unfold reset_partials
  apply spec_mono (reset_loop_spec partials 0#usize (by simp))
  intro r hr
  exact hr.1

theorem advance_get_spec (get delta buf_size : U64) (hbs : buf_size.val ≤ 536870912) :
    pc_stream.advance_get get delta buf_size ⦃ r =>
      (buf_size = 0#u64 → r = get) ∧
      (buf_size ≠ 0#u64 → r.val < buf_size.val ∧
        r.val = (get.val % buf_size.val + delta.val % buf_size.val) % buf_size.val) ⦄ := by
  unfold pc_stream.advance_get
  split
  · refine (spec_ok get).mpr ⟨fun _ => rfl, fun hh => absurd ‹buf_size = 0#u64› hh⟩
  · have hb : 0 < buf_size.val := Nat.pos_of_ne_zero (by
      intro hc; apply ‹¬buf_size = 0#u64›
      exact UScalar.eq_of_val_eq (by rw [hc]; rfl))
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have h1 : i.val < buf_size.val := by rw [hi]; exact Nat.mod_lt _ hb
    have h2 : i1.val < buf_size.val := by rw [hi1]; exact Nat.mod_lt _ hb
    have hbound : i.val + i1.val ≤ U64.max := by
      rw [U64.max_eq]; omega
    step as ⟨next, hnext⟩ <;> first | exact hbound | skip
    split
    · step as ⟨r, hr⟩ <;> first | exact (by
        exact (UScalar.le_equiv buf_size next).mp ‹next ≥ buf_size›) | skip
      have hge2 : buf_size.val ≤ next.val := (UScalar.le_equiv buf_size next).mp ‹next ≥ buf_size›
      have hb2 : next.val < 2 * buf_size.val := by omega
      have hlt2 : next.val - buf_size.val < buf_size.val := by omega
      refine ⟨fun hh => absurd hh ‹¬buf_size = 0#u64›, fun _ => ⟨?_, ?_⟩⟩
      · rw [hr]; exact hlt2
      · rw [hr, ← hi, ← hi1, ← hnext]
        have hmod : next.val % buf_size.val = next.val - buf_size.val := by
          conv_lhs => rw [show next.val = (next.val - buf_size.val) + buf_size.val by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        rw [hmod]
    · have hlt : next.val < buf_size.val := Nat.lt_of_not_ge
        ((UScalar.le_equiv buf_size next).not.mp ‹¬next ≥ buf_size›)
      refine (spec_ok next).mpr ⟨fun hh => absurd hh ‹¬buf_size = 0#u64›, fun _ => ⟨hlt, ?_⟩⟩
      rw [← hi, ← hi1, ← hnext]
      exact (Nat.mod_eq_of_lt hlt).symm

/-! ### PcStreamState.empty (full, including topology) -/

theorem empty_spec_full :
    pc_stream.PcStreamState.empty ⦃ r =>
      r.root.fd = (-1)#i32 ∧ r.root.client = 0#u32 ∧ r.root.parent = 0#u32 ∧
      r.root.object = 0#u32 ∧ r.gpu = (-1)#i32 ∧ r.map_fd = (-1)#i32 ∧
      r.mapping.device = 0#u32 ∧ r.mapping.memory = 0#u32 ∧ r.mapping.size = 0#usize ∧
      r.mapping.linear = 0#u64 ∧ r.mapping.address = 0#usize ∧ r.channel = .None ∧
      r.variant = .None ∧ r.buf_size = 0#u64 ∧ r.get = 0#u64 ∧ r.streaming = false ∧
      r.overflow_seen = false ∧ r.topology.architecture = 0#u32 ∧
      r.topology.implementation = 0#u32 ∧ r.topology.blackwell = 0#u32 ∧
      r.topology.gpcs = 0#u32 ∧ r.topology.max_tpc = 0#u32 ∧ r.topology.sms = 0#u32 ⦄ := by
  unfold pc_stream.PcStreamState.empty
  apply spec_bind topology_default_spec ?_
  intro t ht
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩

/-! ### Stop -/

theorem stop_ops_idle {O : Type} (inst : PcStreamOs O) (os : O) (st : PcStreamState)
    (h : st.streaming = false) :
    pc_stream_stop_ops inst os st ⦃ r => r.1 = 0#i32 ∧ r.2.1 = os ∧ r.2.2 = st ⦄ := by
  unfold pc_stream_stop_ops
  simp only [h, Bool.false_eq_true, ite_false]
  exact (spec_ok (0#i32, os, st)).mpr ⟨rfl, rfl, rfl⟩

theorem stop_ops_no_variant {O : Type} (inst : PcStreamOs O) (os : O) (st : PcStreamState)
    (hst : st.streaming = true) (hv : st.variant = .None) :
    pc_stream_stop_ops inst os st ⦃ r => r.1 = (-19)#i32 ∧ r.2.1 = os ∧ r.2.2 = st ⦄ := by
  unfold pc_stream_stop_ops
  rw [hst, hv]
  exact (spec_ok ((-19)#i32, os, st)).mpr ⟨rfl, rfl, rfl⟩

theorem stop_ops_active_ok {O : Type} (inst : PcStreamOs O) (os : O) (st : PcStreamState)
    (v : pma.Variant) (hst : st.streaming = true) (hv : st.variant = .Some v)
    (hdisarm : ∀ (o : O) (prof : profiler_ops.RmIds) (b : pma.ChipProfile) (off : U32),
      inst.pc_disarm o prof b off ⦃ r => r.1 = 0#i32 ⦄) :
    pc_stream_stop_ops inst os st ⦃ r => r.1 = 0#i32 ∧ r.2.2.streaming = false ∧
      r.2.2 = { st with streaming := false } ⦄ := by
  unfold pc_stream_stop_ops
  rw [hst, hv]
  apply spec_bind (client_profiler_spec st.root) ?_
  intro prof hp
  apply spec_bind (disarm_spec v) ?_
  intro off hgr
  apply spec_bind (hdisarm os prof counter_ops.BOUNDS off) ?_
  intro ⟨rc, os1⟩ hrc
  rw [show rc = 0#i32 from hrc]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl⟩

theorem stop_ops_active_err {O : Type} (inst : PcStreamOs O) (os : O) (st : PcStreamState)
    (v : pma.Variant) (err : I32) (hst : st.streaming = true) (hv : st.variant = .Some v)
    (hdisarm : ∀ (o : O) (prof : profiler_ops.RmIds) (b : pma.ChipProfile) (off : U32),
      inst.pc_disarm o prof b off ⦃ r => r.1 = err ⦄) :
    pc_stream_stop_ops inst os st ⦃ r => r.1 = err ∧
      (err = 0#i32 → r.2.2.streaming = false) ∧ (err ≠ 0#i32 → r.2.2 = st) ⦄ := by
  unfold pc_stream_stop_ops
  rw [hst, hv]
  apply spec_bind (client_profiler_spec st.root) ?_
  intro prof hp
  apply spec_bind (disarm_spec v) ?_
  intro off hgr
  apply spec_bind (hdisarm os prof counter_ops.BOUNDS off) ?_
  intro y hrc
  obtain ⟨rc, os1⟩ := y
  have herr : rc = err := hrc
  by_cases he : err = 0#i32
  · have h0 : rc = 0#i32 := by rw [herr]; exact he
    rw [show rc = 0#i32 from h0]
    exact (spec_ok _).mpr ⟨he.symm, fun _ => rfl, fun hh => absurd he hh⟩
  · have hne : rc ≠ 0#i32 := by rw [herr]; exact he
    show ((let (rc, os1) := (rc, os1); if rc = 0#i32 then ok (rc, os1, { st with streaming := false, variant := .Some v }) else ok (rc, os1, st)) :
      RustM (I32 × O × PcStreamState)) ⦃ r => r.1 = err ∧ (err = 0#i32 → r.2.2.streaming = false) ∧ (err ≠ 0#i32 → r.2.2 = st) ⦄
    simp only [hne, ite_false]
    exact (spec_ok _).mpr ⟨herr, fun hh => absurd hh he, fun _ => rfl⟩

/-! ### Start: error paths -/

theorem start_ops_streaming {O : Type} (inst : PcStreamOs O) (os : O) (st : PcStreamState)
    (partials : Slice pc.Partial) (h : st.streaming = true) :
    pc_stream_start_ops inst os st partials ⦃ r =>
      r.1 = (-16)#i32 ∧ r.2.1 = os ∧ r.2.2.1 = st ∧ r.2.2.2 = partials ⦄ := by
  unfold pc_stream_start_ops
  simp only [h, ite_true]
  exact (spec_ok ((-16)#i32, os, st, partials)).mpr ⟨rfl, rfl, rfl, rfl⟩

theorem start_ops_no_channel {O : Type} (inst : PcStreamOs O) (os : O) (st : PcStreamState)
    (partials : Slice pc.Partial) (hst : st.streaming = false) (hc : st.channel = .None) :
    pc_stream_start_ops inst os st partials ⦃ r =>
      r.1 = (-19)#i32 ∧ r.2.1 = os ∧ r.2.2.1 = st ∧ r.2.2.2 = partials ⦄ := by
  unfold pc_stream_start_ops
  rw [hst, hc]
  exact (spec_ok ((-19)#i32, os, st, partials)).mpr ⟨rfl, rfl, rfl, rfl⟩

theorem start_ops_pm_update_err {O : Type} (inst : PcStreamOs O) (os : O) (st : PcStreamState)
    (partials : Slice pc.Partial) (ch : U32) (err : I32)
    (hst : st.streaming = false) (hc : st.channel = .Some ch) (herr : err ≠ 0#i32)
    (hpm : ∀ (o : O) (prof : profiler_ops.RmIds) (c : rm_proto.Cursor),
      inst.pm_update o prof c ⦃ r => r.1 = err ⦄) :
    pc_stream_start_ops inst os st partials ⦃ r =>
      r.1 = err ∧ r.2.2.1 = st ∧ r.2.2.2 = partials ⦄ := by
  unfold pc_stream_start_ops
  rw [hst, hc]
  apply spec_bind (client_profiler_spec st.root) ?_
  intro prof hp
  apply spec_bind cursor_empty_spec ?_
  intro cursor hcur
  apply spec_bind (hpm os prof { cursor with update := 1#u8, wait := 1#u8, request := 1#u8, channel := ch }) ?_
  intro y hrc
  obtain ⟨rc, os1, cursor1⟩ := y
  have hrc' : rc = err := hrc
  have hne : rc ≠ 0#i32 := by rw [hrc']; exact herr
  have hne' : (rc != 0#i32) = true := bne_iff_ne.mpr hne
  show ((if (rc != 0#i32) = true then ok (rc, os1, st, partials) else
      (if (cursor1.available != 0#u64) = true then
        (if (st.buf_size != 0#u64) = true then do
          let avail ← if cursor1.available > st.buf_size then ok st.buf_size else ok cursor1.available
          let i ← avail % 32#u64
          let avail1 ← avail - i
          if (avail1 != 0#u64) = true then do
            let (rc1, os2, _) ← inst.pm_update os1 prof
              { consumed := avail1, update := cursor.update, wait := cursor.wait, available := cursor.available,
                request := cursor.request, put := cursor.put, channel := ch, overflow := cursor.overflow }
            if (rc1 != 0#i32) = true then ok (rc1, os2, st, partials)
            else do
              let i1 ← advance_get st.get avail1 st.buf_size
              let partials1 ← reset_partials partials
              let (rc2, os3) ← inst.pc_program os2 prof counter_ops.BOUNDS st.topology
              if (rc2 != 0#i32) = true then
                ok (rc2, os3,
                  { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                    channel := core.option.Option.Some ch, variant := st.variant, topology := st.topology,
                    buf_size := st.buf_size, get := i1, streaming := false, overflow_seen := st.overflow_seen },
                  partials1)
              else
                ok (0#i32, os3,
                  { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                    channel := core.option.Option.Some ch, variant := st.variant, topology := st.topology,
                    buf_size := st.buf_size, get := i1, streaming := true, overflow_seen := false },
                  partials1)
          else do
            let partials1 ← reset_partials partials
            let (rc1, os2) ← inst.pc_program os1 prof counter_ops.BOUNDS st.topology
            if (rc1 != 0#i32) = true then ok (rc1, os2, st, partials1)
            else
              ok (0#i32, os2,
                { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                  channel := core.option.Option.Some ch, variant := st.variant, topology := st.topology,
                  buf_size := st.buf_size, get := st.get, streaming := true, overflow_seen := false },
                partials1)
        else do
          let partials1 ← reset_partials partials
          let (rc1, os2) ← inst.pc_program os1 prof counter_ops.BOUNDS st.topology
          if (rc1 != 0#i32) = true then ok (rc1, os2, st, partials1)
          else
            ok (0#i32, os2,
              { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                channel := core.option.Option.Some ch, variant := st.variant, topology := st.topology,
                buf_size := st.buf_size, get := st.get, streaming := true, overflow_seen := false },
              partials1))
      else do
        let partials1 ← reset_partials partials
        let (rc1, os2) ← inst.pc_program os1 prof counter_ops.BOUNDS st.topology
        if (rc1 != 0#i32) = true then ok (rc1, os2, st, partials1)
        else
          ok (0#i32, os2,
            { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
              channel := core.option.Option.Some ch, variant := st.variant, topology := st.topology,
              buf_size := st.buf_size, get := st.get, streaming := true, overflow_seen := false },
            partials1))) :
      RustM (I32 × O × PcStreamState × (Slice pc.Partial))) ⦃ r =>
      r.1 = err ∧ r.2.2.1 = st ∧ r.2.2.2 = partials ⦄
  rw [hne']
  simp only [ite_true]
  exact (spec_ok _).mpr ⟨hrc', rfl, rfl⟩

theorem start_ops_no_backlog_success {O : Type} (inst : PcStreamOs O) (os : O) (st : PcStreamState)
    (partials : Slice pc.Partial) (ch : U32)
    (hst : st.streaming = false) (hc : st.channel = .Some ch)
    (hpm : ∀ (o : O) (prof : profiler_ops.RmIds) (c : rm_proto.Cursor),
      inst.pm_update o prof c ⦃ r => r.1 = 0#i32 ∧ r.2.2.available = 0#u64 ⦄)
    (hprog : ∀ (o : O) (prof : profiler_ops.RmIds) (b : pma.ChipProfile) (t : rm_proto.Topology),
      inst.pc_program o prof b t ⦃ r => r.1 = 0#i32 ⦄) :
    pc_stream_start_ops inst os st partials ⦃ r =>
      r.1 = 0#i32 ∧ r.2.2.1.streaming = true ∧ r.2.2.1.overflow_seen = false ∧
      r.2.2.1.get = st.get ∧ r.2.2.2.val.length = partials.val.length ⦄ := by
  unfold pc_stream_start_ops
  rw [hst, hc]
  apply spec_bind (client_profiler_spec st.root) ?_
  intro prof hp
  apply spec_bind cursor_empty_spec ?_
  intro cursor hcur
  apply spec_bind (hpm os prof { cursor with update := 1#u8, wait := 1#u8, request := 1#u8, channel := ch }) ?_
  intro y hrc
  obtain ⟨rc, os1, cursor1⟩ := y
  have hne1 : rc = 0#i32 := hrc.1
  have hne1' : (rc != 0#i32) = false := bne_false_of_eq rc 0#i32 hne1
  show ((if (rc != 0#i32) = true then ok (rc, os1, st, partials) else
      (if (cursor1.available != 0#u64) = true then
        (if (st.buf_size != 0#u64) = true then do
          let avail ← if cursor1.available > st.buf_size then ok st.buf_size else ok cursor1.available
          let i ← avail % 32#u64
          let avail1 ← avail - i
          if (avail1 != 0#u64) = true then do
            let (rc1, os2, _) ← inst.pm_update os1 prof
              { consumed := avail1, update := cursor.update, wait := cursor.wait, available := cursor.available,
                request := cursor.request, put := cursor.put, channel := ch, overflow := cursor.overflow }
            if (rc1 != 0#i32) = true then ok (rc1, os2, st, partials)
            else do
              let i1 ← advance_get st.get avail1 st.buf_size
              let partials1 ← reset_partials partials
              let (rc2, os3) ← inst.pc_program os2 prof counter_ops.BOUNDS st.topology
              if (rc2 != 0#i32) = true then
                ok (rc2, os3,
                  { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                    channel := core.option.Option.Some ch, variant := st.variant, topology := st.topology,
                    buf_size := st.buf_size, get := i1, streaming := false, overflow_seen := st.overflow_seen },
                  partials1)
              else
                ok (0#i32, os3,
                  { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                    channel := core.option.Option.Some ch, variant := st.variant, topology := st.topology,
                    buf_size := st.buf_size, get := i1, streaming := true, overflow_seen := false },
                  partials1)
          else do
            let partials1 ← reset_partials partials
            let (rc1, os2) ← inst.pc_program os1 prof counter_ops.BOUNDS st.topology
            if (rc1 != 0#i32) = true then ok (rc1, os2, st, partials1)
            else
              ok (0#i32, os2,
                { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                  channel := core.option.Option.Some ch, variant := st.variant, topology := st.topology,
                  buf_size := st.buf_size, get := st.get, streaming := true, overflow_seen := false },
                partials1)
        else do
          let partials1 ← reset_partials partials
          let (rc1, os2) ← inst.pc_program os1 prof counter_ops.BOUNDS st.topology
          if (rc1 != 0#i32) = true then ok (rc1, os2, st, partials1)
          else
            ok (0#i32, os2,
              { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
                channel := core.option.Option.Some ch, variant := st.variant, topology := st.topology,
                buf_size := st.buf_size, get := st.get, streaming := true, overflow_seen := false },
              partials1))
      else do
        let partials1 ← reset_partials partials
        let (rc1, os2) ← inst.pc_program os1 prof counter_ops.BOUNDS st.topology
        if (rc1 != 0#i32) = true then ok (rc1, os2, st, partials1)
        else
          ok (0#i32, os2,
            { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
              channel := core.option.Option.Some ch, variant := st.variant, topology := st.topology,
              buf_size := st.buf_size, get := st.get, streaming := true, overflow_seen := false },
            partials1))) :
      RustM (I32 × O × PcStreamState × (Slice pc.Partial))) ⦃ r =>
      r.1 = 0#i32 ∧ r.2.2.1.streaming = true ∧ r.2.2.1.overflow_seen = false ∧
        r.2.2.1.get = st.get ∧ r.2.2.2.length = partials.length ⦄
  simp only [hne1', reduceCtorEq, ite_false]
  have hne2 : cursor1.available = 0#u64 := hrc.2
  have hne2' : (cursor1.available != 0#u64) = false := bne_false_of_eq cursor1.available 0#u64 hne2
  simp only [hne2', reduceCtorEq, ite_false]
  apply spec_bind (reset_partials_len partials) ?_
  intro partials1 hpl
  apply spec_bind (hprog os1 prof counter_ops.BOUNDS st.topology) ?_
  intro y1 hpr
  obtain ⟨rc1, os2⟩ := y1
  have hne3 : rc1 = 0#i32 := hpr
  have hne3' : (rc1 != 0#i32) = false := bne_false_of_eq rc1 0#i32 hne3
  show ((if (rc1 != 0#i32) = true then ok (rc1, os2, st, partials1) else
      ok (0#i32, os2,
        { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
          channel := core.option.Option.Some ch, variant := st.variant, topology := st.topology,
          buf_size := st.buf_size, get := st.get, streaming := true, overflow_seen := false },
        partials1)) : RustM (I32 × O × PcStreamState × (Slice pc.Partial))) ⦃ r =>
      r.1 = 0#i32 ∧ r.2.2.1.streaming = true ∧ r.2.2.1.overflow_seen = false ∧
        r.2.2.1.get = st.get ∧ r.2.2.2.length = partials.length ⦄
  simp only [hne3', reduceCtorEq, ite_false]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, hpl⟩

end PcSamplingProof
