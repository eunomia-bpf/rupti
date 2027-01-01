import Rupti.Proofs.PcSampling.StreamTop
open Aeneas Aeneas.Std RustM WP rupti CoreModels PcSamplingProof
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PcSamplingProof
open pc pc_stream

theorem clamp_avail_spec (a b : U64) :
    (if a > b then ok b else ok a) ⦃ r => (r = b ∧ b.val < a.val) ∨ (r = a ∧ a.val ≤ b.val) ⦄ := by
  split
  · exact (spec_ok b).mpr (Or.inl ⟨rfl, ‹b < a›⟩)
  · exact (spec_ok a).mpr (Or.inr ⟨rfl, Nat.le_of_not_lt ‹¬ b < a›⟩)

theorem start_ops_drain_pm_update_err {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial) (ch : U32) (err : I32)
    (hst : st.streaming = false) (hc : st.channel = .Some ch) (herr : err ≠ 0#i32)
    (hbs : st.buf_size ≠ 0#u64) (hbsz : st.buf_size.val ≤ 536870912)
    (hpm : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_update o prof
        { consumed := 0#u64, update := 1#u8, wait := 1#u8, available := 0#u64,
          request := 1#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ∧ r.2.2.available ≠ 0#u64 ⦄)
    (hpm2 : ∀ (o : O) (prof : profiler_ops.RmIds) (a1 : U64),
      inst.pm_update o prof
        { consumed := a1, update := 0#u8, wait := 0#u8, available := 0#u64,
          request := 0#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = err ⦄)
    (hprog : ∀ (o : O) (prof : profiler_ops.RmIds) (b : pma.ChipProfile) (t : rm_proto.Topology),
      inst.pc_program o prof b t ⦃ r => r.1 = err ⦄) :
    pc_stream_start_ops inst os st partials ⦃ r =>
      r.1 = err ∧ r.2.2.1 = st ∧ r.2.2.2.val.length = partials.val.length ⦄ := by
  unfold pc_stream_start_ops
  rw [hst, hc]
  apply spec_bind (client_profiler_spec st.root) ?_
  intro prof hp
  apply spec_bind cursor_empty_spec ?_
  intro cursor hcur
  have hceq : cursor = rm_proto.Cursor.mk 0#u64 0#u8 0#u8 0#u64 0#u8 0#u64 0#u32 0#u8 := by
    cases cursor <;> simp_all
  rw [hceq]
  apply spec_bind (hpm os prof) ?_
  intro y hrc
  obtain ⟨rc, os1, cursor1⟩ := y
  have hrc1 : rc = 0#i32 := hrc.1
  have hrc1' : (rc != 0#i32) = false := bne_false_of_eq rc 0#i32 hrc1
  have hav1 : cursor1.available ≠ 0#u64 := hrc.2
  have hav1' : (cursor1.available != 0#u64) = true := bne_iff_ne.mpr hav1
  have hbs' : (st.buf_size != 0#u64) = true := bne_iff_ne.mpr hbs
  show ((if (rc != 0#i32) = true then ok (rc, os1, st, partials) else
      (if (cursor1.available != 0#u64) = true then
        (if (st.buf_size != 0#u64) = true then do
          let avail ← if cursor1.available > st.buf_size then ok st.buf_size else ok cursor1.available
          let i ← avail % 32#u64
          let avail1 ← avail - i
          if (avail1 != 0#u64) = true then do
            let (rc1, os2, _) ← inst.pm_update os1 prof
              { consumed := avail1, update := 0#u8, wait := 0#u8, available := 0#u64,
                request := 0#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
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
      r.1 = err ∧ r.2.2.1 = st ∧ r.2.2.2.val.length = partials.val.length ⦄
  simp only [hrc1', reduceCtorEq, ite_false]
  simp only [hav1', ite_true]
  simp only [hbs', ite_true]
  apply spec_bind (clamp_avail_spec cursor1.available st.buf_size) ?_
  intro avail haves
  apply spec_bind (u64_mod_spec avail 32#u64 (by simp)) ?_
  intro i hi
  apply spec_bind (u64_sub_spec avail i (by rw [hi.1]; exact Nat.mod_le avail.val 32)) ?_
  intro avail1 ha1
  by_cases hne : avail1 = 0#u64
  · have hne' : (avail1 != 0#u64) = false := bne_false_of_eq avail1 0#u64 hne
    simp only [hne', reduceCtorEq, ite_false]
    apply spec_bind (reset_partials_len partials) ?_
    intro partials1 hpl
    apply spec_bind (hprog os1 prof counter_ops.BOUNDS st.topology) ?_
    intro y1 hpr
    obtain ⟨rc1, os2⟩ := y1
    have hrc1p : rc1 = err := hpr
    have hne2 : rc1 ≠ 0#i32 := by rw [hrc1p]; exact herr
    have hne2' : (rc1 != 0#i32) = true := bne_iff_ne.mpr hne2
    show ((if (rc1 != 0#i32) = true then ok (rc1, os2, st, partials1) else
        ok (0#i32, os2,
          { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
            channel := core.option.Option.Some ch, variant := st.variant, topology := st.topology,
            buf_size := st.buf_size, get := st.get, streaming := true, overflow_seen := false },
          partials1)) : RustM (I32 × O × PcStreamState × (Slice pc.Partial))) ⦃ r =>
        r.1 = err ∧ r.2.2.1 = st ∧ r.2.2.2.val.length = partials.val.length ⦄
    simp only [hne2', ite_true]
    exact (spec_ok _).mpr ⟨hrc1p, rfl, hpl⟩
  · have hne' : (avail1 != 0#u64) = true := bne_iff_ne.mpr hne
    simp only [hne', ite_true]
    apply spec_bind (hpm2 os1 prof avail1) ?_
    intro y1 hrc1d
    obtain ⟨rc1, os2, _⟩ := y1
    have hrc1d' : rc1 = err := hrc1d
    have hne2 : rc1 ≠ 0#i32 := by rw [hrc1d']; exact herr
    have hne2' : (rc1 != 0#i32) = true := bne_iff_ne.mpr hne2
    show ((if (rc1 != 0#i32) = true then ok (rc1, os2, st, partials) else
        do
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
              partials1)) : RustM (I32 × O × PcStreamState × (Slice pc.Partial))) ⦃ r =>
        r.1 = err ∧ r.2.2.1 = st ∧ r.2.2.2.val.length = partials.val.length ⦄
    simp only [hne2', ite_true]
    exact (spec_ok _).mpr ⟨hrc1d', rfl, rfl⟩

theorem start_ops_drain_success {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial) (ch : U32)
    (hst : st.streaming = false) (hc : st.channel = .Some ch)
    (hbs : st.buf_size ≠ 0#u64)
    (hget : st.get.val < st.buf_size.val)
    (hpm : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_update o prof
        { consumed := 0#u64, update := 1#u8, wait := 1#u8, available := 0#u64,
          request := 1#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ∧ r.2.2.available ≠ 0#u64 ⦄)
    (hpm2 : ∀ (o : O) (prof : profiler_ops.RmIds) (a1 : U64),
      inst.pm_update o prof
        { consumed := a1, update := 0#u8, wait := 0#u8, available := 0#u64,
          request := 0#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
        ⦃ r => r.1 = 0#i32 ⦄)
    (hprog : ∀ (o : O) (prof : profiler_ops.RmIds) (b : pma.ChipProfile) (t : rm_proto.Topology),
      inst.pc_program o prof b t ⦃ r => r.1 = 0#i32 ⦄) :
    pc_stream_start_ops inst os st partials ⦃ r =>
      r.1 = 0#i32 ∧ r.2.2.1.streaming = true ∧ r.2.2.1.overflow_seen = false ∧
        r.2.2.1.get.val < st.buf_size.val ∧ r.2.2.2.val.length = partials.val.length ⦄ := by
  unfold pc_stream_start_ops
  rw [hst, hc]
  apply spec_bind (client_profiler_spec st.root) ?_
  intro prof hp
  apply spec_bind cursor_empty_spec ?_
  intro cursor hcur
  have hceq : cursor = rm_proto.Cursor.mk 0#u64 0#u8 0#u8 0#u64 0#u8 0#u64 0#u32 0#u8 := by
    cases cursor <;> simp_all
  rw [hceq]
  apply spec_bind (hpm os prof) ?_
  intro y hrc
  obtain ⟨rc, os1, cursor1⟩ := y
  have hrc1 : rc = 0#i32 := hrc.1
  have hrc1' : (rc != 0#i32) = false := bne_false_of_eq rc 0#i32 hrc1
  have hav1 : cursor1.available ≠ 0#u64 := hrc.2
  have hav1' : (cursor1.available != 0#u64) = true := bne_iff_ne.mpr hav1
  have hbs' : (st.buf_size != 0#u64) = true := bne_iff_ne.mpr hbs
  show ((if (rc != 0#i32) = true then ok (rc, os1, st, partials) else
      (if (cursor1.available != 0#u64) = true then
        (if (st.buf_size != 0#u64) = true then do
          let avail ← if cursor1.available > st.buf_size then ok st.buf_size else ok cursor1.available
          let i ← avail % 32#u64
          let avail1 ← avail - i
          if (avail1 != 0#u64) = true then do
            let (rc1, os2, _) ← inst.pm_update os1 prof
              { consumed := avail1, update := 0#u8, wait := 0#u8, available := 0#u64,
                request := 0#u8, put := 0#u64, channel := ch, overflow := 0#u8 }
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
        r.2.2.1.get.val < st.buf_size.val ∧ r.2.2.2.val.length = partials.val.length ⦄
  simp only [hrc1', reduceCtorEq, ite_false]
  simp only [hav1', ite_true]
  simp only [hbs', ite_true]
  apply spec_bind (clamp_avail_spec cursor1.available st.buf_size) ?_
  intro avail haves
  apply spec_bind (u64_mod_spec avail 32#u64 (by simp)) ?_
  intro i hi
  apply spec_bind (u64_sub_spec avail i (by rw [hi.1]; exact Nat.mod_le avail.val 32)) ?_
  intro avail1 ha1
  by_cases hne : avail1 = 0#u64
  · have hne' : (avail1 != 0#u64) = false := bne_false_of_eq avail1 0#u64 hne
    simp only [hne', reduceCtorEq, ite_false]
    apply spec_bind (reset_partials_len partials) ?_
    intro partials1 hpl
    apply spec_bind (hprog os1 prof counter_ops.BOUNDS st.topology) ?_
    intro y1 hpr
    obtain ⟨rc1, os2⟩ := y1
    have hrc1p : rc1 = 0#i32 := hpr
    have hne2' : (rc1 != 0#i32) = false := bne_false_of_eq rc1 0#i32 hrc1p
    show ((if (rc1 != 0#i32) = true then ok (rc1, os2, st, partials1) else
        ok (0#i32, os2,
          { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
            channel := core.option.Option.Some ch, variant := st.variant, topology := st.topology,
            buf_size := st.buf_size, get := st.get, streaming := true, overflow_seen := false },
          partials1)) : RustM (I32 × O × PcStreamState × (Slice pc.Partial))) ⦃ r =>
        r.1 = 0#i32 ∧ r.2.2.1.streaming = true ∧ r.2.2.1.overflow_seen = false ∧
          r.2.2.1.get.val < st.buf_size.val ∧ r.2.2.2.val.length = partials.val.length ⦄
    simp only [hne2', reduceCtorEq, ite_false]
    exact (spec_ok _).mpr ⟨rfl, rfl, rfl, hget, hpl⟩
  · have hne' : (avail1 != 0#u64) = true := bne_iff_ne.mpr hne
    simp only [hne', ite_true]
    apply spec_bind (hpm2 os1 prof avail1) ?_
    intro y1 hrc1d
    obtain ⟨rc1, os2, _⟩ := y1
    have hrc1d' : rc1 = 0#i32 := hrc1d
    have hne2' : (rc1 != 0#i32) = false := bne_false_of_eq rc1 0#i32 hrc1d'
    show ((if (rc1 != 0#i32) = true then ok (rc1, os2, st, partials) else
        do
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
              partials1)) : RustM (I32 × O × PcStreamState × (Slice pc.Partial))) ⦃ r =>
        r.1 = 0#i32 ∧ r.2.2.1.streaming = true ∧ r.2.2.1.overflow_seen = false ∧
          r.2.2.1.get.val < st.buf_size.val ∧ r.2.2.2.val.length = partials.val.length ⦄
    simp only [hne2', reduceCtorEq, ite_false]
    apply spec_bind (advance_get_spec st.get avail1 st.buf_size) ?_
    intro i1 hi1
    apply spec_bind (reset_partials_len partials) ?_
    intro partials1 hpl
    apply spec_bind (hprog os2 prof counter_ops.BOUNDS st.topology) ?_
    intro y2 hpr
    obtain ⟨rc2, os3⟩ := y2
    have hrc2p : rc2 = 0#i32 := hpr
    have hne3' : (rc2 != 0#i32) = false := bne_false_of_eq rc2 0#i32 hrc2p
    show ((if (rc2 != 0#i32) = true then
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
          partials1)) : RustM (I32 × O × PcStreamState × (Slice pc.Partial))) ⦃ r =>
        r.1 = 0#i32 ∧ r.2.2.1.streaming = true ∧ r.2.2.1.overflow_seen = false ∧
          r.2.2.1.get.val < st.buf_size.val ∧ r.2.2.2.val.length = partials.val.length ⦄
    simp only [hne3', reduceCtorEq, ite_false]
    exact (spec_ok _).mpr ⟨rfl, rfl, rfl, (hi1.2 hbs).1, hpl⟩

theorem start_ops_buf_size_zero {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (partials : Slice pc.Partial) (ch : U32)
    (hst : st.streaming = false) (hc : st.channel = .Some ch)
    (hbs : st.buf_size = 0#u64)
    (hpm : ∀ (o : O) (prof : profiler_ops.RmIds) (c : rm_proto.Cursor),
      inst.pm_update o prof c ⦃ r => r.1 = 0#i32 ∧ r.2.2.available ≠ 0#u64 ⦄)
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
  have hrc1 : rc = 0#i32 := hrc.1
  have hrc1' : (rc != 0#i32) = false := bne_false_of_eq rc 0#i32 hrc1
  have hav1 : cursor1.available ≠ 0#u64 := hrc.2
  have hav1' : (cursor1.available != 0#u64) = true := bne_iff_ne.mpr hav1
  have hbs' : (st.buf_size != 0#u64) = false := bne_false_of_eq st.buf_size 0#u64 hbs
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
        r.2.2.1.get = st.get ∧ r.2.2.2.val.length = partials.val.length ⦄
  simp only [hrc1', reduceCtorEq, ite_false]
  simp only [hav1', ite_true]
  simp only [hbs', reduceCtorEq, ite_false]
  apply spec_bind (reset_partials_len partials) ?_
  intro partials1 hpl
  apply spec_bind (hprog os1 prof counter_ops.BOUNDS st.topology) ?_
  intro y1 hpr
  obtain ⟨rc1, os2⟩ := y1
  have hrc1p : rc1 = 0#i32 := hpr
  have hne2' : (rc1 != 0#i32) = false := bne_false_of_eq rc1 0#i32 hrc1p
  show ((if (rc1 != 0#i32) = true then ok (rc1, os2, st, partials1) else
      ok (0#i32, os2,
        { root := st.root, gpu := st.gpu, map_fd := st.map_fd, mapping := st.mapping,
          channel := core.option.Option.Some ch, variant := st.variant, topology := st.topology,
          buf_size := st.buf_size, get := st.get, streaming := true, overflow_seen := false },
        partials1)) : RustM (I32 × O × PcStreamState × (Slice pc.Partial))) ⦃ r =>
      r.1 = 0#i32 ∧ r.2.2.1.streaming = true ∧ r.2.2.1.overflow_seen = false ∧
        r.2.2.1.get = st.get ∧ r.2.2.2.val.length = partials.val.length ⦄
  simp only [hne2', reduceCtorEq, ite_false]
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, rfl, hpl⟩


end PcSamplingProof
