import Rupti.Proofs.PcSampling.StreamTop
open Aeneas Aeneas.Std RustM WP rupti CoreModels PcSamplingProof
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
namespace PcSamplingProof
open pc pc_stream

/-! ### Continuation helpers (factorized over `Variant`) -/

/-! ### `open_setup_channel` -/

/-- Bad page: `getpagesize ≤ 0` returns `(-22)` with state and `os` unchanged. -/
theorem open_setup_channel_bad_page {O : Type} (inst : PcStreamOs O) (os : O)
    (state : PcStreamState) (v : pma.Variant) (hw_buf_bytes : U64)
    (hpage : ∀ (o : O), inst.getpagesize o ⦃ r => r ≤ 0#i32 ⦄) :
    open_setup_channel inst os state v hw_buf_bytes ⦃ r =>
      r.1 = (-22)#i32 ∧ r.2.1 = os ∧ r.2.2 = state ⦄ := by
  unfold open_setup_channel
  apply spec_bind (hpage os) ?_
  intro page hp
  split
  · exact (spec_ok _).mpr ⟨rfl, rfl, rfl⟩
  · exfalso; exact ‹¬page ≤ 0#i32› hp

/-- Success: all stages succeed, giving a channel and a 32-byte-aligned
    buffer size in `[PC_HW_BUF_MIN, PC_HW_BUF_MAX]`. -/
theorem open_setup_channel_success {O : Type} (inst : PcStreamOs O) (os : O)
    (state : PcStreamState) (v : pma.Variant) (hw_buf_bytes : U64)
    (hstream : state.streaming = false) (hget : state.get = 0#u64)
    (hpage : ∀ (o : O), inst.getpagesize o ⦃ r => r > 0#i32 ⦄)
    (hopen : ∀ (o : O) (prof : profiler_ops.RmIds), inst.pm_open_pc o prof ⦃ r => r.1 = 0#i32 ⦄)
    (halloc : ∀ (o : O) (root : profiler_ops.RmIds) (d : U32) (m : U32) (s : U64) (o1 : U64) (f : U32),
      inst.rm_alloc_mem o root d m s o1 f ⦃ r => r.1 = 0#i32 ⦄)
    (hstart : ∀ (o : O) (prof : profiler_ops.RmIds) (s : rm_proto.Stream),
      inst.pm_start_pc o prof s ⦃ r => r.1 = 0#i32 ⦄)
    (hcred : ∀ (o : O) (prof : profiler_ops.RmIds) (ch : U32) (t : rm_proto.Topology),
      inst.pm_credits o prof ch t ⦃ r => r.1 = 0#i32 ⦄)
    (hmap : ∀ (o : O) (root : profiler_ops.RmIds) (ms : profiler_ops.MapState),
      inst.rm_map o root ms ⦃ r => r.1.1 = 0#i32 ⦄) :
    open_setup_channel inst os state v hw_buf_bytes ⦃ r =>
      r.1 = 0#i32 ∧ r.2.2.channel.isSome ∧ 4096 ≤ r.2.2.buf_size.val ∧
        r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0 ∧
        r.2.2.streaming = false ∧ r.2.2.get = 0#u64 ∧ r.2.2.variant = state.variant ⦄ := by
  unfold open_setup_channel
  apply spec_bind (hpage os) ?_
  intro page hp
  split
  · exact absurd ‹page ≤ 0#i32› (not_le.mpr hp)
  · apply spec_bind (show lift (IScalar.hcast .U64 page) ⦃ _ => True ⦄ from by step*) ?_
    intro i _
    have hgb : (match v with
      | pma.Variant.Legacy => ok false
      | pma.Variant.Volta => ok false
      | pma.Variant.Turing => ok false
      | pma.Variant.Ampere => ok false
      | pma.Variant.Ga10x => ok false
      | pma.Variant.Ga10b => ok false
      | pma.Variant.Hopper => ok false
      | pma.Variant.Ada => ok false
      | pma.Variant.Gb202 => ok false
      | pma.Variant.Gb100 => ok true
      | pma.Variant.Gb20b => ok false) ⦃ _ => True ⦄ := by
      cases v <;> exact (spec_ok _).mpr trivial
    apply spec_bind hgb ?_
    intro b _
    apply spec_bind (dma_buffer_bytes_spec hw_buf_bytes i b) ?_
    intro buf_size hbs
    apply spec_bind (client_profiler_spec state.root) ?_
    intro prof hpr
    apply spec_bind (hopen os prof) ?_
    intro y hrc
    obtain ⟨rc, os1⟩ := y
    have hrc0 : rc = 0#i32 := hrc
    subst hrc0
    show ((let (rc, os1) := (0#i32, os1)
      if (rc != 0#i32) = true then ok (rc, os1, state)
      else
        do
          let i1 ← lift (IScalar.hcast .U64 page)
          let (rc1, os2) ← inst.rm_alloc_mem os1 state.root counter_ops.DEVICE counter_ops.BUFFER buf_size i1 9#u32
          if (rc1 != 0#i32) = true then ok (rc1, os2, state)
          else
            do
              let i2 ← lift (IScalar.hcast .U64 page)
              let i3 ← lift (IScalar.hcast .U64 page)
              let (rc2, os3) ← inst.rm_alloc_mem os2 state.root counter_ops.DEVICE counter_ops.AVAILABLE i2 i3 4194313#u32
              if (rc2 != 0#i32) = true then ok (rc2, os3, state)
              else
                do
                  let stream ← rm_proto.Stream.empty
                  let (rc3, os4, stream1) ← inst.pm_start_pc os3 prof
                    { stream with mem := counter_ops.BUFFER, size := buf_size, available := counter_ops.AVAILABLE }
                  if (rc3 != 0#i32) = true then ok (rc3, os4, state)
                  else
                    do
                      let (rc4, os5) ← inst.pm_credits os4 prof stream1.channel state.topology
                      if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
                      else
                        do
                          let i4 ← lift (UScalar.cast .Usize buf_size)
                          let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
                            { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
                          if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                          else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
      RustM (I32 × O × PcStreamState)) ⦃ r =>
        r.1 = 0#i32 ∧ r.2.2.channel.isSome ∧ 4096 ≤ r.2.2.buf_size.val ∧
          r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0 ∧
          r.2.2.streaming = false ∧ r.2.2.get = 0#u64 ∧ r.2.2.variant = state.variant ⦄
    simp only [reduceCtorEq, ite_false]
    apply spec_bind (show lift (IScalar.hcast .U64 page) ⦃ _ => True ⦄ from by step*) ?_
    intro i1 _
    apply spec_bind (halloc os1 state.root counter_ops.DEVICE counter_ops.BUFFER buf_size i1 9#u32) ?_
    intro y1 hrc1
    obtain ⟨rc1, os2⟩ := y1
    have hrc10 : rc1 = 0#i32 := hrc1
    subst hrc10
    show ((let (rc1, os2) := (0#i32, os2)
      if (rc1 != 0#i32) = true then ok (rc1, os2, state)
      else
        do
          let i2 ← lift (IScalar.hcast .U64 page)
          let i3 ← lift (IScalar.hcast .U64 page)
          let (rc2, os3) ← inst.rm_alloc_mem os2 state.root counter_ops.DEVICE counter_ops.AVAILABLE i2 i3 4194313#u32
          if (rc2 != 0#i32) = true then ok (rc2, os3, state)
          else
            do
              let stream ← rm_proto.Stream.empty
              let (rc3, os4, stream1) ← inst.pm_start_pc os3 prof
                { stream with mem := counter_ops.BUFFER, size := buf_size, available := counter_ops.AVAILABLE }
              if (rc3 != 0#i32) = true then ok (rc3, os4, state)
              else
                do
                  let (rc4, os5) ← inst.pm_credits os4 prof stream1.channel state.topology
                  if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
                  else
                    do
                      let i4 ← lift (UScalar.cast .Usize buf_size)
                      let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
                        { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
                      if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                      else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
      RustM (I32 × O × PcStreamState)) ⦃ r =>
        r.1 = 0#i32 ∧ r.2.2.channel.isSome ∧ 4096 ≤ r.2.2.buf_size.val ∧
          r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0 ∧
          r.2.2.streaming = false ∧ r.2.2.get = 0#u64 ∧ r.2.2.variant = state.variant ⦄
    simp only [reduceCtorEq, ite_false]
    apply spec_bind (show lift (IScalar.hcast .U64 page) ⦃ _ => True ⦄ from by step*) ?_
    intro i2 _
    apply spec_bind (show lift (IScalar.hcast .U64 page) ⦃ _ => True ⦄ from by step*) ?_
    intro i3 _
    apply spec_bind (halloc os2 state.root counter_ops.DEVICE counter_ops.AVAILABLE i2 i3 4194313#u32) ?_
    intro y2 hrc2
    obtain ⟨rc2, os3⟩ := y2
    have hrc20 : rc2 = 0#i32 := hrc2
    subst hrc20
    show ((let (rc2, os3) := (0#i32, os3)
      if (rc2 != 0#i32) = true then ok (rc2, os3, state)
      else
        do
          let stream ← rm_proto.Stream.empty
          let (rc3, os4, stream1) ← inst.pm_start_pc os3 prof
            { stream with mem := counter_ops.BUFFER, size := buf_size, available := counter_ops.AVAILABLE }
          if (rc3 != 0#i32) = true then ok (rc3, os4, state)
          else
            do
              let (rc4, os5) ← inst.pm_credits os4 prof stream1.channel state.topology
              if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
              else
                do
                  let i4 ← lift (UScalar.cast .Usize buf_size)
                  let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
                    { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
                  if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                  else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
      RustM (I32 × O × PcStreamState)) ⦃ r =>
        r.1 = 0#i32 ∧ r.2.2.channel.isSome ∧ 4096 ≤ r.2.2.buf_size.val ∧
          r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0 ∧
          r.2.2.streaming = false ∧ r.2.2.get = 0#u64 ∧ r.2.2.variant = state.variant ⦄
    simp only [reduceCtorEq, ite_false]
    apply spec_bind stream_empty_spec ?_
    intro stream hs
    apply spec_bind (hstart os3 prof { stream with mem := counter_ops.BUFFER, size := buf_size, available := counter_ops.AVAILABLE }) ?_
    intro y3 hrc3
    obtain ⟨rc3, os4, stream1⟩ := y3
    have hrc30 : rc3 = 0#i32 := hrc3
    subst hrc30
    show ((let (rc3, os4, stream1) := (0#i32, os4, stream1)
      if (rc3 != 0#i32) = true then ok (rc3, os4, state)
      else
        do
          let (rc4, os5) ← inst.pm_credits os4 prof stream1.channel state.topology
          if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
          else
            do
              let i4 ← lift (UScalar.cast .Usize buf_size)
              let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
                { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
              if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
              else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
      RustM (I32 × O × PcStreamState)) ⦃ r =>
        r.1 = 0#i32 ∧ r.2.2.channel.isSome ∧ 4096 ≤ r.2.2.buf_size.val ∧
          r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0 ∧
          r.2.2.streaming = false ∧ r.2.2.get = 0#u64 ∧ r.2.2.variant = state.variant ⦄
    simp only [reduceCtorEq, ite_false]
    apply spec_bind (hcred os4 prof stream1.channel state.topology) ?_
    intro y4 hrc4
    obtain ⟨rc4, os5⟩ := y4
    have hrc40 : rc4 = 0#i32 := hrc4
    subst hrc40
    show ((let (rc4, os5) := (0#i32, os5)
      if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
      else
        do
          let i4 ← lift (UScalar.cast .Usize buf_size)
          let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
            { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
          if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
          else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
      RustM (I32 × O × PcStreamState)) ⦃ r =>
        r.1 = 0#i32 ∧ r.2.2.channel.isSome ∧ 4096 ≤ r.2.2.buf_size.val ∧
          r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0 ∧
          r.2.2.streaming = false ∧ r.2.2.get = 0#u64 ∧ r.2.2.variant = state.variant ⦄
    simp only [reduceCtorEq, ite_false]
    apply spec_bind (show lift (UScalar.cast .Usize buf_size) ⦃ _ => True ⦄ from by step*) ?_
    intro i4 _
    apply spec_bind (hmap os5 state.root
      { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }) ?_
    intro y5 hrm
    obtain ⟨⟨mrc, map_fd⟩, os6, mapping⟩ := y5
    have hmrc0 : mrc = 0#i32 := hrm
    subst hmrc0
    show ((let ((mrc, map_fd), os6, mapping) := ((0#i32, map_fd), os6, mapping)
      if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
      else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
      RustM (I32 × O × PcStreamState)) ⦃ r =>
        r.1 = 0#i32 ∧ r.2.2.channel.isSome ∧ 4096 ≤ r.2.2.buf_size.val ∧
          r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0 ∧
          r.2.2.streaming = false ∧ r.2.2.get = 0#u64 ∧ r.2.2.variant = state.variant ⦄
    simp only [reduceCtorEq, ite_false]
    exact (spec_ok _).mpr ⟨rfl, by simp, hbs.2.1, hbs.2.2, hbs.1, hstream, hget, rfl⟩


/-- Cleanup: any stage failure returns the original state (pre-channel
    failures) or the state with only the channel recorded; success
    establishes the buffer bounds. -/
theorem open_setup_channel_cleanup_on_fail {O : Type} (inst : PcStreamOs O) (os : O)
    (state : PcStreamState) (v : pma.Variant) (hw_buf_bytes : U64)
    (hpage : ∀ (o : O), inst.getpagesize o ⦃ r => r > 0#i32 ⦄)
    (hopen : ∀ (o : O) (prof : profiler_ops.RmIds),
      inst.pm_open_pc o prof ⦃ r => ∃ e, r.1 = e ⦄)
    (halloc : ∀ (o : O) (root : profiler_ops.RmIds) (d : U32) (m : U32) (s : U64) (o1 : U64) (f : U32),
      inst.rm_alloc_mem o root d m s o1 f ⦃ r => ∃ e, r.1 = e ⦄)
    (hstart : ∀ (o : O) (prof : profiler_ops.RmIds) (s : rm_proto.Stream),
      inst.pm_start_pc o prof s ⦃ r => ∃ e, r.1 = e ⦄)
    (hcred : ∀ (o : O) (prof : profiler_ops.RmIds) (ch : U32) (t : rm_proto.Topology),
      inst.pm_credits o prof ch t ⦃ r => ∃ e, r.1 = e ⦄)
    (hmap : ∀ (o : O) (root : profiler_ops.RmIds) (ms : profiler_ops.MapState),
      inst.rm_map o root ms ⦃ r => ∃ e, r.1.1 = e ⦄) :
    open_setup_channel inst os state v hw_buf_bytes ⦃ r =>
      (r.2.2 = state ∧ r.1 ≠ 0#i32) ∨
        (∃ ch, r.2.2 = { state with channel := core.option.Option.Some ch } ∧ r.1 ≠ 0#i32) ∨
        (r.1 = 0#i32 ∧ r.2.2.channel.isSome ∧ 4096 ≤ r.2.2.buf_size.val ∧
          r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0) ⦄ := by
  unfold open_setup_channel
  apply spec_bind (hpage os) ?_
  intro page hp
  split
  · exact absurd ‹page ≤ 0#i32› (not_le.mpr hp)
  · apply spec_bind (show lift (IScalar.hcast .U64 page) ⦃ _ => True ⦄ from by step*) ?_
    intro i _
    have hgb : (match v with
      | pma.Variant.Legacy => ok false
      | pma.Variant.Volta => ok false
      | pma.Variant.Turing => ok false
      | pma.Variant.Ampere => ok false
      | pma.Variant.Ga10x => ok false
      | pma.Variant.Ga10b => ok false
      | pma.Variant.Hopper => ok false
      | pma.Variant.Ada => ok false
      | pma.Variant.Gb202 => ok false
      | pma.Variant.Gb100 => ok true
      | pma.Variant.Gb20b => ok false) ⦃ _ => True ⦄ := by
      cases v <;> exact (spec_ok _).mpr trivial
    apply spec_bind hgb ?_
    intro b _
    apply spec_bind (dma_buffer_bytes_spec hw_buf_bytes i b) ?_
    intro buf_size hbs
    apply spec_bind (client_profiler_spec state.root) ?_
    intro prof hpr
    apply spec_bind (hopen os prof) ?_
    intro y hrc
    obtain ⟨rc, os1⟩ := y
    obtain ⟨e, he⟩ := hrc
    have he' : rc = e := he
    by_cases h0 : e = 0#i32
    · rw [h0] at he'
      subst he'
      show ((let (rc, os1) := (0#i32, os1)
      if (rc != 0#i32) = true then ok (rc, os1, state)
        else
          do
            let i1 ← lift (IScalar.hcast .U64 page)
            let (rc1, os2) ← inst.rm_alloc_mem os1 state.root counter_ops.DEVICE counter_ops.BUFFER buf_size i1 9#u32
            if (rc1 != 0#i32) = true then ok (rc1, os2, state)
              else
                do
                  let i2 ← lift (IScalar.hcast .U64 page)
                  let i3 ← lift (IScalar.hcast .U64 page)
                  let (rc2, os3) ← inst.rm_alloc_mem os2 state.root counter_ops.DEVICE counter_ops.AVAILABLE i2 i3 4194313#u32
                  if (rc2 != 0#i32) = true then ok (rc2, os3, state)
                    else
                      do
                        let stream ← rm_proto.Stream.empty
                        let (rc3, os4, stream1) ← inst.pm_start_pc os3 prof
                            { stream with mem := counter_ops.BUFFER, size := buf_size, available := counter_ops.AVAILABLE }
                        if (rc3 != 0#i32) = true then ok (rc3, os4, state)
                          else
                            do
                              let (rc4, os5) ← inst.pm_credits os4 prof stream1.channel state.topology
                              if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
                                else
                                  do
                                    let i4 ← lift (UScalar.cast .Usize buf_size)
                                    let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
                                        { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
                                    if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                                      else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
      RustM (I32 × O × PcStreamState)) ⦃ r =>
      (r.2.2 = state ∧ r.1 ≠ 0#i32) ∨
        (∃ ch, r.2.2 = { state with channel := core.option.Option.Some ch } ∧ r.1 ≠ 0#i32) ∨
        (r.1 = 0#i32 ∧ Option.isSome r.2.2.channel = true ∧ 4096 ≤ r.2.2.buf_size.val ∧
          r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0) ⦄
      simp only [reduceCtorEq, ite_false]
      apply spec_bind (show lift (IScalar.hcast .U64 page) ⦃ _ => True ⦄ from by step*) ?_
      intro i1 _
      apply spec_bind (halloc os1 state.root counter_ops.DEVICE counter_ops.BUFFER buf_size i1 9#u32) ?_
      intro y1 hrc1
      obtain ⟨rc1, os2⟩ := y1
      obtain ⟨e1, he1⟩ := hrc1
      have he1' : rc1 = e1 := he1
      by_cases h1 : e1 = 0#i32
      · rw [h1] at he1'
        subst he1'
        show ((let (rc1, os2) := (0#i32, os2)
          if (rc1 != 0#i32) = true then ok (rc1, os2, state)
            else
              do
                let i2 ← lift (IScalar.hcast .U64 page)
                let i3 ← lift (IScalar.hcast .U64 page)
                let (rc2, os3) ← inst.rm_alloc_mem os2 state.root counter_ops.DEVICE counter_ops.AVAILABLE i2 i3 4194313#u32
                if (rc2 != 0#i32) = true then ok (rc2, os3, state)
                  else
                    do
                      let stream ← rm_proto.Stream.empty
                      let (rc3, os4, stream1) ← inst.pm_start_pc os3 prof
                          { stream with mem := counter_ops.BUFFER, size := buf_size, available := counter_ops.AVAILABLE }
                      if (rc3 != 0#i32) = true then ok (rc3, os4, state)
                        else
                          do
                            let (rc4, os5) ← inst.pm_credits os4 prof stream1.channel state.topology
                            if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
                              else
                                do
                                  let i4 ← lift (UScalar.cast .Usize buf_size)
                                  let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
                                      { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
                                  if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                                    else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
        RustM (I32 × O × PcStreamState)) ⦃ r =>
        (r.2.2 = state ∧ r.1 ≠ 0#i32) ∨
          (∃ ch, r.2.2 = { state with channel := core.option.Option.Some ch } ∧ r.1 ≠ 0#i32) ∨
          (r.1 = 0#i32 ∧ Option.isSome r.2.2.channel = true ∧ 4096 ≤ r.2.2.buf_size.val ∧
            r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0) ⦄
        simp only [reduceCtorEq, ite_false]
        apply spec_bind (show lift (IScalar.hcast .U64 page) ⦃ _ => True ⦄ from by step*) ?_
        intro i2 _
        apply spec_bind (show lift (IScalar.hcast .U64 page) ⦃ _ => True ⦄ from by step*) ?_
        intro i3 _
        apply spec_bind (halloc os2 state.root counter_ops.DEVICE counter_ops.AVAILABLE i2 i3 4194313#u32) ?_
        intro y2 hrc2
        obtain ⟨rc2, os3⟩ := y2
        obtain ⟨e2, he2⟩ := hrc2
        have he2' : rc2 = e2 := he2
        by_cases h2 : e2 = 0#i32
        · rw [h2] at he2'
          subst he2'
          show ((let (rc2, os3) := (0#i32, os3)
              if (rc2 != 0#i32) = true then ok (rc2, os3, state)
                else
                  do
                    let stream ← rm_proto.Stream.empty
                    let (rc3, os4, stream1) ← inst.pm_start_pc os3 prof
                        { stream with mem := counter_ops.BUFFER, size := buf_size, available := counter_ops.AVAILABLE }
                    if (rc3 != 0#i32) = true then ok (rc3, os4, state)
                      else
                        do
                          let (rc4, os5) ← inst.pm_credits os4 prof stream1.channel state.topology
                          if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
                            else
                              do
                                let i4 ← lift (UScalar.cast .Usize buf_size)
                                let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
                                    { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
                                if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                                  else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
            RustM (I32 × O × PcStreamState)) ⦃ r =>
            (r.2.2 = state ∧ r.1 ≠ 0#i32) ∨
              (∃ ch, r.2.2 = { state with channel := core.option.Option.Some ch } ∧ r.1 ≠ 0#i32) ∨
              (r.1 = 0#i32 ∧ Option.isSome r.2.2.channel = true ∧ 4096 ≤ r.2.2.buf_size.val ∧
                r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0) ⦄
          simp only [reduceCtorEq, ite_false]
          apply spec_bind stream_empty_spec ?_
          intro stream hs
          apply spec_bind (hstart os3 prof { stream with mem := counter_ops.BUFFER, size := buf_size, available := counter_ops.AVAILABLE }) ?_
          intro y3 hrc3
          obtain ⟨rc3, os4, stream1⟩ := y3
          obtain ⟨e3, he3⟩ := hrc3
          have he3' : rc3 = e3 := he3
          by_cases h3 : e3 = 0#i32
          · rw [h3] at he3'
            subst he3'
            show ((let (rc3, os4, stream1) := (0#i32, os4, stream1)
              if (rc3 != 0#i32) = true then ok (rc3, os4, state)
                else
                  do
                    let (rc4, os5) ← inst.pm_credits os4 prof stream1.channel state.topology
                    if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
                      else
                        do
                          let i4 ← lift (UScalar.cast .Usize buf_size)
                          let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
                              { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
                          if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                            else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
            RustM (I32 × O × PcStreamState)) ⦃ r =>
            (r.2.2 = state ∧ r.1 ≠ 0#i32) ∨
              (∃ ch, r.2.2 = { state with channel := core.option.Option.Some ch } ∧ r.1 ≠ 0#i32) ∨
              (r.1 = 0#i32 ∧ Option.isSome r.2.2.channel = true ∧ 4096 ≤ r.2.2.buf_size.val ∧
                r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0) ⦄
            simp only [reduceCtorEq, ite_false]
            apply spec_bind (hcred os4 prof stream1.channel state.topology) ?_
            intro y4 hrc4
            obtain ⟨rc4, os5⟩ := y4
            obtain ⟨e4, he4⟩ := hrc4
            have he4' : rc4 = e4 := he4
            by_cases h4 : e4 = 0#i32
            · rw [h4] at he4'
              subst he4'
              show ((let (rc4, os5) := (0#i32, os5)
                if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
                  else
                    do
                      let i4 ← lift (UScalar.cast .Usize buf_size)
                      let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
                          { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
                      if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                        else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
              RustM (I32 × O × PcStreamState)) ⦃ r =>
              (r.2.2 = state ∧ r.1 ≠ 0#i32) ∨
                (∃ ch, r.2.2 = { state with channel := core.option.Option.Some ch } ∧ r.1 ≠ 0#i32) ∨
                (r.1 = 0#i32 ∧ Option.isSome r.2.2.channel = true ∧ 4096 ≤ r.2.2.buf_size.val ∧
                  r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0) ⦄
              simp only [reduceCtorEq, ite_false]
              apply spec_bind (show lift (UScalar.cast .Usize buf_size) ⦃ _ => True ⦄ from by step*) ?_
              intro i4 _
              apply spec_bind (hmap os5 state.root { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }) ?_
              intro y5 hrm
              obtain ⟨⟨mrc, map_fd⟩, os6, mapping⟩ := y5
              obtain ⟨e5, he5⟩ := hrm
              have he5' : mrc = e5 := he5
              by_cases h5 : e5 = 0#i32
              · rw [h5] at he5'
                subst he5'
                show ((let ((mrc, map_fd), os6, mapping) := ((0#i32, map_fd), os6, mapping)
                  if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                    else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
                RustM (I32 × O × PcStreamState)) ⦃ r =>
                (r.2.2 = state ∧ r.1 ≠ 0#i32) ∨
                  (∃ ch, r.2.2 = { state with channel := core.option.Option.Some ch } ∧ r.1 ≠ 0#i32) ∨
                  (r.1 = 0#i32 ∧ Option.isSome r.2.2.channel = true ∧ 4096 ≤ r.2.2.buf_size.val ∧
                    r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0) ⦄
                simp only [reduceCtorEq, ite_false]
                exact (spec_ok _).mpr (Or.inr (Or.inr ⟨rfl, by simp, hbs.2.1, hbs.2.2, hbs.1⟩))
              · rw [he5']
                show ((let ((mrc, map_fd), os6, mapping) := ((e5, map_fd), os6, mapping)
                  if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                    else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
                RustM (I32 × O × PcStreamState)) ⦃ r =>
                (r.2.2 = state ∧ r.1 ≠ 0#i32) ∨
                  (∃ ch, r.2.2 = { state with channel := core.option.Option.Some ch } ∧ r.1 ≠ 0#i32) ∨
                  (r.1 = 0#i32 ∧ Option.isSome r.2.2.channel = true ∧ 4096 ≤ r.2.2.buf_size.val ∧
                    r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0) ⦄
                simp only [bne_iff_ne.mpr h5, ite_true]
                exact (spec_ok _).mpr (Or.inr (Or.inl ⟨stream1.channel, rfl, h5⟩))
            · rw [he4']
              show ((let (rc4, os5) := (e4, os5)
                if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
                  else
                    do
                      let i4 ← lift (UScalar.cast .Usize buf_size)
                      let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
                          { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
                      if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                        else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
              RustM (I32 × O × PcStreamState)) ⦃ r =>
              (r.2.2 = state ∧ r.1 ≠ 0#i32) ∨
                (∃ ch, r.2.2 = { state with channel := core.option.Option.Some ch } ∧ r.1 ≠ 0#i32) ∨
                (r.1 = 0#i32 ∧ Option.isSome r.2.2.channel = true ∧ 4096 ≤ r.2.2.buf_size.val ∧
                  r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0) ⦄
              simp only [bne_iff_ne.mpr h4, ite_true]
              exact (spec_ok _).mpr (Or.inr (Or.inl ⟨stream1.channel, rfl, h4⟩))
          · rw [he3']
            show ((let (rc3, os4, stream1) := (e3, os4, stream1)
              if (rc3 != 0#i32) = true then ok (rc3, os4, state)
                else
                  do
                    let (rc4, os5) ← inst.pm_credits os4 prof stream1.channel state.topology
                    if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
                      else
                        do
                          let i4 ← lift (UScalar.cast .Usize buf_size)
                          let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
                              { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
                          if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                            else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
            RustM (I32 × O × PcStreamState)) ⦃ r =>
            (r.2.2 = state ∧ r.1 ≠ 0#i32) ∨
              (∃ ch, r.2.2 = { state with channel := core.option.Option.Some ch } ∧ r.1 ≠ 0#i32) ∨
              (r.1 = 0#i32 ∧ Option.isSome r.2.2.channel = true ∧ 4096 ≤ r.2.2.buf_size.val ∧
                r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0) ⦄
            simp only [bne_iff_ne.mpr h3, ite_true]
            exact (spec_ok _).mpr (Or.inl ⟨rfl, h3⟩)
        · rw [he2']
          show ((let (rc2, os3) := (e2, os3)
              if (rc2 != 0#i32) = true then ok (rc2, os3, state)
                else
                  do
                    let stream ← rm_proto.Stream.empty
                    let (rc3, os4, stream1) ← inst.pm_start_pc os3 prof
                        { stream with mem := counter_ops.BUFFER, size := buf_size, available := counter_ops.AVAILABLE }
                    if (rc3 != 0#i32) = true then ok (rc3, os4, state)
                      else
                        do
                          let (rc4, os5) ← inst.pm_credits os4 prof stream1.channel state.topology
                          if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
                            else
                              do
                                let i4 ← lift (UScalar.cast .Usize buf_size)
                                let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
                                    { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
                                if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                                  else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
            RustM (I32 × O × PcStreamState)) ⦃ r =>
            (r.2.2 = state ∧ r.1 ≠ 0#i32) ∨
              (∃ ch, r.2.2 = { state with channel := core.option.Option.Some ch } ∧ r.1 ≠ 0#i32) ∨
              (r.1 = 0#i32 ∧ Option.isSome r.2.2.channel = true ∧ 4096 ≤ r.2.2.buf_size.val ∧
                r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0) ⦄
          simp only [bne_iff_ne.mpr h2, ite_true]
          exact (spec_ok _).mpr (Or.inl ⟨rfl, h2⟩)
      · rw [he1']
        show ((let (rc1, os2) := (e1, os2)
          if (rc1 != 0#i32) = true then ok (rc1, os2, state)
            else
              do
                let i2 ← lift (IScalar.hcast .U64 page)
                let i3 ← lift (IScalar.hcast .U64 page)
                let (rc2, os3) ← inst.rm_alloc_mem os2 state.root counter_ops.DEVICE counter_ops.AVAILABLE i2 i3 4194313#u32
                if (rc2 != 0#i32) = true then ok (rc2, os3, state)
                  else
                    do
                      let stream ← rm_proto.Stream.empty
                      let (rc3, os4, stream1) ← inst.pm_start_pc os3 prof
                          { stream with mem := counter_ops.BUFFER, size := buf_size, available := counter_ops.AVAILABLE }
                      if (rc3 != 0#i32) = true then ok (rc3, os4, state)
                        else
                          do
                            let (rc4, os5) ← inst.pm_credits os4 prof stream1.channel state.topology
                            if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
                              else
                                do
                                  let i4 ← lift (UScalar.cast .Usize buf_size)
                                  let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
                                      { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
                                  if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                                    else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
        RustM (I32 × O × PcStreamState)) ⦃ r =>
        (r.2.2 = state ∧ r.1 ≠ 0#i32) ∨
          (∃ ch, r.2.2 = { state with channel := core.option.Option.Some ch } ∧ r.1 ≠ 0#i32) ∨
          (r.1 = 0#i32 ∧ Option.isSome r.2.2.channel = true ∧ 4096 ≤ r.2.2.buf_size.val ∧
            r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0) ⦄
        simp only [bne_iff_ne.mpr h1, ite_true]
        exact (spec_ok _).mpr (Or.inl ⟨rfl, h1⟩)
    · rw [he']
      show ((let (rc, os1) := (e, os1)
      if (rc != 0#i32) = true then ok (rc, os1, state)
        else
          do
            let i1 ← lift (IScalar.hcast .U64 page)
            let (rc1, os2) ← inst.rm_alloc_mem os1 state.root counter_ops.DEVICE counter_ops.BUFFER buf_size i1 9#u32
            if (rc1 != 0#i32) = true then ok (rc1, os2, state)
              else
                do
                  let i2 ← lift (IScalar.hcast .U64 page)
                  let i3 ← lift (IScalar.hcast .U64 page)
                  let (rc2, os3) ← inst.rm_alloc_mem os2 state.root counter_ops.DEVICE counter_ops.AVAILABLE i2 i3 4194313#u32
                  if (rc2 != 0#i32) = true then ok (rc2, os3, state)
                    else
                      do
                        let stream ← rm_proto.Stream.empty
                        let (rc3, os4, stream1) ← inst.pm_start_pc os3 prof
                            { stream with mem := counter_ops.BUFFER, size := buf_size, available := counter_ops.AVAILABLE }
                        if (rc3 != 0#i32) = true then ok (rc3, os4, state)
                          else
                            do
                              let (rc4, os5) ← inst.pm_credits os4 prof stream1.channel state.topology
                              if (rc4 != 0#i32) = true then ok (rc4, os5, { state with channel := core.option.Option.Some stream1.channel })
                                else
                                  do
                                    let i4 ← lift (UScalar.cast .Usize buf_size)
                                    let ((mrc, map_fd), os6, mapping) ← inst.rm_map os5 state.root
                                        { device := counter_ops.DEVICE, memory := counter_ops.BUFFER, size := i4, linear := 0#u64, address := 0#usize }
                                    if (mrc != 0#i32) = true then ok (mrc, os6, { state with channel := core.option.Option.Some stream1.channel })
                                      else ok (0#i32, os6, { state with map_fd, mapping, channel := core.option.Option.Some stream1.channel, buf_size })) :
    RustM (I32 × O × PcStreamState)) ⦃ r =>
    (r.2.2 = state ∧ r.1 ≠ 0#i32) ∨
      (∃ ch, r.2.2 = { state with channel := core.option.Option.Some ch } ∧ r.1 ≠ 0#i32) ∨
      (r.1 = 0#i32 ∧ Option.isSome r.2.2.channel = true ∧ 4096 ≤ r.2.2.buf_size.val ∧
        r.2.2.buf_size.val ≤ 536870912 ∧ r.2.2.buf_size.val % 32 = 0) ⦄
      simp only [bne_iff_ne.mpr h0, ite_true]
      exact (spec_ok _).mpr (Or.inl ⟨rfl, h0⟩)


/-! ### `pc_stream_open_ops` -/

/-- Error cleanup: a failed `open_device` closes the (partial) state and
    returns `None`, preserving the error code. -/
theorem pc_stream_open_ops_open_device_fail {O : Type} (inst : PcStreamOs O) (os : O)
    (ordinal : U32) (hw_buf_bytes : U64) (err : I32) (herr : err ≠ 0#i32)
    (hdev : ∀ (o : O) (ord : U32), inst.open_device o ord ⦃ r => r.1.1 = err ⦄)
    (hclose : ∀ (o : O) (st : PcStreamState), pc_stream_close_ops inst o st ⦃ _ => True ⦄) :
    pc_stream_open_ops inst os ordinal hw_buf_bytes ⦃ r =>
      r.1.1 = err ∧ r.1.2 = core.option.Option.None ⦄ := by
  unfold pc_stream_open_ops
  apply spec_bind (hdev os ordinal) ?_
  intro y hd
  obtain ⟨⟨rc, root, gpu, top⟩, os1⟩ := y
  have hrc : rc = err := hd
  have hne : (rc != 0#i32) = true := by rw [hrc]; exact bne_iff_ne.mpr herr
  show ((let ((rc, root, gpu, top), os1) := ((rc, root, gpu, top), os1)
    do
      let state ← PcStreamState.empty
      if (rc != 0#i32) = true then do
          let (_, os2, _) ← pc_stream_close_ops inst os1
            { root := root, gpu := gpu, map_fd := state.map_fd, mapping := state.mapping,
              channel := state.channel, variant := state.variant, topology := top,
              buf_size := state.buf_size, get := state.get, streaming := state.streaming,
              overflow_seen := state.overflow_seen }
          ok ((rc, core.option.Option.None), os2)
        else do
          let o ← pma.variant top.architecture top.implementation
          match o with
          | core.option.Option.None => do
            let (_, os2, _) ← pc_stream_close_ops inst os1
              { root := root, gpu := gpu, map_fd := state.map_fd, mapping := state.mapping,
                channel := state.channel, variant := state.variant, topology := top,
                buf_size := state.buf_size, get := state.get, streaming := state.streaming,
                overflow_seen := state.overflow_seen }
            ok (((-95)#i32, core.option.Option.None), os2)
          | core.option.Option.Some v => do
            let o1 ← pma.sm_base_for v 0#u32 0#u32 0#u32 1#u32 top.max_tpc
            let b ← core.option.Option.is_none o1
            if b = true then do
                let (_, os2, _) ← pc_stream_close_ops inst os1
                  { root := root, gpu := gpu, map_fd := state.map_fd, mapping := state.mapping,
                    channel := state.channel, variant := state.variant, topology := top,
                    buf_size := state.buf_size, get := state.get, streaming := state.streaming,
                    overflow_seen := state.overflow_seen }
                ok (((-95)#i32, core.option.Option.None), os2)
            else do
              let (crc, os2, state1) ← open_setup_channel inst os1
                { root := root, gpu := gpu, map_fd := state.map_fd, mapping := state.mapping,
                  channel := state.channel, variant := o, topology := top, buf_size := state.buf_size,
                  get := state.get, streaming := state.streaming, overflow_seen := state.overflow_seen }
                v hw_buf_bytes
              if (crc != 0#i32) = true then do
                  let (_, os3, _) ← pc_stream_close_ops inst os2 state1
                  ok ((crc, core.option.Option.None), os3)
              else ok ((0#i32, core.option.Option.Some state1), os2)) :
    RustM ((I32 × core.option.Option PcStreamState) × O)) ⦃ r =>
      r.1.1 = err ∧ r.1.2 = core.option.Option.None ⦄
  simp only [hne, ite_true]
  apply spec_bind empty_spec_full ?_
  intro state hs
  apply spec_bind (hclose os1 { state with root, gpu, topology := top }) ?_
  intro _ _
  exact (spec_ok _).mpr ⟨hrc, rfl⟩

/-- Error cleanup: an unknown device variant closes the (partial) state and
    returns `(-95)` with `None`. -/
theorem pc_stream_open_ops_variant_none {O : Type} (inst : PcStreamOs O) (os : O)
    (ordinal : U32) (hw_buf_bytes : U64)
    (hdev : ∀ (o : O) (ord : U32), inst.open_device o ord ⦃ r =>
      r.1.1 = 0#i32 ∧ r.1.2.2.2.architecture = 0#u32 ∧
        r.1.2.2.2.implementation = 0#u32 ⦄)
    (hclose : ∀ (o : O) (st : PcStreamState), pc_stream_close_ops inst o st ⦃ _ => True ⦄) :
    pc_stream_open_ops inst os ordinal hw_buf_bytes ⦃ r =>
      r.1.1 = (-95)#i32 ∧ r.1.2 = core.option.Option.None ⦄ := by
  unfold pc_stream_open_ops
  apply spec_bind (hdev os ordinal) ?_
  intro y hd
  obtain ⟨⟨rc, root, gpu, top⟩, os1⟩ := y
  have hrc : rc = 0#i32 := hd.1
  have harch : top.architecture = 0#u32 := hd.2.1
  have himpl : top.implementation = 0#u32 := hd.2.2
  subst hrc
  show ((let ((rc, root, gpu, top), os1) := ((0#i32, root, gpu, top), os1)
    do
      let state ← PcStreamState.empty
      if (rc != 0#i32) = true then do
          let (_, os2, _) ← pc_stream_close_ops inst os1
            { root := root, gpu := gpu, map_fd := state.map_fd, mapping := state.mapping,
              channel := state.channel, variant := state.variant, topology := top,
              buf_size := state.buf_size, get := state.get, streaming := state.streaming,
              overflow_seen := state.overflow_seen }
          ok ((rc, core.option.Option.None), os2)
        else do
          let o ← pma.variant top.architecture top.implementation
          match o with
          | core.option.Option.None => do
            let (_, os2, _) ← pc_stream_close_ops inst os1
              { root := root, gpu := gpu, map_fd := state.map_fd, mapping := state.mapping,
                channel := state.channel, variant := state.variant, topology := top,
                buf_size := state.buf_size, get := state.get, streaming := state.streaming,
                overflow_seen := state.overflow_seen }
            ok (((-95)#i32, core.option.Option.None), os2)
          | core.option.Option.Some v => do
            let o1 ← pma.sm_base_for v 0#u32 0#u32 0#u32 1#u32 top.max_tpc
            let b ← core.option.Option.is_none o1
            if b = true then do
                let (_, os2, _) ← pc_stream_close_ops inst os1
                  { root := root, gpu := gpu, map_fd := state.map_fd, mapping := state.mapping,
                    channel := state.channel, variant := state.variant, topology := top,
                    buf_size := state.buf_size, get := state.get, streaming := state.streaming,
                    overflow_seen := state.overflow_seen }
                ok (((-95)#i32, core.option.Option.None), os2)
            else do
              let (crc, os2, state1) ← open_setup_channel inst os1
                { root := root, gpu := gpu, map_fd := state.map_fd, mapping := state.mapping,
                  channel := state.channel, variant := o, topology := top, buf_size := state.buf_size,
                  get := state.get, streaming := state.streaming, overflow_seen := state.overflow_seen }
                v hw_buf_bytes
              if (crc != 0#i32) = true then do
                  let (_, os3, _) ← pc_stream_close_ops inst os2 state1
                  ok ((crc, core.option.Option.None), os3)
              else ok ((0#i32, core.option.Option.Some state1), os2)) :
    RustM ((I32 × core.option.Option PcStreamState) × O)) ⦃ r =>
      r.1.1 = (-95)#i32 ∧ r.1.2 = core.option.Option.None ⦄
  simp only [show ((0#i32 : I32) != 0#i32) = false from by decide, ite_false]
  apply spec_bind empty_spec_full ?_
  intro state hs
  rw [harch, himpl]
  apply spec_bind (show pma.variant 0#u32 0#u32 ⦃ r => r = core.option.Option.None ⦄ by
    unfold pma.variant
    exact (spec_ok core.option.Option.None).mpr rfl) ?_
  intro o ho
  rw [ho]
  apply spec_bind (hclose os1 { state with root, gpu, topology := top }) ?_
  intro _ _
  exact (spec_ok _).mpr ⟨rfl, rfl⟩

theorem pc_stream_open_ops_success {O : Type} (inst : PcStreamOs O) (os : O)
    (ordinal : U32) (hw_buf_bytes : U64)
    (hdev : ∀ (o : O) (ord : U32), inst.open_device o ord ⦃ r =>
      r.1.1 = 0#i32 ∧ r.1.2.2.2.architecture = 384#u32 ∧
        r.1.2.2.2.implementation = 0#u32 ∧ r.1.2.2.2.max_tpc = 1#u32 ⦄)
    (hpage : ∀ (o : O), inst.getpagesize o ⦃ r => r > 0#i32 ⦄)
    (hopen : ∀ (o : O) (prof : profiler_ops.RmIds), inst.pm_open_pc o prof ⦃ r => r.1 = 0#i32 ⦄)
    (halloc : ∀ (o : O) (root : profiler_ops.RmIds) (d : U32) (m : U32) (s : U64) (o1 : U64) (f : U32),
      inst.rm_alloc_mem o root d m s o1 f ⦃ r => r.1 = 0#i32 ⦄)
    (hstart : ∀ (o : O) (prof : profiler_ops.RmIds) (s : rm_proto.Stream),
      inst.pm_start_pc o prof s ⦃ r => r.1 = 0#i32 ⦄)
    (hcred : ∀ (o : O) (prof : profiler_ops.RmIds) (ch : U32) (t : rm_proto.Topology),
      inst.pm_credits o prof ch t ⦃ r => r.1 = 0#i32 ⦄)
    (hmap : ∀ (o : O) (root : profiler_ops.RmIds) (ms : profiler_ops.MapState),
      inst.rm_map o root ms ⦃ r => r.1.1 = 0#i32 ⦄) :
    pc_stream_open_ops inst os ordinal hw_buf_bytes ⦃ r =>
      r.1.1 = 0#i32 ∧ ∃ st, r.1.2 = core.option.Option.Some st ∧ st.channel.isSome ∧
        4096 ≤ st.buf_size.val ∧ st.buf_size.val ≤ 536870912 ∧
        st.buf_size.val % 32 = 0 ∧ st.streaming = false ∧ st.get = 0#u64 ∧
        st.variant = core.option.Option.Some pma.Variant.Hopper ⦄ := by
  unfold pc_stream_open_ops
  apply spec_bind (hdev os ordinal) ?_
  intro y hd
  obtain ⟨⟨rc, root, gpu, top⟩, os1⟩ := y
  have hrc : rc = 0#i32 := hd.1
  have harch : top.architecture = 384#u32 := hd.2.1
  have himpl : top.implementation = 0#u32 := hd.2.2.1
  have hmax : top.max_tpc = 1#u32 := hd.2.2.2
  subst hrc
  show ((let ((rc, root, gpu, top), os1) := ((0#i32, root, gpu, top), os1)
    do
      let state ← PcStreamState.empty
      if (rc != 0#i32) = true then do
          let (_, os2, _) ← pc_stream_close_ops inst os1
            { root := root, gpu := gpu, map_fd := state.map_fd, mapping := state.mapping,
              channel := state.channel, variant := state.variant, topology := top,
              buf_size := state.buf_size, get := state.get, streaming := state.streaming,
              overflow_seen := state.overflow_seen }
          ok ((rc, core.option.Option.None), os2)
        else do
          let o ← pma.variant top.architecture top.implementation
          match o with
          | core.option.Option.None => do
            let (_, os2, _) ← pc_stream_close_ops inst os1
              { root := root, gpu := gpu, map_fd := state.map_fd, mapping := state.mapping,
                channel := state.channel, variant := state.variant, topology := top,
                buf_size := state.buf_size, get := state.get, streaming := state.streaming,
                overflow_seen := state.overflow_seen }
            ok (((-95)#i32, core.option.Option.None), os2)
          | core.option.Option.Some v => do
            let o1 ← pma.sm_base_for v 0#u32 0#u32 0#u32 1#u32 top.max_tpc
            let b ← core.option.Option.is_none o1
            if b = true then do
                let (_, os2, _) ← pc_stream_close_ops inst os1
                  { root := root, gpu := gpu, map_fd := state.map_fd, mapping := state.mapping,
                    channel := state.channel, variant := state.variant, topology := top,
                    buf_size := state.buf_size, get := state.get, streaming := state.streaming,
                    overflow_seen := state.overflow_seen }
                ok (((-95)#i32, core.option.Option.None), os2)
            else do
              let (crc, os2, state1) ← open_setup_channel inst os1
                { root := root, gpu := gpu, map_fd := state.map_fd, mapping := state.mapping,
                  channel := state.channel, variant := o, topology := top, buf_size := state.buf_size,
                  get := state.get, streaming := state.streaming, overflow_seen := state.overflow_seen }
                v hw_buf_bytes
              if (crc != 0#i32) = true then do
                  let (_, os3, _) ← pc_stream_close_ops inst os2 state1
                  ok ((crc, core.option.Option.None), os3)
              else ok ((0#i32, core.option.Option.Some state1), os2)) :
    RustM ((I32 × core.option.Option PcStreamState) × O)) ⦃ r =>
      r.1.1 = 0#i32 ∧ ∃ st, r.1.2 = core.option.Option.Some st ∧ st.channel.isSome ∧
        4096 ≤ st.buf_size.val ∧ st.buf_size.val ≤ 536870912 ∧
        st.buf_size.val % 32 = 0 ∧ st.streaming = false ∧ st.get = 0#u64 ∧
        st.variant = core.option.Option.Some pma.Variant.Hopper ⦄
  simp only [show ((0#i32 : I32) != 0#i32) = false from by decide, ite_false]
  apply spec_bind empty_spec_full ?_
  intro state hs
  rw [harch, himpl]
  apply spec_bind (show pma.variant 384#u32 0#u32 ⦃ r => r = core.option.Option.Some pma.Variant.Hopper ⦄ by
    unfold pma.variant
    exact (spec_ok (core.option.Option.Some pma.Variant.Hopper)).mpr rfl) ?_
  intro o ho
  simp only [ho]
  rw [hmax]
  apply spec_bind (show pma.sm_base_for pma.Variant.Hopper 0#u32 0#u32 0#u32 1#u32 1#u32
      ⦃ r => r ≠ core.option.Option.None ⦄ by
    unfold pma.sm_base_for pma.bank_capacity; step*) ?_
  intro o1 hb
  have hb1 : core.option.Option.is_none o1 ⦃ r => r = false ⦄ := by
    cases o1 with
    | none => exact absurd rfl hb
    | some _ => dsimp only [CoreModels.core.option.Option.is_none, CoreModels.core.option.Option.is_some]; rw [bind_ok]; exact (spec_ok false).mpr rfl
  apply spec_bind hb1 ?_
  intro b hb1
  simp only [hb1, ite_false]
  apply spec_bind (open_setup_channel_success inst os1 { state with root, gpu, variant := core.option.Option.Some pma.Variant.Hopper, topology := top }
    pma.Variant.Hopper hw_buf_bytes (by exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) hpage hopen halloc hstart hcred hmap) ?_
  intro y1 hsc
  obtain ⟨crc, os2, state1⟩ := y1
  have hcrc : crc = 0#i32 := hsc.1
  show ((let (crc, os2, state1) := (crc, os2, state1)
    if (crc != 0#i32) = true then do
        let (_, os3, _) ← pc_stream_close_ops inst os2 state1
        ok ((crc, core.option.Option.None), os3)
      else ok ((0#i32, core.option.Option.Some state1), os2)) :
    RustM ((I32 × core.option.Option PcStreamState) × O)) ⦃ r =>
      r.1.1 = 0#i32 ∧ ∃ st, r.1.2 = core.option.Option.Some st ∧ st.channel.isSome ∧
        4096 ≤ st.buf_size.val ∧ st.buf_size.val ≤ 536870912 ∧
        st.buf_size.val % 32 = 0 ∧ st.streaming = false ∧ st.get = 0#u64 ∧
        st.variant = core.option.Option.Some pma.Variant.Hopper ⦄
  simp only [show (crc != 0#i32) = false from by rw [hcrc]; decide, ite_false]
  exact (spec_ok _).mpr ⟨rfl, state1, rfl, hsc.2.1, hsc.2.2.1, hsc.2.2.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2.1, hsc.2.2.2.2.2.2.1, hsc.2.2.2.2.2.2.2⟩

end PcSamplingProof
