import Rupti.Proofs.PcSampling.Core
import Rupti.Extraction
import Rupti.Proofs.Storage
open Aeneas Aeneas.Std RustM WP rupti CoreModels
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
namespace PcSamplingProof
open pc pc_stream

theorem topology_default_spec : rm_proto.Topology.Insts.CoreDefaultDefault.default ⦃ r =>
    r.architecture = 0#u32 ∧ r.implementation = 0#u32 ∧ r.blackwell = 0#u32 ∧
    r.gpcs = 0#u32 ∧ r.max_tpc = 0#u32 ∧ r.sms = 0#u32 ⦄ := by
  unfold rm_proto.Topology.Insts.CoreDefaultDefault.default
  unfold core.U32.Insts.CoreDefaultDefault.default
  rw [bind_ok]
  apply spec_bind (StorageProof.defaults 32#usize core.U16.Insts.CoreDefaultDefault 0#u16 rfl) ?_
  intro a ha
  apply spec_bind (StorageProof.defaults 32#usize core.U32.Insts.CoreDefaultDefault 0#u32 rfl) ?_
  intro a1 ha1
  apply (spec_ok _).mpr
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem empty_spec :
    pc_stream.PcStreamState.empty ⦃ r =>
      r.root.fd = (-1)#i32 ∧ r.root.client = 0#u32 ∧ r.root.parent = 0#u32 ∧
      r.root.object = 0#u32 ∧ r.gpu = (-1)#i32 ∧ r.map_fd = (-1)#i32 ∧
      r.mapping.device = 0#u32 ∧ r.mapping.memory = 0#u32 ∧ r.mapping.size = 0#usize ∧
      r.mapping.linear = 0#u64 ∧ r.mapping.address = 0#usize ∧ r.channel = .None ∧
      r.variant = .None ∧ r.buf_size = 0#u64 ∧ r.get = 0#u64 ∧ r.streaming = false ∧
      r.overflow_seen = false ⦄ := by
  unfold pc_stream.PcStreamState.empty
  apply spec_bind topology_default_spec ?_
  intro t ht
  apply (spec_ok _).mpr
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem emit_samples_loop_body_spec (tmp : Array pc.Sample 4#usize) (n : Usize)
    (out : Slice pc.Sample) (emitted : Usize) (k : Usize)
    (hk : k.val ≤ n.val) (hk4 : k.val ≤ 4) :
    pc_stream.emit_samples_loop.body tmp n out emitted k ⦃ r =>
      match r with
      | .done y => y.2.val = emitted.val ∧ y.1.length = out.length
      | .cont y => y.2.1.val = emitted.val + 1 ∧ y.2.2.val = k.val + 1 ∧
          y.1.length = out.length ∧ y.2.1.val ≤ out.length ∧ y.2.2.val ≤ n.val ∧
          y.2.2.val ≤ 4 ⦄ := by
  unfold pc_stream.emit_samples_loop.body
  have hlen : core.slice.Slice.len out = ok out.len := rfl
  simp only [hlen, bind_ok]
  by_cases hkn : k.val < n.val
  · have hkn' : k < n := (UScalar.lt_equiv _ _).mpr (by simpa using hkn)
    simp only [hkn', ite_true]
    by_cases hk4' : k.val < 4
    · have hk4'' : k < 4#usize := (UScalar.lt_equiv _ _).mpr (by simpa using hk4')
      simp only [hk4'', ite_true]
      by_cases hem : emitted.val < out.length
      · have hem' : emitted < out.len := (UScalar.lt_equiv _ _).mpr (by simpa using hem)
        simp only [hem', ite_true]
        have hlenk : k.val < tmp.length := by
          simp only [Array.length_eq]
          have hv : (4#usize : Usize).val = 4 := rfl; rw [hv]; exact hk4'
        step as ⟨s, hsk, hs⟩ <;> first | exact hlenk | skip
        step as ⟨s1, hs1⟩ <;> first | exact hem | skip
        step as ⟨emitted1, hem1⟩
        step as ⟨k1, hk1⟩
        refine ⟨hem1, hk1, ?_, ?_, ?_, ?_⟩
        · have hset : s1 = out.set emitted s := by assumption
          rw [hset]; exact Slice.set_length _ _ _
        · rw [hem1]; omega
        · rw [hk1]; omega
        · rw [hk1]; omega
      · have hem' : ¬ (emitted < out.len) := fun hh => hem (by
          have := (UScalar.lt_equiv _ _).mp hh; simpa using this)
        simp only [hem', ite_false]
        exact (spec_ok (ControlFlow.done (out, emitted))).mpr ⟨rfl, rfl⟩
    · have hk4'' : ¬ (k < 4#usize) := fun hh => hk4' (by
        have := (UScalar.lt_equiv _ _).mp hh; simpa using this)
      simp only [hk4'', ite_false]
      exact (spec_ok (ControlFlow.done (out, emitted))).mpr ⟨rfl, rfl⟩
  · have hkn' : ¬ (k < n) := fun hh => hkn (by
      have := (UScalar.lt_equiv _ _).mp hh; simpa using this)
    simp only [hkn', ite_false]
    exact (spec_ok (ControlFlow.done (out, emitted))).mpr ⟨rfl, rfl⟩

theorem emit_samples_loop_spec (tmp : Array pc.Sample 4#usize) (n : Usize)
    (out : Slice pc.Sample) (emitted : Usize) (k : Usize)
    (hk : k.val ≤ n.val) (hk4 : k.val ≤ 4) (hem : emitted.val ≤ out.length) :
    pc_stream.emit_samples_loop out tmp n emitted k ⦃ r =>
      r.2.val ≤ out.length ∧ r.1.length = out.length ∧ r.2.val ≥ emitted.val ⦄ := by
  unfold pc_stream.emit_samples_loop
  apply loop.spec_decr_nat (fun s => n.val - s.2.2.val)
    (fun s => s.2.2.val ≤ n.val ∧ s.2.2.val ≤ 4 ∧ s.2.1.val ≤ out.length ∧
      s.1.length = out.length ∧ s.2.1.val ≥ emitted.val)
  · rintro ⟨o, e, kk⟩ ⟨hkn, hk4', he, hlen, hmono⟩
    apply spec_mono (emit_samples_loop_body_spec tmp n o e kk hkn hk4') ?_
    intro r hr
    cases r with
    | done y =>
      dsimp only at hr ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [hr.1]; exact he
      · rw [hr.2]; exact hlen
      · rw [hr.1]; exact hmono
    | cont y =>
      dsimp only at hr ⊢
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · exact hr.2.2.2.2.1
      · exact hr.2.2.2.2.2
      · rw [← hlen]; exact hr.2.2.2.1
      · rw [hr.2.2.1]; exact hlen
      · rw [hr.1]; exact Nat.le_trans hmono (Nat.le_succ _)
      · rw [hr.2.1]; omega
  · exact ⟨hk, hk4, hem, rfl, Nat.le_refl _⟩

@[step] theorem emit_samples_spec (tmp : Array pc.Sample 4#usize) (n : Usize)
    (out : Slice pc.Sample) (emitted : Usize) (hem : emitted.val ≤ out.length) :
    pc_stream.emit_samples out tmp n emitted ⦃ r =>
      r.2.val ≤ out.length ∧ r.1.length = out.length ∧ r.2.val ≥ emitted.val ⦄ := by
  unfold pc_stream.emit_samples
  have h0 : (0#usize : Usize).val = 0 := rfl
  have hkn : (0#usize : Usize).val ≤ n.val := by rw [h0]; omega
  have hk4 : (0#usize : Usize).val ≤ 4 := by rw [h0]; omega
  exact emit_samples_loop_spec tmp n out emitted 0#usize hkn hk4 hem

theorem drain_span_packets_loop_body_spec {O : Type} (inst : pc_stream.PcStreamOs O)
    (os : O) (base : Usize) (start : U64) (span_bytes : U64) (bw : Bool)
    (partials : Slice pc.Partial) (out : Slice pc.Sample) (emitted : Usize)
    (dropped : U64) (budget : Usize) (off : U64) (tmp : Array pc.Sample 4#usize)
    (hread : ∀ (os : O) (b : Usize) (a : U64), inst.read_packet os b a ⦃ _ => True ⦄)
    (hpacket : ∀ (pkt : Array U8 32#usize) (ps : Slice pc.Partial) (b : Bool)
      (t : Array pc.Sample 4#usize),
      pc.packet pkt ps b t ⦃ r => r.2.1.length = ps.length ∧ r.2.2.length = t.length ∧
        (∀ h n, r.1 = .Some (h, n) → n.val ≤ 4) ⦄)
    (hoff : off.val ≤ span_bytes.val) (hoff32 : off.val % 32 = 0)
    (hem : emitted.val ≤ out.length)
    (hcapmax : out.length + 4 ≤ Usize.max) (hso : start.val + span_bytes.val ≤ U64.max) :
    pc_stream.drain_span_packets_loop.body inst os base start span_bytes bw partials out
      emitted dropped budget off tmp ⦃ r =>
      match r with
      | .done (y : U64 × Slice pc.Partial × Slice pc.Sample × Usize × U64 × Usize) =>
          y.1.val ≤ span_bytes.val ∧ y.2.2.2.1.val ≤ out.length ∧
          y.2.1.length = partials.length ∧ y.2.2.1.length = out.length ∧
          y.1.val % 32 = 0 ∧ y.1 = off
      | .cont (y : Slice pc.Partial × Slice pc.Sample × Usize × U64 × Usize × U64 × Array pc.Sample 4#usize) =>
          y.1.length = partials.length ∧ y.2.1.length = out.length ∧
          y.2.2.1.val ≤ out.length ∧ y.2.2.2.2.2.1.val ≤ span_bytes.val ∧
          y.2.2.2.2.1.val < budget.val ∧ y.2.2.2.2.2.1.val % 32 = 0 ∧
          y.2.2.2.2.2.1.val = off.val + 32 ⦄ := by
  unfold pc_stream.drain_span_packets_loop.body
  by_cases hoff' : off.val ≤ span_bytes.val
  · have hoff'' : off ≤ span_bytes := (UScalar.le_equiv _ _).mpr (by simpa using hoff')
    simp only [hoff'', ite_true]
    step as ⟨i, hi⟩
    by_cases hrem : 32 ≤ span_bytes.val - off.val
    · have hrem' : i ≥ 32#u64 := by show i.val ≥ (32#u64 : U64).val; have hv : (32#u64 : U64).val = 32 := rfl; rw [hv]; omega
      simp only [hrem', ite_true]
      by_cases hbud : 0 < budget.val
      · have hbud' : budget > 0#usize := by show budget.val > (0#usize : Usize).val; have hv : (0#usize : Usize).val = 0 := rfl; rw [hv]; omega
        simp only [hbud', ite_true]
        have ho : emitted.val + 4 ≤ Usize.max := by omega
        step as ⟨i1, hi1⟩ <;> first | exact ho | skip
        have hlen : core.slice.Slice.len out = ok out.len := rfl
        rw [hlen, bind_ok]
        by_cases hcap : emitted.val + 4 ≤ out.length
        · have hcap' : i1 ≤ out.len := (UScalar.le_equiv _ _).mpr (by rw [hi1]; simpa using hcap)
          simp only [hcap', ite_true]
          have hso2 : start.val + off.val ≤ U64.max := by omega
          step as ⟨i3, hi3⟩ <;> first | exact hso2 | skip
          apply spec_bind (hread os base i3) ?_
          intro pkt hpkt
          apply spec_bind (hpacket pkt partials bw tmp) ?_
          intro ⟨o, partials1, tmp1⟩ hpr
          obtain ⟨hp1, hp2, hpn⟩ := hpr
          have hmx : off.val + 32 ≤ U64.max := by omega
          cases ho : o with
          | none =>
            step as ⟨off1, hoff1⟩ <;> first | exact hmx | skip
            step as ⟨budget1, hbud1⟩
            refine ⟨hp1, hem, ?_, ?_, ?_⟩
            · rw [hoff1]; omega
            · rw [hbud1]; omega
            · rw [hoff1]; omega
          | some p =>
            obtain ⟨hdr, n⟩ := p
            have hn4 : n.val ≤ 4 := hpn hdr n (by rw [ho])
            show (do
              let (partials2, out1, emitted1, dropped1, tmp2) ←
                (do
                  let dropped2 ← if hdr.dropped = true then CoreModels.core.num.U64.saturating_add dropped 1#u64 else ok dropped
                  let (out2, emitted2) ← pc_stream.emit_samples out tmp1 n emitted
                  ok (partials1, out2, emitted2, dropped2, tmp1))
              let off1 ← off + 32#u64
              let budget1 ← budget - 1#usize
              ok (ControlFlow.cont (partials2, out1, emitted1, dropped1, budget1, off1, tmp2))) ⦃ r =>
              match r with
              | .done (y : U64 × Slice pc.Partial × Slice pc.Sample × Usize × U64 × Usize) =>
                  y.1.val ≤ span_bytes.val ∧ y.2.2.2.1.val ≤ out.length ∧
                  y.2.1.length = partials.length ∧ y.2.2.1.length = out.length ∧
                  y.1.val % 32 = 0 ∧ y.1 = off
              | .cont (y : Slice pc.Partial × Slice pc.Sample × Usize × U64 × Usize × U64 × Array pc.Sample 4#usize) =>
                  y.1.length = partials.length ∧ y.2.1.length = out.length ∧
                  y.2.2.1.val ≤ out.length ∧ y.2.2.2.2.2.1.val ≤ span_bytes.val ∧
                  y.2.2.2.2.1.val < budget.val ∧ y.2.2.2.2.2.1.val % 32 = 0 ∧
                  y.2.2.2.2.2.1.val = off.val + 32 ⦄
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
                refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩
                · rw [hoff1]; omega
                · rw [hbud1]; omega
                · rw [hoff1]; omega
                · rw [hoff1]
            · rw [ite_eq_right hd]
              rw [bind_ok]
              refine spec_bind (Pₘ := fun r => r.1.length = partials.length ∧ r.2.1.length = out.length ∧ r.2.2.1.val ≤ out.length) ?_ ?_
              · refine spec_bind (emit_samples_spec tmp1 n out emitted hem) ?_
                rintro ⟨out2, emitted2⟩ hem2
                exact (spec_ok _).mpr ⟨hp1, hem2.2.1, hem2.1⟩
              · rintro ⟨partials2, out2, emitted2, dropped2, tmp2⟩ ⟨h1, h2, h3⟩
                step as ⟨off1, hoff1⟩ <;> first | exact hmx | skip
                step as ⟨budget1, hbud1⟩
                refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩
                · rw [hoff1]; omega
                · rw [hbud1]; omega
                · rw [hoff1]; omega
                · rw [hoff1]
        · have hcap' : ¬ (i1 ≤ out.len) := fun hh => hcap (by
            have := (UScalar.le_equiv _ _).mp hh; rw [hi1] at this; simpa using this)
          simp only [hcap', ite_false]
          refine (spec_ok (ControlFlow.done (off, partials, out, emitted, dropped, budget))).mpr ?_
          exact ⟨hoff', hem, rfl, rfl, hoff32, rfl⟩
      · have hbud' : ¬ (budget > 0#usize) := fun hh => hbud (by
          have hv : (0#usize : Usize).val = 0 := rfl
          have h2 : budget.val > 0 := hh
          omega)
        rw [ite_eq_right hbud']
        refine (spec_ok (ControlFlow.done (off, partials, out, emitted, dropped, budget))).mpr ?_
        exact ⟨hoff', hem, rfl, rfl, hoff32, rfl⟩
    · have hrem' : ¬ (i ≥ 32#u64) := fun hh => hrem (by
        have h2 : i.val ≥ 32 := hh
        omega)
      simp only [hrem', ite_false]
      exact (spec_ok (ControlFlow.done (off, partials, out, emitted, dropped, budget))).mpr
        ⟨hoff', hem, rfl, rfl, hoff32, rfl⟩
  · have hoff'' : ¬ (off ≤ span_bytes) := fun hh => hoff' (by
      have := (UScalar.le_equiv _ _).mp hh; simpa using this)
    simp only [hoff'', ite_false]
    exact (spec_ok (ControlFlow.done (off, partials, out, emitted, dropped, budget))).mpr
      ⟨hoff, hem, rfl, rfl, hoff32, rfl⟩

theorem drain_span_packets_loop_spec {O : Type} (inst : pc_stream.PcStreamOs O)
    (os : O) (base : Usize) (start : U64) (span_bytes : U64) (bw : Bool)
    (partials : Slice pc.Partial) (out : Slice pc.Sample) (emitted : Usize)
    (dropped : U64) (budget : Usize) (off : U64) (tmp : Array pc.Sample 4#usize)
    (hread : ∀ (os : O) (b : Usize) (a : U64), inst.read_packet os b a ⦃ _ => True ⦄)
    (hpacket : ∀ (pkt : Array U8 32#usize) (ps : Slice pc.Partial) (b : Bool)
      (t : Array pc.Sample 4#usize),
      pc.packet pkt ps b t ⦃ r => r.2.1.length = ps.length ∧ r.2.2.length = t.length ∧
        (∀ h n, r.1 = .Some (h, n) → n.val ≤ 4) ⦄)
    (hoff : off.val ≤ span_bytes.val) (hoff32 : off.val % 32 = 0)
    (hem : emitted.val ≤ out.length)
    (hcapmax : out.length + 4 ≤ Usize.max) (hso : start.val + span_bytes.val ≤ U64.max) :
    pc_stream.drain_span_packets_loop inst os base start span_bytes bw partials out
      emitted dropped budget off tmp ⦃ r =>
      r.2.1.length = partials.length ∧ r.2.2.1.length = out.length ∧
      r.2.2.2.1.val ≤ out.length ∧ r.1.val % 32 = 0 ∧ r.1.val ≤ span_bytes.val ⦄ := by
  unfold pc_stream.drain_span_packets_loop
  apply loop.spec_decr_nat (fun s => s.2.2.2.2.1.val)
    (fun s => s.2.2.2.2.2.1.val ≤ span_bytes.val ∧ s.2.2.2.2.2.1.val % 32 = 0 ∧
      s.2.2.1.val ≤ s.2.1.length ∧ s.1.length = partials.length ∧
      s.2.1.length = out.length ∧ s.2.1.length + 4 ≤ Usize.max ∧
      start.val + span_bytes.val ≤ U64.max)
  · rintro ⟨ps, o, e, d, b, of, t⟩ ⟨h1, h2, h3, h4, h5, h6, h7⟩
    apply spec_mono (drain_span_packets_loop_body_spec inst os base start span_bytes bw
      ps o e d b of t hread hpacket h1 h2 h3 h6 h7) ?_
    intro r hr
    cases r with
    | done y =>
      dsimp only at hr ⊢
      obtain ⟨h_off, h_em, h_ps, h_out, h_32, h_eq⟩ := hr
      refine ⟨?_, ?_, ?_, h_32, h_off⟩
      · rw [h_ps]; exact h4
      · rw [h_out]; exact h5
      · have h5' : o.length = out.length := h5
        rw [← h5']; exact h_em
    | cont y =>
      dsimp only at hr ⊢
      obtain ⟨h1, h2, h3, h4', h5', h6', h7'⟩ := hr
      refine ⟨⟨h4', h6', by rw [h2]; exact h3, by rw [h1, h4], by rw [h2, h5], by rw [h2]; exact h6, h7⟩, ?_⟩
      have hdec : y.2.2.2.2.2.1.val > of.val := by omega
      omega
  · exact ⟨hoff, hoff32, hem, rfl, rfl, hcapmax, hso⟩

theorem sample_default_spec : pc.Sample.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄ := by
  unfold pc.Sample.Insts.CoreDefaultDefault.default
    core.U64.Insts.CoreDefaultDefault.default core.U8.Insts.CoreDefaultDefault.default
    core.Bool.Insts.CoreDefaultDefault.default
  simp only [bind_ok]
  exact (spec_ok _).mpr trivial

theorem repeat_tmp (s : pc.Sample) :
    CoreModels.core.array.repeat 4#usize pc.Sample.Insts.CoreCloneClone s
      ⦃ a => a = Array.repeat 4#usize s ⦄ := by
  apply StorageProof.triple
  apply CoreModels.core.array.repeat_spec
  intro y
  simp [pc.Sample.Insts.CoreCloneClone.clone, Std.Do.Triple, Std.Do.WP.wp,
    Std.Do.PredTrans.apply]

theorem drain_span_packets_spec {O : Type} (inst : pc_stream.PcStreamOs O)
    (os : O) (base : Usize) (start : U64) (span_bytes : U64) (bw : Bool)
    (partials : Slice pc.Partial) (out : Slice pc.Sample) (emitted : Usize)
    (dropped : U64) (budget : Usize)
    (hread : ∀ (os : O) (b : Usize) (a : U64), inst.read_packet os b a ⦃ _ => True ⦄)
    (hpacket : ∀ (pkt : Array U8 32#usize) (ps : Slice pc.Partial) (b : Bool)
      (t : Array pc.Sample 4#usize),
      pc.packet pkt ps b t ⦃ r => r.2.1.length = ps.length ∧ r.2.2.length = t.length ∧
        (∀ h n, r.1 = .Some (h, n) → n.val ≤ 4) ⦄)
    (hem : emitted.val ≤ out.length) (hcapmax : out.length + 4 ≤ Usize.max)
    (hso : start.val + span_bytes.val ≤ U64.max) :
    pc_stream.drain_span_packets inst os base start span_bytes bw partials out emitted
      dropped budget ⦃ r =>
      r.2.1.length = partials.length ∧ r.2.2.1.length = out.length ∧
      r.2.2.2.1.val ≤ out.length ∧ r.1.val % 32 = 0 ∧ r.1.val ≤ span_bytes.val ⦄ := by
  unfold pc_stream.drain_span_packets
  apply spec_bind (sample_default_spec) ?_
  intro s hs
  apply spec_bind (repeat_tmp s) ?_
  intro tmp _
  exact drain_span_packets_loop_spec inst os base start span_bytes bw partials out
    emitted dropped budget 0#u64 tmp hread hpacket (by simp) (by simp) hem hcapmax hso

end PcSamplingProof
