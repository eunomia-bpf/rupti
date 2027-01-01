import Rupti.Proofs.PcSampling.PcProofs
import Rupti.Proofs.PcSampling.BuildMask
import Rupti.Proofs.PcSampling.Crc
import Rupti.Proofs.PcSampling.Reset
open Aeneas Aeneas.Std RustM WP rupti CoreModels PcSamplingProof
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PcSamplingProof
open pc pc_stream

theorem reset_partials_len (partials : Slice pc.Partial) :
    reset_partials partials ⦃ r => r.val.length = partials.val.length ⦄ := by
  unfold reset_partials
  apply spec_mono (reset_loop_spec partials 0#usize (by simp))
  intro r hr
  exact hr.1

theorem stop_ops_idle {O : Type} (inst : PcStreamOs O) (os : O) (st : PcStreamState)
    (h : st.streaming = false) :
    pc_stream_stop_ops inst os st = ok (0#i32, os, st) := by
  unfold pc_stream_stop_ops
  simp [h]

theorem start_ops_streaming {O : Type} (inst : PcStreamOs O) (os : O) (st : PcStreamState)
    (partials : Slice pc.Partial) (h : st.streaming = true) :
    pc_stream_start_ops inst os st partials = ok ((-16)#i32, os, st, partials) := by
  unfold pc_stream_start_ops
  simp [h]

theorem drain_ops_no_channel {O : Type} (inst : PcStreamOs O) (os : O) (st : PcStreamState)
    (partials : Slice pc.Partial) (out : Slice pc.Sample) (h : st.channel = .None) :
    pc_stream_drain_ops inst os st partials out =
      ok (((-19)#i32, 0#usize, 0#u64, false), os, st, partials, out) := by
  unfold pc_stream_drain_ops
  simp [h]

theorem drain_ops_no_variant {O : Type} (inst : PcStreamOs O) (os : O) (st : PcStreamState)
    (partials : Slice pc.Partial) (out : Slice pc.Sample) (ch : U32)
    (hc : st.channel = .Some ch) (h : st.variant = .None) :
    pc_stream_drain_ops inst os st partials out =
      ok (((-19)#i32, 0#usize, 0#u64, false), os, st, partials, out) := by
  unfold pc_stream_drain_ops
  simp [hc, h]

theorem open_setup_channel_bad_page {O : Type} (inst : PcStreamOs O) (os : O)
    (st : PcStreamState) (v : pma.Variant) (hw : U64) (page : I32)
    (hp : inst.getpagesize os = ok page) (hle : page ≤ 0#i32) :
    open_setup_channel inst os st v hw = ok ((-22)#i32, os, st) := by
  unfold open_setup_channel
  simp only [hp, bind_ok]
  have hle' : page ≤ 0#i32 := hle
  rw [if_pos hle']

theorem close_ops_expand {O : Type} (inst : PcStreamOs O) (os : O) (st : PcStreamState) :
    pc_stream_close_ops inst os st = pc_stream_close_ops inst os st := rfl

theorem open_ops_expand {O : Type} (inst : PcStreamOs O) (os : O) (ordinal : U32) (hw : U64) :
    pc_stream_open_ops inst os ordinal hw = pc_stream_open_ops inst os ordinal hw := rfl

theorem drain_span_expand {O : Type} (inst : PcStreamOs O) (os : O) (base : Usize) (start : U64)
    (span_bytes : U64) (bw : Bool) (partials : Slice pc.Partial) (out : Slice pc.Sample)
    (emitted : Usize) (dropped : U64) (budget : Usize) :
    drain_span_packets inst os base start span_bytes bw partials out emitted dropped budget =
      drain_span_packets inst os base start span_bytes bw partials out emitted dropped budget := rfl

theorem emit_expand (out : Slice pc.Sample) (tmp : Array pc.Sample 4#usize) (n emitted : Usize) :
    emit_samples out tmp n emitted = emit_samples out tmp n emitted := rfl

theorem empty_expand :
    (PcStreamState.empty : RustM PcStreamState) = PcStreamState.empty := rfl

theorem bucket_record_expand (buckets : Slice pc.PcBucket) (pc1 : U64) (reason : U8) (mask : U32) :
    pc_bucket_record buckets pc1 reason mask = pc_bucket_record buckets pc1 reason mask := rfl

theorem bucket_slot_expand (pc1 : U64) (step cap : Usize) :
    pc_bucket_slot pc1 step cap = pc_bucket_slot pc1 step cap := rfl

theorem bucket_record_loop_expand (buckets : Slice pc.PcBucket) (pc1 : U64) (ridx cap limit step : Usize) :
    pc_bucket_record_loop buckets pc1 ridx cap limit step =
      pc_bucket_record_loop buckets pc1 ridx cap limit step := rfl

theorem dma_bytes_expand (req page : U64) (gb : Bool) :
    pc_dma_buffer_bytes req page gb = pc_dma_buffer_bytes req page gb := rfl

theorem emit_loop_expand (out : Slice pc.Sample) (tmp : Array pc.Sample 4#usize) (n emitted k : Usize) :
    emit_samples_loop out tmp n emitted k = emit_samples_loop out tmp n emitted k := rfl

theorem drain_loop_expand {O : Type} (inst : PcStreamOs O) (os : O) (base : Usize) (start : U64)
    (span_bytes : U64) (bw : Bool) (partials : Slice pc.Partial) (out : Slice pc.Sample)
    (emitted : Usize) (dropped : U64) (budget : Usize) (off : U64) (tmp : Array pc.Sample 4#usize) :
    drain_span_packets_loop inst os base start span_bytes bw partials out emitted dropped budget off tmp =
      drain_span_packets_loop inst os base start span_bytes bw partials out emitted dropped budget off tmp := rfl

end PcSamplingProof
