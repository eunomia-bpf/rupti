import RuptiCore.Proofs.Storage
import RuptiCore.Proofs.Protocol
import RuptiCore.Proofs.Rm
import RuptiCore.Proofs.Clock
import RuptiCore.Proofs.Ring
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 4000000
namespace BoundaryProof

theorem zero : clock.Clock.new ⦃ c => c.dg.val = 0 ∧ c.last.val = 0 ⦄ := by
  simp [clock.Clock.new]

theorem words (r : ring.Record) :
    (do let w ← ring.Record.pack r; ring.Record.unpack w) ⦃ v => v = r ⦄ := by
  unfold ring.Record.pack ring.Record.unpack
  step*; simp_all [Array.make]

theorem writable (seq pos n : U64) :
    ring.writable seq pos n ⦃ b => b = true ↔ seq = pos ∨ (pos < n ∧ seq = core.num.U64.MAX) ⦄ := by
  unfold ring.writable
  split_ifs <;> simp_all

theorem exhaustion (p n : U64) (cap : 2 ≤ n.val) :
    (do let (h,d) ← ring.offer p p n
        let (t,s) ← ring.take h p n
        ok (h,d,t,s)) ⦃ r => (r.2.1 = true ↔ 2^64 ≤ p.val + n.val) ∧
        r.2.2.1 = r.1 ∧ (¬r.2.1 → r.2.2.2.val = p.val + n.val) ⦄ := by
  have ho : ring.offer p p n ⦃ r => (r.2 = true ↔ 2^64 ≤ p.val + n.val) ∧ r.1.val + r.2.toNat = p.val + 1 ⦄ := by
    unfold ring.offer
    step* <;> simp_all [global_simps,U64.rMax] <;> scalar_tac
  apply spec_bind ho
  rintro ⟨h,d⟩ hd
  have ht : ring.take h p n ⦃ v => v.1 = h ∧ (¬d → v.2.val = p.val+n.val) ⦄ := by
    unfold ring.take
    cases d <;> step* <;> simp_all [global_simps,U64.rMax] <;> scalar_tac
  apply spec_bind ht
  rintro ⟨t,s⟩ hv
  simp [hd.1]; simpa using hv

theorem request : rm_proto.Correlation.request ⦃ c => c.clock.val = 3 ∧ c.count.val = 2 ⦄ := by
  unfold rm_proto.Correlation.request rm_proto.Correlation.Insts.CoreDefaultDefault.default core.U8.Insts.CoreDefaultDefault.default
  simp
  apply spec_bind (StorageProof.defaults 6#usize core.U8.Insts.CoreDefaultDefault 0#u8 rfl)
  intro a _
  apply spec_bind (StorageProof.defaults 16#usize rm_proto.Sample.Insts.CoreDefaultDefault ⟨0#u64,0#u64⟩ (by simp [rm_proto.Sample.Insts.CoreDefaultDefault.default,core.U64.Insts.CoreDefaultDefault.default]))
  intros; simp

theorem command (c o k : U32) (p : U64) (n : U32) :
    rm_proto.command c o k p n ⦃ f => f.client = c ∧ f.object = o ∧ f.cmd = k ∧
      f.size = n ∧ f.flags.val = 0 ∧ f.params = (if n = 0#u32 then 0#u64 else p) ⦄ := by
  unfold rm_proto.command
  split <;> simp_all

theorem errno (rc : I64) (nv : U32) :
    rm_proto.status rc nv ⦃ r => r = if rc < 0#i64 then IScalar.cast .I32 rc else UScalar.hcast .I32 nv ⦄ := by
  unfold rm_proto.status
  split <;> simp_all

theorem failure (nv : U32) (v : fecs.Record) :
    (do let rc ← rm_proto.status (-9)#i64 nv
        let ready ← fecs.publish rc v
        ok (rc,ready)) ⦃ r => r = ((-9)#i32,false) ⦄ := by
  have e : rm_proto.status (-9)#i64 nv = ok (-9)#i32 := by rfl
  simp [e, fecs.publish]

theorem permission (rc : I32) (ctx : Bool) (dev loc : U8) :
    rm_proto.permission rc ctx dev loc ⦃ r => r =
      if rc = 86#i32 then 0#i32 else if rc = 0#i32 ∧ (if ctx then loc else dev) = 0#u8
        then (-13)#i32 else rc ⦄ := by
  unfold rm_proto.permission
  cases ctx <;> split_ifs <;> simp_all

theorem bracket (a b g : U64) :
    rm_proto.bracket a b g ⦃ r => (r = .None ↔ b.val < a.val) ∧ ∀ s w, r = .Some (s,w) →
      s.gpu = g ∧ a.val + w.val = b.val ∧ s.cpu.val = a.val + w.val/2 ⦄ := by
  unfold rm_proto.bracket
  step*; simp_all [global_simps]

theorem anchor (a b : U64) :
    timeline.anchor a b ⦃ t => t.val = a.val + (b.val-a.val)/2 ⦄ := by
  unfold timeline.anchor
  step*; scalar_tac

theorem interval (e o d : U64) :
    timeline.interval e o d ⦃ r => e.val ≤ r.1.val ∧ r.1.val ≤ r.2.val ⦄ := by
  unfold timeline.interval CoreModels.core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
  step*
  have sat (x y : U64) : x.val ≤ (UScalar.saturating_add x y).val := by
    simp only [UScalar.saturating_add, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
    change x.val ≤ (BitVec.ofNat 64 (min 18446744073709551615 (x.val+y.val))).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    scalar_tac
  exact ⟨sat _ _,sat _ _⟩

theorem response (p t id : U64) (k : U32) :
    report.publish p t k id ⦃ r => ∀ v, r = .Some v →
      v.kind.val = 11 ∧ v.b = id ∧ v.time = t ∧ p.val % 2^32 = k.val ⦄ := by
  unfold report.publish ring.Record.Insts.CoreDefaultDefault.default core.U64.Insts.CoreDefaultDefault.default
  step*; cases o <;> simp_all [global_simps]

theorem frame (r : rm_proto.Read) (c o : U32) (p : U64) (n : Usize) :
    r.frame c o p n ⦃ f =>
      let len := match r with | .Time => 8 | .Correlation => 264
      (f ≠ .None ↔ n.val = len ∧ p.val ≠ 0 ∧ p.val % 8 = 0 ∧ p.val + len ≤ 2^64) ∧
      ∀ v, f = .Some v → v.cmd.val = (match r with | .Time => 0x20800403 | .Correlation => 0x20800406) ⦄ := by
  unfold rm_proto.Read.frame
  cases r <;> step* <;> simp_all [global_simps,U64.rMax]

theorem span (g a n : U64) (o : Bool) :
    pma.span g a n o ⦃ r => r ≠ .None ↔ ¬o ∧ g.val < n.val ∧ a.val ≤ n.val ⦄ := by
  unfold pma.span
  cases o <;> step*

theorem buffer (s h r n : U32) :
    rm_proto.Buffer.request s h r n ⦃ b => ∀ x, b = .Some x →
      x.sub = s ∧ x.hdr = h ∧ x.records = r ∧ x.count = n ∧ x.size.val = 32 ∧
      2 ≤ n.val ∧ n.val * 32 < 2^32 ⦄ := by
  unfold rm_proto.Buffer.request
  step*; simp_all [global_simps,U32.rMax]; scalar_tac

theorem binding (b : U32) :
    rm_proto.Binding.request b ⦃ r => r.buffer = b ∧ r.size.val = 24 ∧ r.filter.val = 0 ⦄ := by
  simp [rm_proto.Binding.request]

theorem batchWrite (b : rm_proto.Batch) (off v m : U32) (k : U8) :
    b.write off v m k ⦃ r => (¬r.1 → r.2 = b) ∧
      (r.1 → r.2.count.val = b.count.val + 1 ∧ r.2.count.val ≤ 124) ⦄ := by
  unfold rm_proto.Batch.write pma.RegOp.Insts.CoreDefaultDefault.default
    core.U8.Insts.CoreDefaultDefault.default core.U32.Insts.CoreDefaultDefault.default
  step*

theorem replayRecord (s : graph.Slot) (t d u id e : U64) :
    s.record t d u id e ⦃ r => r.kind.val = 9 ∧ r.time = t ∧ r.object = s.node ∧ r.stream = u ∧
      r.a = d ∧ r.b = id ∧ r.c = s.function ∧ r.d = e ⦄ := by
  simp [graph.Slot.record]

theorem mapping (c d m : U32) (n v : U64) (fd : I32) :
    (do let p ← rm_proto.Map.request c d m n fd
        let q ← rm_proto.Unmap.request p.client p.device p.memory v
        ok (p,q)) ⦃ r => r.1.len = n ∧ r.1.fd = fd ∧ r.1.flags.val = 1 ∧
          r.2.client = c ∧ r.2.device = d ∧ r.2.memory = m ∧ r.2.linear = v ∧ r.2.flags.val = 0 ⦄ := by
  simp [rm_proto.Map.request,rm_proto.Unmap.request]

theorem stream (s : rm_proto.Stream) (pc : I32) :
    s.valid pc ⦃ v => v → s.ctx.val ≤ 1 ∧ (pc.val = 0 ∨ pc.val = 1) ∧
      0 < s.size.val ∧ s.size.val ≤ 0xffe00000 ⦄ := by
  unfold rm_proto.Stream.valid
  step*
end BoundaryProof
