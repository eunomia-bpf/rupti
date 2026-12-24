import Rupti.Extraction
import Rupti.Proofs.Rm
import Rupti.Proofs.Storage

open CoreModels Aeneas Aeneas.Std RustM WP rupti
open Std.Do
set_option maxHeartbeats 2000000
namespace RmGraphFfiProof

private theorem repeat_ok {T : Type} (n : Usize) (inst : CoreModels.core.clone.Clone T) (x : T)
    (h : ∀ y, inst.clone y = ok y) :
    CoreModels.core.array.repeat n inst x ⦃ a => a = Array.repeat n x ⦄ := by
  apply StorageProof.triple
  apply CoreModels.core.array.repeat_spec
  intro y
  rw [h y]
  simp [Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.apply]

-- 1. rm_proto constructors & FULL FFI control/correlation/sample paths.
theorem batch_empty_zero_count (mode : U32) :
    rm_proto.Batch.empty mode ⦃ b => b.count = 0#u32 ∧ b.mode = mode ⦄ := by
  unfold rm_proto.Batch.empty
  apply spec_bind (show pma.RegOp.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄ by
    unfold pma.RegOp.Insts.CoreDefaultDefault.default
    simp [CoreModels.core.U32.Insts.CoreDefaultDefault.default,
      CoreModels.core.U8.Insts.CoreDefaultDefault.default])
  intro ro _
  apply spec_bind (repeat_ok 124#usize pma.RegOp.Insts.CoreCloneClone ro (fun y => by simp [pma.RegOp.Insts.CoreCloneClone.clone]))
  intro _ _
  simp

theorem stream_empty_zero :
    rm_proto.Stream.empty ⦃ s => s.channel = 0#u32 ∧ s.size = 0#u64 ⦄ := by
  unfold rm_proto.Stream.empty; step*

theorem cursor_empty_zero :
    rm_proto.Cursor.empty ⦃ c => c.put = 0#u64 ∧ c.overflow = 0#u8 ⦄ := by
  unfold rm_proto.Cursor.empty; step*

theorem credit_pool_empty_zero :
    rm_proto.CreditPool.empty ⦃ p => p.total = 0#u16 ∧ p.id = 0#u8 ∧ p.kind = 0#u8 ⦄ := by
  unfold rm_proto.CreditPool.empty; step*

theorem credit_pools_empty_zero :
    rm_proto.CreditPools.empty ⦃ p => p.count = 0#u32 ⦄ := by
  unfold rm_proto.CreditPools.empty rm_proto.CreditPool.empty
  simp only [bind_ok]
  apply spec_bind (repeat_ok 30#usize rm_proto.CreditPool.Insts.CoreCloneClone _
    (fun y => by simp [rm_proto.CreditPool.Insts.CoreCloneClone.clone]))
  intro _ _; simp

theorem credit_mapping_empty_zero :
    rm_proto.CreditMapping.empty ⦃ m => m.count = 0#u16 ⦄ := by
  unfold rm_proto.CreditMapping.empty
  apply spec_bind (StorageProof.bytes 3#usize 0#u8)
  intro inner _
  apply spec_bind (StorageProof.triple (CoreModels.core.array.repeat_spec 63#usize
    (CoreModels.core.Array.Insts.CoreCloneClone 3#usize CoreModels.core.U8.Insts.CoreCloneClone)
    (fun y => by
      change ⦃ ⌜True⌝ ⦄
        (CoreModels.core.Array.Insts.CoreCloneClone.clone CoreModels.core.U8.Insts.CoreCloneClone y)
        ⦃ ⇓ r => ⌜r = y⌝ ⦄
      exact CoreModels.core.Array.Insts.CoreCloneClone.clone_spec
        CoreModels.core.U8.Insts.CoreCloneClone (fun z => by
          simp [CoreModels.core.U8.Insts.CoreCloneClone.clone,
            Std.Do.Triple, Std.Do.WP.wp, Std.Do.PredTrans.apply]) y)
    inner))
  intro _ _; simp

structure ControlLog where
  ioRc : I64
  respStatus : U32
  calls : Nat

def controlLogInst : rm_proto.RmControlOs ControlLog where
  ioctl_control s _ c := ok (s.ioRc, { s with calls := s.calls + 1 }, { c with status := s.respStatus })

theorem rm_control_ops_rejects_std_fd {O : Type} (inst : rm_proto.RmControlOs O) (os : O)
    (fd : I32) (client obj : U32) (read : rm_proto.Read) (ptr : U64) (sz : Usize)
    (hfd : fd < 3#i32) :
    rm_proto.rm_control_ops inst os fd client obj read ptr sz ⦃ res => res.1 = (-9)#i32 ∧ res.2 = os ⦄ := by
  unfold rm_proto.rm_control_ops; simp [hfd]

theorem rm_control_ops_rejects_null_payload {O : Type} (inst : rm_proto.RmControlOs O) (os : O)
    (fd : I32) (client obj : U32) (read : rm_proto.Read) (sz : Usize)
    (hfd : ¬ fd < 3#i32) :
    rm_proto.rm_control_ops inst os fd client obj read 0#u64 sz ⦃ res => res.1 = (-22)#i32 ∧ res.2 = os ⦄ := by
  unfold rm_proto.rm_control_ops
  simp only [hfd, ite_false]
  apply spec_bind (RmProof.framing read client obj 0#u64 sz)
  intro out hout
  cases out with
  | none => simp
  | some f => have hf := (hout f rfl).2.2.2.2.2.2.1; simp at hf

-- Full ioctl + status dispatch path for rm_control_ops!
theorem rm_control_ops_dispatches_ioctl_and_status (s : ControlLog) (fd : I32)
    (client obj : U32) (read : rm_proto.Read) (ptr : U64) (sz : Usize) (c : rm_proto.Control)
    (hfd : ¬ fd < 3#i32) (hframe : read.frame client obj ptr sz = ok (.Some c)) :
    rm_proto.rm_control_ops controlLogInst s fd client obj read ptr sz ⦃ res =>
      res.2.calls = s.calls + 1 ∧
      (s.ioRc < 0#i64 → res.1 = IScalar.cast .I32 s.ioRc) ∧
      (¬ s.ioRc < 0#i64 → res.1 = UScalar.hcast .I32 s.respStatus) ∧
      (s.ioRc = 0#i64 → s.respStatus = 0#u32 → res.1 = 0#i32) ⦄ := by
  unfold rm_proto.rm_control_ops
  simp only [hfd, ite_false, hframe, bind_ok, controlLogInst]
  have hst : rm_proto.status s.ioRc s.respStatus ⦃ rc =>
      (s.ioRc < 0#i64 → rc = IScalar.cast .I32 s.ioRc) ∧
      (¬ s.ioRc < 0#i64 → rc = UScalar.hcast .I32 s.respStatus) ∧
      (s.ioRc = 0#i64 → s.respStatus = 0#u32 → rc = 0#i32) ⦄ := by
    unfold rm_proto.status
    by_cases hneg : s.ioRc < 0#i64
    · simp only [hneg, ite_true]
      apply (spec_ok _).mpr
      exact ⟨fun _ => rfl, fun h => absurd trivial h, fun h0 _ => absurd h0 (by scalar_tac)⟩
    · simp only [hneg, ite_false]
      apply (spec_ok _).mpr
      refine ⟨fun h => False.elim h, fun _ => rfl, fun _ hs0 => ?_⟩
      rw [hs0]; decide
  apply spec_bind hst
  intro rc ⟨hneg, hnn, h0⟩
  apply (spec_ok _).mpr
  exact ⟨rfl, hneg, hnn, h0⟩

theorem rm_correlation_ops_rejects_null_out {O : Type} (inst : rm_proto.RmCorrOs O) (os : O)
    (fd : I32) (client obj : U32) :
    rm_proto.rm_correlation_ops inst os false fd client obj ⦃ res =>
      res.1.1 = (-22)#i32 ∧ res.1.2 = .None ∧ res.2 = os ⦄ := by
  unfold rm_proto.rm_correlation_ops; simp

structure CorrLog where
  rc : I32
  resp : rm_proto.Correlation
  calls : Nat

def corrLogInst : rm_proto.RmCorrOs CorrLog where
  ioctl_corr s _ _ _ _ := ok (s.rc, { s with calls := s.calls + 1 }, s.resp)

private theorem corr_default_ok : rm_proto.Correlation.Insts.CoreDefaultDefault.default ⦃ _ => True ⦄ := by
  unfold rm_proto.Correlation.Insts.CoreDefaultDefault.default
  simp only [CoreModels.core.U8.Insts.CoreDefaultDefault.default, bind_ok]
  apply spec_bind (StorageProof.defaults 6#usize CoreModels.core.U8.Insts.CoreDefaultDefault 0#u8 rfl)
  intro _ _
  apply spec_bind (StorageProof.defaults 16#usize rm_proto.Sample.Insts.CoreDefaultDefault
    { cpu := 0#u64, gpu := 0#u64 } (by
      change rm_proto.Sample.Insts.CoreDefaultDefault.default = ok { cpu := 0#u64, gpu := 0#u64 }
      unfold rm_proto.Sample.Insts.CoreDefaultDefault.default
      simp [CoreModels.core.U64.Insts.CoreDefaultDefault.default]))
  intro _ _; simp

private theorem corr_request_ok : rm_proto.Correlation.request ⦃ _ => True ⦄ := by
  unfold rm_proto.Correlation.request
  apply spec_bind corr_default_ok
  intro _ _; simp

theorem rm_correlation_ops_validates_response (s : CorrLog) (fd : I32) (client obj : U32) :
    rm_proto.rm_correlation_ops corrLogInst s true fd client obj ⦃ res =>
      res.2.calls = s.calls + 1 ∧
      (∀ p, res.1.2 = .Some p → res.1.1 = 0#i32 ∧ p = s.resp) ⦄ := by
  unfold rm_proto.rm_correlation_ops
  simp only [ite_true]
  apply spec_bind corr_request_ok
  intro _ _
  simp only [corrLogInst, bind_ok]
  by_cases hrc : s.rc = 0#i32
  · simp only [hrc]
    apply spec_bind (show rm_proto.Correlation.valid s.resp ⦃ _ => True ⦄ by
      unfold rm_proto.Correlation.valid; step*)
    intro b _
    cases b <;> simp
  · simp [hrc]

-- Full now -> ioctl_time -> now -> bracket + -34 clock-regression proof for rm_sample_ops!
structure SampleLog where
  tBefore : U64
  tAfter : U64
  ioRc : I32
  gpuVal : U64
  nowCalls : Nat
  ioctlCalls : Nat

def sampleLogInst : rm_proto.RmSampleOs SampleLog where
  now s := ok (if s.nowCalls = 0 then s.tBefore else s.tAfter, { s with nowCalls := s.nowCalls + 1 })
  ioctl_time s _ _ _ := ok ((s.ioRc, s.gpuVal), { s with ioctlCalls := s.ioctlCalls + 1 })

theorem rm_sample_ops_rejects_invalid_args {O : Type} (inst : rm_proto.RmSampleOs O) (os : O)
    (out_v width_v has_now : Bool) (fd : I32) (client obj : U32)
    (hbad : out_v = false ∨ width_v = false ∨ has_now = false ∨ fd < 3#i32) :
    rm_proto.rm_sample_ops inst os out_v width_v has_now fd client obj ⦃ res =>
      res.1.1 ≠ 0#i32 ∧ res.1.2 = .None ∧ res.2 = os ⦄ := by
  unfold rm_proto.rm_sample_ops
  rcases hbad with rfl | rfl | rfl | hfd
  · simp
  · cases out_v <;> simp
  · cases out_v <;> cases width_v <;> simp
  · cases out_v <;> cases width_v <;> cases has_now <;> simp [hfd]

theorem rm_sample_ops_full_bracket_and_regression (s : SampleLog) (fd : I32) (client obj : U32)
    (hfd : ¬ fd < 3#i32) (hinit : s.nowCalls = 0) :
    rm_proto.rm_sample_ops sampleLogInst s true true true fd client obj ⦃ res =>
      res.2.nowCalls = 2 ∧ res.2.ioctlCalls = s.ioctlCalls + 1 ∧
      (s.ioRc ≠ 0#i32 → res.1 = (s.ioRc, .None)) ∧
      (s.ioRc = 0#i32 → s.tAfter < s.tBefore → res.1 = ((-34)#i32, .None)) ∧
      (s.ioRc = 0#i32 → ¬ s.tAfter < s.tBefore →
        ∃ smp w, res.1 = (0#i32, .Some (smp, w)) ∧ smp.gpu = s.gpuVal ∧ w.val = s.tAfter.val - s.tBefore.val) ⦄ := by
  unfold rm_proto.rm_sample_ops
  simp only [ite_true, hfd, ite_false, sampleLogInst, hinit, bind_ok]
  change (if (s.ioRc != 0#i32) = true then _ else _) ⦃ _ ⦄
  by_cases hrc : s.ioRc = 0#i32
  · split
    · rename_i hif; exfalso; rw [hrc] at hif; exact absurd hif (by decide)
    · by_cases hreg : s.tAfter < s.tBefore
      · unfold rm_proto.bracket
        simp [hreg, hrc]
      · have hbr : rm_proto.bracket s.tBefore s.tAfter s.gpuVal ⦃ o =>
            ∃ smp w, o = .Some (smp, w) ∧ smp.gpu = s.gpuVal ∧ w.val = s.tAfter.val - s.tBefore.val ⦄ := by
          unfold rm_proto.bracket
          simp only [hreg, ite_false]
          step as ⟨w, hw⟩
          step as ⟨half, _⟩
          step as ⟨mid, _⟩
          exact ⟨{ cpu := mid, gpu := s.gpuVal }, w, rfl, rfl, by omega⟩
        apply spec_bind hbr
        rintro o ⟨smp, w, rfl, hgpu, hw⟩
        apply (spec_ok _).mpr
        exact ⟨rfl, rfl, fun h => absurd hrc h, fun _ hr => absurd hr hreg,
          fun _ _ => ⟨smp, w, rfl, hgpu, hw⟩⟩
  · split
    · apply (spec_ok _).mpr
      exact ⟨rfl, rfl, fun _ => rfl, fun h0 => absurd h0 hrc, fun h0 => absurd h0 hrc⟩
    · rename_i hif; exfalso; exact hif (bne_iff_ne.mpr hrc)

-- 2. graph.trailing_zeros_u32
theorem graph_trailing_zeros_zero :
    graph.trailing_zeros_u32 0#u32 ⦃ r => r = 32#u32 ⦄ := by
  unfold graph.trailing_zeros_u32; simp

-- 3. GraphCore FFI lifecycle theorems: REAL restore_ops induction, release_ops full teardown, destroy_ops!
structure GraphLog where
  curPid : U64
  nowTs : U64
  nodeCount : core.option.Option Usize
  edgeCount : core.option.Option Usize
  nodeKindRes : core.option.Option I32
  nodeParamsRes : core.option.Option U64
  evCreate : core.option.Option U64
  evDestroyRc : I32
  evRecordRc : I32
  evQueryRc : I32
  evElapsed : core.option.Option U64
  addEventRes : core.option.Option U64
  addDepRc : I32
  removeNodeRc : I32
  instRc : I32
  instExec : U64
  launchRc : I32
  destroyRc : I32
  destroys : Nat
  evDestroys : Nat
  removes : Nat
  removedVals : List U64
  launches : Nat
  instantiates : Nat

def graphLogInst : graph.GraphOs GraphLog where
  pid s := ok s.curPid
  now s := ok (s.nowTs, s)
  query_node_count s _ := ok (s.nodeCount, s)
  query_edge_count s _ := ok (s.edgeCount, s)
  fill_nodes s _ buf _ := ok (s.nodeCount, s, buf)
  fill_edges s _ f t _ := ok (s.edgeCount, s, f, t)
  node_kind s _ := ok (s.nodeKindRes, s)
  node_params s _ := ok (s.nodeParamsRes, s)
  event_create s := ok (s.evCreate, s)
  event_destroy s _ := ok (s.evDestroyRc, { s with evDestroys := s.evDestroys + 1 })
  event_record s _ _ := ok (s.evRecordRc, s)
  event_query s _ := ok (s.evQueryRc, s)
  event_elapsed_ns s _ _ := ok (s.evElapsed, s)
  add_event_node s _ _ _ _ := ok (s.addEventRes, s)
  add_dep s _ _ _ := ok (s.addDepRc, s)
  remove_node s v := ok (s.removeNodeRc, { s with removes := s.removes + 1, removedVals := v :: s.removedVals })
  observe s _ := ok s
  call_instantiate s := ok ((s.instRc, s.instExec), { s with instantiates := s.instantiates + 1 })
  call_launch s := ok (s.launchRc, { s with launches := s.launches + 1 })
  call_destroy s := ok (s.destroyRc, { s with destroys := s.destroys + 1 })

-- 3a. Inductive proof for GraphCore.restore_ops:
-- NEVER calls remove_node on any original kernel node (index % 3 == 1), only on spliced event nodes (index % 3 != 1)!
private theorem restore_ops_loop_preserves_original_nodes :
    ∀ (k : Nat) (self : graph.GraphCore) (s : GraphLog) (ok1 : Bool) (i : Usize),
      i.val = k → (h96 : k ≤ 96) →
      graph.GraphCore.restore_ops_loop graphLogInst self s ok1 i ⦃ res =>
        res.2.1.state = self.state ∧
        res.2.1.completion = self.completion ∧
        res.2.1.reference = self.reference ∧
        res.2.2.curPid = s.curPid ∧
        res.2.2.evDestroyRc = s.evDestroyRc ∧
        res.2.2.evDestroys = s.evDestroys ∧
        res.2.2.destroys = s.destroys ∧
        res.2.2.instRc = s.instRc ∧
        res.2.2.instantiates = s.instantiates ∧
        (ok1 = true → s.removeNodeRc = 0#i32 → res.1 = true) ∧
        (ok1 = false → res.1 = false) ∧
        (∀ v, v ∈ res.2.2.removedVals →
          v ∈ s.removedVals ∨
          ∃ (idx : Nat) (hidx : idx < k), idx % 3 ≠ 1 ∧ v ≠ 0#u64 ∧ v = self.plan.val[idx]'(by scalar_tac)) ⦄ := by
  intro k
  induction k with
  | zero =>
    intro self s ok1 i hik h96
    unfold graph.GraphCore.restore_ops_loop
    rw [loop.eq_def]
    have h0 : ¬ (i > 0#usize) := by scalar_tac
    simp [graph.GraphCore.restore_ops_loop.body, h0]
    intro h _; exact h
  | succ k ih =>
    intro self s ok1 i hik h96
    unfold graph.GraphCore.restore_ops_loop
    rw [loop.eq_def]
    have hgt : i > 0#usize := by scalar_tac
    have hbody : graph.GraphCore.restore_ops_loop.body graphLogInst self s ok1 i ⦃ cf =>
        ∃ self1 s1 ok2 i1, cf = .cont (self1, s1, ok2, i1) ∧
          i1.val = k ∧
          self1.state = self.state ∧ self1.completion = self.completion ∧ self1.reference = self.reference ∧
          s1.curPid = s.curPid ∧ s1.evDestroyRc = s.evDestroyRc ∧ s1.evDestroys = s.evDestroys ∧
          s1.destroys = s.destroys ∧ s1.instRc = s.instRc ∧ s1.instantiates = s.instantiates ∧ s1.removeNodeRc = s.removeNodeRc ∧
          (ok1 = true → s.removeNodeRc = 0#i32 → ok2 = true) ∧
          (ok1 = false → ok2 = false) ∧
          (∀ j (hj : j < k), self1.plan.val[j]'(by scalar_tac) = self.plan.val[j]'(by scalar_tac)) ∧
          (∀ w, w ∈ s1.removedVals →
            w ∈ s.removedVals ∨ (k % 3 ≠ 1 ∧ w ≠ 0#u64 ∧ w = self.plan.val[k]'(by scalar_tac))) ⦄ := by
      simp only [graph.GraphCore.restore_ops_loop.body, hgt, ite_true]
      have hi1_spec : (i - 1#usize : RustM Usize) ⦃ i1 => i1.val = k ⦄ := by step; scalar_tac
      apply spec_bind hi1_spec; intro i1 hi1
      have hidx_spec : Array.index_usize self.plan i1 ⦃ v => v = self.plan.val[k]'(by scalar_tac) ⦄ := by
        step as ⟨v, _, hv⟩; rw [hv]; have hge : ∀ {a b : Nat} (ha : a < self.plan.val.length) (hb : b < self.plan.val.length), a = b → self.plan.val[a]'ha = self.plan.val[b]'hb := by intro a b ha hb he; subst he; rfl
        exact hge _ _ hi1
      apply spec_bind hidx_spec; intro v hv
      have hmod_spec : (i1 % 3#usize : RustM Usize) ⦃ m => m.val = k % 3 ⦄ := by step; scalar_tac
      apply spec_bind hmod_spec; intro m hm
      by_cases horig : m = 1#usize
      · simp only [horig, bne_self_eq_false, Bool.false_eq_true, ite_false]
        have hupd : Array.update self.plan i1 0#u64 ⦃ a => ∀ j (hj : j < k), a.val[j]'(by scalar_tac) = self.plan.val[j]'(by scalar_tac) ⦄ := by
          step as ⟨a, ha⟩
          rename_i j hj
          have hne : i1.val ≠ j := by omega
          rw [ha]
          simp [List.getElem_set_ne hne]
        apply spec_bind hupd; intro a ha
        rw [spec_ok]
        exact ⟨{ self with plan := a }, s, ok1, i1, rfl, hi1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          fun h _ => h, id, ha, fun _ hw => Or.inl hw⟩
      · have hne1 : m.val ≠ 1 := fun h => horig (by scalar_tac)
        have hkmod : k % 3 ≠ 1 := by omega
        have hb1 : (m != 1#usize) = true := bne_iff_ne.mpr horig
        simp only [hb1, ite_true]
        by_cases hv0 : v = 0#u64
        · simp only [hv0, bne_self_eq_false, Bool.false_eq_true, ite_false]
          have hupd : Array.update self.plan i1 0#u64 ⦃ a => ∀ j (hj : j < k), a.val[j]'(by scalar_tac) = self.plan.val[j]'(by scalar_tac) ⦄ := by
            step as ⟨a, ha⟩
            rename_i j hj
            have hne : i1.val ≠ j := by omega
            rw [ha]
            simp [List.getElem_set_ne hne]
          apply spec_bind hupd; intro a ha
          rw [spec_ok]
          exact ⟨{ self with plan := a }, s, ok1, i1, rfl, hi1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            fun h _ => h, id, ha, fun _ hw => Or.inl hw⟩
        · have hvnz : (v != 0#u64) = true := bne_iff_ne.mpr hv0
          simp only [hvnz, ite_true]
          have hrm : graphLogInst.remove_node s v ⦃ p =>
              p = (s.removeNodeRc, { s with removes := s.removes + 1, removedVals := v :: s.removedVals }) ⦄ :=
            (spec_ok _).mpr rfl
          apply spec_bind hrm; rintro ⟨i3, os1⟩ hp; cases hp
          change (if (s.removeNodeRc != 0#i32) = true then _ else _) ⦃ _ ⦄
          by_cases hrrc : s.removeNodeRc = 0#i32
          · split
            · rename_i hif; exfalso; rw [hrrc] at hif; exact absurd hif (by decide)
            have hupd : Array.update self.plan i1 0#u64 ⦃ a => ∀ j (hj : j < k), a.val[j]'(by scalar_tac) = self.plan.val[j]'(by scalar_tac) ⦄ := by
              step as ⟨a, ha⟩
              rename_i j hj
              have hne : i1.val ≠ j := by omega
              rw [ha]
              simp [List.getElem_set_ne hne]
            apply spec_bind hupd; intro a ha
            rw [spec_ok]
            exact ⟨{ self with plan := a }, { s with removes := s.removes + 1, removedVals := v :: s.removedVals },
              ok1, i1, rfl, hi1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              fun h _ => h, id, ha, fun w hw => by
                rcases List.mem_cons.mp hw with rfl | ht
                · exact Or.inr ⟨hkmod, hv0, hv⟩
                · exact Or.inl ht⟩
          · split
            · apply (spec_ok _).mpr
              exact ⟨self, { s with removes := s.removes + 1, removedVals := v :: s.removedVals },
                false, i1, rfl, hi1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                fun _ h0 => absurd h0 hrrc, fun _ => rfl, fun _ _ => rfl, fun w hw => by
                  rcases List.mem_cons.mp hw with rfl | ht
                  · exact Or.inr ⟨hkmod, hv0, hv⟩
                  · exact Or.inl ht⟩
            · rename_i hif
              exfalso; exact hif (bne_iff_ne.mpr hrrc)
    apply spec_bind hbody
    rintro _ ⟨self1, s1, ok2, i1, rfl, hi1, hst1, hc1, href1, hp1, hed1, hevd1, hd1, hirc1, hinst1, hrc1, hokt1, hokf1, hpl1, hrem1⟩
    apply spec_mono (ih self1 s1 ok2 i1 hi1 (by omega))
    intro res ⟨hst, hc, href, hp, hed, hevd, hd, hirc, hinst, hokt, hokf, hrem⟩
    refine ⟨hst.trans hst1, hc.trans hc1, href.trans href1, hp.trans hp1, hed.trans hed1,
      hevd.trans hevd1, hd.trans hd1, hirc.trans hirc1, hinst.trans hinst1, fun h1 h0 => hokt (hokt1 h1 h0) (hrc1.trans h0),
      fun h0 => hokf (hokf1 h0), fun w hw => ?_⟩
    rcases hrem w hw with hs1 | ⟨idx, hidx, hmod', hnz, hveq⟩
    · rcases hrem1 w hs1 with hs0 | ⟨hkmod, hnz, hveq⟩
      · exact Or.inl hs0
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hkmod, hnz, hveq⟩
    · exact Or.inr ⟨idx, by omega, hmod', hnz, hveq.trans (hpl1 idx hidx)⟩

theorem graph_restore_ops_preserves_original_nodes (self : graph.GraphCore) (s : GraphLog) :
    self.restore_ops graphLogInst s ⦃ res =>
      (s.removeNodeRc = 0#i32 → res.1 = true) ∧
      ∀ v, v ∈ res.2.2.removedVals →
        v ∈ s.removedVals ∨
        ∃ (idx : Nat) (hidx : idx < 96), idx % 3 ≠ 1 ∧ v ≠ 0#u64 ∧ v = self.plan.val[idx]'(by scalar_tac) ⦄ := by
  unfold graph.GraphCore.restore_ops
  apply spec_mono (restore_ops_loop_preserves_original_nodes 96 self s true 96#usize rfl (by decide))
  intro res ⟨_, _, _, _, _, _, _, _, _, hokt, _, hrem⟩
  exact ⟨fun h0 => hokt rfl h0, hrem⟩

-- 3b. Inductive preservation lemmas for release_ops_loop0 & release_ops_loop1 -> FULL owned teardown proof!
private theorem release_ops_loop0_inner_preserves (i : Usize) (hi : i.val < 32) :
    ∀ k (self : graph.GraphCore) (j : Usize), j.val ≤ i.val → i.val - j.val = k →
      graph.GraphCore.release_ops_loop0_loop0 self i j ⦃ self' =>
        self'.state = self.state ∧ self'.completion = self.completion ∧ self'.reference = self.reference ⦄ := by
  intro k
  induction k with
  | zero =>
    intro self j hle hk
    unfold graph.GraphCore.release_ops_loop0_loop0
    rw [loop.eq_def]
    have hge : ¬ (j < i) := by scalar_tac
    simp [graph.GraphCore.release_ops_loop0_loop0.body, hge]
  | succ k ih =>
    intro self j hle hk
    unfold graph.GraphCore.release_ops_loop0_loop0
    rw [loop.eq_def]
    have hlt : j < i := by scalar_tac
    have hlt32 : j < 32#usize := by scalar_tac
    have hbody : graph.GraphCore.release_ops_loop0_loop0.body i self j ⦃ cf =>
        ∃ self1 j1, cf = .cont (self1, j1) ∧ j1.val = j.val + 1 ∧
          self1.state = self.state ∧ self1.completion = self.completion ∧ self1.reference = self.reference ⦄ := by
      simp only [graph.GraphCore.release_ops_loop0_loop0.body, hlt, hlt32, ite_true]
      step as ⟨_, _⟩
      step as ⟨_, _⟩
      apply spec_bind (show graph.owned_start _ _ ⦃ _ => True ⦄ by unfold graph.owned_start; step*)
      intro _ _
      apply spec_bind (show Array.index_mut_usize self.slots i ⦃ _ => True ⦄ by
        unfold Array.index_mut_usize; step*)
      rintro ⟨s2, back⟩ _
      step as ⟨j1, hj1⟩
      exact ⟨{ self with slots := back _ }, j1, rfl, by omega, rfl, rfl, rfl⟩
    apply spec_bind hbody
    rintro _ ⟨self1, j1, rfl, hj1, hs1, hc1, hr1⟩
    apply spec_mono (ih self1 j1 (by omega) (by omega))
    intro self' ⟨hs', hc', hr'⟩
    exact ⟨hs'.trans hs1, hc'.trans hc1, hr'.trans hr1⟩

private theorem release_ops_loop0_preserves :
    ∀ k (self : graph.GraphCore) (i : Usize), i.val = k → k ≤ 32 →
      graph.GraphCore.release_ops_loop0 self i ⦃ self' =>
        self'.state = self.state ∧ self'.completion = self.completion ∧ self'.reference = self.reference ⦄ := by
  intro k
  induction k with
  | zero =>
    intro self i hik h32
    unfold graph.GraphCore.release_ops_loop0
    rw [loop.eq_def]
    have h0 : ¬ (i > 0#usize) := by scalar_tac
    simp [graph.GraphCore.release_ops_loop0.body, h0]
  | succ k ih =>
    intro self i hik h32
    unfold graph.GraphCore.release_ops_loop0
    rw [loop.eq_def]
    have hgt : i > 0#usize := by scalar_tac
    have hbody : graph.GraphCore.release_ops_loop0.body self i ⦃ cf =>
        ∃ self1 i1, cf = .cont (self1, i1) ∧ i1.val = k ∧
          self1.state = self.state ∧ self1.completion = self.completion ∧ self1.reference = self.reference ⦄ := by
      simp only [graph.GraphCore.release_ops_loop0.body, hgt, ite_true]
      have hi1 : (i - 1#usize : RustM Usize) ⦃ r => r.val = k ⦄ := by step; scalar_tac
      apply spec_bind hi1; intro i1 hi1v
      have h0 : (0#usize).val = 0 := rfl
      apply spec_bind (release_ops_loop0_inner_preserves i1 (by omega) k self 0#usize (by omega) (by omega))
      intro self1 ⟨hs1, hc1, hr1⟩
      rw [spec_ok]
      exact ⟨self1, i1, rfl, hi1v, hs1, hc1, hr1⟩
    apply spec_bind hbody
    rintro _ ⟨self1, i1, rfl, hi1v, hs1, hc1, hr1⟩
    apply spec_mono (ih self1 i1 hi1v (by omega))
    intro self' ⟨hs', hc', hr'⟩
    exact ⟨hs'.trans hs1, hc'.trans hc1, hr'.trans hr1⟩

private theorem release_ops_loop1_preserves :
    ∀ n (self : graph.GraphCore) (s : GraphLog) (k : Usize),
      k.val ≤ 32 → 32 - k.val = n → s.evDestroyRc = 0#i32 →
      graph.GraphCore.release_ops_loop1 graphLogInst self s 0#i32 k ⦃ res =>
        res.1.state = self.state ∧ res.1.completion = self.completion ∧ res.1.reference = self.reference ∧
        res.2.1.evDestroyRc = 0#i32 ∧ res.2.1.destroys = s.destroys ∧
        res.2.1.instRc = s.instRc ∧ res.2.1.instantiates = s.instantiates ∧
        s.evDestroys ≤ res.2.1.evDestroys ∧ res.2.2 = 0#i32 ⦄ := by
  intro n
  induction n with
  | zero =>
    intro self s k hle hn hed
    unfold graph.GraphCore.release_ops_loop1
    rw [loop.eq_def]
    have hge : ¬ (k < 32#usize) := by scalar_tac
    simp [graph.GraphCore.release_ops_loop1.body, hge, hed]
  | succ n ih =>
    intro self s k hle hn hed
    unfold graph.GraphCore.release_ops_loop1
    rw [loop.eq_def]
    have hlt : k < 32#usize := by scalar_tac
    have hbody : graph.GraphCore.release_ops_loop1.body graphLogInst self s 0#i32 k ⦃ cf =>
        ∃ self1 os2 k1, cf = .cont (self1, os2, 0#i32, k1) ∧ k1.val = k.val + 1 ∧
          self1.state = self.state ∧ self1.completion = self.completion ∧ self1.reference = self.reference ∧
          os2.evDestroyRc = 0#i32 ∧ os2.destroys = s.destroys ∧ os2.instRc = s.instRc ∧ os2.instantiates = s.instantiates ∧ s.evDestroys ≤ os2.evDestroys ⦄ := by
      simp only [graph.GraphCore.release_ops_loop1.body, hlt, ite_true]
      apply spec_bind (show Array.index_mut_usize self.slots k ⦃ _ => True ⦄ by
        unfold Array.index_mut_usize; step*)
      rintro ⟨sl, back⟩ _
      apply spec_bind (show graph.take sl ⦃ _ => True ⦄ by unfold graph.take; step*)
      rintro ⟨⟨a, b⟩, sl1⟩ _
      have ha_step : (if a != 0#u64 then do
            let (i, os2) ← graphLogInst.event_destroy s a
            let (a2, i1) ← if i != 0#i32 then do
                let a3 := back sl1
                let (s2, back1) ← Array.index_mut_usize a3 k
                ok (back1 { s2 with start := a }, (-1)#i32)
              else ok (back sl1, 0#i32)
            ok (a2, os2, i1)
          else ok (back sl1, s, 0#i32)) ⦃ r =>
          r.2.1.evDestroyRc = 0#i32 ∧ r.2.1.destroys = s.destroys ∧
          r.2.1.instRc = s.instRc ∧ r.2.1.instantiates = s.instantiates ∧
          s.evDestroys ≤ r.2.1.evDestroys ∧ r.2.2 = 0#i32 ⦄ := by
        by_cases ha0 : a = 0#u64
        · simp [ha0, hed]
        · have hane : (a != 0#u64) = true := bne_iff_ne.mpr ha0
          simp [hane, graphLogInst, hed]
      apply spec_bind ha_step
      rintro ⟨a1, os1, rc1⟩ ⟨hed1, hd1, hirc1, hinst1, hev1, hrc1⟩
      dsimp only at hed1 hd1 hirc1 hinst1 hev1 hrc1
      subst hrc1
      have hb_step : (if b != 0#u64 then do
            let (i, os3) ← graphLogInst.event_destroy os1 b
            let (a3, i1) ← if i != 0#i32 then do
                let (s2, back1) ← Array.index_mut_usize a1 k
                ok (back1 { s2 with «end» := b }, (-1)#i32)
              else ok (a1, 0#i32)
            ok (a3, os3, i1)
          else ok (a1, os1, 0#i32)) ⦃ r =>
          r.2.1.evDestroyRc = 0#i32 ∧ r.2.1.destroys = s.destroys ∧
          r.2.1.instRc = s.instRc ∧ r.2.1.instantiates = s.instantiates ∧
          s.evDestroys ≤ r.2.1.evDestroys ∧ r.2.2 = 0#i32 ⦄ := by
        by_cases hb0 : b = 0#u64
        · simp [hb0, hed1, hd1, hirc1, hinst1, hev1]
        · have hbne : (b != 0#u64) = true := bne_iff_ne.mpr hb0
          simp [hbne, graphLogInst, hed1, hd1, hirc1, hinst1]; omega
      apply spec_bind hb_step
      rintro ⟨a2, os2, rc2⟩ ⟨hed2, hd2, hirc2, hinst2, hev2, hrc2⟩
      dsimp only at hed2 hd2 hirc2 hinst2 hev2 hrc2
      subst hrc2
      have hk1 : (k + 1#usize : RustM Usize) ⦃ r => r.val = k.val + 1 ⦄ := by step; scalar_tac
      apply spec_bind hk1; intro k1 hk1v
      rw [spec_ok]
      exact ⟨{ self with slots := a2 }, os2, k1, rfl, hk1v, rfl, rfl, rfl, hed2, hd2, hirc2, hinst2, hev2⟩
    apply spec_bind hbody
    rintro _ ⟨self1, os2, k1, rfl, hk1v, hst1, hc1, href1, hed2, hd2, hirc2, hinst2, hev2⟩
    apply spec_mono (ih self1 os2 k1 (by omega) (by omega) hed2)
    intro res ⟨hst, hc, href, hed', hd', hirc', hinst', hev', hrc'⟩
    exact ⟨hst.trans hst1, hc.trans hc1, href.trans href1, hed', hd'.trans hd2, hirc'.trans hirc2, hinst'.trans hinst2, le_trans hev2 hev', hrc'⟩

theorem graph_owns_ops_fork_guard {O : Type} (inst : graph.GraphOs O) (self : graph.GraphCore)
    (os : O) (pid x : U64) (hpid : inst.pid os = ok pid) (hneq : pid ≠ self.state.owner) :
    self.owns_ops inst os x ⦃ b => b = false ⦄ := by
  unfold graph.GraphCore.owns_ops
  rw [hpid, bind_ok]
  unfold graph.owned
  by_cases hp : pid = 0#u64 <;> simp [hp, hneq]

theorem graph_completion_event_direct (self : graph.GraphCore) (hc : self.completion ≠ 0#u64) :
    self.completion_event_ops ⦃ ev => ev = self.completion ⦄ := by
  unfold graph.GraphCore.completion_event_ops
  have hne : (self.completion != 0#u64) = true := bne_iff_ne.mpr hc
  simp [hne]

theorem graph_inspect_ops_rejects_none (self : graph.GraphCore) (s : GraphLog) (g : U64)
    (hnone : s.nodeCount = .None) :
    self.inspect_ops graphLogInst s g ⦃ res => res.1 = .None ∧ res.2.1 = self ∧ res.2.2 = s ⦄ := by
  unfold graph.GraphCore.inspect_ops
  simp [graphLogInst, hnone,
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

theorem graph_splice_node_ops_bounds_guard {O : Type} (inst : graph.GraphOs O)
    (self : graph.GraphCore) (os : O) (g : U64) (rank i a b z : Usize)
    (outgoing : Array Usize 32#usize) (ends : Array U64 32#usize)
    (hoob : 32 ≤ i.val ∨ 32 ≤ rank.val ∨ 96 ≤ a.val ∨ 96 ≤ z.val) :
    self.splice_node_ops inst os g (rank, i) (a, b, z) outgoing ends ⦃ res =>
      res.1 = .None ∧ res.2.1 = self ∧ res.2.2.1 = os ⦄ := by
  unfold graph.GraphCore.splice_node_ops
  dsimp only
  rcases hoob with h1 | h2 | h3 | h4
  · simp [h1]
  · by_cases hi : 32 ≤ i.val <;> simp [hi, h2]
  · simp [h3]
  · by_cases ha : 96 ≤ a.val <;> simp [ha, h4]

theorem graph_splice_edges_ops_rejects_overflow {O : Type} (inst : graph.GraphOs O)
    (self : graph.GraphCore) (os : O) (g : U64) (n m : Usize) (hm : m > 128#usize) :
    self.splice_edges_ops inst os g n m ⦃ res => res.1 = .None ∧ res.2.1 = self ∧ res.2.2 = os ⦄ := by
  unfold graph.GraphCore.splice_edges_ops
  simp [hm]

theorem graph_splice_ops_propagates_inspect_none (self : graph.GraphCore) (s : GraphLog)
    (g : U64) (budget : Usize) (hnone : s.nodeCount = .None) :
    self.splice_ops graphLogInst s g budget ⦃ res => res.1 = .None ∧ res.2.1 = self ∧ res.2.2 = s ⦄ := by
  unfold graph.GraphCore.splice_ops
  apply spec_bind (graph_inspect_ops_rejects_none self s g hnone)
  rintro ⟨o, self1, s1⟩ ⟨ho, hself, hs⟩
  subst ho; subst hself; subst hs
  simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

theorem graph_release_ops_fork_guard {O : Type} (inst : graph.GraphOs O) (self : graph.GraphCore)
    (os : O) (pid : U64) (hpid : inst.pid os = ok pid)
    (hneq : pid ≠ self.state.owner) :
    self.release_ops inst os ⦃ res => res.1 = (-1)#i32 ∧ res.2.1 = self ∧ res.2.2 = os ⦄ := by
  unfold graph.GraphCore.release_ops
  rw [hpid, bind_ok]
  unfold graph.Replay.reclaim
  by_cases hp : pid = 0#u64 <;> simp [hp, Ne.symm hneq]

-- Real FULL owned teardown proof: release_ops restores spliced nodes, destroys slot & completion & reference events,
-- and clears completion, reference, and state.owner!
theorem graph_release_ops_full_teardown (self : graph.GraphCore) (s : GraphLog)
    (hown : s.curPid = self.state.owner) (hnz : self.state.owner ≠ 0#u64)
    (hexec : self.state.exec = 0#u64) (hpend : self.state.pending = 0#u64)
    (hcomp : self.completion ≠ 0#u64)
    (hrem : s.removeNodeRc = 0#i32) (hed : s.evDestroyRc = 0#i32) :
    self.release_ops graphLogInst s ⦃ res =>
      res.1 = 0#i32 ∧
      res.2.1.completion = 0#u64 ∧
      res.2.1.reference = 0#u64 ∧
      res.2.1.state.owner = 0#u64 ∧
      s.evDestroys + 1 ≤ res.2.2.evDestroys ∧
      res.2.2.instRc = s.instRc ∧
      res.2.2.instantiates = s.instantiates ⦄ := by
  unfold graph.GraphCore.release_ops
  have hrec : graph.Replay.reclaim self.state s.curPid = ok true := by
    unfold graph.Replay.reclaim
    have hnz' : self.state.owner.val ≠ 0 := fun h0 => hnz (UScalar.eq_of_val_eq h0)
    simp [hown, hnz', hexec, hpend]
  have hpid0 : graphLogInst.pid s = ok s.curPid := rfl
  simp only [hpid0, bind_ok, hrec, ite_true]
  unfold graph.GraphCore.restore_ops
  apply spec_bind (restore_ops_loop_preserves_original_nodes 96 self s true 96#usize rfl (by decide))
  rintro ⟨b1, self1, os1⟩ ⟨hst1, hc1, href1, _, hed1, hevd1, _, hirc1, hinst1, hok1, _, _⟩
  dsimp only at hst1 hc1 href1 hed1 hevd1 hirc1 hinst1 hok1
  have hb1 : b1 = true := hok1 rfl hrem
  subst hb1
  apply spec_bind (release_ops_loop0_preserves 32 self1 32#usize rfl (by decide))
  intro self2 ⟨hst2, hc2, href2⟩
  apply spec_bind (release_ops_loop1_preserves 32 self2 os1 0#usize (by decide) (by decide) (hed1.trans hed))
  rintro ⟨self3, os2, rc⟩ ⟨hst3, hc3, href3, hed2, _, hirc2, hinst2, hevd2, hrc⟩
  dsimp only at hst3 hc3 href3 hed2 hirc2 hinst2 hevd2 hrc
  subst hrc
  have hcomp3 : (self3.completion != 0#u64) = true := bne_iff_ne.mpr (by rw [hc3, hc2, hc1]; exact hcomp)
  have hstep_c : (if (self3.completion != 0#u64) = true then do
        let (i2, os4) ← graphLogInst.event_destroy os2 self3.completion
        let (i3, i4) ← if (i2 != 0#i32) = true then ok (self3.completion, (-1)#i32) else ok (0#u64, 0#i32)
        ok (i3, os4, i4)
      else ok (0#u64, os2, 0#i32)) ⦃ p =>
      p = (0#u64, { os2 with evDestroys := os2.evDestroys + 1 }, 0#i32) ⦄ := by
    simp only [hcomp3, ite_true]
    have hed_c : graphLogInst.event_destroy os2 self3.completion ⦃ p =>
        p = (os2.evDestroyRc, { os2 with evDestroys := os2.evDestroys + 1 }) ⦄ :=
      (spec_ok _).mpr rfl
    apply spec_bind hed_c; rintro ⟨i2, os4⟩ hp; cases hp
    have hif_step : (if (os2.evDestroyRc != 0#i32) = true then ok (self3.completion, (-1)#i32) else ok (0#u64, 0#i32)) ⦃ p => p = (0#u64, 0#i32) ⦄ := by
      split
      · rename_i hif; exfalso; rw [hed2] at hif; exact absurd hif (by decide)
      · exact (spec_ok _).mpr rfl
    apply spec_bind hif_step; rintro ⟨i3, i4⟩ hp2; cases hp2
    exact (spec_ok _).mpr rfl
  apply spec_bind hstep_c
  rintro ⟨i1, os3, rc1⟩ hp1; cases hp1
  have hstep_r : (if (self3.reference != 0#u64) = true then do
        let (i3, os5) ← graphLogInst.event_destroy { os2 with evDestroys := os2.evDestroys + 1 } self3.reference
        let (i4, i5) ← if (i3 != 0#i32) = true then ok (self3.reference, (-1)#i32) else ok (0#u64, 0#i32)
        ok (i4, os5, i5)
      else ok (0#u64, { os2 with evDestroys := os2.evDestroys + 1 }, 0#i32)) ⦃ p =>
      p.1 = 0#u64 ∧ p.2.2 = 0#i32 ∧
      os2.evDestroys + 1 ≤ p.2.1.evDestroys ∧
      p.2.1.instRc = os2.instRc ∧ p.2.1.instantiates = os2.instantiates ⦄ := by
    by_cases href0 : self3.reference = 0#u64
    · have hrb : (self3.reference != 0#u64) = false := by simp [href0]
      simp only [hrb, Bool.false_eq_true, ite_false]
      exact (spec_ok _).mpr ⟨rfl, rfl, Nat.le_refl _, rfl, rfl⟩
    · have hrefne : (self3.reference != 0#u64) = true := bne_iff_ne.mpr href0
      simp only [hrefne, ite_true]
      have hed_r : graphLogInst.event_destroy { os2 with evDestroys := os2.evDestroys + 1 } self3.reference ⦃ p =>
          p = (os2.evDestroyRc, { os2 with evDestroys := os2.evDestroys + 1 + 1 }) ⦄ :=
        (spec_ok _).mpr rfl
      apply spec_bind hed_r; rintro ⟨i3, os5⟩ hp; cases hp
      have hif_step : (if (os2.evDestroyRc != 0#i32) = true then ok (self3.reference, (-1)#i32) else ok (0#u64, 0#i32)) ⦃ p => p = (0#u64, 0#i32) ⦄ := by
        split
        · rename_i hif; exfalso; rw [hed2] at hif; exact absurd hif (by decide)
        · exact (spec_ok _).mpr rfl
      apply spec_bind hif_step; rintro ⟨i4, i5⟩ hp2; cases hp2
      exact (spec_ok _).mpr ⟨rfl, rfl, by dsimp only; omega, rfl, rfl⟩
  apply spec_bind hstep_r
  rintro ⟨i2, os4, rc2⟩ ⟨hi2, hrc2, hevd4, hirc4, hinst4⟩
  dsimp only at hi2 hrc2 hevd4 hirc4 hinst4
  subst hi2; subst hrc2
  have hrel_st : self3.state.release (decide (0#i32 = 0#i32)) ⦃ r => r.owner = 0#u64 ⦄ := by
    simp [graph.Replay.release, hst3, hst2, hst1, hexec, hpend]
  apply spec_bind hrel_st; intro r hr
  exact (spec_ok _).mpr ⟨rfl, rfl, rfl, hr, by dsimp only; omega, hirc4.trans (hirc2.trans hirc1), hinst4.trans (hinst2.trans hinst1)⟩

theorem graph_poll_ops_fork_guard {O : Type} (inst : graph.GraphOs O) (self : graph.GraphCore)
    (os : O) (pid : U64) (hpid : inst.pid os = ok pid) (hneq : pid ≠ self.state.owner) :
    self.poll_ops inst os ⦃ res => res.1 = 0#i32 ∧ res.2.1 = self ∧ res.2.2 = os ⦄ := by
  unfold graph.GraphCore.poll_ops
  apply spec_bind (graph_owns_ops_fork_guard inst self os pid self.state.exec hpid hneq)
  intro b hb; subst hb; simp

theorem graph_launch_ops_untracked_passthrough (self : graph.GraphCore) (s : GraphLog)
    (id x stream : U64) (hneq : s.curPid ≠ self.state.owner) :
    self.launch_ops graphLogInst s id x stream ⦃ res =>
      res.1 = s.launchRc ∧ res.2.1 = self ∧ res.2.2.launches = s.launches + 1 ⦄ := by
  unfold graph.GraphCore.launch_ops
  apply spec_bind (graph_owns_ops_fork_guard graphLogInst self s s.curPid x rfl hneq)
  intro tr htr; subst htr
  simp [graphLogInst]

theorem graph_destroy_ops_untracked_passthrough (self : graph.GraphCore) (s : GraphLog)
    (x : U64) (hneq : s.curPid ≠ self.state.owner) :
    self.destroy_ops graphLogInst s x ⦃ res =>
      res.1 = s.destroyRc ∧ res.2.1 = self ∧ res.2.2.destroys = s.destroys + 1 ⦄ := by
  unfold graph.GraphCore.destroy_ops
  apply spec_bind (graph_owns_ops_fork_guard graphLogInst self s s.curPid x rfl hneq)
  intro tr htr; subst htr
  simp [graphLogInst]

theorem graph_instantiate_ops_rejects_null_args (self : graph.GraphCore) (s : GraphLog)
    (budget : Usize) (g : U64) (out_v err_ok log_ok : Bool)
    (hbad : out_v = false ∨ err_ok = false ∨ log_ok = false) :
    self.instantiate_ops graphLogInst s budget g out_v err_ok log_ok ⦃ res =>
      res.1 = (-1)#i32 ∧ res.2.1 = self ∧ res.2.2.instantiates = s.instantiates ⦄ := by
  unfold graph.GraphCore.instantiate_ops
  rcases hbad with rfl | rfl | rfl
  · simp
  · cases out_v <;> simp
  · cases out_v <;> cases err_ok <;> simp

theorem graph_instantiate_ops_zero_budget_passthrough (self : graph.GraphCore) (s : GraphLog)
    (g : U64) :
    self.instantiate_ops graphLogInst s 0#usize g true true true ⦃ res =>
      res.1 = s.instRc ∧ res.2.1 = self ∧ res.2.2.instantiates = s.instantiates + 1 ⦄ := by
  unfold graph.GraphCore.instantiate_ops
  simp [graphLogInst]

-- Real rollback proof on instantiate_ops: when splice_ops fails (e.g. inspect returns None) after claiming ownership,
-- instantiate_ops releases ownership via release_ops AND still forwards call_instantiate cleanly!
theorem graph_instantiate_ops_releases_on_splice_fail (self : graph.GraphCore) (s : GraphLog)
    (budget : Usize) (g : U64)
    (hbud : budget ≠ 0#usize) (hpid : s.curPid ≠ 0#u64)
    (hfree : self.state.owner = 0#u64) (hexec : self.state.exec = 0#u64) (hpend : self.state.pending = 0#u64)
    (hcomp : self.completion ≠ 0#u64) (hnone : s.nodeCount = .None)
    (hrem : s.removeNodeRc = 0#i32) (hed : s.evDestroyRc = 0#i32) :
    self.instantiate_ops graphLogInst s budget g true true true ⦃ res =>
      res.1 = s.instRc ∧
      res.2.1.state.owner = 0#u64 ∧
      res.2.1.completion = 0#u64 ∧
      res.2.2.instantiates = s.instantiates + 1 ∧
      s.evDestroys + 1 ≤ res.2.2.evDestroys ⦄ := by
  unfold graph.GraphCore.instantiate_ops
  have hclm : graph.Replay.claim self.state s.curPid = ok (true, { self.state with owner := s.curPid }) := by
    unfold graph.Replay.claim
    simp [hpid, hfree, hexec, hpend]
  have hpid0 : graphLogInst.pid s = ok s.curPid := rfl
  simp only [ite_true, hpid0, hbud, ite_false, hclm, bind_ok]
  apply spec_bind (graph_splice_ops_propagates_inspect_none { self with state := { self.state with owner := s.curPid } } s g budget hnone)
  rintro ⟨o, self1, s1⟩ ⟨ho, hself1, hs1⟩
  dsimp only at ho hself1 hs1
  subst o; subst self1; subst s1
  have his : CoreModels.core.option.Option.is_some (core.option.Option.None : core.option.Option Unit) ⦃ b => b = false ⦄ := by
    simp [CoreModels.core.option.Option.is_some]
  apply spec_bind his
  intro ok1 hok1; subst hok1
  have hrel : (if false = true then ok ({ self with state := { self.state with owner := s.curPid } }, s)
      else do
        let (_, self3, os3) ← graph.GraphCore.release_ops graphLogInst { self with state := { self.state with owner := s.curPid } } s
        ok (self3, os3)) ⦃ p =>
        p.1.completion = 0#u64 ∧ p.1.state.owner = 0#u64 ∧
        s.evDestroys + 1 ≤ p.2.evDestroys ∧ p.2.instRc = s.instRc ∧ p.2.instantiates = s.instantiates ⦄ := by
    simp only [Bool.false_eq_true, ite_false]
    apply spec_bind (graph_release_ops_full_teardown { self with state := { self.state with owner := s.curPid } } s rfl hpid hexec hpend hcomp hrem hed)
    rintro ⟨_, self3, os3⟩ ⟨_, hcomp3, _, hown3, hevd3, hirc3, hinst3⟩
    dsimp only at hcomp3 hown3 hevd3 hirc3 hinst3
    exact (spec_ok _).mpr ⟨hcomp3, hown3, hevd3, hirc3, hinst3⟩
  apply spec_bind hrel
  rintro ⟨self2, os2⟩ ⟨hcomp2, hown2, hevd2, hirc2, hinst2⟩
  dsimp only at hcomp2 hown2 hevd2 hirc2 hinst2
  have hci : graphLogInst.call_instantiate os2 ⦃ p =>
      p = ((os2.instRc, os2.instExec), { os2 with instantiates := os2.instantiates + 1 }) ⦄ := by
    simp [graphLogInst]
  apply spec_bind hci
  rintro ⟨⟨rc, exec⟩, os3⟩ hp
  cases hp
  exact (spec_ok _).mpr ⟨hirc2, hown2, hcomp2, by simp [hinst2], hevd2⟩











-- 4. GraphCore.plan_stamp_step_ops & GraphCore.plan_stamps_ops (PTX timestamp graph planner)
private theorem trailing_zeros_u32_total (x : U32) :
    graph.trailing_zeros_u32 x ⦃ r => r.val ≤ 32 ⦄ := by
  unfold graph.trailing_zeros_u32
  split
  · exact (spec_ok _).mpr (by decide)
  · unfold graph.trailing_zeros_u32_loop
    apply loop.spec_decr_nat
      (fun (st : U32 × U32) => 32 - st.2.val)
      (fun (st : U32 × U32) => st.2.val ≤ 32)
    · rintro ⟨x1, n1⟩ hn1
      dsimp only at hn1 ⊢
      unfold graph.trailing_zeros_u32_loop.body
      split
      · rename_i hlt
        have hnlt : n1.val < 32 := by scalar_tac
        simp only [lift, bind_ok]
        split
        · step as ⟨x2, _⟩
          step as ⟨n2, hn2⟩
          exact ⟨by omega, by omega⟩
        · exact (spec_ok _).mpr hn1
      · exact (spec_ok _).mpr hn1
    · show (0#u32).val ≤ 32
      decide

private theorem range_u32_next_spec (it : CoreModels.core.ops.range.Range U32)
    (hend : it.end = 32#u32) (hst : it.start.val ≤ 32) :
    CoreModels.core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      CoreModels.core.U32.Insts.CoreIterRangeStep it ⦃ res =>
      (res.1 = none → it.start.val = 32) ∧
      (∀ i, res.1 = some i → i = it.start ∧ i.val < 32 ∧
        res.2.end = 32#u32 ∧ res.2.start.val = it.start.val + 1) ⦄ := by
  unfold CoreModels.core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
    CoreModels.core.IteratorRange.next
    CoreModels.core.U32.Insts.CoreIterRangeStep
    CoreModels.core.U32.Insts.CoreCmpPartialOrdU32
    CoreModels.core.mkUPartialOrd
    CoreModels.core.U32.Insts.CoreCloneClone
    CoreModels.core.U32.Insts.CoreCloneClone.clone
  dsimp only
  simp only [bind_ok]
  split
  · rename_i hlt
    have hlt' : it.start.val < 32 := by
      have := (compare_lt_iff_lt (a := it.start.val) (b := it.end.val)).mp hlt
      rw [hend] at this; scalar_tac
    have hfwd : CoreModels.core.U32.Insts.CoreIterRangeStep.forward_checked it.start 1#usize ⦃ o =>
        ∃ nxt, o = some nxt ∧ nxt.val = it.start.val + 1 ⦄ := by
      unfold CoreModels.core.U32.Insts.CoreIterRangeStep.forward_checked
      have htry : CoreModels.core.U32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from 1#usize ⦃ r =>
          r = CoreModels.core.result.Result.Ok 1#u32 ⦄ := by
        unfold CoreModels.core.U32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
        simp only [lift, bind_ok]
        split
        · rename_i hgt
          exfalso
          have h32 : (UScalar.cast .Usize CoreModels.core.num.U32.MAX).val = 4294967295 := by
            unfold CoreModels.core.num.U32.MAX U32.rMax
            have hle : 4294967295 ≤ Usize.max := by scalar_tac
            scalar_tac
          scalar_tac
        · split
          · rename_i hltm
            exfalso; unfold CoreModels.core.num.U32.MIN at hltm; scalar_tac
          · apply (spec_ok _).mpr
            congr 1
            apply UScalar.eq_of_val_eq
            scalar_tac
      apply spec_bind htry; intro r hr; subst hr
      unfold CoreModels.core.num.U32.checked_add CoreModels.core.num.U32.overflowing_add
        rust_primitives.arithmetic.overflowing_add_u32
      simp only [UScalar.overflowing_add, bind_ok]
      have hfb : it.start.bv.uaddOverflow 1#u32.bv = false := by
        simp only [BitVec.uaddOverflow, decide_eq_false_iff_not]
        change ¬(it.start.val + 1 ≥ 2 ^ 32)
        omega
      rw [hfb]
      apply (spec_ok _).mpr
      refine ⟨_, rfl, ?_⟩
      change (it.start.val + 1) % 2 ^ 32 = it.start.val + 1
      exact Nat.mod_eq_of_lt (by omega)
    apply spec_bind hfwd; rintro o ⟨nxt, ho, hnxt⟩; subst ho
    apply (spec_ok _).mpr
    exact ⟨fun h => (by cases h), fun i hi => by cases hi; exact ⟨rfl, hlt', hend, hnxt⟩⟩
  · rename_i heq0
    have heq : it.start.val = 32 := by
      have := (compare_eq_iff_eq (a := it.start.val) (b := it.end.val)).mp heq0
      rw [hend] at this; scalar_tac
    apply (spec_ok _).mpr
    exact ⟨fun _ => heq, fun _ h => (by cases h)⟩
  · rename_i hgt0
    exfalso
    have := (compare_gt_iff_gt (a := it.start.val) (b := it.end.val)).mp hgt0
    rw [hend] at this; scalar_tac

private theorem count_ones_u32_total (x : U32) :
    CoreModels.core.num.U32.count_ones x ⦃ r => r.val ≤ 32 ⦄ := by
  unfold CoreModels.core.num.U32.count_ones CoreModels.core.num.U32.count_ones_loop
  apply loop.spec_decr_nat
    (fun (st : CoreModels.core.ops.range.Range U32 × U32) => st.1.end.val - st.1.start.val)
    (fun (st : CoreModels.core.ops.range.Range U32 × U32) =>
      st.1.end = 32#u32 ∧ st.1.start.val ≤ 32 ∧ st.2.val ≤ st.1.start.val)
  · rintro ⟨it, n⟩ ⟨hend, hst, hn⟩
    dsimp only at hend hst hn ⊢
    unfold CoreModels.core.num.U32.count_ones_loop.body
    apply spec_bind (range_u32_next_spec it hend hst)
    rintro ⟨o, it2⟩ ⟨hnone, hsome⟩
    dsimp only at hnone hsome
    cases o with
    | none =>
      have := hnone rfl
      apply (spec_ok _).mpr; omega
    | some i =>
      obtain ⟨hieq, hilt, hend2, hst2⟩ := hsome i rfl
      subst hieq
      step as ⟨sh, _⟩
      simp only [lift, bind_ok]
      split
      · step as ⟨n1, hn1⟩
        exact ⟨hend2, by omega, by omega, by rw [hend, hend2]; scalar_tac⟩
      · apply (spec_ok _).mpr
        change it2.end = 32#u32 ∧ it2.start.val ≤ 32 ∧ n.val ≤ it2.start.val ∧
          it2.end.val - it2.start.val < it.end.val - it.start.val
        exact ⟨hend2, by omega, by omega, by rw [hend, hend2]; scalar_tac⟩
  · exact ⟨rfl, by decide, by decide⟩

private theorem shadow_total (ins outs : Usize) (parent next : U64) :
    graph.shadow ins outs parent next ⦃ _ => True ⦄ := by
  unfold graph.shadow
  step*

private theorem ready_loop_total (s : Slice U32) (done1 : U32) :
    graph.ready_loop s done1 0#usize ⦃ _ => True ⦄ := by
  unfold graph.ready_loop
  apply loop.spec_decr_nat (fun (i : Usize) => s.val.length - i.val) (fun (i : Usize) => i.val ≤ s.val.length)
  · intro i hi
    unfold graph.ready_loop.body
    simp only [CoreModels.core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
    split
    · rename_i hlt
      have hlt' : i.val < s.val.length := by scalar_tac
      split
      · rename_i h32
        have hi32 : i.val < 32 := by scalar_tac
        step as ⟨i2, _⟩
        simp only [lift, bind_ok]
        split
        · step as ⟨i1, hi1⟩
          exact ⟨by omega, by omega⟩
        · step as ⟨w, _⟩
          split
          · step as ⟨i1, hi1⟩
            exact ⟨by omega, by omega⟩
          · exact (spec_ok _).mpr trivial
      · exact (spec_ok _).mpr trivial
    · exact (spec_ok _).mpr trivial
  · exact Nat.zero_le _

private theorem ready_total (s : Slice U32) (done1 : U32) :
    graph.ready s done1 ⦃ _ => True ⦄ := by
  unfold graph.ready
  apply spec_bind (ready_loop_total s done1)
  intro i _
  simp only [CoreModels.core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  split
  · split <;> exact (spec_ok _).mpr trivial
  · exact (spec_ok _).mpr trivial

private theorem advance_total (s : Slice U32) (done1 : U32) :
    graph.advance s done1 ⦃ _ => True ⦄ := by
  unfold graph.advance
  apply spec_bind (ready_total s done1)
  intro o _
  cases o with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  | some i =>
    have hbr : core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch (some i) ⦃ c =>
        c = CoreModels.core.ops.control_flow.ControlFlow.Continue i ⦄ := by
      simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
    apply spec_bind hbr; intro c hc; subst hc
    dsimp only
    split
    · exact (spec_ok _).mpr trivial
    · rename_i h32
      have hi32 : i.val < 32 := by scalar_tac
      step*

theorem graph_plan_stamp_step_ops_bounds {O : Type} (inst : graph.GraphOs O)
    (self : graph.GraphCore) (os : O) (rank i : Usize)
    (outgoing : Array Usize 32#usize) (ends : Array U64 32#usize) (next : U64)
    (hbad : rank ≥ 32#usize ∨ i ≥ 32#usize) :
    self.plan_stamp_step_ops inst os rank i outgoing ends next ⦃ res =>
      res = (none, self, os, ends) ⦄ := by
  unfold graph.GraphCore.plan_stamp_step_ops
  split
  · exact (spec_ok _).mpr rfl
  · rename_i hnr
    split
    · exact (spec_ok _).mpr rfl
    · rename_i hni
      exfalso; rcases hbad with h | h
      · exact hnr h
      · exact hni h

theorem graph_plan_stamp_step_ops_spec (self : graph.GraphCore) (s : GraphLog)
    (rank i : Usize) (outgoing : Array Usize 32#usize) (ends : Array U64 32#usize) (next : U64) :
    self.plan_stamp_step_ops graphLogInst s rank i outgoing ends next ⦃ res =>
      res.2.1.state = self.state ∧ res.2.1.incoming = self.incoming ∧
      res.2.1.nodes = self.nodes ∧ res.2.2.1 = s ∧
      (s.nodeParamsRes = none → res.1 = none) ⦄ := by
  unfold graph.GraphCore.plan_stamp_step_ops
  split
  · apply (spec_ok _).mpr; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · rename_i hnr
    split
    · apply (spec_ok _).mpr; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · rename_i hni
      have hrlt : rank.val < 32 := by scalar_tac
      have hilt : i.val < 32 := by scalar_tac
      step as ⟨deps, _⟩
      apply spec_bind (trailing_zeros_u32_total deps)
      intro tz _
      simp only [lift, bind_ok]
      have hout : (if (UScalar.cast .Usize tz) < 32#usize then Array.index_usize outgoing (UScalar.cast .Usize tz) else ok 0#usize) ⦃ _ => True ⦄ := by
        split
        · rename_i hp
          have hlt : (UScalar.cast .Usize tz).val < 32 := by scalar_tac
          step*
        · exact (spec_ok _).mpr trivial
      apply spec_bind hout; intro out_deg _
      have hend : (if (UScalar.cast .Usize tz) < 32#usize then Array.index_usize ends (UScalar.cast .Usize tz) else ok 0#u64) ⦃ _ => True ⦄ := by
        split
        · rename_i hp
          have hlt : (UScalar.cast .Usize tz).val < 32 := by scalar_tac
          step*
        · exact (spec_ok _).mpr trivial
      apply spec_bind hend; intro parent_end _
      apply spec_bind (count_ones_u32_total deps)
      intro ones _
      apply spec_bind (shadow_total (UScalar.cast .Usize ones) out_deg parent_end next)
      intro o _
      cases o with
      | none =>
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_ok]
        apply (spec_ok _).mpr; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
      | some tup =>
        rcases tup with ⟨st, en, tot, gate⟩
        have hbr1 : core.option.Option.Insts.CoreOpsTry_traitTry.branch (some (st, en, tot, gate)) ⦃ c =>
            c = CoreModels.core.ops.control_flow.ControlFlow.Continue (st, en, tot, gate) ⦄ := by
          simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
            core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
        apply spec_bind hbr1; intro c1 hc1; subst hc1
        have hsub : CoreModels.core.num.Usize.checked_sub (UScalar.cast .Usize en) 1#usize ⦃ _ => True ⦄ := by
          unfold CoreModels.core.num.Usize.checked_sub CoreModels.core.num.Usize.overflowing_sub
            rust_primitives.arithmetic.overflowing_sub_usize
          simp only [bind_ok]
          cases uoverflowing_sub (UScalar.cast .Usize en) 1#usize with
          | mk _ ov => cases ov <;> exact (spec_ok _).mpr trivial
        apply spec_bind hsub; intro o1 _
        cases o1 with
        | none =>
          simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
            core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_ok]
          apply (spec_ok _).mpr; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
        | some pidx =>
          have hbr2 : core.option.Option.Insts.CoreOpsTry_traitTry.branch (some pidx) ⦃ c =>
              c = CoreModels.core.ops.control_flow.ControlFlow.Continue pidx ⦄ := by
            simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
              core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
          apply spec_bind hbr2; intro c2 hc2; subst hc2
          dsimp only
          split
          · apply (spec_ok _).mpr; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
          · rename_i hlt96
            have hp96 : pidx.val < 96 := by scalar_tac
            step as ⟨node, _⟩
            have hnp : graphLogInst.node_params s node ⦃ p => p = (s.nodeParamsRes, s) ⦄ := by
              simp [graphLogInst]
            apply spec_bind hnp; rintro ⟨onp, s1⟩ h1; cases h1
            cases hnp' : s.nodeParamsRes with
            | none =>
              have hbrn : core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option U64) ⦃ c =>
                  c = CoreModels.core.ops.control_flow.ControlFlow.Break none ⦄ := by
                simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                  core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
              apply spec_bind hbrn; intro c3 hc3; subst hc3
              have hfr : core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual U64 none ⦃ o =>
                  o = none ⦄ := by
                simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
              apply spec_bind hfr; intro o3 ho3; subst ho3
              apply (spec_ok _).mpr; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
            | some fn_val =>
              have hbr3 : core.option.Option.Insts.CoreOpsTry_traitTry.branch (some fn_val) ⦃ c =>
                  c = CoreModels.core.ops.control_flow.ControlFlow.Continue fn_val ⦄ := by
                simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
                  core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
              apply spec_bind hbr3; intro c3 hc3; subst hc3
              step as ⟨a_slots, _⟩
              step as ⟨ends1, _⟩
              have hgv : (if gate = true then ok (UScalar.cast .U64 deps) else ok 0#u64) ⦃ _ => True ⦄ := by
                cases gate <;> exact (spec_ok _).mpr trivial
              apply spec_bind hgv; intro gv _
              step as ⟨a_plan, _⟩
              intro h; cases h

theorem graph_plan_stamps_ops_loop0_spec (kinds : Array I32 32#usize) (n k : Usize)
    (all_k : Bool) (hn : n.val ≤ 32) (hk : k.val ≤ n.val) :
    graph.GraphCore.plan_stamps_ops_loop0 kinds n all_k k ⦃ b =>
      b = true ↔ all_k = true ∧ ∀ j (hj : j < 32), k.val ≤ j → j < n.val → kinds.val[j]'(by simp; omega) = 0#i32 ⦄ := by
  unfold graph.GraphCore.plan_stamps_ops_loop0
  apply loop.spec_decr_nat
    (fun (st : Bool × Usize) => n.val - st.2.val)
    (fun (st : Bool × Usize) => st.2.val ≤ n.val ∧
      ((st.1 = true ∧ ∀ j (hj : j < 32), st.2.val ≤ j → j < n.val → kinds.val[j]'(by simp; omega) = 0#i32) ↔
       (all_k = true ∧ ∀ j (hj : j < 32), k.val ≤ j → j < n.val → kinds.val[j]'(by simp; omega) = 0#i32)))
  · rintro ⟨ak, j⟩ ⟨hjle, hiff⟩
    dsimp only at hjle hiff ⊢
    unfold graph.GraphCore.plan_stamps_ops_loop0.body
    cases ak with
    | false =>
      apply (spec_ok _).mpr
      constructor
      · intro h; cases h
      · intro h; exact (Bool.false_ne_true (hiff.mpr h).1).elim
    | true =>
      simp only [↓reduceIte]
      split
      · rename_i hlt
        have hjn : j.val < n.val := by scalar_tac
        have hjlt : j.val < 32 := by omega
        split
        · step as ⟨v, _, hv⟩
          have hnext : (if (v != 0#i32) = true then ok false else ok true) ⦃ b => b = decide (v = 0#i32) ⦄ := by
            by_cases hv0 : v = 0#i32 <;> simp [hv0]
          apply spec_bind hnext; intro ak1 hak1
          step as ⟨j1, hj1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [← hiff]
          constructor
          · rintro ⟨hak1t, htail⟩
            have hv0 : v = 0#i32 := by rw [hak1] at hak1t; exact of_decide_eq_true hak1t
            refine ⟨rfl, fun m hm hjm hmn => ?_⟩
            by_cases hmeq : m = j.val
            · subst hmeq; rw [← hv]; exact hv0
            · exact htail m hm (by omega) hmn
          · rintro ⟨_, hall⟩
            have hv0 : v = 0#i32 := by
              rw [hv]; exact hall j.val hjlt (Nat.le_refl _) hjn
            exact ⟨by simp [hak1, hv0], fun m hm hjm hmn => hall m hm (by omega) hmn⟩
        · rename_i hge32
          exfalso; apply hge32; scalar_tac
      · rename_i hge
        have hjn : j.val = n.val := by scalar_tac
        apply (spec_ok _).mpr
        rw [← hiff]
        exact ⟨fun _ => ⟨rfl, fun _ _ hjm hmn => by omega⟩, fun _ => rfl⟩
  · exact ⟨hk, Iff.rfl⟩

theorem graph_plan_stamps_ops_loop1_spec (self : graph.GraphCore) (s : GraphLog)
    (out : Array Usize 32#usize) (n : Usize) (ends : Array U64 32#usize)
    (next : U64) (done1 : U32) (rank : Usize) (ok1 : Bool)
    (hn : n.val ≤ 32) (hr : rank.val ≤ n.val) :
    graph.GraphCore.plan_stamps_ops_loop1 graphLogInst self s out n ends next done1 rank ok1 ⦃ res =>
      res.1.state = self.state ∧ res.2.1 = s ∧ (ok1 = false → res.2.2.2 = false) ⦄ := by
  unfold graph.GraphCore.plan_stamps_ops_loop1
  apply loop.spec_decr_nat
    (fun (st : graph.GraphCore × GraphLog × Array U64 32#usize × U64 × U32 × Usize × Bool) => n.val - st.2.2.2.2.2.1.val)
    (fun (st : graph.GraphCore × GraphLog × Array U64 32#usize × U64 × U32 × Usize × Bool) =>
      st.2.2.2.2.2.1.val ≤ n.val ∧ st.1.state = self.state ∧ st.2.1 = s ∧
      (ok1 = false → st.2.2.2.2.2.2 = false))
  · rintro ⟨self1, os1, ends1, next1, done2, r1, ok2⟩ ⟨hr1, hst1, hos1, hokf⟩
    dsimp only at hr1 hst1 hos1 hokf ⊢
    unfold graph.GraphCore.plan_stamps_ops_loop1.body
    cases ok2 with
    | false =>
      apply (spec_ok _).mpr; exact ⟨hst1, hos1, fun _ => rfl⟩
    | true =>
      simp only [↓reduceIte]
      split
      · rename_i hlt
        have hrlt : r1.val < n.val := by scalar_tac
        split
        · have hslice : CoreModels.core.Array.Insts.CoreOpsIndexIndex.index
              (CoreModels.core.Slice.Insts.CoreOpsIndexIndex
                (CoreModels.core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U32))
              self1.incoming { «end» := n } ⦃ _ => True ⦄ := by
            simp only [CoreModels.core.Array.Insts.CoreOpsIndexIndex.index,
              CoreModels.core.array.Array.as_slice,
              CoreModels.core.Slice.Insts.CoreOpsIndexIndex.index]
            unfold CoreModels.core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get
            simp only [rust_primitives.slice.array_as_slice, rust_primitives.slice.slice_length, bind_ok]
            split
            · unfold rust_primitives.slice.slice_slice
              have hlen32 : self1.incoming.to_slice.val.length = 32 := by simp
              step*
            · rename_i hgt
              exfalso; apply hgt; scalar_tac
          apply spec_bind hslice; intro sl _
          apply spec_bind (advance_total sl done2)
          intro o _
          have hstep : (match o with
              | none => ok (self1, os1, ends1, next1, done2, false)
              | some p => do
                let (i, mask) := p
                let (o1, self2, os2, ends2) ←
                  self1.plan_stamp_step_ops graphLogInst os1 r1 i out ends1 next1
                let (i1, b) ← match o1 with
                  | none => ok (next1, false)
                  | some total => ok (total, true)
                ok (self2, os2, ends2, i1, mask, b)) ⦃ q =>
              q.1.state = self.state ∧ q.2.1 = s ∧ (ok1 = false → q.2.2.2.2.2 = false) ⦄ := by
            cases o with
            | none =>
              apply (spec_ok _).mpr; exact ⟨hst1, hos1, fun _ => rfl⟩
            | some p =>
              rcases p with ⟨idx, mask⟩
              apply spec_bind (graph_plan_stamp_step_ops_spec self1 os1 r1 idx out ends1 next1)
              rintro ⟨o1, self2, os2, ends2⟩ ⟨hst2, _, _, hos2, _⟩
              dsimp only at hst2 hos2
              cases o1 with
              | none =>
                have hmb : (ok (next1, false) : RustM (U64 × Bool)) ⦃ p => p = (next1, false) ⦄ :=
                  (spec_ok _).mpr rfl
                apply spec_bind hmb; rintro ⟨_, _⟩ h; cases h
                apply (spec_ok _).mpr; exact ⟨hst2.trans hst1, hos2.trans hos1, fun _ => rfl⟩
              | some tot =>
                have hmb : (ok (tot, true) : RustM (U64 × Bool)) ⦃ p => p = (tot, true) ⦄ :=
                  (spec_ok _).mpr rfl
                apply spec_bind hmb; rintro ⟨_, _⟩ h; cases h
                apply (spec_ok _).mpr
                exact ⟨hst2.trans hst1, hos2.trans hos1, fun h => by have := hokf h; cases this⟩
          apply spec_bind hstep
          rintro ⟨self2, os2, ends2, next2, done3, ok3⟩ ⟨hst2, hos2, hok3⟩
          dsimp only at hst2 hos2 hok3
          have hr1_lt_max : r1.val + 1 ≤ Usize.max := by scalar_tac
          step as ⟨r2, hr2⟩
          exact ⟨by omega, hst2, hos2, hok3, by omega⟩
        · rename_i hge32
          exfalso; apply hge32; scalar_tac
      · apply (spec_ok _).mpr; exact ⟨hst1, hos1, hokf⟩
  · exact ⟨hr, rfl, rfl, id⟩

theorem graph_plan_stamps_ops_propagates_inspect_none (self : graph.GraphCore) (s : GraphLog)
    (source : U64) (budget : Usize) (hnone : s.nodeCount = none) :
    self.plan_stamps_ops graphLogInst s source budget ⦃ res =>
      res = (none, self, s) ⦄ := by
  unfold graph.GraphCore.plan_stamps_ops
  apply spec_bind (graph_inspect_ops_rejects_none self s source hnone)
  rintro ⟨o, self1, s1⟩ ⟨ho, hself, hs⟩
  dsimp only at ho hself hs
  subst ho; subst hself; subst hs
  simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

theorem graph_plan_stamps_ops_spec (self : graph.GraphCore) (s : GraphLog)
    (source : U64) (budget : Usize)
    (hinsp : self.inspect_ops graphLogInst s source ⦃ r => r.2.1.state = self.state ∧ r.2.2 = s ⦄) :
    self.plan_stamps_ops graphLogInst s source budget ⦃ res =>
      res.2.1.state = self.state ∧ res.2.2 = s ⦄ := by
  unfold graph.GraphCore.plan_stamps_ops
  apply spec_bind hinsp
  rintro ⟨o, self1, os1⟩ ⟨hst1, hos1⟩
  dsimp only at hst1 hos1; subst hos1
  cases o with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, hst1]
  | some top =>
    have hbr : core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch (some top) ⦃ c =>
        c = CoreModels.core.ops.control_flow.ControlFlow.Continue top ⦄ := by
      simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch]
    apply spec_bind hbr; intro c hc; subst hc
    dsimp only
    split
    · apply (spec_ok _).mpr; exact ⟨hst1, rfl⟩
    · split
      · apply (spec_ok _).mpr; exact ⟨hst1, rfl⟩
      · rename_i hle32
        split
        · apply (spec_ok _).mpr; exact ⟨hst1, rfl⟩
        · have hn32 : top.n.val ≤ 32 := by scalar_tac
          apply spec_bind (graph_plan_stamps_ops_loop0_spec top.kinds top.n 0#usize true hn32 (Nat.zero_le _))
          intro ak _
          cases ak with
          | false =>
            apply (spec_ok _).mpr; exact ⟨hst1, rfl⟩
          | true =>
            apply spec_bind (repeat_ok 32#usize CoreModels.core.U64.Insts.CoreCloneClone 0#u64
              (fun y => by simp [CoreModels.core.U64.Insts.CoreCloneClone.clone]))
            intro ends _
            apply spec_bind (graph_plan_stamps_ops_loop1_spec self1 os1 top.outgoing top.n ends 1#u64 0#u32 0#usize true hn32 (Nat.zero_le _))
            rintro ⟨self2, os2, next2, ok2⟩ ⟨hst2, hos2, _⟩
            dsimp only at hst2 hos2
            cases ok2 with
            | false =>
              apply (spec_ok _).mpr; exact ⟨hst2.trans hst1, hos2⟩
            | true =>
              simp only [lift, bind_ok]
              apply (spec_ok _).mpr; exact ⟨hst2.trans hst1, hos2⟩

end RmGraphFfiProof
