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

-- 1. rm_proto constructors & FFI control/correlation/sample wrappers.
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
  unfold rm_proto.Stream.empty
  step*

theorem cursor_empty_zero :
    rm_proto.Cursor.empty ⦃ c => c.put = 0#u64 ∧ c.overflow = 0#u8 ⦄ := by
  unfold rm_proto.Cursor.empty
  step*

theorem credit_pool_empty_zero :
    rm_proto.CreditPool.empty ⦃ p => p.total = 0#u16 ∧ p.id = 0#u8 ∧ p.kind = 0#u8 ⦄ := by
  unfold rm_proto.CreditPool.empty
  step*

theorem credit_pools_empty_zero :
    rm_proto.CreditPools.empty ⦃ p => p.count = 0#u32 ⦄ := by
  unfold rm_proto.CreditPools.empty rm_proto.CreditPool.empty
  simp only [bind_ok]
  apply spec_bind (repeat_ok 30#usize rm_proto.CreditPool.Insts.CoreCloneClone _
    (fun y => by simp [rm_proto.CreditPool.Insts.CoreCloneClone.clone]))
  intro _ _
  simp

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
  intro _ _
  simp

theorem rm_control_ops_rejects_std_fd {O : Type} (inst : rm_proto.RmControlOs O) (os : O)
    (fd : I32) (client obj : U32) (read : rm_proto.Read) (ptr : U64) (sz : Usize)
    (hfd : fd < 3#i32) :
    rm_proto.rm_control_ops inst os fd client obj read ptr sz ⦃ res => res.1 = (-9)#i32 ∧ res.2 = os ⦄ := by
  unfold rm_proto.rm_control_ops
  simp [hfd]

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
  | some f =>
    have hf := (hout f rfl).2.2.2.2.2.2.1
    simp at hf

theorem rm_correlation_ops_rejects_null_out {O : Type} (inst : rm_proto.RmCorrOs O) (os : O)
    (fd : I32) (client obj : U32) :
    rm_proto.rm_correlation_ops inst os false fd client obj ⦃ res =>
      res.1.1 = (-22)#i32 ∧ res.1.2 = .None ∧ res.2 = os ⦄ := by
  unfold rm_proto.rm_correlation_ops
  simp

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
  intro _ _
  simp

private theorem corr_request_ok : rm_proto.Correlation.request ⦃ _ => True ⦄ := by
  unfold rm_proto.Correlation.request
  apply spec_bind corr_default_ok
  intro _ _
  simp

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

-- 2. graph.trailing_zeros_u32
theorem graph_trailing_zeros_zero :
    graph.trailing_zeros_u32 0#u32 ⦃ r => r = 32#u32 ⦄ := by
  unfold graph.trailing_zeros_u32
  simp

-- 3. GraphCore FFI lifecycle theorems covering ALL 12 GraphCore.*_ops!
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
  remove_node s _ := ok (s.removeNodeRc, { s with removes := s.removes + 1 })
  observe s _ := ok s
  call_instantiate s := ok ((s.instRc, s.instExec), { s with instantiates := s.instantiates + 1 })
  call_launch s := ok (s.launchRc, { s with launches := s.launches + 1 })
  call_destroy s := ok (s.destroyRc, { s with destroys := s.destroys + 1 })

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

end RmGraphFfiProof
