import RuptiCore.Verification.Graph
import RuptiCore.Proofs.HwStamp
import RuptiCore.Proofs.Stack
import RuptiCore.Proofs.Boundary

open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 4000000
namespace Completeness

theorem stream (s : rm_proto.Stream) (pc : I32) :
    s.valid pc ⦃ b => b = true ↔ s.ctx.val ≤ 1 ∧ (pc.val = 0 ∨ pc.val = 1) ∧
      0 < s.size.val ∧ s.size.val ≤ 0xffe00000 ⦄ := by
  unfold rm_proto.Stream.valid
  step*

theorem buffer (s h r n : U32) :
    rm_proto.Buffer.request s h r n ⦃ b => b ≠ .None ↔ 2 ≤ n.val ∧ n.val * 32 < 2^32 ⦄ := by
  unfold rm_proto.Buffer.request
  step* <;> simp_all [global_simps,U32.rMax] <;> scalar_tac

theorem permission (rc : I32) (ctx : Bool) (dev loc : U8) :
    rm_proto.permission rc ctx dev loc ⦃ v => v.val = 0 ↔
      rc.val = 86 ∨ (rc.val = 0 ∧ (if ctx then loc.val else dev.val) ≠ 0) ⦄ := by
  unfold rm_proto.permission
  cases ctx <;> step* <;> split <;> step*

theorem batch_space (b : rm_proto.Batch) (off v m : U32) (k : U8) :
    b.write off v m k ⦃ r => r.1 = true ↔ b.count.val < 124 ⦄ := by
  unfold rm_proto.Batch.write pma.RegOp.Insts.CoreDefaultDefault.default
    core.U8.Insts.CoreDefaultDefault.default core.U32.Insts.CoreDefaultDefault.default
  step*

theorem acknowledge (h : fecs.Header) (n : U32) :
    fecs.acknowledge h n ⦃ r =>
      (r ≠ .None ↔ h.get.val < n.val ∧ h.put.val < n.val ∧ h.get.val ≠ h.put.val) ∧
      ∀ i d v, r = .Some (i,d,v) → d = h.dropped ∧ v = h.var_dropped ∧
        i.val = (if h.get.val + 1 = n.val then 0 else h.get.val+1) ⦄ := by
  have next : fecs.next h.get h.put n ⦃ r =>
      (r ≠ .None ↔ h.get.val < n.val ∧ h.put.val < n.val ∧ h.get.val ≠ h.put.val) ∧
      ∀ i, r = .Some i → i.val = (if h.get.val + 1 = n.val then 0 else h.get.val+1) ⦄ := by
    unfold fecs.next
    step*; simp_all [global_simps]; scalar_tac
  unfold fecs.acknowledge
  apply spec_bind next
  intro r hr
  cases r <;> simp_all

theorem span (g a n : U64) (o : Bool) :
    pma.span g a n o ⦃ r =>
      (r = .None ↔ o ∨ n.val ≤ g.val ∨ n.val < a.val) ∧
      ∀ x y t, r = .Some (x,y,t) → x.val = min a.val (n.val-g.val) ∧
        y.val = a.val-x.val ∧ t.val = (if g.val+a.val < n.val then g.val+a.val else y.val) ⦄ := by
  unfold pma.span
  cases o <;> step* <;> simp_all [global_simps] <;> scalar_tac

theorem offer (h t n : U64) :
    ring.offer h t n ⦃ r => (r.2 = false ↔ 2 ≤ n.val ∧ h.val+n.val < 2^64 ∧
      t.val ≤ h.val ∧ h.val < t.val+n.val) ∧ r.1.val + r.2.toNat = h.val+1 ⦄ := by
  unfold ring.offer
  step* <;> simp_all [global_simps,U64.rMax] <;> scalar_tac

theorem take (h t n : U64) :
    ring.take h t n ⦃ r => (r.1 ≠ t ↔ 2 ≤ n.val ∧ t.val < h.val ∧ t.val+n.val < 2^64) ∧
      (r.1 = t → r.2.val = 0) ∧ (r.1 ≠ t → r.1.val = t.val+1 ∧ r.2.val = t.val+n.val) ⦄ := by
  unfold ring.take
  step* <;> simp_all [global_simps,U64.rMax] <;> scalar_tac

theorem push (s : correlation.Stack) (k : Usize) (v : U64)
    (bound : s.used.val ≤ 64) (link : s.free.val ≤ s.used.val) :
    s.push k v ⦃ r =>
      (r.1.val = 0 ↔ 0 < k.val ∧ k.val < 6 ∧ (s.free.val ≠ 0 ∨ s.used.val < 64)) ∧
      (r.1.val = 12 ↔ 0 < k.val ∧ k.val < 6 ∧ s.free.val = 0 ∧ s.used.val = 64) ∧
      (r.1.val ≠ 0 → r.2 = s) ⦄ := by
  by_cases domain : 0 < k.val ∧ k.val < 6
  · by_cases free : s.free.val = 0
    · have hf : s.free = 0#u8 := by scalar_tac
      by_cases room : s.used.val < 64
      · apply spec_mono (StackProof.fresh s k v domain room hf)
        intro r h
        simp [h.1,domain,room]; omega
      · apply spec_mono (ActivityProof.overflow s k v (by scalar_tac) hf domain)
        intro r h
        simp [h.1,h.2,domain,free,room,global_simps]; omega
    · apply spec_mono (StackProof.reuse s k v domain ⟨by omega,link⟩ bound)
      intro r h
      simp [h.1,domain,free]
  · apply spec_mono (StackProof.invalid s k v domain)
    intro r h
    simp [h,global_simps]; omega

theorem header (c : activity.Cursor) :
    c.check ⦃ rc => rc.val = 0 ↔ c.pos.val % 8 = 0 ∧ c.pos.val+4 ≤ c.len.val ⦄ := by
  have readable : activity.readable c.pos c.len ⦃ b =>
      b = true ↔ c.pos.val % 8 = 0 ∧ c.pos.val+4 ≤ c.len.val ⦄ := by
    unfold activity.readable
    step*
  obtain ⟨b,eq,h⟩ := spec_imp_exists readable
  unfold activity.Cursor.check
  cases b <;> simp [eq] <;> split_ifs <;> simp_all [global_simps]

theorem advance (p l n : Usize) :
    activity.advance p l n ⦃ e => e.val ≠ 0 ↔
      p.val % 8 = 0 ∧ n.val ≠ 0 ∧ n.val % 8 = 0 ∧ p.val+n.val ≤ l.val ⦄ := by
  unfold activity.advance
  step*; simp_all [global_simps]; scalar_tac

theorem decode (c : activity.Cursor) (k p : U32) :
    (do let n ← activity.size k p
        let (rc,t) ← c.consume k p
        ok (n,rc,t)) ⦃ r =>
          (r.2.1.val ≠ 21 ↔ c.pos.val % 8 = 0 ∧ r.1.val ≠ 0 ∧ c.pos.val+r.1.val ≤ c.len.val) ∧
          (r.2.1.val = 21 → r.2.2 = c) ⦄ := by
  obtain ⟨n,hn,_,align⟩ := spec_imp_exists (ActivityProof.sizes k p)
  simp [activity.Cursor.consume,activity.cursor,hn]
  apply spec_bind (advance _ _ _)
  intro e he
  cases hs : c.skip <;> split <;> simp_all [global_simps]

def allowed (p : pma.ChipProfile) (r : pma.RegOp) :=
  ProtocolProof.valid p r ∧ r.hi = 0#u32 ∧ r.mask_hi = 0#u32 ∧
    (r.op = 0#u8 ∨ r.value &&& (~~~ r.mask) = 0#u32)

@[local step] theorem reg (p : pma.ChipProfile) (r : pma.RegOp) :
    pma.valid p r ⦃ b => b = true ↔ allowed p r ⦄ := by
  unfold pma.valid allowed ProtocolProof.valid
  split <;> step*

def prefixOK (p : pma.ChipProfile) (s : Slice pma.RegOp) (i : Nat) :=
  ∀ j (hj : j < s.val.length), j < i → allowed p s.val[j]

@[local step] theorem scan (p : pma.ChipProfile) (s : Slice pma.RegOp) :
    pma.validate_loop p s true 0#usize ⦃ b => b = true ↔ prefixOK p s s.val.length ⦄ := by
  unfold pma.validate_loop
  apply loop.spec_decr_nat (fun r => s.val.length - r.2.val)
    (fun r => r.2.val ≤ s.val.length ∧ (r.1 = true ↔ prefixOK p s r.2.val))
  · rintro ⟨b,i⟩ hi
    unfold pma.validate_loop.body CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
    step* <;> unfold prefixOK at * <;> simp_all <;> grind
  · simp [prefixOK]

theorem validate (p : pma.ChipProfile) (s : Slice pma.RegOp) :
    pma.validate p s ⦃ b => b = true ↔
      0 < s.val.length ∧ s.val.length ≤ 124 ∧ prefixOK p s s.val.length ⦄ := by
  unfold pma.validate CoreModels.core.slice.Slice.is_empty CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  step*

theorem region (base n : Usize) :
    activity.region base n ⦃ b => b = true ↔ base.val ≠ 0 ∧ base.val % 8 = 0 ∧
      n ≤ IScalar.hcast .Usize core.num.Isize.MAX ∧ base.val+n.val < Usize.size ⦄ := by
  unfold activity.region
  step*; simp_all [global_simps,show ∀ x : Nat, x &&& 7 = x % 8 from fun x => Nat.and_two_pow_sub_one_eq_mod x 3]
  scalar_tac

end Completeness

theorem Completeness.sampling_family (a : U32) :
    pma.sampling_register_family a ⦃ r =>
      (r = .Some false ↔ a.val = 320 ∨ a.val = 352 ∨ a.val = 368 ∨ a.val = 384 ∨ a.val = 400) ∧
      (r = .Some true ↔ a.val = 416 ∨ a.val = 432) ⦄ := by
  unfold pma.sampling_register_family pma.register_family
  split <;> (try split) <;> simp_all [global_simps,
    show (320#32#uscalar : U32).val = 320 by rfl,
    show (352#32#uscalar : U32).val = 352 by rfl,
    show (368#32#uscalar : U32).val = 368 by rfl,
    show (384#32#uscalar : U32).val = 384 by rfl,
    show (400#32#uscalar : U32).val = 400 by rfl,
    show (416#32#uscalar : U32).val = 416 by rfl,
    show (432#32#uscalar : U32).val = 432 by rfl]

namespace Completeness

theorem chip_classification (a i : U32) :
    (∃! n, activity.chip_id_from_rm a i = ok n ∧ n.val ≤ 39) ∧
    (∃! n, activity.chip_id_from_cc a i = ok n ∧ n.val ≤ 39) := by
  obtain ⟨r,hr,br⟩ := spec_imp_exists (ActivityProof.rm_total a i)
  obtain ⟨c,hc,bc⟩ := spec_imp_exists (ActivityProof.cc_total a i)
  simp [hr,hc,br,bc,ExistsUnique]

theorem recycled (last id : U32) (key : U64) (live : id.val ≤ last.val)
    (room : last.val < 4294967294) (valid : key ≠ 0#u64) :
    (do let retired ← activity.lookup_handle key key 0#u32
        let fresh ← activity.next_handle last
        let hit ← activity.lookup_handle key key fresh
        ok (retired,hit)) ⦃ p => p.1.val = 0 ∧ id.val < p.2.val ⦄ := by
  obtain ⟨n,hn,hz,hs⟩ := spec_imp_exists (ActivityProof.fresh last id.val)
  have pos := hs (by omega)
  simp [activity.lookup_handle,hn,valid,global_simps]
  omega

end Completeness

namespace Completeness

-- The adapter serializes changes to a key and publishes a successful counter
-- update once. The relation permits arbitrary removals and pointer reuse.
def distinctHandles (live : U64 → U32) (last : U32) : Prop :=
  (∀ key, (live key).val ≤ last.val) ∧
  ∀ a b, (live a).val ≠ 0 → live a = live b → a = b

theorem insert_handle (live : U64 → U32) (key : U64) (last : U32)
    (inv : distinctHandles live last) (valid : key ≠ 0#u64) (room : last.val < 4294967294) :
    activity.next_handle last ⦃ n =>
      distinctHandles (fun k => if k = key then n else live k) n ∧
      activity.lookup_handle key key n = ok n ∧ n.val ≠ 0 ⦄ := by
  refine spec_mono (ActivityProof.fresh last last.val) ?_
  intro n h
  have nz : n.val ≠ 0 := by omega
  have gt := (h.2 nz).1
  have diff (k : U64) : live k ≠ n := by
    have le := inv.1 k
    intro eq
    rw [eq] at le
    omega
  refine ⟨⟨?_,?_⟩,by simp [activity.lookup_handle,valid],nz⟩
  · intro k
    have := inv.1 k
    dsimp only
    split <;> omega
  · intro a b
    dsimp only
    split_ifs <;> grind [distinctHandles]

theorem remove_handle (live : U64 → U32) (key : U64) (last : U32)
    (inv : distinctHandles live last) :
    distinctHandles (fun k => if k = key then 0#u32 else live k) last := by
  constructor
  · intro k
    dsimp only
    split
    · exact Nat.zero_le _
    · exact inv.1 k
  · intro a b
    dsimp only
    split_ifs <;> simp_all [distinctHandles,global_simps]; grind

namespace Completeness

theorem graph_step (s : Slice U32) (n rank budget : Usize) (len : n.val = s.val.length) :
    (do let enabled ← graph.scale.per_node n budget
        let span ← graph.scale.bracket rank n rank budget
        let node ← graph.ready_words s
        ok (enabled,span,node)) ⦃ r => ∀ x y z i, r = (true,.Some (x,y,z),.Some i) →
          ∃ h : i.val < s.val.length, s.val[i.val]'h = 0#u32 ∧
            z.val < 3*n.val ∧ n.val ≤ 4096 ∧ n.val ≤ budget.val ⦄ := by
  apply spec_bind (GraphScale.eligible n budget)
  intro b hb
  apply spec_bind (GraphScale.bracket rank n rank budget)
  intro a ha
  apply spec_bind (GraphScale.ready s)
  intro c hc
  rw [spec_ok]
  rintro x y z i h
  cases h
  obtain ⟨hi,hbound,hz⟩ := hc i rfl
  exact ⟨hi,hz,(ha.2 x y z rfl).2.2.2.1,by omega,((hb.mp rfl).2.1)⟩

theorem prepared_release (v : U16) (base : U64) (slot : Usize) (hi ctrl : U32) :
    hw_stamp.qmd_prepare_slot v base slot hi ctrl ⦃ r => ∀ p lo h c,
      r = .Some (p,lo,h,c) → p.val = base.val + slot.val * 32 + 8 ∧
        ∃ e : U64, e.val = p.val + 8 ∧ e ≠ 0#u64 ∧ e &&& 15#u64 = 0#u64 ⦄ := by
  apply spec_mono (HwStampProof.prepare_slot v base slot hi ctrl)
  intro r hr p lo h c eq
  obtain ⟨_,_,hp,e,he,_,rel⟩ := hr p lo h c eq
  have safe := HwStampProof.qmd_release_control v e hi ctrl lo h c rel
  exact ⟨hp,e,he,safe.1,safe.2.1⟩

end Completeness
