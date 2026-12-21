import RuptiCore.Verification.Concurrency
import RuptiCore.Proofs.Dispatch

namespace NonDestruction
open WeakMemory MemorySafety

-- Access checks operate on live regions supplied by the caller. The
-- loader owns ELF parsing, symbol identity and lifetime of pinned targets.
structure Spatial : Prop where
  bytes : ∀ {r o n a w}, Check r o n a w → ∀ {i}, i < n →
    Contains r (r.base+o+i) ∧ r.base+o+i < 2^64 ∧ (r.base+o)%a = 0
  frame : ∀ (rs : RegionMap) i j m src o n a x, (i ≠ j ∨ j = .code) →
    Contains (rs.get j) x → store m (rs.get i) o n a src x = m x
  reject : ∀ m src r o n a, ¬Check r o n a true → store m r o n a src = m
  loader : ∀ (l : LoaderSafety.Lookup) p, LoaderSafety.resolve l = some p →
    l.pinned p ∧ (l.next = some p ∨ (l.next = none ∧ l.localHandle = some p))
  loan : ∀ k r (regions : RegionMap) id, Redlines.Rely k r → Redlines.safeCallback r regions id →
    ∀ x j, j ≠ .output id → Contains (regions.get j) x → ¬r.changed x

open Aeneas Aeneas.Std RustM WP rupti_core

structure Validators : Prop where
  api : ∀ (c : activity.Cursor), c.check ⦃ rc =>
    rc.val = 0 ↔ c.pos.val % 8 = 0 ∧ c.pos.val+4 ≤ c.len.val ⦄
  cursor : ∀ (c : activity.Cursor) k p,
    (do let n ← activity.size k p
        let (rc,t) ← c.consume k p
        ok (n,rc,t)) ⦃ r =>
      (r.2.1.val ≠ 21 ↔ c.pos.val % 8 = 0 ∧ r.1.val ≠ 0 ∧ c.pos.val+r.1.val ≤ c.len.val) ∧
      (r.2.1.val = 21 → r.2.2 = c) ⦄
  buffer : ∀ (s : activity.Buffer) (n : Usize) (b : Nat),
    b%8 = 0 → s.used.val%8 = 0 → b+s.capacity.val < 2^64 →
    s.reserve n ⦃ r => (r.1 = false → r.2 = s) ∧ (r.1 = true →
      (b+s.used.val)%8 = 0 ∧ b+s.used.val+n.val ≤ b+s.capacity.val ∧ b+s.used.val+n.val < 2^64) ⦄
  batch : ∀ k : Nat, k ≤ 5 → 24*k+40 ≤ 160 ∧ (24*k+40)%8 = 0 ∧
    ∀ j, j < k → 24*j+24 ≤ 24*k
  ioctl : ∀ (r : rm_proto.Read) c o p n,
    r.frame c o p n ⦃ out => ∀ f, out = .Some f →
      f.client = c ∧ f.object = o ∧ f.params = p ∧ f.flags = 0#u32 ∧
      f.size.val = n.val ∧ RmProof.allowed f.cmd.val n.val ∧
      p.val ≠ 0 ∧ p.val+n.val ≤ 2^64 ⦄
  registers : ∀ p s, pma.validate p s ⦃ b => b = true ↔
    0 < s.val.length ∧ s.val.length ≤ 124 ∧ Completeness.prefixOK p s s.val.length ⦄
  fecs : ∀ g p n, fecs.next g p n ⦃ r =>
    (r = .None ↔ g.val ≥ n.val ∨ p.val ≥ n.val ∨ g.val = p.val) ∧
    ∀ i, r = .Some i → i.val < n.val ∧
      DmaProof.distance i.val p.val n.val + 1 = DmaProof.distance g.val p.val n.val ⦄
  span : ∀ g a n o, pma.span g a n o ⦃ r =>
    (r = .None ↔ o ∨ n.val ≤ g.val ∨ n.val < a.val) ∧
    ∀ x y t, r = .Some (x,y,t) → x.val = min a.val (n.val-g.val) ∧
      y.val = a.val-x.val ∧ t.val = (if g.val+a.val < n.val then g.val+a.val else y.val) ⦄
  graph : ∀ i n u b, graph.bracket i n u b ⦃ r =>
    r = .None ↔ n.val ≤ i.val ∨ 32 < n.val ∨ b.val ≤ u.val ∨ n.val ≤ u.val ⦄
  ring : ∀ h t n, ring.offer h t n ⦃ r =>
    (r.2 = false ↔ 2 ≤ n.val ∧ h.val+n.val < 2^64 ∧ t.val ≤ h.val ∧ h.val < t.val+n.val) ∧
    r.1.val + r.2.toNat = h.val+1 ⦄

structure Preservation : Prop where
  trace : ∀ xs s, Refinement.Invariant s → Refinement.run xs s ⦃ out =>
    Refinement.Refines s xs out.1 out.2 ∧ Refinement.Invariant out.2 ∧ Refinement.Progress s out.2 ⦄
  disabled : ∀ x o p i c, graph.route x o p i false c ⦃ r => r.val = 0 ⦄
  detached : ∀ driver, activity.site_mask 0#u64 driver false false false ⦃ r => r.val = 0 ⦄
  fork : ∀ a b x y, a ≠ b → graph.owned a b x y ⦃ r => r = false ⦄
  overflow : ∀ h t n : U64, n.val ≤ h.val-t.val → ring.offer h t n ⦃ r => r = (h,true) ⦄
  errno : ∀ s pre post real, (Redlines.around s pre post real).errno = real s.errno ∧
    (Redlines.around s pre post id).errno = s.errno
  signals : ∀ s xs, List.foldl Redlines.step (Redlines.guard s) xs =
    (xs.filter (fun op => match op with | .asyncSignal => false | _ => true)).foldl
      Redlines.step (Redlines.guard s)
  child : ∀ xs effects, (Request.fork :: xs).foldl childStep (false,effects) = (true,effects)

structure Concurrent {E : Type} (g : Graph E) (m : Arch) : Prop where
  exclusive : ∀ (c : Cursor g) x y, c.cas x → c.cas y →
    g.loc x = g.loc y → g.val x = g.val y → x = y
  words : ∀ n (s : WeakMemory.Ring g n) p i, s.loaded p i →
    order g m (s.put p i) (s.get p i) ∧ g.rf (s.put p i) (s.get p i) ∧
    g.input (s.get p i) = g.val (s.put p i)
  conflicts : ∀ n (s : WeakMemory.Ring g n) p q i, s.loaded p i → s.written q i → q%n = p%n →
    order g m (s.put q i) (s.get p i) ∨ order g m (s.get p i) (s.put q i)
  writers : ∀ n (s : WeakMemory.Ring g n) p q i, s.written q i → q%n = p%n → p < q →
    order g m (s.put p i) (s.put q i)
  reuse : ∀ n (s : WeakMemory.Ring g n) p q i, q%n = p%n → p < q → s.written q i →
    s.loaded p i ∧ order g m (s.get p i) (s.put q i)
  dma : ∀ (d : DMA g) j, d.first ≤ j → j < d.first+d.consumed →
    j < d.put ∧ g.input (d.load j) = g.val (d.data j) ∧
    ∀ k, d.live k → j < k → k % d.size = j % d.size → order g m (d.load j) (d.data k)
  pma : ∀ (d : DMA g) (get avail size : U64) (overflow : Bool),
    size.val = d.size → get.val = d.first % d.size → avail.val = d.put - d.first →
    pma.span get avail size overflow ⦃ r => ∀ x y t, r = .Some (x,y,t) →
      overflow = false ∧ get.val+x.val ≤ size.val ∧ y.val ≤ size.val ∧
      x.val+y.val = avail.val ∧ ∀ i, i < d.consumed →
        i < x.val+y.val ∧ d.first+i < d.put ∧
        g.input (d.load (d.first+i)) = g.val (d.data (d.first+i)) ∧
        ∀ k, d.live k → d.first+i < k → k % d.size = (d.first+i) % d.size →
          order g m (d.load (d.first+i)) (d.data k) ⦄
  teardown : ∀ s a b t, History g a s → t ∈ s.active → rmw g a b →
    s.finalizing = false ∧ g.input b ≠ 0
  cleanup : ∀ x a b c y, po g x a → g.rel a → Sequence g a b → rmw g b c →
    g.acq c → po g c y → order g m x y

theorem universal_non_destruction :
    Spatial ∧ Validators ∧ Preservation ∧
    ∀ (E : Type) (g : Graph E) (m : Arch), Valid g m → Concurrent g m := by
  refine ⟨⟨spatial,frame,?_,LoaderSafety.pinned_target,?_⟩,
    ⟨Completeness.header,Completeness.decode,buffer,batch,RmProof.framing,
      Completeness.validate,DmaProof.next,Completeness.span,?_,Completeness.offer⟩,
    ⟨Refinement.trace,?_,?_,DmaProof.fork,?_,Redlines.host_errno,interrupts,forked⟩,?_⟩
  · intro m src r o n a bad; simp [store,bad]
  · exact fun _ _ _ _ ok loan _ _ => Redlines.callback_isolation ok loan
  · intro i n u b; unfold graph.bracket; step*
  · intro x o p i c; unfold graph.route; step*
  · intro d; apply spec_mono (RecordProof.mask 0#u64 d false false false)
    intro r h; simp [h (by decide) (by decide) (by decide)]
  · exact LifecycleProof.reject
  · intro E g m v
    exact ⟨oneClaim v,fun _ s _ _ r => ⟨(publication v s r).2,payload v s r⟩,
      fun _ s _ _ _ => conflict v s,fun _ s _ _ _ => WeakMemory.writers v s,
      fun _ s _ _ _ => later v s,fun d _ => dmaRead v d,
      pmaBytes v,fun _ _ _ _ => noReclaim v,fun _ _ _ _ _ => reclaimOrder m⟩

end NonDestruction
