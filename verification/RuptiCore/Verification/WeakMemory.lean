import RuptiCore.Proofs.TimelineProof
import RuptiCore.Proofs.Concurrency
import RuptiCore.Proofs.Redlines

namespace WeakMemory

abbrev ThreadId := Nat
inductive Arch where | rc11 | armv8
variable {E : Type}

-- E indexes the actual events, with no bound on the number of threads or events.
structure Graph (E : Type) where
  thread : E → ThreadId
  stamp : E → Nat
  loc : E → Nat
  input : E → Nat
  val : E → Nat
  write : E → Prop
  read : E → Prop
  rel : E → Prop
  acq : E → Prop
  dmb : E → Prop
  dma : E → Prop
  rf : E → E → Prop
  co : E → E → Prop

variable (g : Graph E)
def po (a b : E) := g.thread a = g.thread b ∧ g.stamp a < g.stamp b
def rmw (g : Graph E) (a b : E) := g.rf a b ∧ g.co a b ∧ ∀ z, g.co a z → ¬g.co z b

-- Release sequences consist entirely of atomic modifications to users.
inductive Sequence (g : Graph E) (a : E) : E → Prop where
  | head : Sequence g a a
  | next {b c} : Sequence g a b → rmw g b c → Sequence g a c

def directSync (a b : E) := (∃ w, Sequence g a w ∧ g.rf w b) ∧ g.rel a ∧ g.acq b
def fenceSync (a b : E) := g.rel a ∧ ∃ r, g.rf a r ∧ po g r b ∧ (g.dmb b ∨ g.dma b)
def sw (a b : E) := directSync g a b ∨ fenceSync g a b
def fr (r w : E) := ∃ a, g.rf a r ∧ g.co a w
def hb := Relation.TransGen (fun a b => po g a b ∨ sw g a b)
def barrier (a b : E) := po g a b ∧
  (g.rel b ∨ g.acq a ∨ (g.dmb a ∨ g.dma a) ∨ ∃ f, po g a f ∧ po g f b ∧ (g.dmb f ∨ g.dma f))
def obs (a b : E) := g.thread a ≠ g.thread b ∧ (g.rf a b ∨ g.co a b ∨ fr g a b)
def ob := Relation.TransGen (fun a b => barrier g a b ∨ obs g a b ∨ sw g a b)
def order : Arch → E → E → Prop
  | .rc11 => hb g
  | .armv8 => ob g

-- Common coherence obligations. For ARM these are the coherent-memory
-- interface at the mapped release/acquire operations, including local rf.
structure Valid (m : Arch) : Prop where
  source : ∀ {r}, g.read r → ∃ w, g.rf w r
  typed : ∀ {w r}, g.rf w r → g.write w ∧ g.read r ∧ g.loc w = g.loc r ∧ g.val w = g.input r
  unique : ∀ {a b r}, g.rf a r → g.rf b r → a = b
  localRF : ∀ {w r}, g.rf w r → g.thread w = g.thread r → po g w r
  strict : ∀ a, ¬g.co a a
  trans : ∀ {a b c}, g.co a b → g.co b c → g.co a c
  location : ∀ {a b}, g.co a b → g.write a ∧ g.write b ∧ g.loc a = g.loc b
  total : ∀ {a b}, g.write a → g.write b → g.loc a = g.loc b → a ≠ b → g.co a b ∨ g.co b a
  causal : m = .rc11 → ∀ a, ¬ Relation.TransGen (fun x y => po g x y ∨ g.rf x y) a a
  acyclic : ∀ a, ¬ order g m a a
  poLoc : ∀ {a b}, po g a b → ¬g.co b a
  ww : ∀ {a b}, order g m a b → ¬g.co b a
  rw : ∀ {r w}, order g m r w → ¬g.rf w r
  wr : ∀ {w r}, order g m w r → ¬fr g r w

variable {g} {m : Arch} {a b c : E}

theorem concat (ab : order g m a b) (bc : order g m b c) : order g m a c := by
  cases m <;> exact Relation.TransGen.trans ab bc

theorem fenced (m : Arch) (h : barrier g a b) : order g m a b := by
  cases m
  · exact Relation.TransGen.single (.inl h.1)
  · exact Relation.TransGen.single (.inl h)

theorem sync (m : Arch) (h : sw g a b) : order g m a b := by
  cases m
  · exact Relation.TransGen.single (.inr h)
  · exact Relation.TransGen.single (.inr (.inr h))

theorem message (m : Arch) {s r : E} (before : po g a s) (seen : directSync g s r)
    (after : po g r b) : order g m a b :=
  concat (fenced m ⟨before,.inl seen.2.1⟩)
    (concat (sync m (.inl seen)) (fenced m ⟨after,.inr (.inl seen.2.2)⟩))

theorem exactRead (v : Valid g m) (wr : order g m a b) (rd : g.read b)
    (others : ∀ w, g.rf w b → w = a ∨ g.co w a ∨ order g m b w) :
    g.rf a b ∧ g.input b = g.val a := by
  obtain ⟨w,h⟩ := v.source rd
  rcases others w h with eq | old | later
  · subst w; exact ⟨h,(v.typed h).2.2.2.symm⟩
  · exact (v.wr wr ⟨w,h,old⟩).elim
  · exact (v.rw later h).elim

section
open Aeneas Aeneas.Std RustM WP rupti_core

-- Successful native CAS, with the sampled sequence and the two Rust outputs.
def Issued (push : Bool) (n p seq after stamp : Nat) : Prop :=
  ∃ h t cap s next free : U64, ring.claim push h t cap s = ok (.Some (next,free)) ∧
    cap.val = n ∧ (if push then h.val else t.val) = p ∧ s.val = seq ∧
    next.val = after ∧ free.val = stamp

theorem Issued.result {b n p s a f} (call : Issued b n p s a f) :
    2 ≤ n ∧ p+n < 2^64 ∧ a = p+1 ∧
    (if b then f = p+1 ∧ (n ≤ p → s = p) else f = p+n ∧ s = p+1) := by
  obtain ⟨h,t,cap,seq,x,y,eq,rfl,rfl,rfl,rfl,rfl⟩ := call
  have spec := Concurrency.reserve b h t cap seq
  rw [eq] at spec
  obtain ⟨size,room,next,rest⟩ := (spec_ok _).mp spec x y rfl
  refine ⟨size,room,next,?_⟩
  cases b <;> simp at * <;> grind

-- The adapter translates the two sequence tags into event labels.
def Tagged (g : Graph E) (push : Bool) (read store : E) : Prop :=
  ∃ a c w r : U8, ring.orders push = ok (a,c,w,r) ∧
    (a.val = 1 → g.acq read) ∧ (r.val = 2 → g.rel store)

theorem Tagged.labels {b x y} (h : Tagged g b x y) : g.acq x ∧ g.rel y := by
  obtain ⟨a,c,w,r,eq,acq,rel⟩ := h
  have spec : ring.orders b ⦃ z => z.1.val = 1 ∧ z.2.2.2.val = 2 ⦄ := by
    rw [Concurrency.tags]; exact (spec_ok _).mpr ⟨rfl,rfl⟩
  rw [eq] at spec
  obtain ⟨first,last⟩ := (spec_ok _).mp spec
  exact ⟨acq first,rel last⟩

end

-- Successful atomic increments read their immediate co predecessor.
structure Cursor (g : Graph E) where
  cas : E → Prop
  pred : E → E
  atomic : ∀ {e}, cas e → g.rf (pred e) e ∧ g.co (pred e) e ∧
    ∀ z, g.co (pred e) z → ¬g.co z e
  init : E
  zero : g.val init = 0
  cold : ∀ {e}, cas e → ¬g.co e init
  issued : ∀ {x}, cas x → (∃ b n s f, Issued b n (g.val (pred x)) s (g.val x) f) ∧
    (pred x = init ∨ cas (pred x))

theorem Cursor.step (c : Cursor g) {x} (hx : c.cas x) :
    g.val x = g.val (c.pred x) + 1 ∧ (c.pred x = c.init ∨ c.cas (c.pred x)) := by
  obtain ⟨⟨_,_,_,_,run⟩,prev⟩ := c.issued hx
  exact ⟨run.result.2.2.1,prev⟩

theorem oneClaim (v : Valid g m) (c : Cursor g) (x y : E) (hx : c.cas x) (hy : c.cas y)
    (same : g.loc x = g.loc y) (ticket : g.val x = g.val y) : x = y := by
  obtain ⟨incX,preX⟩ := c.step hx
  obtain ⟨incY,preY⟩ := c.step hy
  obtain ⟨rx,cx,ax⟩ := c.atomic hx
  obtain ⟨ry,cy,ay⟩ := c.atomic hy
  have loc := ((v.location cx).2.2.trans same).trans (v.location cy).2.2.symm
  have eq : c.pred x = c.pred y := by
    have zero := c.zero
    rcases preX with ix|px <;> rcases preY with iy|py
    · exact ix.trans iy.symm
    · rw [ix] at incX; have := (c.step py).1; omega
    · rw [iy] at incY; have := (c.step px).1; omega
    · exact oneClaim v c _ _ px py loc (by omega)
  by_contra ne
  rcases v.total (v.location cx).2.1 (v.location cy).2.1 same ne with lt|gt
  · exact ay x (eq ▸ cx) lt
  · exact ax y (eq.symm ▸ cy) gt
termination_by g.val x
decreasing_by omega

-- Walk the modification order backwards using only the RMW predecessor
-- and the step proved above. No increasing-ticket premise is needed.
theorem cursorOrder (v : Valid g m) (c : Cursor g) (x y : E)
    (hx : c.cas x) (hy : c.cas y) (co : g.co x y) : g.val x < g.val y := by
  obtain ⟨inc,prev⟩ := c.step hy
  obtain ⟨_,edge,imm⟩ := c.atomic hy
  by_cases eq : x = c.pred y
  · rw [eq,inc]; omega
  have same := (v.location co).2.2.trans (v.location edge).2.2.symm
  have earlier := (v.total (v.location co).1 (v.location edge).1 same eq).resolve_right
    (fun later => imm x later co)
  rcases prev with init|prev
  · exact (c.cold hx (init ▸ earlier)).elim
  · have := cursorOrder v c x _ hx prev earlier
    omega
termination_by g.val y
decreasing_by omega

theorem fifo (v : Valid g m) (c : Cursor g) (x y : E)
    (hx : c.cas x) (hy : c.cas y) (same : g.loc x = g.loc y)
    (before : po g x y) : g.val x < g.val y := by
  have ne : x ≠ y := by intro eq; subst y; exact Nat.lt_irrefl _ before.2
  have wx := (v.location (c.atomic hx).2.1).2.1
  have wy := (v.location (c.atomic hy).2.1).2.1
  exact cursorOrder v c x y hx hy ((v.total wx wy same ne).resolve_right (v.poLoc before))

-- A projection of one cold ring lifetime. Partial producers and consumers
-- count only the words actually touched. Slot sequence sources range over
-- the initializer, release publications and release frees at that address.
structure Ring (g : Graph E) (n : Nat) where
  cap : 2 ≤ n
  put : Nat → Fin 8 → E
  get : Nat → Fin 8 → E
  written : Nat → Fin 8 → Prop
  loaded : Nat → Fin 8 → Prop
  publish : Nat → E
  ready : Nat → E
  free : Nat → E
  reuse : Nat → E
  published : Nat → Prop
  freed : Nat → Prop
  stores : ∀ {p}, published p → ∀ i, written p i ∧ po g (put p i) (publish p)
  loads : ∀ {p}, freed p → ∀ i, loaded p i ∧ po g (get p i) (free p)
  head : Cursor g
  tail : Cursor g
  headCAS : Nat → E
  tailCAS : Nat → E
  headEvent : ∀ {p i}, written p i → head.cas (headCAS p) ∧ g.input (headCAS p) = p
  tailEvent : ∀ {p i}, loaded p i → tail.cas (tailCAS p) ∧ g.input (tailCAS p) = p
  -- A partial operation records its computed stamp even before the store.
  putStamp : Nat → Nat
  getStamp : Nat → Nat
  push : ∀ {p i}, written p i → g.write (put p i) ∧ po g (reuse p) (put p i) ∧
    g.read (reuse p) ∧ Issued true n p (g.input (reuse p)) (g.val (headCAS p)) (putStamp p)
  pop : ∀ {p i}, loaded p i → g.read (get p i) ∧ po g (ready p) (get p i) ∧
    g.read (ready p) ∧ Issued false n p (g.input (ready p)) (g.val (tailCAS p)) (getStamp p)
  putTags : ∀ {p i}, written p i → Tagged g true (reuse p) (publish p)
  getTags : ∀ {p i}, loaded p i → Tagged g false (ready p) (free p)
  posted : ∀ {p}, published p → g.val (publish p) = putStamp p
  retired : ∀ {p}, freed p → g.val (free p) = getStamp p
  sources : ∀ p w r, (r = ready p ∨ r = reuse p) → g.rf w r →
    g.val w = 2^64-1 ∨ (∃ q, q%n = p%n ∧ published q ∧ w = publish q) ∨
      (∃ q, q%n = p%n ∧ freed q ∧ w = free q)
  slot : ∀ p q i, p%n = q%n → g.loc (put p i) = g.loc (put q i)
  word : ∀ {p i w}, loaded p i → g.rf w (get p i) →
    g.co w (put p i) ∨ ∃ q, q%n = p%n ∧ written q i ∧ w = put q i

theorem Ring.producer {n p i} (s : Ring g n) (h : s.written p i) :
    g.write (s.put p i) ∧ po g (s.reuse p) (s.put p i) ∧
    (n ≤ p → g.input (s.reuse p) = p ∧ g.read (s.reuse p)) := by
  obtain ⟨w,o,r,call⟩ := s.push h
  have spec := call.result.2.2.2
  simp only [ite_true] at spec
  exact ⟨w,o,fun le => ⟨spec.2 le,r⟩⟩

theorem Ring.nowrap {n p i} (s : Ring g n) (h : s.written p i) : p+n < 2^64 :=
  (s.push h).2.2.2.result.2.1

theorem Ring.consumer {n p i} (s : Ring g n) (h : s.loaded p i) :
    g.read (s.get p i) ∧ po g (s.ready p) (s.get p i) ∧
    g.input (s.ready p) = p+1 ∧ g.read (s.ready p) ∧ p+n < 2^64 := by
  obtain ⟨w,o,r,call⟩ := s.pop h
  have spec := call.result
  simp at spec
  exact ⟨w,o,spec.2.2.2.2,r,spec.2.1⟩

theorem Ring.seq {n} (s : Ring g n) (p : Nat) (w r : E)
    (atSlot : (r = s.ready p ∧ ∃ i, s.loaded p i) ∨ (r = s.reuse p ∧ ∃ i, s.written p i)) (rf : g.rf w r) :
    g.val w = 2^64-1 ∨
    (∃ q, q%n = p%n ∧ g.val w = q+1 ∧ s.published q ∧ w = s.publish q ∧ g.rel w ∧ g.acq r) ∨
    (∃ q, q%n = p%n ∧ g.val w = q+n ∧ s.freed q ∧ w = s.free q ∧ g.rel w ∧ g.acq r) := by
  have acq : g.acq r := by
    rcases atSlot with ⟨rfl,_,read⟩|⟨rfl,_,write⟩
    · exact (s.getTags read).labels.1
    · exact (s.putTags write).labels.1
  rcases s.sources p w r (atSlot.imp And.left And.left) rf with init|⟨q,same,pub,rfl⟩|⟨q,same,done,rfl⟩
  · exact .inl init
  · have spec := (s.push (s.stores pub 0).1).2.2.2.result.2.2.2
    simp at spec
    exact .inr (.inl ⟨q,same,(s.posted pub).trans spec.1,pub,rfl,(s.putTags (s.stores pub 0).1).labels.2,acq⟩)
  · have spec := (s.pop (s.loads done 0).1).2.2.2.result.2.2.2
    simp at spec
    exact .inr (.inr ⟨q,same,(s.retired done).trans spec.1,done,rfl,(s.getTags (s.loads done 0).1).labels.2,acq⟩)

variable {n p q : Nat} {i : Fin 8} (v : Valid g m) (s : Ring g n)
include v

theorem writerFIFO (first : s.written p i) (second : s.written q i)
    (same : g.loc (s.headCAS p) = g.loc (s.headCAS q))
    (before : po g (s.headCAS p) (s.headCAS q)) : p < q := by
  have h := fifo v s.head _ _ (s.headEvent first).1 (s.headEvent second).1 same before
  rw [(s.push first).2.2.2.result.2.2.1,(s.push second).2.2.2.result.2.2.1] at h
  omega

theorem publication (read : s.loaded p i) :
    s.written p i ∧ order g m (s.put p i) (s.get p i) := by
  obtain ⟨_,after,val,rd,room⟩ := s.consumer read
  obtain ⟨w,h⟩ := v.source rd
  have eq := (v.typed h).2.2.2
  rcases s.seq p w _ (.inl ⟨rfl,i,read⟩) h with init | ⟨q,_,e,pub,rfl,rel,acq⟩ | ⟨q,loc,e,_,_⟩
  · have := s.cap; omega
  · have : q = p := by omega
    subst q
    exact ⟨(s.stores pub i).1,message m (s.stores pub i).2 ⟨⟨_,.head,h⟩,rel,acq⟩ after⟩
  · have := Concurrency.unique_release s.cap room (.retire q) ⟨by omega,loc.symm⟩
    contradiction

theorem predecessor (write : s.written (p+n) i) :
    s.freed p ∧ order g m (s.get p i) (s.put (p+n) i) := by
  obtain ⟨_,after,t⟩ := s.producer write
  obtain ⟨val,rd⟩ := t (by omega)
  obtain ⟨w,h⟩ := v.source rd
  have eq := (v.typed h).2.2.2
  have cap := s.cap
  have room := s.nowrap write
  rcases s.seq (p+n) w _ (.inr ⟨rfl,i,write⟩) h with init | ⟨q,loc,e,pub,_⟩ | ⟨q,_,e,free,rfl,rel,acq⟩
  · omega
  · rw [Nat.add_mod_right] at loc
    have := Concurrency.unique_release cap (s.nowrap (s.stores pub i).1)
      (.retire p) ⟨by omega,loc⟩
    contradiction
  · have : q = p := by omega
    subst q
    exact ⟨free,message m (s.loads free i).2 ⟨⟨_,.head,h⟩,rel,acq⟩ after⟩

-- Work backwards from the later writer, without assuming a chain of handoffs.
theorem later (same : q%n = p%n) (lt : p < q) (write : s.written q i) :
    s.loaded p i ∧ order g m (s.get p i) (s.put q i) := by
  obtain ⟨k,rfl⟩ := Concurrency.later_lap same lt
  clear same lt
  induction k with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at write ⊢
    obtain ⟨free,h⟩ := predecessor v s write
    exact ⟨(s.loads free i).1,h⟩
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at write ⊢
    obtain ⟨free,h⟩ := predecessor v s write
    obtain ⟨prev,r⟩ := publication v s (s.loads free i).1
    exact ⟨(ih prev).1,concat (ih prev).2 (concat r h)⟩

theorem payload (read : s.loaded p i) :
    g.rf (s.put p i) (s.get p i) ∧ g.input (s.get p i) = g.val (s.put p i) := by
  obtain ⟨write,visible⟩ := publication v s read
  apply exactRead v visible (s.consumer read).1
  intro w h
  rcases s.word read h with old | ⟨q,same,other,rfl⟩
  · exact .inr (.inl old)
  rcases lt_trichotomy q p with lt|eq|gt
  · obtain ⟨prev,hq⟩ := later v s same.symm lt write
    have before := concat (publication v s prev).2 hq
    have ne : s.put q i ≠ s.put p i := fun e => v.acyclic _ (e ▸ before)
    exact .inr (.inl ((v.total (s.producer other).1 (s.producer write).1
      (s.slot q p i same) ne).resolve_right (v.ww before)))
  · exact .inl (by rw [eq])
  · exact .inr (.inr (later v s same gt other).2)


-- The complete record and both reservations belong to the same ticket.
theorem delivered (done : s.freed p) :
    g.input (s.headCAS p) = p ∧ g.input (s.tailCAS p) = p ∧
    ∀ j, g.input (s.get p j) = g.val (s.put p j) := by
  have read := (s.loads done 0).1
  exact ⟨(s.headEvent (publication v s read).1).2,(s.tailEvent read).2,
    fun j => (payload v s (s.loads done j).1).2⟩

theorem conflict (read : s.loaded p i) (write : s.written q i) (same : q%n = p%n) :
    order g m (s.put q i) (s.get p i) ∨ order g m (s.get p i) (s.put q i) := by
  obtain ⟨own,seen⟩ := publication v s read
  rcases lt_trichotomy q p with lt|eq|gt
  · obtain ⟨older,h⟩ := later v s same.symm lt own
    exact .inl (concat (publication v s older).2 (concat h seen))
  · subst q; exact .inl seen
  · exact .inr (later v s same gt write).2

theorem writers (y : s.written q i) (same : q%n = p%n) (lt : p < q) :
    order g m (s.put p i) (s.put q i) := by
  obtain ⟨read,h⟩ := later v s same lt y
  exact concat (publication v s read).2 h

-- Coherent device interface. A publication covers its prefix of absolute
-- byte/record positions. A producer needs returned credit to pass one lap.
-- The header observation is mapped to an acquire by its following fence.
structure DeviceOrder (g : Graph E) where
  size : Nat
  first : Nat
  put : Nat
  consumed : Nat
  marker : E
  header : E
  fence : E
  ack : E
  data : Nat → E
  load : Nat → E
  credit : Nat → E
  live : Nat → Prop
  range : first ≤ put ∧ put ≤ first + size ∧ consumed ≤ put-first
  published : ∀ j, first ≤ j → j < put → po g (data j) marker
  snapshot : g.rf marker header ∧ g.rel marker
  -- A later lap can also use a subsequent credit from this reader.
  returns : ∀ k, live k → first+size ≤ k → ∃ a,
    (ack = a ∨ po g ack a) ∧ directSync g a (credit k) ∧ po g (credit k) (data k)
  sources : ∀ j w, g.rf w (load j) → g.co w (data j) ∨
    ∃ k, w = data k ∧ live k ∧ k % size = j % size ∧ j ≤ k

-- Host-side event order from the volatile access, fence and acknowledgement.
structure DMA (g : Graph E) extends DeviceOrder g where
  acquire : po g header fence ∧ (g.dmb fence ∨ g.dma fence)
  poll : ∀ j, first ≤ j → j < first+consumed → g.read (load j) ∧
    po g fence (load j) ∧ po g (load j) ack

theorem dmaRead (d : DMA g) {j} (lo : d.first ≤ j) (hi : j < d.first+d.consumed) :
    j < d.put ∧ g.input (d.load j) = g.val (d.data j) ∧
    ∀ k, d.live k → j < k → k % d.size = j % d.size →
      order g m (d.load j) (d.data k) := by
  have bounds := d.range
  have inRange : j < d.put := by omega
  obtain ⟨rd,post,ret⟩ := d.poll j lo hi
  have pub : sw g d.marker d.fence :=
    .inr ⟨d.snapshot.2,d.header,d.snapshot.1,d.acquire.1,d.acquire.2⟩
  have visible := concat (fenced m ⟨d.published j lo inRange,.inl d.snapshot.2⟩)
    (concat (sync m pub) (fenced m ⟨post,.inr (.inr (.inl d.acquire.2))⟩))
  have noOverwrite : ∀ k, d.live k → j < k → k % d.size = j % d.size →
      order g m (d.load j) (d.data k) := by
    intro k live lt same
    obtain ⟨l,eq⟩ := Concurrency.later_lap same lt
    obtain ⟨a,atAck,edge,after⟩ := d.returns k live (by omega)
    have before : po g (d.load j) a := by
      rcases atAck with rfl|laterAck
      · exact ret
      · exact ⟨ret.1.trans laterAck.1,Nat.lt_trans ret.2 laterAck.2⟩
    exact message m before edge after
  refine ⟨inRange, (exactRead v visible rd ?_).2, noOverwrite⟩
  intro w h
  rcases d.sources j w h with old|⟨k,rfl,live,same,le⟩
  · exact .inr (.inl old)
  rcases le.eq_or_lt with eq|lt
  · exact .inl (by rw [eq])
  · exact .inr (.inr (noOverwrite k live lt same))

theorem fecs (d : DMA g) (one : d.consumed = 1) :
    d.first < d.put ∧ g.input (d.load d.first) = g.val (d.data d.first) ∧
    ∀ k, d.live k → d.first < k → k % d.size = d.first % d.size →
      order g m (d.load d.first) (d.data k) :=
  dmaRead v d le_rfl (by omega)

open Aeneas Aeneas.Std RustM WP rupti_core in
theorem acknowledged (d : DMA g) (h : rupti_core.fecs.Header) (n : U32)
    (size : n.val = d.size) (get : h.get.val = d.first % d.size)
    (put : h.put.val = d.put % d.size) (one : d.consumed = 1) :
    rupti_core.fecs.acknowledge h n ⦃ r => ∀ i drop varDrop, r = .Some (i,drop,varDrop) →
      i.val = (if d.first % d.size + 1 = d.size then 0 else d.first % d.size + 1) ∧
      drop = h.dropped ∧ varDrop = h.var_dropped ∧ h.get.val ≠ d.put % d.size ∧
      g.input (d.load d.first) = g.val (d.data d.first) ⦄ := by
  apply spec_mono (Completeness.acknowledge h n)
  intro r spec i x y eq
  obtain ⟨dx,dy,idx⟩ := spec.2 i x y eq
  have ne := (spec.1.mp (by rw [eq]; simp)).2.2
  exact ⟨by rw [idx,get,size],dx,dy,by rw [← put]; exact ne,(fecs v d one).2.1⟩

open Aeneas Aeneas.Std RustM WP rupti_core in
theorem pmaBytes (d : DMA g) (get avail size : U64) (overflow : Bool)
    (capacity : size.val = d.size) (start : get.val = d.first % d.size)
    (count : avail.val = d.put - d.first) :
    pma.span get avail size overflow ⦃ r => ∀ x y t, r = .Some (x,y,t) →
      overflow = false ∧ get.val+x.val ≤ size.val ∧ y.val ≤ size.val ∧
      x.val+y.val = avail.val ∧ ∀ i, i < d.consumed →
        i < x.val+y.val ∧ d.first+i < d.put ∧
        g.input (d.load (d.first+i)) = g.val (d.data (d.first+i)) ∧
        ∀ k, d.live k → d.first+i < k → k % d.size = (d.first+i) % d.size →
          order g m (d.load (d.first+i)) (d.data k) ⦄ := by
  apply spec_mono (DmaProof.span get avail size overflow)
  intro r hr x y t ok
  obtain ⟨o,sum,_,fit,_⟩ := hr x y t ok
  have := d.range
  refine ⟨o,fit,by omega,sum,?_⟩
  intro i hi
  exact ⟨by omega,dmaRead v d (by omega) (by omega)⟩

omit v in
theorem packets (available : Nat) :
    let consumed := available - available % 32
    consumed ≤ available ∧ consumed % 32 = 0 ∧ available < consumed + 32 ∧
    ∀ i, i < consumed → i < available := by
  dsimp
  exact ⟨by omega,by omega,by omega,fun i hi => by omega⟩

omit v in
theorem batch (ids : Nat) (h : ids ≤ 5) :
    24*ids+40 ≤ 160 ∧ (24*ids+40)%8 = 0 ∧
    ∀ j, j < ids → 24*j+24 ≤ 24*ids := by
  exact ⟨by omega,by omega,fun j hj => by omega⟩

end WeakMemory

namespace WeakMemory
open Aeneas Aeneas.Std RustM WP rupti_core
variable {E : Type} {g : Graph E}

inductive HostAction where
  | snapshot (get put : U32)
  | acquire
  | payload (index : U32)
  | acknowledge (next : U32)

def pollTrace (get put n : U32) : RustM (List HostAction) := do
  let action ← rupti_core.fecs.profiler_poll_step get put n
  match action with
  | .Idle => ok [.snapshot get put]
  | .Acquire j i => ok [.snapshot get put,.acquire,.payload j,.acknowledge i]

theorem pollDecision (get put n : U32) :
    pollTrace get put n ⦃ xs =>
      (xs = [.snapshot get put] ↔ get.val ≥ n.val ∨ put.val ≥ n.val ∨ get.val = put.val) ∧
      (xs ≠ [.snapshot get put] → ∃ i, xs = [.snapshot get put,.acquire,.payload get,.acknowledge i] ∧
        i.val < n.val ∧ DmaProof.distance i.val put.val n.val + 1 =
          DmaProof.distance get.val put.val n.val) ⦄ := by
  obtain ⟨o,eq,h⟩ := spec_imp_exists (DmaProof.next get put n)
  cases o <;> simp_all [pollTrace,rupti_core.fecs.profiler_poll_step]

-- Lowering maps instruction positions to events on a single reader thread.
-- It may insert arbitrary intervening instructions.
structure Lowering (d : DeviceOrder g) (xs : List HostAction) where
  event : Nat → E
  atIndex : ∀ (i : Nat) (a : HostAction), xs[i]? = some a → match a with
    | .snapshot get put => event i = d.header ∧ get.val = d.first % d.size ∧ put.val = d.put % d.size
    | .acquire => event i = d.fence ∧ (g.dmb (event i) ∨ g.dma (event i))
    | .payload j => event i = d.load d.first ∧ g.read (event i) ∧ j.val = d.first % d.size
    | .acknowledge _ => event i = d.ack
  thread : ∀ i, i < xs.length → g.thread (event i) = g.thread d.header
  stamps : StrictMonoOn (fun i => g.stamp (event i)) (Set.Iio xs.length)

theorem hostDMA (d : DeviceOrder g) (get put n : U32) (one : d.consumed = 1)
    (size : n.val = d.size) :
    pollTrace get put n ⦃ xs => xs ≠ [.snapshot get put] → Lowering d xs →
      ∃ t : DMA g, t.toDeviceOrder = d ∧ po g d.header d.fence ∧
        (g.dmb d.fence ∨ g.dma d.fence) ∧ po g d.fence (d.load d.first) ∧
        po g (d.load d.first) d.ack ∧ get.val = d.first % n.val ∧ put.val = d.put % n.val ⦄ := by
  apply spec_mono (pollDecision get put n)
  intro xs spec live adapter
  obtain ⟨i,rfl,_⟩ := spec.2 live
  have h := adapter.atIndex 0 _ rfl
  have f := adapter.atIndex 1 _ rfl
  have r := adapter.atIndex 2 _ rfl
  have a := adapter.atIndex 3 _ rfl
  dsimp at h f r a
  have ord (x y : Nat) (xy : x < y) (lt : y < 4) : po g (adapter.event x) (adapter.event y) :=
    ⟨(adapter.thread x (by simp; omega)).trans (adapter.thread y lt).symm,
     adapter.stamps (show x < 4 by omega) lt xy⟩
  have hf := ord 0 1 (by decide) (by decide)
  have fr := ord 1 2 (by decide) (by decide)
  have ra := ord 2 3 (by decide) (by decide)
  rw [h.1,f.1] at hf
  rw [f.1,r.1] at fr
  rw [r.1,a] at ra
  have barrier := f.2
  have rd := r.2.1
  rw [f.1] at barrier
  rw [r.1] at rd
  refine ⟨⟨d,⟨hf,barrier⟩,?_⟩,rfl,hf,barrier,fr,ra,by rw [size]; exact h.2.1,by rw [size]; exact h.2.2⟩
  intro j lo hi
  have : j = d.first := by omega
  subst j
  exact ⟨rd,fr,ra⟩
end WeakMemory
