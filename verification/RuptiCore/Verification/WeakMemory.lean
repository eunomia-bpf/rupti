import RuptiCore.Proofs.Concurrency
import RuptiCore.Proofs.Redlines

namespace WeakMemory

open Aeneas Aeneas.Std RustM WP rupti_core in
theorem offsets (a b : U64) :
    timeline.bounds a b ⦃ r => r.1.val = max a.val b.val ∧
      r.2.val = b.val - a.val ∧ a.val + r.2.val = r.1.val ⦄ := by
  unfold timeline.bounds
  step* <;> simp_all [global_simps]; scalar_tac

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

-- Successful atomic increments read their immediate co predecessor.
structure Cursor (g : Graph E) where
  cas : E → Prop
  pred : E → E
  atomic : ∀ {e}, cas e → g.rf (pred e) e ∧ g.co (pred e) e ∧
    ∀ z, g.co (pred e) z → ¬g.co z e
  init : E
  zero : g.val init = 0
  step : ∀ {x}, cas x → g.val x = g.val (pred x) + 1 ∧
    (pred x = init ∨ cas (pred x))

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
  producer : ∀ {p i}, written p i → g.write (put p i) ∧ po g (reuse p) (put p i) ∧
    (n ≤ p → g.input (reuse p) = p ∧ g.read (reuse p))
  consumer : ∀ {p i}, loaded p i → g.read (get p i) ∧ po g (ready p) (get p i) ∧
    g.input (ready p) = p+1 ∧ g.read (ready p) ∧ p+n < 2^64
  seq : ∀ p w r, (r = ready p ∨ r = reuse p) → g.rf w r →
    g.val w = 2^64-1 ∨
    (∃ q, q%n = p%n ∧ g.val w = q+1 ∧ published q ∧ w = publish q ∧ g.rel w ∧ g.acq r) ∨
    (∃ q, q%n = p%n ∧ g.val w = q+n ∧ freed q ∧ w = free q ∧ g.rel w ∧ g.acq r)
  nowrap : ∀ {p i}, written p i → p+n < 2^64
  slot : ∀ p q i, p%n = q%n → g.loc (put p i) = g.loc (put q i)
  word : ∀ {p i w}, loaded p i → g.rf w (get p i) →
    g.co w (put p i) ∨ ∃ q, q%n = p%n ∧ written q i ∧ w = put q i

variable {n p q : Nat} {i : Fin 8} (v : Valid g m) (s : Ring g n)
include v

theorem publication (read : s.loaded p i) :
    s.written p i ∧ order g m (s.put p i) (s.get p i) := by
  obtain ⟨_,after,val,rd,room⟩ := s.consumer read
  obtain ⟨w,h⟩ := v.source rd
  have eq := (v.typed h).2.2.2
  rcases s.seq p w _ (.inl rfl) h with init | ⟨q,_,e,pub,rfl,rel,acq⟩ | ⟨q,loc,e,_,_⟩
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
  rcases s.seq (p+n) w _ (.inr rfl) h with init | ⟨q,loc,e,pub,_⟩ | ⟨q,_,e,free,rfl,rel,acq⟩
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
structure DMA (g : Graph E) where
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
  acquire : po g header fence ∧ (g.dmb fence ∨ g.dma fence)
  poll : ∀ j, first ≤ j → j < first+consumed → g.read (load j) ∧
    po g fence (load j) ∧ po g (load j) ack
  -- A later lap can also use a subsequent credit from this reader.
  returns : ∀ k, live k → first+size ≤ k → ∃ a,
    (ack = a ∨ po g ack a) ∧ directSync g a (credit k) ∧ po g (credit k) (data k)
  sources : ∀ j w, g.rf w (load j) → g.co w (data j) ∨
    ∃ k, w = data k ∧ live k ∧ k % size = j % size ∧ j ≤ k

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
