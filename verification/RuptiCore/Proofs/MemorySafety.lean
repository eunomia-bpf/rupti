import RuptiCore.Proofs.Refinement

namespace MemorySafety

inductive Area where
  | header | slots | activity | fecsHeader | fecsRecords | pma | packet | partials
  | reports | rm | output (index : Nat) | code
  deriving DecidableEq

structure Region where
  base : Nat
  len : Nat
  alignment : Nat
  readable : Bool
  writable : Bool

def Contains (r : Region) (a : Nat) := r.base ≤ a ∧ a < r.base+r.len

structure RegionMap where
  get : Area → Region
  separate : ∀ i j a, Contains (get i) a → Contains (get j) a → i = j
  text : (get .code).writable = false

def Check (r : Region) (off bytes align : Nat) (write : Bool) : Prop :=
  0 < r.base ∧ 0 < bytes ∧ 0 < align ∧ r.alignment = align ∧
  r.base % align = 0 ∧ off % align = 0 ∧ off+bytes ≤ r.len ∧
  r.len < 2^63 ∧ r.base+r.len < 2^64 ∧
  (if write then r.writable else r.readable) = true

instance (r o n a w) : Decidable (Check r o n a w) := by unfold Check; infer_instance

abbrev Memory := Nat → UInt8
def store (m : Memory) (r : Region) (o n a : Nat) (src : Memory) : Memory :=
  if Check r o n a true then
    fun x => if r.base+o ≤ x ∧ x < r.base+o+n then src (x-(r.base+o)) else m x
  else m

theorem spatial {r o n a w} (h : Check r o n a w) {i : Nat} (hi : i < n) :
    Contains r (r.base+o+i) ∧ r.base+o+i < 2^64 ∧ (r.base+o)%a = 0 := by
  unfold Check at h
  obtain ⟨_,_,_,_,hb,ho,_,_,_,_⟩ := h
  refine ⟨by unfold Contains; omega, by omega, ?_⟩
  simp [Nat.add_mod r.base o a,hb,ho]

theorem rejected (m src : Memory) (r : Region) (o n a : Nat)
    (bad : r.base = 0 ∨ r.len = 0 ∨ n = 0 ∨ r.base%a ≠ 0 ∨ o%a ≠ 0 ∨
      r.len < o+n ∨ 2^63 ≤ r.len ∨ 2^64 ≤ r.base+r.len ∨ r.writable = false) :
    store m r o n a src = m := by
  have h : ¬ Check r o n a true := by
    simp only [Check,ite_true]
    intro ok
    rcases bad with h|h|h|h|h|h|h|h|h <;> first | omega | simp_all
  simp [store,h]

theorem frame (regions : RegionMap) (i j : Area) (m src : Memory) (o n a x : Nat)
    (foreign : i ≠ j ∨ j = .code) (hx : Contains (regions.get j) x) :
    store m (regions.get i) o n a src x = m x := by
  unfold store
  split
  · rename_i ok
    dsimp only
    split
    · rename_i hit
      have eq := regions.separate i j x (by unfold Check at ok; unfold Contains; omega) hx
      subst i
      have : j = .code := foreign.resolve_left (by simp)
      subst j
      simp [Check,regions.text] at ok
    · rfl
  · rfl

def ringBytes : Nat := 24+1024*72

theorem fixed (i : Nat) (h : i < 1024) (word : Fin 8) :
    let offset := 24+72*i+8+8*word.val
    24 ≤ offset ∧ offset+8 ≤ ringBytes ∧ offset%8 = 0 ∧ ringBytes = 73752 := by
  unfold ringBytes
  omega

open Aeneas Aeneas.Std RustM WP rupti_core CoreModels

theorem slot (p : U64) (w : Fin 8) :
    ring.index p 1024#u64 ⦃ i => 24+72*i.val+8+8*w.val+8 ≤ ringBytes ⦄ := by
  obtain ⟨i,eq,h⟩ := spec_imp_exists (RingProof.index_safe p 1024#u64 (by decide))
  rw [eq]
  exact (spec_ok _).mpr (fixed _ h w).2.1

theorem slot_access (p : U64) (w : Fin 8) (regions : RegionMap)
    (shape : let r := regions.get .slots
             0 < r.base ∧ r.base%8 = 0 ∧ r.base+73728 < 2^64 ∧ r.len = 73728 ∧
             r.alignment = 8 ∧ r.writable = true) :
    ring.index p 1024#u64 ⦃ i =>
      Check (regions.get .slots) (72*i.val+8+8*w.val) 8 8 true ⦄ := by
  obtain ⟨i,eq,h⟩ := spec_imp_exists (RingProof.index_safe p 1024#u64 (by decide))
  rw [eq]; apply (spec_ok _).mpr
  change i.val < 1024 at h
  simp only [Check,ite_true]
  obtain ⟨_,_,_,_,_,hw⟩ := shape
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,hw⟩

theorem buffer (s : activity.Buffer) (n : Usize) (base : Nat)
    (hb : base%8 = 0) (ho : s.used.val%8 = 0) (addr : base+s.capacity.val < 2^64) :
    s.reserve n ⦃ r => (r.1 = false → r.2 = s) ∧ (r.1 = true →
      (base+s.used.val)%8 = 0 ∧ base+s.used.val+n.val ≤ base+s.capacity.val ∧
      base+s.used.val+n.val < 2^64) ⦄ := by
  obtain ⟨r,eq,h⟩ := spec_imp_exists (ActivityProof.reserve s n)
  rw [eq]; apply (spec_ok _).mpr
  constructor
  · intro f; exact h.1 (by simp [f])
  · intro t; have := h.2 t; omega

theorem fecsRead (g p n : U32) :
    fecs.next g p n ⦃ r => ∀ i, r = .Some i →
      32*g.val+32 ≤ 32*n.val ∧ 32*g.val%8 = 0 ∧ 32*i.val+32 ≤ 32*n.val ⦄ := by
  obtain ⟨r,eq,h⟩ := spec_imp_exists (DmaProof.next g p n)
  rw [eq]; apply (spec_ok _).mpr
  intro i ok
  have := (h.2 i ok).1
  have : ¬ (g.val ≥ n.val ∨ p.val ≥ n.val ∨ g.val = p.val) := by
    intro no; have := h.1.mpr no; simp [ok] at this
  omega

theorem spans (g a n : U64) (o : Bool) :
    pma.span g a n o ⦃ r => ∀ x y t, r = .Some (x,y,t) →
      g.val+x.val ≤ n.val ∧ y.val ≤ n.val ∧ x.val+y.val = a.val ⦄ := by
  obtain ⟨r,eq,h⟩ := spec_imp_exists (DmaProof.span g a n o)
  obtain ⟨u,eu,hu⟩ := spec_imp_exists (BoundaryProof.span g a n o)
  rw [eq] at eu
  have e : r = u := by simpa using eu
  subst u
  rw [eq]; apply (spec_ok _).mpr
  intro x y t ok
  have := h x y t ok
  have := hu.mp (by simp [ok])
  omega

theorem pcWrite (d : Array U8 32#usize) (b : Bool) (o : Array pc.Sample 4#usize) (s : Slice pc.Partial) :
    pc.packet d s b o ⦃ r => ∀ h n, r.1 = .Some (h,n) →
      4+h.len.val ≤ 32 ∧ 16*n.val ≤ 64 ⦄ := by
  obtain ⟨r,eq,h⟩ := spec_imp_exists (PcProof.packet d b o s)
  rw [eq]; apply (spec_ok _).mpr
  intro v n ok; have := h v n ok; omega

theorem reportRead (w : Slice (Array U64 2#usize)) (g p e : U32) (c : U64) :
    report.consume w g p e c ⦃ r => ∀ i id t, r = .Some (i,id,t) →
      16*g.val+16 ≤ 16*w.val.length ∧ 16*g.val%8 = 0 ⦄ := by
  obtain ⟨r,eq,h⟩ := spec_imp_exists (ContractProof.report w g p e c)
  rw [eq]; apply (spec_ok _).mpr
  intro i id t ok
  obtain ⟨v,hv,_⟩ := (h i id t ok).2.2.2
  have := List.getElem?_eq_some_iff.mp hv
  obtain ⟨_,_⟩ := this
  omega

theorem rmWrite (r : rm_proto.Read) (c o : U32) (p : U64) (n : Usize) (align : p.val%8 = 0) :
    r.frame c o p n ⦃ out => ∀ f, out = .Some f → ∀ j, j < f.size.val →
      0 < f.params.val ∧ f.params.val%8 = 0 ∧ f.params.val+j < 2^64 ⦄ := by
  obtain ⟨u,eq,h⟩ := spec_imp_exists (RmProof.framing r c o p n)
  rw [eq]; apply (spec_ok _).mpr
  intro f ok j bound
  obtain ⟨_,_,hp,_,_,_,_,_⟩ := h f ok
  rw [hp]; omega

end MemorySafety
