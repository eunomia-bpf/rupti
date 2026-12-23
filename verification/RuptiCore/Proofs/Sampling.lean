import RuptiCore.Proofs.Pc
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 2000000
namespace SamplingProof

def monotone (a b : Slice pc.Hot) : Prop :=
  a.val.length = b.val.length ∧ ∀ j (h : j < a.val.length) (k : j < b.val.length),
    a.val[j].samples.val ≤ b.val[j].samples.val

theorem hot (s : Slice pc.Hot) (p k n a i : U64) :
    pc.add s p k n a i ⦃ r => monotone s r ⦄ := by
  unfold monotone pc.add CoreModels.core.slice.Slice.is_empty CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  step*
  split <;> step* <;> (try split) <;> step*
  all_goals simp_all [List.getElem_set]
  all_goals intros; split_ifs <;> simp_all

@[step] theorem chunks (d : Array U8 32#usize) (b : Bool) (o : Array pc.Sample 4#usize)
    (l : U32) (s : pc.Partial) :
    pc.packet_loop d b o l s 0#u32 0#usize ⦃ r => r.2.2.val ≤ 4 ∧
      (s.used.val < (if b then 9 else 8) → r.2.1.used.val < (if b then 9 else 8)) ⦄ := by
  unfold pc.packet_loop
  apply loop.spec_decr_nat (fun r => 28 - r.2.2.1.val)
    (fun r => r.2.2.2.val ≤ 4 ∧
      (s.used.val < (if b then 9 else 8) → r.2.1.used.val < (if b then 9 else 8)))
  · rintro ⟨out,st,j,n⟩ h
    unfold pc.packet_loop.body
    step* <;> split <;> step*
  · simp

theorem packet (d : Array U8 32#usize) (b : Bool) (o : Array pc.Sample 4#usize) (s : Slice pc.Partial)
    (valid : ∀ j (hj : j < s.val.length), s.val[j].used.val < (if b then 9 else 8)) :
    pc.packet d s b o ⦃ r => r.2.1.val.length = s.val.length ∧
      (∀ j (hj : j < r.2.1.val.length), r.2.1.val[j].used.val < (if b then 9 else 8)) ∧
      ∀ h n, r.1 = .Some (h,n) → h.tpc.val < s.val.length ∧ n.val ≤ 4 ∧ h.len.val ≤ 28 ⦄ := by
  unfold pc.packet CoreModels.core.num.U32.from_le_bytes rust_primitives.arithmetic.from_le_bytes_u32
    CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  step*; simp_all [List.getElem_set]; grind

end SamplingProof

namespace SamplingProof
def decoded (s : pc.Sample) : Prop :=
  s.key.val < 64 ∧ s.wave.val < 64 ∧ s.reason.val ≤ 11 ∧ s.pc.val % 16 = 0

theorem aligned (n : Nat) : (n <<< 4 % U64.size) % 16 = 0 := by
  rw [Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (show 16 ∣ U64.size by
    rw [show U64.size = 18446744073709551616 by scalar_tac]; decide)]
  exact Nat.mul_mod_left _ _

@[step] theorem narrow (x : U64) : pc.ampere x ⦃ s => decoded s ⦄ := by
  obtain ⟨s,h,ha⟩ := spec_imp_exists (PcProof.ampere_fields x)
  have hb := PcProof.ampere x
  rw [h,spec_ok] at hb
  rw [h,spec_ok]
  exact ⟨lt_trans hb.1 (by decide),hb.2.1,hb.2.2,ha.1.symm ▸ aligned _⟩

@[step] theorem wide (x : U64) (y : U8) : pc.blackwell x y ⦃ s => decoded s ⦄ := by
  obtain ⟨s,h,ha⟩ := spec_imp_exists (PcProof.blackwell_fields x y)
  have hb := PcProof.blackwell x y
  rw [h,spec_ok] at hb
  rw [h,spec_ok]
  exact ⟨hb.1,hb.2.1,hb.2.2,ha.1.symm ▸ aligned _⟩

theorem byte (s : pc.Partial) (x : U8) (b : Bool) :
    s.feed x b ⦃ r => r.2.used.val < (if b then 9 else 8) ∧ ∀ v, r.1 = .Some v → decoded v ⦄ := by
  unfold pc.Partial.feed
  cases b <;> step* <;> split <;> step* <;> split <;> step* <;> split <;> step*
  all_goals simp_all
end SamplingProof

namespace SamplingProof
def prefixMin (s : Slice pc.Hot) (p k : U64) (i low : Nat) :=
  i ≤ s.val.length ∧
  (∀ j (hj : j < s.val.length), j < i → s.val[j].pc ≠ p ∨ s.val[j].key ≠ k) ∧
  (if i = 0 then low = s.val.length else
    low < i ∧ ∀ h : low < s.val.length, ∀ j (hj : j < s.val.length), j < i →
      s.val[low].samples.val ≤ s.val[j].samples.val ∧
      (s.val[low].samples.val = s.val[j].samples.val → low ≤ j))

theorem minimum (s : Slice pc.Hot) (p k : U64) :
    pc.add_loop s p k 0#usize s.len ⦃ r =>
      prefixMin s p k r.1.val r.2.val ∧
      ∀ h : r.1.val < s.val.length, s.val[r.1.val].pc = p ∧ s.val[r.1.val].key = k ⦄ := by
  unfold pc.add_loop
  apply loop.spec_decr_nat (fun r => s.val.length - r.1.val)
    (fun r => prefixMin s p k r.1.val r.2.val)
  · rintro ⟨i,l⟩ inv
    unfold pc.add_loop.body CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
    unfold prefixMin at *
    step* <;> split <;> step* <;> (try split <;> step*)
    all_goals simp [global_simps] at *; grind
  · simp [prefixMin]

theorem credit_exact (h : pc.Hot) (n a i : U64) :
    pc.credit h n a i ⦃ r => r = { h with
      samples := UScalar.saturating_add h.samples n
      active_lanes := UScalar.saturating_add h.active_lanes a
      issued_lanes := UScalar.saturating_add h.issued_lanes i } ⦄ := by
  simp [pc.credit,CoreModels.core.num.U64.saturating_add,rust_primitives.arithmetic.saturating_add_u64]

theorem counted (h n : U64) (bound : h.val + n.val < 2^64) :
    (UScalar.saturating_add h n).val = h.val + n.val := by
  simp only [UScalar.saturating_add, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
  change (BitVec.ofNat 64 (min 18446744073709551615 (h.val+n.val))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega
end SamplingProof

namespace SamplingProof
def updateAt (h : pc.Hot) (p k n a i : U64) : pc.Hot :=
  let slot := if h.pc = p ∧ h.key = k then h else
    { h with pc := p, key := k, error := h.samples, active_lanes := 0#u64, issued_lanes := 0#u64 }
  { slot with samples := UScalar.saturating_add slot.samples n
              active_lanes := UScalar.saturating_add slot.active_lanes a
              issued_lanes := UScalar.saturating_add slot.issued_lanes i }

def selected (s : Slice pc.Hot) (p k : U64) (j : Nat) (hj : j < s.val.length) :=
  (s.val[j].pc = p ∧ s.val[j].key = k ∧
    ∀ l (hl : l < s.val.length), l < j → s.val[l].pc ≠ p ∨ s.val[l].key ≠ k) ∨
    (∀ l (hl : l < s.val.length), (s.val[l].pc ≠ p ∨ s.val[l].key ≠ k) ∧
      s.val[j].samples.val ≤ s.val[l].samples.val ∧
      (s.val[j].samples.val = s.val[l].samples.val → j ≤ l))

theorem replace_exact (s : Slice pc.Hot) (p k n a i : U64)
    (live : 0 < s.val.length) (positive : n ≠ 0#u64) :
    pc.add s p k n a i ⦃ r => ∃ j, ∃ hj : j < s.val.length, selected s p k j hj ∧
      r.val = s.val.set j (updateAt s.val[j] p k n a i) ⦄ := by
  unfold pc.add CoreModels.core.slice.Slice.is_empty CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  simp only [bind_ok,positive,ite_false]
  split
  · simp_all [global_simps]
  apply spec_bind (minimum s p k)
  rintro ⟨x,y⟩ ⟨⟨bound,miss,low⟩,hit⟩
  simp only at bound miss low hit
  by_cases eq : x.val = s.val.length
  · rw [eq,ite_eq_right (by omega : ¬s.val.length = 0)] at low
    have pick : selected s p k y.val low.1 :=
      .inr fun l hl => ⟨miss l hl (by omega),low.2 low.1 l hl hl⟩
    have hy := miss y.val low.1 (by omega)
    unfold pc.credit CoreModels.core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
    step*; split <;> step*
    simp_all [global_simps]
    step*; simp_all [global_simps]
    refine ⟨y.val,low.1,pick,?_⟩; simp [updateAt]; grind
  · have hx := hit (by omega)
    have pick : selected s p k x.val (by omega) := .inl ⟨hx.1,hx.2,miss⟩
    unfold pc.credit CoreModels.core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
    step*; split <;> step*
    simp_all [global_simps]
    refine ⟨x.val,by omega,pick,?_⟩; simp [updateAt,hx]
end SamplingProof

namespace SamplingProof
abbrev Key := U64 × U64
def ident (v : pc.Hot) : Key := (v.pc,v.key)
def mass (xs : List pc.Hot) := (xs.map (fun x => x.samples.val)).sum

theorem mass_set (xs : List pc.Hot) (j : Nat) (h : j < xs.length) (v : pc.Hot) :
    mass (xs.set j v) + xs[j].samples.val = mass xs + v.samples.val := by
  induction xs generalizing j with
  | nil => simp at h
  | cons x xs ih =>
    cases j with
    | zero => simp [mass]; omega
    | succ j =>
      have z := ih j (by simpa using h)
      simp [mass] at *
      omega

theorem floor_bound (xs : List pc.Hot) (m : Nat)
    (low : ∀ v ∈ xs, m ≤ v.samples.val) :
    xs.length * m ≤ mass xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun v hv => low v (by simp [hv]))
    have hx := low x (by simp)
    simp [mass,Nat.succ_mul] at *
    omega

def lower (xs : List pc.Hot) (m : Nat) :=
  ∀ j (hj : j < xs.length), m ≤ xs[j].samples.val

def summary (xs : List pc.Hot) (f : Key → Nat) : Prop :=
  (∀ j (hj : j < xs.length),
    let v := xs[j]
    v.error.val ≤ v.samples.val ∧ lower xs v.error.val ∧
    v.samples.val ≤ f (ident v) + v.error.val ∧
    (0 < v.samples.val → f (ident v) ≤ v.samples.val ∧
      ∀ l (hl : l < xs.length), l < j → ident xs[l] ≠ ident v)) ∧
  (∀ q, (∀ j (hj : j < xs.length), ident xs[j] = q → xs[j].samples.val = 0) → lower xs (f q))

theorem initial (xs : List pc.Hot) (empty : ∀ v ∈ xs, v.samples.val = 0 ∧ v.error.val = 0) :
    summary xs (fun _ => 0) := by
  refine ⟨fun j hj => ?_,by simp [lower]⟩
  obtain ⟨h,e⟩ := empty xs[j] (List.getElem_mem hj)
  simp [h,e,lower]

theorem error_bound (xs : List pc.Hot) (f : Key → Nat) (inv : summary xs f)
    (j : Nat) (hj : j < xs.length) (active : 0 < xs[j].samples.val)
    (m : Nat) (minSlot : ∃ v ∈ xs, v.samples.val = m) (floor : lower xs m) :
    f (ident xs[j]) ≤ xs[j].samples.val ∧
    xs[j].samples.val - f (ident xs[j]) ≤ xs[j].error.val ∧
    xs[j].error.val ≤ m ∧ m ≤ mass xs / xs.length := by
  obtain ⟨_,lo,over,under⟩ := inv.1 j hj
  obtain ⟨v,hv,rfl⟩ := minSlot
  obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨(under active).1,by omega,lo l hl,(Nat.le_div_iff_mul_le (by omega)).mpr
    (by rw [Nat.mul_comm]; apply floor_bound; intro x hx
        obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp hx; exact floor a ha)⟩
end SamplingProof

namespace SamplingProof
def increment (f : Key → Nat) (q : Key) (n : Nat) (x : Key) :=
  if x = q then f x + n else f x

set_option maxHeartbeats 6000000 in
theorem preserve (xs : List pc.Hot) (j : Nat) (hj : j < xs.length)
    (v : pc.Hot) (q : Key) (f : Key → Nat) (n : Nat) (positive : 0 < n)
    (inv : summary xs f) (idv : ident v = q) (count : v.samples.val = xs[j].samples.val + n)
    (hit : (ident xs[j] = q ∧ v.error = xs[j].error ∧
        ∀ l (hl : l < xs.length), l < j → ident xs[l] ≠ q) ∨
      ((∀ l (hl : l < xs.length), ident xs[l] ≠ q) ∧ lower xs xs[j].samples.val ∧
        v.error = xs[j].samples)) :
    summary (xs.set j v) (increment f q n) := by
  have other (l : Nat) (hl : l < xs.length) (ne : l ≠ j) (pos : 0 < xs[l].samples.val) :
      ident xs[l] ≠ q := by
    have prev := ((inv.1 l hl).2.2.2 pos).2
    grind
  have weak (m : Nat) (lo : lower xs m) : lower (xs.set j v) m := by
    intro l hl
    have h := lo l (by simpa using hl)
    simp only [List.getElem_set]
    split <;> grind
  have fresh (absent : ∀ l (hl : l < xs.length), ident xs[l] = q → xs[l].samples.val = 0) :
      f q ≤ xs[j].samples.val := inv.2 q absent j hj
  have old := inv.1 j hj
  have upper : f q ≤ xs[j].samples.val := by
    by_cases pos : 0 < xs[j].samples.val
    · rcases hit with hit|miss
      · rw [←hit.1]; exact (old.2.2.2 pos).1
      · apply fresh; grind
    · apply fresh; grind
  constructor
  · intro l hl
    by_cases eq : l = j
    · subst l
      simp only [List.getElem_set_self, idv,increment,ite_true]
      have err : lower xs v.error.val := by
        rcases hit with hit|miss
        · rw [hit.2.1]; exact old.2.1
        · rw [miss.2.2]; exact miss.2.1
      refine ⟨by have := err j hj; omega,weak _ err,?_,fun _ => ⟨by omega,?_⟩⟩
      · have := old.2.2.1; grind
      · intro i hi lt
        simp only [List.getElem_set]
        split <;> grind
    · have hv := inv.1 l (by simpa using hl)
      simp only [List.getElem_set,ite_eq_right (Ne.symm eq)]
      refine ⟨hv.1,weak _ hv.2.1,?_,fun pos => ?_⟩
      · have := hv.2.2.1; unfold increment; split <;> omega
      · have diff := other l (by simpa using hl) eq pos
        have h := hv.2.2.2 pos
        simp only [increment,ite_eq_right diff]
        exact ⟨h.1,by intros; split <;> grind⟩
  · intro x absent
    have ne : x ≠ q := by
      have a := absent j (by simpa)
      simp only [List.getElem_set_self,idv] at a
      grind
    simp only [increment,ite_eq_right ne]
    apply weak
    by_cases evicted : ident xs[j] = x ∧ 0 < xs[j].samples.val
    · have h := (old.2.2.2 evicted.2).1
      intro i hi
      rcases hit with hit|miss
      · grind
      · have := miss.2.1 i hi; grind
    · apply inv.2
      intro i hi hx
      have a := absent i (by simpa)
      simp only [List.getElem_set] at a
      grind
end SamplingProof

namespace SamplingProof

/-- One induction step for arbitrary weighted streams. After saturation,
    monotonicity still holds but equality with the mathematical total need not. -/
theorem space_saving (s : Slice pc.Hot) (p k n a i : U64) (f : Key → Nat)
    (live : 0 < s.val.length) (inv : summary s.val f)
    (room : mass s.val + n.val < 2^64) :
    pc.add s p k n a i ⦃ r =>
      summary r.val (increment f (p,k) n.val) ∧ mass r.val = mass s.val + n.val ⦄ := by
  by_cases zero : n = 0#u64
  · have same : increment f (p,k) n.val = f := by funext x; simp [increment,zero]
    simp [pc.add,CoreModels.core.slice.Slice.is_empty,CoreModels.core.slice.Slice.len,
      rust_primitives.slice.slice_length,zero,show increment f (p,k) 0 = f by simpa [zero] using same,inv]
  apply spec_mono (replace_exact s p k n a i live zero)
  rintro r ⟨j,hj,choice,eq⟩
  let v := updateAt s.val[j] p k n a i
  have le : s.val[j].samples.val ≤ mass s.val := by
    have h := mass_set s.val j hj (⟨p,k,0#u64,0#u64,0#u64,0#u64⟩ : pc.Hot)
    simp only [show (0#u64).val = 0 by rfl] at h
    omega
  have count : v.samples.val = s.val[j].samples.val + n.val := by
    unfold v updateAt
    split <;> exact counted _ _ (by simp; omega)
  rw [eq]
  constructor
  · apply preserve _ j hj v (p,k) f n.val (by scalar_tac) inv _ count
    · rcases choice with ⟨hp,hk,first⟩ | miss
      · left
        simp [ident,v,updateAt,hp,hk]
        grind
      · right
        have absent := (miss j hj).1
        have err : v.error = s.val[j].samples := by unfold v updateAt; split <;> grind
        exact ⟨by simp [ident]; grind,fun l hl => (miss l hl).2.1,err⟩
    · unfold v updateAt ident
      split <;> simp_all
  · have h := mass_set s.val j hj v
    change mass (s.val.set j v) = _
    omega
end SamplingProof

namespace SamplingProof
-- A missing key, including one evicted in any earlier lap, is charged at
-- the minimum. This estimate bounds its entire history.
theorem absent (xs : List pc.Hot) (f : Key → Nat) (inv : summary xs f)
    (q : Key) (miss : ∀ j (hj : j < xs.length), ident xs[j] = q → xs[j].samples.val = 0)
    (j : Nat) (hj : j < xs.length) (floor : lower xs xs[j].samples.val) :
    f q ≤ xs[j].samples.val ∧ xs[j].samples.val - f q ≤ xs[j].samples.val ∧
      xs[j].samples.val ≤ mass xs / xs.length := by
  refine ⟨inv.2 q miss j hj,Nat.sub_le ..,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  rw [Nat.mul_comm]
  apply floor_bound
  intro v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp hv
  exact floor l hl
end SamplingProof

namespace SamplingProof

theorem interval (t : U64) :
    pma.pm_interval_valid t ⦃ b => b = true ↔ 50000 ≤ t.val ∧ t.val ≤ 1000000 ⦄ := by
  unfold pma.pm_interval_valid
  step*

theorem catch_up (s : pma.SampleRing) (p n : U64) :
    s.catch_up p n ⦃ t =>
      t.read.val = max s.read.val (p.val - n.val) ∧
      (t.overflow = true ↔ s.overflow = true ∨ s.read.val + n.val < p.val) ⦄ := by
  unfold pma.SampleRing.catch_up
  step* <;> simp_all [global_simps] <;> omega

theorem wrap (i n : U64) (positive : 0 < n.val) :
    pma.SampleRing.index i n ⦃ j =>
      j.val = i.val % n.val ∧ j.val < n.val ∧ (i.val + n.val) % n.val = j.val ⦄ := by
  unfold pma.SampleRing.index
  step*; simp_all [global_simps,Nat.mod_lt _ positive]

@[local step] theorem percent (a : U32) (b : U64) :
    pma.percentage a b ⦃ r => 0 < r.2.val ∧ r.1.val ≤ 100 * r.2.val ∧
      r.1.val < 2^40 ∧ (b.val = 0 → r.1.val = 0) ⦄ := by
  unfold pma.percentage
  step*; simp_all [global_simps]; scalar_tac

theorem evaluate (i : U32) (d : Array U32 20#usize) (peak : U32) :
    pma.eval_metric i d peak ⦃ r => 0 < r.2.val ∧ r.1.val < 2^40 ∧
      (i.val = 3 ∨ i.val = 5 ∨ i.val = 8 ∨ 16 ≤ i.val → r.1.val ≤ 100 * r.2.val) ⦄ := by
  have product (x y : U32) : x.val * y.val < 2^64 := by
    have h := Nat.mul_le_mul (show x.val ≤ 4294967295 by scalar_tac)
      (show y.val ≤ 4294967295 by scalar_tac)
    omega
  unfold pma.eval_metric
  split <;> step*
  all_goals simp_all [global_simps,
    show (0#32#uscalar : U32).val = 0 by rfl,
    show (1#32#uscalar : U32).val = 1 by rfl,
    show (2#32#uscalar : U32).val = 2 by rfl,
    show (4#32#uscalar : U32).val = 4 by rfl,
    show (6#32#uscalar : U32).val = 6 by rfl,
    show (7#32#uscalar : U32).val = 7 by rfl,
    show (9#32#uscalar : U32).val = 9 by rfl]
  all_goals scalar_tac

end SamplingProof
