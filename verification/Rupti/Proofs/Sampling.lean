import Rupti.Proofs.Pc
open Aeneas Aeneas.Std RustM WP rupti CoreModels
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
    pma.pm_interval_valid t ⦃ b => b = true ↔ 50000 ≤ t.val ∧ t.val ≤ 1000000000 ⦄ := by
  unfold pma.pm_interval_valid
  step*

theorem sysclk_cycles_to_ns_exact (cycles : U64) (khz : U32) :
    pma.sysclk_cycles_to_ns cycles khz ⦃ r =>
      cycles.val * 1000000 < 2^128 ∧
      (r = .None ↔ khz.val = 0 ∨ 2^64 ≤ cycles.val * 1000000 / khz.val) ∧
      ∀ ns, r = .Some ns → ns.val = cycles.val * 1000000 / khz.val ⦄ := by
  unfold pma.sysclk_cycles_to_ns
  step*
  all_goals
    have hi : i.val = cycles.val := by scalar_tac
    have hk : i2.val = khz.val := by scalar_tac
    have hmax : i3.val = 2^64 - 1 := by
      rw [i3_post, UScalar.cast_val_eq]; rfl
    rw [i1_post, hi, hk] at ns_post
    simp
  · scalar_tac
  · have hlt : ns.val < 2^UScalarTy.U64.numBits := by simp [UScalarTy.numBits]; scalar_tac
    rw [i4_post, UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt]
    scalar_tac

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

@[local step] theorem rate_per_second_spec (a : U32) (ns : U64) :
    pma.rate_per_second a ns ⦃ r =>
      0 < r.2.val ∧ r.1.val < 2^62 ∧
      (ns.val = 0 → r.1.val = 0 ∧ r.2.val = 1) ∧
      (0 < ns.val → r.1.val = a.val * 1000000000 ∧ r.2.val = ns.val) ⦄ := by
  have prod : a.val * 1000000000 < 2^62 := by
    have ha : a.val ≤ 4294967295 := by scalar_tac
    omega
  unfold pma.rate_per_second
  step*
  simp_all [global_simps]; omega

@[local step] theorem avg_rate_per_second_spec (a : U32) (ns : U64) (p : U32) :
    pma.avg_rate_per_second a ns p ⦃ r =>
      0 < r.2.val ∧ r.1.val < 2^62 ∧
      (ns.val = 0 → r.1.val = 0 ∧ r.2.val = 1) ∧
      (0 < ns.val ∧ ns.val * max 1 p.val < 2^64 →
        r.1.val = a.val * 1000000000 ∧ r.2.val = ns.val * max 1 p.val) ⦄ := by
  have ha : a.val ≤ 4294967295 := by scalar_tac
  unfold pma.avg_rate_per_second
  by_cases hns : ns = 0#u64
  · simp only [hns, ite_true]
    step*
  · simp only [hns, ite_false]
    have hns_pos : 0 < ns.val := by scalar_tac
    have hparts : (if p = 0#u32 then ok 1#u64 else ok (UScalar.cast .U64 p)) ⦃ parts =>
        parts.val = max 1 p.val ∧ 1 ≤ parts.val ⦄ := by
      split
      · step*
      · step*
        simp_all [global_simps]
        omega
    apply spec_bind hparts
    intro parts ⟨hparts_eq, hparts_pos⟩
    have hdiv : (core.num.U64.MAX / parts) ⦃ q => q.val = (2^64 - 1) / parts.val ⦄ := by
      step*
      rw [q_post]; rfl
    apply spec_bind hdiv
    intro q hq
    by_cases hle : ns <= q
    · simp only [hle, ite_true]
      have hmul_lt : ns.val * parts.val < 2^64 := by
        have h1 : ns.val ≤ (2^64 - 1) / parts.val := by
          have : ns.val ≤ q.val := by scalar_tac
          omega
        have h2 : ns.val * parts.val ≤ ((2^64 - 1) / parts.val) * parts.val :=
          Nat.mul_le_mul_right parts.val h1
        have h3 : ((2^64 - 1) / parts.val) * parts.val ≤ 2^64 - 1 :=
          Nat.div_mul_le_self (2^64 - 1) parts.val
        omega
      have hmul_pos : 0 < ns.val * parts.val := Nat.mul_pos hns_pos (by omega)
      have hprod : a.val * 1000000000 < 2^62 := by omega
      step*
      simp_all [global_simps]
      omega
    · simp only [hle, ite_false]
      have hnot_lt : ¬(ns.val * parts.val < 2^64) := by
        have hgt : (2^64 - 1) / parts.val < ns.val := by
          have : q.val < ns.val := by scalar_tac
          omega
        have hdiv_lt : (2^64 - 1) < ((2^64 - 1) / parts.val + 1) * parts.val := by
          have hmod := Nat.div_add_mod (2^64 - 1) parts.val
          have hlt := Nat.mod_lt (2^64 - 1) (by omega : 0 < parts.val)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((2^64 - 1) / parts.val) parts.val]
          omega
        have hle' : ((2^64 - 1) / parts.val + 1) * parts.val ≤ ns.val * parts.val :=
          Nat.mul_le_mul_right parts.val hgt
        omega
      have hquot_le : a.val / parts.val ≤ a.val := Nat.div_le_self a.val parts.val
      have hprod : (a.val / parts.val) * 1000000000 < 2^62 := by omega
      step*
      simp_all [global_simps]
      omega

def expectedSlotMask (n : Nat) : Nat :=
  match n with
  | 0 => 1 <<< 0
  | 1 => 1 <<< 4
  | 2 => 1 <<< 5
  | 3 => (1 <<< 0) ||| (1 <<< 6)
  | 4 => 1 <<< 1
  | 5 => (1 <<< 1) ||| (1 <<< 4)
  | 6 => 1 <<< 7
  | 7 => 1 <<< 2
  | 8 => (1 <<< 2) ||| (1 <<< 8)
  | 9 => 1 <<< 3
  | 21 => (1 <<< 0) ||| (1 <<< 4)
  | 22 => (1 <<< 4) ||| (1 <<< 5)
  | 23 => 1 <<< 4
  | 24 => 1 <<< 3
  | 25 => 1 <<< 9
  | 26 => 1 <<< 10
  | 27 => 1 <<< 11
  | 28 => 1 <<< 12
  | 29 => 1 <<< 13
  | 30 => 1 <<< 14
  | k =>
    if 10 ≤ k ∧ k ≤ 15 then 1 <<< (k - 1)
    else if 16 ≤ k ∧ k ≤ 20 then (1 <<< 6) ||| (1 <<< (k - 1))
    else 0

private theorem expectedSlotMask_ge31 (n : Nat) (h : 31 ≤ n) : expectedSlotMask n = 0 := by
  unfold expectedSlotMask
  split
  all_goals first | omega | (split_ifs <;> first | rfl | omega)

theorem metric_slot_mask_eq (i : U32) :
    pma.metric_slot_mask i ⦃ r => r.val = expectedSlotMask i.val ⦄ := by
  unfold pma.metric_slot_mask
  split
  case h_21 _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 =>
    by_cases h10 : 10#u32 <= i
    · by_cases h15 : i <= 15#u32
      · clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30
        have hvals : i = 10#u32 ∨ i = 11#u32 ∨ i = 12#u32 ∨
            i = 13#u32 ∨ i = 14#u32 ∨ i = 15#u32 := by scalar_tac
        rcases hvals with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [h10, h15, ite_true]; step*; simp_all [expectedSlotMask, global_simps, U32.size, U32.numBits])
      · by_cases h16 : 16#u32 <= i
        · by_cases h20 : i <= 20#u32
          · clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30
            have hvals : i = 16#u32 ∨ i = 17#u32 ∨ i = 18#u32 ∨
                i = 19#u32 ∨ i = 20#u32 := by scalar_tac
            rcases hvals with rfl | rfl | rfl | rfl | rfl <;>
              (simp only [h10, h15, h16, h20, ite_true, ite_false]; step*; simp_all [expectedSlotMask, global_simps, U32.size, U32.numBits])
          · have hge31 : 31 ≤ i.val := by
              have hcases : i = 21#u32 ∨ i = 22#u32 ∨ i = 23#u32 ∨ i = 24#u32 ∨ i = 25#u32 ∨
                  i = 26#u32 ∨ i = 27#u32 ∨ i = 28#u32 ∨ i = 29#u32 ∨ i = 30#u32 ∨
                  31 ≤ i.val := by scalar_tac
              rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
              all_goals first | exact hge | exact absurd rfl (by assumption)
            simp only [h10, h15, h16, h20, ite_true, ite_false]
            step*
            simp [expectedSlotMask_ge31 i.val hge31]
        · exfalso; scalar_tac
    · have hcases : i = 0#u32 ∨ i = 1#u32 ∨ i = 2#u32 ∨ i = 3#u32 ∨ i = 4#u32 ∨
          i = 5#u32 ∨ i = 6#u32 ∨ i = 7#u32 ∨ i = 8#u32 ∨ i = 9#u32 := by scalar_tac
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact absurd rfl (by assumption)
  all_goals
    step*
    simp_all [expectedSlotMask, global_simps, U32.size, U32.numBits]
    rfl

theorem metric_slot_mask_spec (i : U32) :
    pma.metric_slot_mask i ⦃ r =>
      (i.val < 31 → 0 < r.val ∧ r.val ≤ 1048575) ∧
      (31 ≤ i.val → r.val = 0) ⦄ := by
  apply spec_mono (metric_slot_mask_eq i)
  intro r hr
  rw [hr]
  have hfin : ∀ n : Fin 31, 0 < expectedSlotMask n.val ∧ expectedSlotMask n.val ≤ 1048575 := by
    decide
  exact ⟨fun hlt => hfin ⟨i.val, hlt⟩, expectedSlotMask_ge31 i.val⟩

theorem evaluate (i : U32) (d : Array U32 20#usize) (peak : U32) (elapsed_ns : U64)
    (sm0_parts : U32) :
    pma.eval_metric i d peak elapsed_ns sm0_parts ⦃ r =>
      0 < r.2.val ∧ r.1.val < 2^62 ∧
      (i.val < 23 ∨ 31 ≤ i.val → r.1.val < 2^40) ∧
      (i.val = 3 ∨ i.val = 5 ∨ i.val = 8 ∨ (16 ≤ i.val ∧ i.val ≤ 22) → r.1.val ≤ 100 * r.2.val) ∧
      (23 ≤ i.val ∧ i.val < 31 ∧ elapsed_ns.val = 0 → r.1.val = 0 ∧ r.2.val = 1) ∧
      (i.val = 23 ∧ 0 < elapsed_ns.val ∧ elapsed_ns.val * max 1 sm0_parts.val < 2^64 →
        r.1.val = d.val[4]!.val * 1000000000 ∧ r.2.val = elapsed_ns.val * max 1 sm0_parts.val) ⦄ := by
  have product (x y : U32) : x.val * y.val < 2^64 := by
    have h := Nat.mul_le_mul (show x.val ≤ 4294967295 by scalar_tac)
      (show y.val ≤ 4294967295 by scalar_tac)
    omega
  have mul4 (x : U32) : x.val * 4 < 2^64 := by
    have hx : x.val ≤ 4294967295 := by scalar_tac
    omega
  unfold pma.eval_metric
  split <;> step*
  all_goals simp_all [global_simps,
    show (0#32#uscalar : U32).val = 0 by rfl,
    show (1#32#uscalar : U32).val = 1 by rfl,
    show (2#32#uscalar : U32).val = 2 by rfl,
    show (3#32#uscalar : U32).val = 3 by rfl,
    show (4#32#uscalar : U32).val = 4 by rfl,
    show (5#32#uscalar : U32).val = 5 by rfl,
    show (6#32#uscalar : U32).val = 6 by rfl,
    show (7#32#uscalar : U32).val = 7 by rfl,
    show (8#32#uscalar : U32).val = 8 by rfl,
    show (9#32#uscalar : U32).val = 9 by rfl,
    show (21#32#uscalar : U32).val = 21 by rfl,
    show (22#32#uscalar : U32).val = 22 by rfl,
    show (23#32#uscalar : U32).val = 23 by rfl,
    show (24#32#uscalar : U32).val = 24 by rfl,
    show (25#32#uscalar : U32).val = 25 by rfl,
    show (26#32#uscalar : U32).val = 26 by rfl,
    show (27#32#uscalar : U32).val = 27 by rfl,
    show (28#32#uscalar : U32).val = 28 by rfl,
    show (29#32#uscalar : U32).val = 29 by rfl,
    show (30#32#uscalar : U32).val = 30 by rfl]
  all_goals try omega
  all_goals scalar_tac

/-- Soundness of hardware counter-slot decoupling: `eval_metric` never depends on
    any counter word outside `metric_slot_mask`. -/
theorem eval_metric_slot_mask_sound (i : U32) (d1 d2 : Array U32 20#usize)
    (peak : U32) (elapsed_ns : U64) (sm0_parts : U32)
    (agree : ∀ mask : U32, pma.metric_slot_mask i = ok mask →
      ∀ k : Nat, k < 20 → (mask.val >>> k) % 2 = 1 → d1.val[k]! = d2.val[k]!) :
    pma.eval_metric i d1 peak elapsed_ns sm0_parts =
      pma.eval_metric i d2 peak elapsed_ns sm0_parts := by
  have idx_eq (j : Usize) (hj : j.val < 20) (heq : d1.val[j.val]! = d2.val[j.val]!) :
      Array.index_usize d1 j = Array.index_usize d2 j := by
    have h1 : Array.index_usize d1 j ⦃ x => x = d1.val[j.val]! ⦄ := by
      step*; simp_all [global_simps]
    have h2 : Array.index_usize d2 j ⦃ x => x = d2.val[j.val]! ⦄ := by
      step*; simp_all [global_simps]
    obtain ⟨x1, hx1, rfl⟩ := spec_imp_exists h1
    obtain ⟨x2, hx2, rfl⟩ := spec_imp_exists h2
    rw [hx1, hx2, heq]
  obtain ⟨mask, hmask, hmv⟩ := spec_imp_exists (metric_slot_mask_eq i)
  have hit (j : Usize) (hj : j.val < 20)
      (hbit : (expectedSlotMask i.val >>> j.val) % 2 = 1) :
      Array.index_usize d1 j = Array.index_usize d2 j :=
    idx_eq j hj (agree mask hmask j.val hj (by rw [hmv]; exact hbit))
  have hit_sub1 (hlo : 10 ≤ i.val) (hhi : i.val ≤ 20) :
      ∃ x : U32, i - 1#u32 = ok x ∧
        Array.index_usize d1 (UScalar.cast .Usize x) = Array.index_usize d2 (UScalar.cast .Usize x) := by
    have hsub : (i - 1#u32) ⦃ x => x.val = i.val - 1 ⦄ := by step*
    obtain ⟨x, hx, hxv⟩ := spec_imp_exists hsub
    have hbit_fin : ∀ n : Fin 21, 10 ≤ n.val → (expectedSlotMask n.val >>> (n.val - 1)) % 2 = 1 := by
      decide
    have hcast : (UScalar.cast .Usize x).val = i.val - 1 := by scalar_tac
    refine ⟨x, hx, hit (UScalar.cast .Usize x) (by omega) ?_⟩
    rw [hcast]
    exact hbit_fin ⟨i.val, by omega⟩ hlo
  unfold pma.eval_metric
  split
  case h_21 =>
    by_cases h10 : 10#u32 <= i
    · by_cases h15 : i <= 15#u32
      · simp only [h10, h15, ite_true]
        obtain ⟨x, hx, hidx⟩ := hit_sub1 (by scalar_tac) (by scalar_tac)
        simp [hx, lift, hidx, global_simps]
      · by_cases h16 : 16#u32 <= i
        · by_cases h20 : i <= 20#u32
          · simp only [h10, h15, h16, h20, ite_true, ite_false]
            obtain ⟨x, hx, hidx⟩ := hit_sub1 (by scalar_tac) (by scalar_tac)
            have h6_fin : ∀ n : Fin 21, 16 ≤ n.val → (expectedSlotMask n.val >>> 6) % 2 = 1 := by
              decide
            have h6eq := hit 6#usize (by decide) (h6_fin ⟨i.val, by scalar_tac⟩ (by scalar_tac))
            simp [hx, lift, hidx, h6eq, global_simps]
          · simp only [h10, h15, h16, h20, ite_true, ite_false]
        · simp only [h10, h15, h16, ite_true, ite_false]
    · have h16 : ¬(16#u32 <= i) := by scalar_tac
      simp only [h10, h16, ite_false]
  all_goals rw [hit _ (by decide) (by decide)]
  all_goals rw [hit _ (by decide) (by decide)]

end SamplingProof
