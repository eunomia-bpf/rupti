import Rupti.Proofs.Pc
import Rupti.Proofs.Pma
open Aeneas Aeneas.Std RustM WP rupti CoreModels
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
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
    pma.pm_interval_valid t ⦃ b => b = true ↔ 50000 ≤ t.val ∧ t.val ≤ 100000000 ⦄ := by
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
      0 < r.2.val ∧ r.1.val < 2^68 ∧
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
      0 < r.2.val ∧ r.1.val < 2^68 ∧
      (ns.val = 0 → r.1.val = 0 ∧ r.2.val = 1) ∧
      (0 < ns.val →
        r.1.val = a.val * 1000000000 ∧ r.2.val = ns.val * max 1 p.val) ⦄ := by
  have ha : a.val ≤ 4294967295 := by scalar_tac
  unfold pma.avg_rate_per_second
  by_cases hns : ns = 0#u64
  · simp only [hns, ite_true]
    step*
  · simp only [hns, ite_false]
    have hns_pos : 0 < ns.val := by scalar_tac
    have hp : max 1 p.val ≤ 4294967295 := by scalar_tac
    have bounded := Nat.mul_le_mul (show ns.val ≤ 2^64 - 1 by scalar_tac) hp
    have pos := Nat.mul_pos hns_pos (show 0 < max 1 p.val by omega)
    have hparts : (if p = 0#u32 then ok 1#u128 else ok (UScalar.cast .U128 p)) ⦃ parts =>
        parts.val = max 1 p.val ⦄ := by
      split <;> step*
      simp_all [global_simps]; omega
    apply spec_bind hparts
    intro parts eq
    step*
    simp_all [global_simps]; omega

def rate64 (n : Nat) := if n < 2^64 then n else 0

@[local step] theorem peak_rate_exact (a b c : U32) :
    pma.peak_rate a b c ⦃ r => r.val = rate64 (a.val * b.val * c.val) ⦄ := by
  have ab := Nat.mul_le_mul (show a.val ≤ 4294967295 by scalar_tac)
    (show b.val ≤ 4294967295 by scalar_tac)
  have abc := Nat.mul_le_mul ab (show c.val ≤ 4294967295 by scalar_tac)
  unfold pma.peak_rate rate64
  step*
  all_goals
    have hi : i.val = a.val := by scalar_tac
    have hj : i1.val = b.val := by scalar_tac
    have hk : i3.val = c.val := by scalar_tac
    have hm : i4.val = 2^64 - 1 := by rw [i4_post, UScalar.cast_val_eq]; rfl
    rw [i2_post, hi, hj, hk] at rate_post
    split <;> scalar_tac

theorem peak_dram_exact (bits khz : U32) :
    pma.peak_dram_bytes_per_sec bits khz ⦃ r =>
      r.val = if bits.val % 8 = 0 then rate64 (bits.val / 8 * khz.val * 2000) else 0 ⦄ := by
  unfold pma.peak_dram_bytes_per_sec
  step*; simp_all [global_simps, show ∀ x : Nat, x &&& 7 = x % 8 from fun x => Nat.and_two_pow_sub_one_eq_mod x 3]

def ltsSectors : pma.Variant → Nat
  | .Legacy => 0
  | .Volta | .Turing | .Ga10x => 1
  | .Ga10b | .Ada | .Gb202 | .Gb20b => 2
  | .Ampere | .Hopper | .Gb100 => 3

theorem peak_lts_exact (v : pma.Variant) (n khz : U32) :
    pma.peak_lts_sectors_per_sec v n khz ⦃ r =>
      r.val = rate64 (n.val * khz.val * (ltsSectors v * 1000)) ⦄ := by
  unfold pma.peak_lts_sectors_per_sec
  cases v <;> step* <;> simp_all [global_simps, ltsSectors]

@[local step] theorem throughput_window_representable_exact (peak ns : U64) :
    pma.throughput_window_representable peak ns ⦃ b =>
      b = true ↔ peak.val ≠ 0 ∧ peak.val * ns.val ≤ (2^32 - 1) * 1000000000 ⦄ := by
  have bound := Nat.mul_le_mul (show peak.val ≤ 18446744073709551615 by scalar_tac)
    (show ns.val ≤ 18446744073709551615 by scalar_tac)
  unfold pma.throughput_window_representable
  rw [show core.num.U32.MAX = 4294967295#u32 by rfl]
  step*
  simp_all [global_simps]

theorem throughput_window_representable_sound (peak ns : U64) (c : Nat)
    (subpeak : c * 1000000000 ≤ peak.val * ns.val) :
    pma.throughput_window_representable peak ns ⦃ b => b = true → c < 2^32 ⦄ := by
  apply spec_mono (throughput_window_representable_exact peak ns)
  intro b hb fits
  have := (hb.mp fits).2
  omega

@[local step] theorem lts_window_representable_exact (peak ns : U64) :
    pma.lts_window_representable peak ns ⦃ b =>
      b = true ↔ peak.val ≠ 0 ∧ peak.val * 4 * ns.val ≤ (2^32 - 1) * 1000000000 ⦄ := by
  have bound := Nat.mul_le_mul (show peak.val ≤ 18446744073709551615 by scalar_tac)
    (show ns.val ≤ 18446744073709551615 by scalar_tac)
  unfold pma.lts_window_representable
  rw [show core.num.U32.MAX = 4294967295#u32 by rfl, pma.LTS_BURST_HEADROOM,
      Nat.mul_right_comm peak.val 4 ns.val]
  step*
  simp_all [global_simps]
  omega

theorem lts_window_representable_sound (peak ns : U64) (c : Nat)
    (burst : c * 1000000000 ≤ peak.val * 4 * ns.val)
    (fits : pma.lts_window_representable peak ns = ok true) : c < 2^32 := by
  have exactGuard := lts_window_representable_exact peak ns
  rw [fits, spec_ok] at exactGuard
  have := (exactGuard.mp rfl).2
  omega

def throughput (count exposure : Nat) : Nat × Nat :=
  let q := count * 10000000000000000000 / exposure
  if exposure = 0 then (0, 1)
  else if q ≥ 10000000000 then (100, 1)
  else (q, 100000000)

theorem throughput_exact (a b ns : U64) :
    pma.throughput_pct_of_peak a b ns ⦃ r =>
      (r.1.val, r.2.val) = throughput a.val (b.val * ns.val) ⦄ := by
  have bound := Nat.mul_le_mul (show b.val ≤ 18446744073709551615 by scalar_tac)
    (show ns.val ≤ 18446744073709551615 by scalar_tac)
  have ha : a.val ≤ 18446744073709551615 := by scalar_tac
  unfold pma.throughput_pct_of_peak
  step*
  all_goals
    have hi : i.val = b.val := by scalar_tac
    have hj : i1.val = ns.val := by scalar_tac
    rw [hi, hj] at exposure_post
    unfold throughput
    simp only [← exposure_post]
  · simp_all [global_simps]
  all_goals
    have hk : i2.val = a.val := by scalar_tac
    rw [i3_post, hk] at scaled_post
    split_ifs <;> simp only [Prod.mk.injEq] <;> scalar_tac

private theorem scaled_lt_iff (count exposure : Nat) (positive : 0 < exposure) :
    count * 10000000000000000000 / exposure < 10000000000 ↔
    count * 1000000000 < exposure := by
  rw [Nat.div_lt_iff_lt_mul positive, Nat.mul_comm 10000000000,
    show (10000000000000000000 : Nat) = 1000000000 * 10000000000 by decide, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_right (by decide)

/-- For positive exposure the result either saturates exactly, or brackets
    the true percentage between consecutive hundred-millionths. -/
theorem throughput_rounding (count exposure : Nat) (positive : 0 < exposure) :
    let r := throughput count exposure
    if exposure ≤ count * 1000000000 then r = (100, 1)
    else r.2 = 100000000 ∧
      r.1 * exposure ≤ 100 * count * 1000000000 * r.2 ∧
      100 * count * 1000000000 * r.2 < (r.1 + 1) * exposure := by
  have small := scaled_lt_iff count exposure positive
  simp only [throughput, ite_eq_right (Nat.ne_of_gt positive)]
  split
  · split <;> first | rfl | omega
  · split
    · omega
    dsimp only
    rw [show 100 * count * 1000000000 * 100000000 = count * 10000000000000000000 by omega]
    refine ⟨rfl, Nat.div_mul_le_self _ _, ?_⟩
    rw [← Nat.div_lt_iff_lt_mul positive]
    omega

@[local step] theorem throughput_bounds (a b ns : U64) :
    pma.throughput_pct_of_peak a b ns ⦃ r =>
      0 < r.2.val ∧ r.1.val < 2^40 ∧ r.1.val ≤ 100 * r.2.val ∧
      (b.val = 0 ∨ ns.val = 0 → r.1.val = 0 ∧ r.2.val = 1) ∧
      (a.val * 1000000000 < b.val * ns.val → r.1.val < 100 * r.2.val) ⦄ := by
  apply spec_mono (throughput_exact a b ns)
  intro r hr
  unfold throughput at hr
  dsimp only at hr
  split_ifs at hr <;> simp only [Prod.mk.injEq] at hr
  · omega
  all_goals
    have hn : b.val ≠ 0 ∧ ns.val ≠ 0 := by
      constructor <;> intro h <;> simp_all
    constructor
    · omega
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro h
    have := (scaled_lt_iff _ _ (by omega : 0 < b.val * ns.val)).mpr h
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
  | 31 => 1 <<< 2
  | 32 => 1 <<< 3
  | 33 => 1 <<< 9
  | 34 => 1 <<< 10
  | 43 => 1 <<< 1
  | 44 => (1 <<< 4) ||| (1 <<< 6)
  | 45 => 1 <<< 6
  | 46 => 1 <<< 4
  | 47 => (1 <<< 13) ||| (1 <<< 14)
  | 48 => 1 <<< 3
  | 49 => 1 <<< 9
  | 50 => 1 <<< 10
  | 51 => 1 <<< 2
  | 52 => 1 <<< 7
  | 53 => 1 <<< 3
  | 54 => 1 <<< 9
  | 55 => 1 <<< 10
  | 56 => 1 <<< 2
  | 57 => 1 <<< 7
  | k =>
    if 10 ≤ k ∧ k ≤ 15 then 1 <<< (k - 1)
    else if 16 ≤ k ∧ k ≤ 20 then (1 <<< 6) ||| (1 <<< (k - 1))
    else 0

private theorem expectedSlotMask_ge35 (n : Nat) (h : 35 ≤ n) (hgap : n < 43 ∨ 57 < n) :
    expectedSlotMask n = 0 := by
  rcases hgap with hlt | hgt
  · have : n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · unfold expectedSlotMask
    split <;> first | omega | (split_ifs <;> omega)

theorem metric_slot_mask_eq (i : U32) :
    pma.metric_slot_mask i ⦃ r => r.val = expectedSlotMask i.val ⦄ := by
  unfold pma.metric_slot_mask
  split
  case h_40 _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34
      h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 =>
    by_cases h10 : 10#u32 <= i
    · by_cases h15 : i <= 15#u32
      · clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34
          h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57
        have hvals : i = 10#u32 ∨ i = 11#u32 ∨ i = 12#u32 ∨
            i = 13#u32 ∨ i = 14#u32 ∨ i = 15#u32 := by scalar_tac
        rcases hvals with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [h10, h15, ite_true]; step*; simp_all [expectedSlotMask, global_simps, U32.size, U32.numBits])
      · by_cases h16 : 16#u32 <= i
        · by_cases h20 : i <= 20#u32
          · clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34
              h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57
            have hvals : i = 16#u32 ∨ i = 17#u32 ∨ i = 18#u32 ∨
                i = 19#u32 ∨ i = 20#u32 := by scalar_tac
            rcases hvals with rfl | rfl | rfl | rfl | rfl <;>
              (simp only [h10, h15, h16, h20, ite_true, ite_false]; step*; simp_all [expectedSlotMask, global_simps, U32.size, U32.numBits])
          · have hgap : 35 ≤ i.val ∧ (i.val < 43 ∨ 57 < i.val) := by
              have hval : i.val ≠ 21 ∧ i.val ≠ 22 ∧ i.val ≠ 23 ∧ i.val ≠ 24 ∧ i.val ≠ 25 ∧
                  i.val ≠ 26 ∧ i.val ≠ 27 ∧ i.val ≠ 28 ∧ i.val ≠ 29 ∧ i.val ≠ 30 ∧
                  i.val ≠ 31 ∧ i.val ≠ 32 ∧ i.val ≠ 33 ∧ i.val ≠ 34 ∧ i.val ≠ 43 ∧
                  i.val ≠ 44 ∧ i.val ≠ 45 ∧ i.val ≠ 46 ∧ i.val ≠ 47 ∧ i.val ≠ 48 ∧
                  i.val ≠ 49 ∧ i.val ≠ 50 ∧ i.val ≠ 51 ∧ i.val ≠ 52 ∧ i.val ≠ 53 ∧
                  i.val ≠ 54 ∧ i.val ≠ 55 ∧ i.val ≠ 56 ∧ i.val ≠ 57 := by
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h21
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h22
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h23
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h24
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h25
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h26
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h27
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h28
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h29
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h30
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h31
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h32
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h33
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h34
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h43
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h44
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h45
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h46
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h47
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h48
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h49
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h50
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h51
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h52
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h53
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h54
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h55
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h56
                · intro h; exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h57
              have hb1 : 21 ≤ i.val := by scalar_tac
              omega
            simp only [h10, h15, h16, h20, ite_true, ite_false]
            step*
            simp [expectedSlotMask_ge35 i.val hgap.1 hgap.2]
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
      ((i.val < 35 ∨ 43 ≤ i.val ∧ i.val ≤ 57) → 0 < r.val ∧ r.val ≤ 1048575) ∧
      ((35 ≤ i.val ∧ (i.val < 43 ∨ 57 < i.val)) → r.val = 0) ⦄ := by
  apply spec_mono (metric_slot_mask_eq i)
  intro r hr
  rw [hr]
  have hfin : ∀ n : Fin 58, 0 < expectedSlotMask n.val ∧ expectedSlotMask n.val ≤ 1048575 ∨
      expectedSlotMask n.val = 0 := by
    decide
  constructor
  · intro hdom
    have hlt : i.val < 58 := by omega
    rcases hfin ⟨i.val, hlt⟩ with hpos | hzero
    · exact hpos
    · exfalso
      have hne : ∀ n : Fin 58, (n.val < 35 ∨ 43 ≤ n.val ∧ n.val ≤ 57) →
          expectedSlotMask n.val ≠ 0 := by decide
      exact hne ⟨i.val, hlt⟩ hdom hzero
  · intro hgap
    exact expectedSlotMask_ge35 i.val hgap.1 hgap.2

@[local step] theorem dram_window_representable_exact (peak ns : U64) :
    pma.dram_window_representable peak ns ⦃ b =>
      b = true ↔ peak.val ≠ 0 ∧
        peak.val * ns.val ≤ (2^32 - 1) * 32 * 1000000000 ⦄ := by
  unfold pma.dram_window_representable
  rw [show core.num.U32.MAX = 4294967295#u32 by rfl]
  step*
  simp_all [global_simps]

@[local step] theorem sector_rate_spec (a : U32) (ns : U64) :
    pma.sector_rate a ns ⦃ r =>
      0 < r.2.val ∧ r.1.val < 2^68 ∧
      (ns.val = 0 → r.1.val = 0 ∧ r.2.val = 1) ∧
      (0 < ns.val → r.1.val = a.val * 32 * 1000000000 ∧ r.2.val = ns.val) ⦄ := by
  have prod : a.val * 32 * 1000000000 < 2^68 := by
    have ha : a.val ≤ 4294967295 := by scalar_tac
    omega
  unfold pma.sector_rate
  step*
  all_goals
    constructor
    · scalar_tac
    constructor
    · scalar_tac
    constructor
    · intro hns
      exfalso; exact absurd hns (by scalar_tac)
    · intro hpos
      constructor <;> scalar_tac

@[local step] theorem widen_spec (x : U64) (y : U128) :
    pma.widen (x, y) ⦃ r => r.1.val = x.val ∧ r.2.val = y.val ⦄ := by
  unfold pma.widen
  step*

theorem sampled_dram_throughput_exact (a : U32) (peak ns : U64) :
    pma.sampled_dram_throughput a peak ns ⦃ r =>
      (r.1.val, r.2.val) =
        if peak.val ≠ 0 ∧ peak.val * ns.val ≤ (2^32 - 1) * 32 * 1000000000
          then throughput (a.val * 32) (peak.val * ns.val) else (0, 1) ⦄ := by
  unfold pma.sampled_dram_throughput
  apply spec_bind (dram_window_representable_exact peak ns)
  intro b hb
  by_cases hrep : b = true
  · subst hrep
    simp only [ite_true]
    have hb' : peak.val ≠ 0 ∧ peak.val * ns.val ≤ (2^32 - 1) * 32 * 1000000000 :=
      hb.mp rfl
    step
    step
    have hi : i1.val = a.val * 32 := by rw [i1_post, i_post]; simp [global_simps]
    apply spec_bind (throughput_exact i1 peak ns)
    intro p hp
    rw [hi] at hp
    obtain ⟨num, den⟩ := p
    step*
  · have hb' : b = false := by cases b <;> simp_all
    subst hb'
    try simp only [ite_false]
    step*
    try simp_all [global_simps]

@[local step] theorem sampled_dram_throughput_bounds (a : U32) (peak ns : U64) :
    pma.sampled_dram_throughput a peak ns ⦃ r =>
      0 < r.2.val ∧ r.1.val < 2^40 ∧ r.1.val ≤ 100 * r.2.val ∧
      (peak.val = 0 ∨ ns.val = 0 ∨ (2^32 - 1) * 32 * 1000000000 < peak.val * ns.val →
        r.1.val = 0 ∧ r.2.val = 1) ⦄ := by
  unfold pma.sampled_dram_throughput
  apply spec_bind (dram_window_representable_exact peak ns)
  intro b hb
  by_cases hrep : b = true
  · subst hrep
    simp only [ite_true]
    have hb' : peak.val ≠ 0 ∧ peak.val * ns.val ≤ (2^32 - 1) * 32 * 1000000000 :=
      hb.mp rfl
    step
    step
    apply spec_bind (throughput_bounds i1 peak ns)
    intro p hp
    obtain ⟨num, den⟩ := p
    step*
  · have hb' : b = false := by cases b <;> simp_all
    subst hb'
    try simp only [ite_false]
    try step*
    try simp_all [global_simps]

theorem evaluate_throughput_exact (i : U32) (d : Array U32 20#usize)
    (peak parts : U32) (ns dram lts : U64) (range : 31 ≤ i.val ∧ i.val ≤ 34) :
    pma.eval_metric_with_peaks i d peak ns parts dram lts ⦃ r =>
      let slot := if i.val = 31 then 2 else if i.val = 32 then 3 else if i.val = 33 then 9 else 10
      let rate := if i.val = 31 then lts.val else dram.val
      let exposure := rate * ns.val
      let limit := if i.val = 31 then rate * 4 * ns.val else exposure
      (r.1.val, r.2.val) = if rate ≠ 0 ∧ limit ≤ (if i.val = 31 then (2^32 - 1) * 1000000000
          else (2^32 - 1) * 32 * 1000000000)
        then throughput (if i.val = 31 then d.val[slot]!.val
          else d.val[slot]!.val * 32) exposure else (0, 1) ⦄ := by
  have ids : i = (31#32#uscalar : U32) ∨ i = (32#32#uscalar : U32) ∨ i = (33#32#uscalar : U32) ∨ i = (34#32#uscalar : U32) := by
    have h : i = 31#u32 ∨ i = 32#u32 ∨ i = 33#u32 ∨ i = 34#u32 := by scalar_tac
    exact h
  rcases ids with rfl | rfl | rfl | rfl
  · -- metric 31: LTS window guard then throughput_pct_of_peak
    unfold pma.eval_metric_with_peaks
    simp only [global_simps]
    apply spec_bind (lts_window_representable_exact lts ns)
    intro b hb
    by_cases hrep : b = true
    · subst hrep
      simp only [ite_true]
      step
      step
      apply spec_bind (throughput_exact i1 lts ns)
      intro p hp
      step*
      apply spec_mono (widen_spec p.1 p.2)
      intro r hr
      have hi : i1.val = d.val[2]!.val := by rw [i1_post, i_post1]; simp [global_simps]
      rw [hi] at hp
      have hb' : lts.val ≠ 0 ∧ lts.val * 4 * ns.val ≤ (2^32 - 1) * 1000000000 := hb.mp rfl
      simp only [show (31#32#uscalar : U32).val = 31 by rfl, ite_true] at ⊢
      by_cases hc : lts.val ≠ 0 ∧ lts.val * 4 * ns.val ≤ (2^32 - 1) * 1000000000
      · rw [if_pos hc, hr.1, hr.2]; exact hp
      · exfalso; exact hc ⟨hb'.1, hb'.2⟩
    · have hb' : b = false := by cases b <;> simp_all
      subst hb'
      try simp only [ite_false]
      try step*
      simp only [show (31#32#uscalar : U32).val = 31 by rfl, ite_true] at ⊢
      by_cases hc : lts.val ≠ 0 ∧ lts.val * 4 * ns.val ≤ (2^32 - 1) * 1000000000
      · exfalso; exact absurd (hb.mpr hc) (by decide)
      · rw [if_neg hc]; rfl
  · -- metric 32
    unfold pma.eval_metric_with_peaks
    simp only [global_simps]
    step
    apply spec_mono (sampled_dram_throughput_exact _ _ _)
    intro r hr
    rw [hr]
    simp only [show (32#32#uscalar : U32).val = 32 by rfl]
    rw [if_neg (show ¬((32:Nat) = 31) by decide)]
    simp only [ite_true]
    try rw [if_neg (show ¬((32:Nat) = 31) by decide)]
    try rw [if_neg (show ¬((32:Nat) = 32) by decide)]
    try rw [if_neg (show ¬((32:Nat) = 33) by decide)]
    rw [if_neg (show ¬((32:Nat) = 31) by decide)]
    by_cases hc : dram.val ≠ 0 ∧ dram.val * ns.val ≤ (2^32 - 1) * 32 * 1000000000
    · rw [if_pos hc]
      conv_rhs => rw [if_pos hc]
      rw [i_post1]
      have h3231 : ((32:Nat) = 31) ↔ False := by decide
      simp only [h3231, if_false]
      have hge32 : (↑d : List U32)[3]! = (↑d : List U32)[3] :=
        getElem!_pos (↑d : List U32) 3 (show 3 < (↑d : List U32).length from i_post)
      rw [hge32]
    · rw [if_neg hc]
      conv_rhs => rw [if_neg hc]
  · -- metric 33
    unfold pma.eval_metric_with_peaks
    simp only [global_simps]
    step
    apply spec_mono (sampled_dram_throughput_exact _ _ _)
    intro r hr
    rw [hr]
    simp only [show (33#32#uscalar : U32).val = 33 by rfl]
    rw [if_neg (show ¬((33:Nat) = 31) by decide),
        if_neg (show ¬((33:Nat) = 32) by decide)]
    simp only [ite_true]
    try rw [if_neg (show ¬((33:Nat) = 31) by decide)]
    try rw [if_neg (show ¬((33:Nat) = 32) by decide)]
    try rw [if_neg (show ¬((33:Nat) = 33) by decide)]
    rw [if_neg (show ¬((33:Nat) = 31) by decide)]
    by_cases hc : dram.val ≠ 0 ∧ dram.val * ns.val ≤ (2^32 - 1) * 32 * 1000000000
    · rw [if_pos hc]
      conv_rhs => rw [if_pos hc]
      rw [i_post1]
      have h3331 : ((33:Nat) = 31) ↔ False := by decide
      simp only [h3331, if_false]
      have hge33 : (↑d : List U32)[9]! = (↑d : List U32)[9] :=
        getElem!_pos (↑d : List U32) 9 (show 9 < (↑d : List U32).length from i_post)
      rw [hge33]
    · rw [if_neg hc]
      conv_rhs => rw [if_neg hc]
  · -- metric 34
    unfold pma.eval_metric_with_peaks
    simp only [global_simps]
    step
    apply spec_mono (sampled_dram_throughput_exact _ _ _)
    intro r hr
    rw [hr]
    simp only [show (34#32#uscalar : U32).val = 34 by rfl]
    rw [if_neg (show ¬((34:Nat) = 31) by decide),
        if_neg (show ¬((34:Nat) = 32) by decide), if_neg (show ¬((34:Nat) = 33) by decide)]
    try simp only [ite_true]
    try rw [if_neg (show ¬((34:Nat) = 31) by decide)]
    try rw [if_neg (show ¬((34:Nat) = 32) by decide)]
    try rw [if_neg (show ¬((34:Nat) = 33) by decide)]
    rw [if_neg (show ¬((34:Nat) = 31) by decide)]
    by_cases hc : dram.val ≠ 0 ∧ dram.val * ns.val ≤ (2^32 - 1) * 32 * 1000000000
    · rw [if_pos hc]
      conv_rhs => rw [if_pos hc]
      rw [i_post1]
      have h3431 : ((34:Nat) = 31) ↔ False := by decide
      simp only [h3431, if_false]
      have hge34 : (↑d : List U32)[10]! = (↑d : List U32)[10] :=
        getElem!_pos (↑d : List U32) 10 (show 10 < (↑d : List U32).length from i_post)
      rw [hge34]
    · rw [if_neg hc]
      conv_rhs => rw [if_neg hc]

theorem evaluate (i : U32) (d : Array U32 20#usize) (peak : U32) (elapsed_ns : U64)
    (sm0_parts : U32) (dram lts : U64) :
    pma.eval_metric_with_peaks i d peak elapsed_ns sm0_parts dram lts ⦃ r =>
      0 < r.2.val ∧ r.1.val < 2^68 ∧
      (i.val < 23 ∨ 31 ≤ i.val → r.1.val < 2^40) ∧
      (i.val = 3 ∨ i.val = 5 ∨ i.val = 8 ∨ (16 ≤ i.val ∧ i.val ≤ 22) ∨ 31 ≤ i.val → r.1.val ≤ 100 * r.2.val) ∧
      (23 ≤ i.val ∧ i.val < 35 ∧ elapsed_ns.val = 0 → r.1.val = 0 ∧ r.2.val = 1) ∧
      (31 ≤ i.val ∧ i.val ≤ 34 ∧
        (if i.val = 31 then (2^32 - 1) * 1000000000
          else (2^32 - 1) * 32 * 1000000000) <
        (if i.val = 31 then lts.val * 4 else dram.val) * elapsed_ns.val →
        r.1.val = 0 ∧ r.2.val = 1) ∧
      (i.val = 23 ∧ 0 < elapsed_ns.val →
        r.1.val = d.val[4]!.val * 1000000000 ∧ r.2.val = elapsed_ns.val * max 1 sm0_parts.val) ⦄ := by
  have product (x y : U32) : x.val * y.val < 2^64 := by
    have h := Nat.mul_le_mul (show x.val ≤ 4294967295 by scalar_tac)
      (show y.val ≤ 4294967295 by scalar_tac)
    omega
  have mul4 (x : U32) : x.val * 4 < 2^64 := by
    have hx : x.val ≤ 4294967295 := by scalar_tac
    omega
  unfold pma.eval_metric_with_peaks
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
    show (10#32#uscalar : U32).val = 10 by rfl,
    show (11#32#uscalar : U32).val = 11 by rfl,
    show (12#32#uscalar : U32).val = 12 by rfl,
    show (13#32#uscalar : U32).val = 13 by rfl,
    show (14#32#uscalar : U32).val = 14 by rfl,
    show (15#32#uscalar : U32).val = 15 by rfl,
    show (16#32#uscalar : U32).val = 16 by rfl,
    show (17#32#uscalar : U32).val = 17 by rfl,
    show (18#32#uscalar : U32).val = 18 by rfl,
    show (19#32#uscalar : U32).val = 19 by rfl,
    show (20#32#uscalar : U32).val = 20 by rfl,
    show (35#32#uscalar : U32).val = 35 by rfl,
    show (36#32#uscalar : U32).val = 36 by rfl,
    show (37#32#uscalar : U32).val = 37 by rfl,
    show (38#32#uscalar : U32).val = 38 by rfl,
    show (39#32#uscalar : U32).val = 39 by rfl,
    show (40#32#uscalar : U32).val = 40 by rfl,
    show (41#32#uscalar : U32).val = 41 by rfl,
    show (42#32#uscalar : U32).val = 42 by rfl,
    show (43#32#uscalar : U32).val = 43 by rfl,
    show (44#32#uscalar : U32).val = 44 by rfl,
    show (45#32#uscalar : U32).val = 45 by rfl,
    show (46#32#uscalar : U32).val = 46 by rfl,
    show (47#32#uscalar : U32).val = 47 by rfl,
    show (48#32#uscalar : U32).val = 48 by rfl,
    show (49#32#uscalar : U32).val = 49 by rfl,
    show (50#32#uscalar : U32).val = 50 by rfl,
    show (51#32#uscalar : U32).val = 51 by rfl,
    show (52#32#uscalar : U32).val = 52 by rfl,
    show (53#32#uscalar : U32).val = 53 by rfl,
    show (54#32#uscalar : U32).val = 54 by rfl,
    show (55#32#uscalar : U32).val = 55 by rfl,
    show (56#32#uscalar : U32).val = 56 by rfl,
    show (57#32#uscalar : U32).val = 57 by rfl,
    show (21#32#uscalar : U32).val = 21 by rfl,
    show (22#32#uscalar : U32).val = 22 by rfl,
    show (23#32#uscalar : U32).val = 23 by rfl,
    show (24#32#uscalar : U32).val = 24 by rfl,
    show (25#32#uscalar : U32).val = 25 by rfl,
    show (26#32#uscalar : U32).val = 26 by rfl,
    show (27#32#uscalar : U32).val = 27 by rfl,
    show (28#32#uscalar : U32).val = 28 by rfl,
    show (29#32#uscalar : U32).val = 29 by rfl,
    show (30#32#uscalar : U32).val = 30 by rfl,
    show (31#32#uscalar : U32).val = 31 by rfl,
    show (32#32#uscalar : U32).val = 32 by rfl,
    show (33#32#uscalar : U32).val = 33 by rfl,
    show (34#32#uscalar : U32).val = 34 by rfl]
  all_goals try omega
  all_goals first
    | (apply spec_mono (widen_spec p.1 p.2); intro r hr; simp_all [global_simps]; omega)
    | (apply spec_mono (widen_spec p.1 p.2); intro r hr; rw [hr.1, hr.2]; repeat constructor <;> omega)
    | (apply spec_mono (widen_spec p.1 p.2); intro r hr; rw [hr.1]; omega)
    | (apply spec_mono (widen_spec p.1 p.2); intro r hr; simp_all [global_simps]; omega)
    | scalar_tac

theorem eval_metric_spec (i : U32) (d : Array U32 20#usize)
    (peak : U32) (ns : U64) (parts : U32) :
    pma.eval_metric i d peak ns parts =
      pma.eval_metric_with_peaks i d peak ns parts 0#u64 0#u64 := by
  rfl

theorem eval_metric_missing_peaks (i : U32) (d : Array U32 20#usize)
    (peak : U32) (ns : U64) (parts : U32) (range : 31 ≤ i.val ∧ i.val ≤ 34) :
    pma.eval_metric i d peak ns parts ⦃ r => (r.1.val, r.2.val) = (0, 1) ⦄ := by
  rw [eval_metric_spec]
  apply spec_mono (evaluate_throughput_exact _ _ _ _ _ _ _ range)
  intro r hr
  simpa [throughput, global_simps] using hr

/-- `eval_metric_with_peaks` never depends on
    any counter word outside `metric_slot_mask`. -/
theorem eval_metric_slot_mask_sound (i : U32) (d1 d2 : Array U32 20#usize)
    (peak : U32) (elapsed_ns : U64) (sm0_parts : U32) (dram lts : U64)
    (agree : ∀ mask : U32, pma.metric_slot_mask i = ok mask →
      ∀ k : Nat, k < 20 → (mask.val >>> k) % 2 = 1 → d1.val[k]! = d2.val[k]!) :
    pma.eval_metric_with_peaks i d1 peak elapsed_ns sm0_parts dram lts =
      pma.eval_metric_with_peaks i d2 peak elapsed_ns sm0_parts dram lts := by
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
  unfold pma.eval_metric_with_peaks
  split
  case h_27 =>
    by_cases h12 : 12#u32 <= i
    · by_cases h15 : i <= 15#u32
      · simp only [h12, h15, ite_true]
        obtain ⟨x, hx, hidx⟩ := hit_sub1 (by scalar_tac) (by scalar_tac)
        simp [hx, lift, hidx, global_simps]
      · by_cases h16 : 16#u32 <= i
        · by_cases h20 : i <= 20#u32
          · simp only [h12, h15, h16, h20, ite_true, ite_false]
            obtain ⟨x, hx, hidx⟩ := hit_sub1 (by scalar_tac) (by scalar_tac)
            have h6_fin : ∀ n : Fin 21, 16 ≤ n.val → (expectedSlotMask n.val >>> 6) % 2 = 1 := by
              decide
            have h6eq := hit 6#usize (by decide) (h6_fin ⟨i.val, by scalar_tac⟩ (by scalar_tac))
            simp [hx, lift, hidx, h6eq, global_simps]
          · simp only [h12, h15, h16, h20, ite_true, ite_false]
        · simp only [h12, h15, h16, ite_true, ite_false]
    · by_cases h16 : 16#u32 <= i
      · by_cases h20 : i <= 20#u32
        · simp only [h12, h16, h20, ite_true, ite_false]
          obtain ⟨x, hx, hidx⟩ := hit_sub1 (by scalar_tac) (by scalar_tac)
          have h6_fin : ∀ n : Fin 21, 16 ≤ n.val → (expectedSlotMask n.val >>> 6) % 2 = 1 := by
            decide
          have h6eq := hit 6#usize (by decide) (h6_fin ⟨i.val, by scalar_tac⟩ (by scalar_tac))
          simp [hx, lift, hidx, h6eq, global_simps]
        · simp only [h12, h16, h20, ite_true, ite_false]
      · simp only [h12, h16, ite_true, ite_false]
  all_goals rw [hit _ (by decide) (by decide)]
  all_goals rw [hit _ (by decide) (by decide)]


@[local step] theorem periodic_slots_bound (i : U32) :
    pma.periodic_metric_slot_mask i ⦃ m => m.val < 2^20 ⦄ := by
  unfold pma.periodic_metric_slot_mask
  apply spec_mono (metric_slot_mask_spec i)
  intro m hm
  by_cases hdom : i.val < 35 ∨ 43 ≤ i.val ∧ i.val ≤ 57
  · have := (hm.1 hdom).2; omega
  · have hgap : 35 ≤ i.val ∧ (i.val < 43 ∨ 57 < i.val) := by omega
    rw [hm.2 hgap]
    decide

@[local step] theorem descriptor_valid (i : U32) :
    pma.formula i ⦃ result => ∀ slot, result = .Some (.Rate slot) → slot.val < 20 ⦄ := by
  unfold pma.formula
  split <;> step*

theorem formula_selected (i : U32) :
    pma.formula_bit i ⦃ b => b ≠ 0#u64 → i.val < 64 ⦄ := by
  unfold pma.formula_bit
  split
  · apply spec_bind (descriptor_valid i)
    intro r _
    cases r <;> simp [CoreModels.core.option.Option.is_some]; step*
  · simp

theorem descriptor_slots (f : pma.Formula) :
    pma.formula_slots f ⦃ m => m.val < 2^20 ⦄ := by
  cases f with
  | Counter i => exact periodic_slots_bound i
  | Rate s =>
    simp only [pma.formula_slots]
    split
    · rename_i h
      have bound : s.val < 20 := by scalar_tac
      have finite : ∀ k : Fin 20, (1#32 <<< k.val).toNat < 2^20 := by decide
      have shift : 1#u32 <<< s = ok (⟨1#32 <<< s.val⟩ : U32) := by
        simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
        split
        · rfl
        · scalar_tac
      rw [shift, spec_ok]
      exact finite ⟨s.val, bound⟩
    · step*
  | Duration => change ok 0#u32 ⦃ m => m.val < 2^20 ⦄; step*
  | ActiveWarps => change ok 64#u32 ⦃ m => m.val < 2^20 ⦄; step*
  | PcieTotal =>
    simp only [pma.formula_slots, show 1#u32 <<< 13#i32 = ok 8192#u32 by rfl,
      show 1#u32 <<< 14#i32 = ok 16384#u32 by rfl, bind_ok, spec_ok]
    decide
  | WarpsAvgElapsed =>
    simp only [pma.formula_slots, show 1#u32 <<< 4#i32 = ok 16#u32 by rfl,
      show 1#u32 <<< 6#i32 = ok 64#u32 by rfl, bind_ok, spec_ok]
    decide
  | PcieBytesRate =>
    simp only [pma.formula_slots, show 1#u32 <<< 13#i32 = ok 8192#u32 by rfl,
      show 1#u32 <<< 14#i32 = ok 16384#u32 by rfl, bind_ok, spec_ok]
    decide
  | Sectors s | TBytes s | TBytesRate s =>
    simp only [pma.formula_slots]
    split
    · rename_i h
      have bound : s.val < 20 := by scalar_tac
      have finite : ∀ k : Fin 20, (1#32 <<< k.val).toNat < 2^20 := by decide
      have shift : 1#u32 <<< s = ok (⟨1#32 <<< s.val⟩ : U32) := by
        simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
        split
        · rfl
        · scalar_tac
      rw [shift, spec_ok]
      exact finite ⟨s.val, bound⟩
    · step*

theorem formula_evaluation (i : U32) (d : Array U32 20#usize) (peak : U32)
    (ns : U64) (parts : U32) (dram lts : U64) :
    pma.eval_formula i d peak ns parts dram lts ⦃ r => 0 < r.2.val ⦄ := by
  unfold pma.eval_formula
  apply spec_bind (descriptor_valid i)
  intro r _
  cases r with
  | none => step*
  | some f =>
    cases f with
    | Counter id =>
      apply spec_mono (evaluate id d peak ns parts dram lts)
      exact fun _ h => h.1
    | _ => first
        | (step*; apply spec_mono (widen_spec p.1 p.2); intro r hr; simp_all [global_simps])
        | step*

/-- Equal inputs on just the descriptor's bits suffice, including the
    empty dependency set for timestamp duration. -/
theorem eval_formula_slots_sound (i : U32) (a b : Array U32 20#usize)
    (peak parts : U32) (ns dram lts : U64)
    (agree : ∀ f mask, pma.formula i = ok (.Some f) → pma.formula_slots f = ok mask →
      ∀ k : Nat, k < 20 → (mask.val >>> k) % 2 = 1 → a.val[k]! = b.val[k]!) :
    pma.eval_formula i a peak ns parts dram lts = pma.eval_formula i b peak ns parts dram lts := by
  have hit (f : pma.Formula) (m : U32) (hf : pma.formula i = ok (.Some f))
      (hm : pma.formula_slots f = ok m) (k : Usize) (hk : k.val < 20)
      (bit : (m.val >>> k.val) % 2 = 1) :
      Array.index_usize a k = Array.index_usize b k := by
    have idx (d : Array U32 20#usize) : Array.index_usize d k ⦃ x => x = d.val[k.val]! ⦄ := by
      step*; simp_all [global_simps]
    obtain ⟨_, ha, rfl⟩ := spec_imp_exists (idx a)
    obtain ⟨_, hb, rfl⟩ := spec_imp_exists (idx b)
    rw [ha, hb, agree f m hf hm k.val hk bit]
  unfold pma.eval_formula
  obtain ⟨r, hr, _⟩ := spec_imp_exists (descriptor_valid i)
  rw [hr, bind_ok, bind_ok]
  rcases r with _ | f
  · rfl
  cases f with
  | Duration => rfl
  | Counter id =>
    apply eval_metric_slot_mask_sound
    intro mask hm
    exact agree _ _ hr (by simp [pma.formula_slots, pma.periodic_metric_slot_mask, hm])
  | PcieTotal =>
    have h := hit _ 24576#u32 hr (by
      simp only [pma.formula_slots, show 1#u32 <<< 13#i32 = ok 8192#u32 by rfl,
        show 1#u32 <<< 14#i32 = ok 16384#u32 by rfl, bind_ok]
      rfl)
    simp only [h 13#usize (by decide) (by decide), h 14#usize (by decide) (by decide)]
  | ActiveWarps => simp only [hit _ 64#u32 hr (by rfl) 6#usize (by decide) (by decide)]
  | Rate s =>
    by_cases h : s < 20#u32
    · have shift : pma.formula_slots (.Rate s) = ok (⟨1#32 <<< s.val⟩ : U32) := by
        simp only [pma.formula_slots, h, ite_true, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
        split
        · rfl
        · scalar_tac
      have finite : ∀ k : Fin 20, ((1#32 <<< k.val).toNat >>> k.val) % 2 = 1 := by decide
      have ix := hit _ _ hr shift (UScalar.cast .Usize s) (by scalar_tac) (by
        rw [show (UScalar.cast .Usize s).val = s.val by scalar_tac]
        exact finite ⟨s.val, by scalar_tac⟩)
      simp only [h, ite_true, lift, bind_ok, ix]
    · simp [h]
  | WarpsAvgElapsed =>
    have h := hit _ 80#u32 hr (by
      simp only [pma.formula_slots, show 1#u32 <<< 4#i32 = ok 16#u32 by rfl,
        show 1#u32 <<< 6#i32 = ok 64#u32 by rfl, bind_ok]
      rfl)
    simp only [h 4#usize (by decide) (by decide), h 6#usize (by decide) (by decide)]
  | PcieBytesRate =>
    have h := hit _ 24576#u32 hr (by
      simp only [pma.formula_slots, show 1#u32 <<< 13#i32 = ok 8192#u32 by rfl,
        show 1#u32 <<< 14#i32 = ok 16384#u32 by rfl, bind_ok]
      rfl)
    simp only [h 13#usize (by decide) (by decide), h 14#usize (by decide) (by decide)]
  | Sectors s =>
    by_cases h : s < 20#u32
    · have shift : pma.formula_slots (.Sectors s) = ok (⟨1#32 <<< s.val⟩ : U32) := by
        simp only [pma.formula_slots, h, ite_true, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
        split
        · rfl
        · scalar_tac
      have finite : ∀ k : Fin 20, ((1#32 <<< k.val).toNat >>> k.val) % 2 = 1 := by decide
      have ix := hit _ _ hr shift (UScalar.cast .Usize s) (by scalar_tac) (by
        rw [show (UScalar.cast .Usize s).val = s.val by scalar_tac]
        exact finite ⟨s.val, by scalar_tac⟩)
      simp only [h, ite_true, lift, bind_ok, ix]
    · simp [h]
  | TBytes s =>
    by_cases h : s < 20#u32
    · have shift : pma.formula_slots (.TBytes s) = ok (⟨1#32 <<< s.val⟩ : U32) := by
        simp only [pma.formula_slots, h, ite_true, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
        split
        · rfl
        · scalar_tac
      have finite : ∀ k : Fin 20, ((1#32 <<< k.val).toNat >>> k.val) % 2 = 1 := by decide
      have ix := hit _ _ hr shift (UScalar.cast .Usize s) (by scalar_tac) (by
        rw [show (UScalar.cast .Usize s).val = s.val by scalar_tac]
        exact finite ⟨s.val, by scalar_tac⟩)
      simp only [h, ite_true, lift, bind_ok, ix]
    · simp [h]
  | TBytesRate s =>
    by_cases h : s < 20#u32
    · have shift : pma.formula_slots (.TBytesRate s) = ok (⟨1#32 <<< s.val⟩ : U32) := by
        simp only [pma.formula_slots, h, ite_true, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]
        split
        · rfl
        · scalar_tac
      have finite : ∀ k : Fin 20, ((1#32 <<< k.val).toNat >>> k.val) % 2 = 1 := by decide
      have ix := hit _ _ hr shift (UScalar.cast .Usize s) (by scalar_tac) (by
        rw [show (UScalar.cast .Usize s).val = s.val by scalar_tac]
        exact finite ⟨s.val, by scalar_tac⟩)
      simp only [h, ite_true, lift, bind_ok, ix]
    · simp [h]

theorem formula_deterministic (i : U32) (d : Array U32 20#usize) (peak : U32)
    (ns : U64) (parts : U32) (dram lts : U64) :
    ∃! r, pma.eval_formula i d peak ns parts dram lts = ok r ∧ 0 < r.2.val := by
  obtain ⟨r, run, positive⟩ := spec_imp_exists (formula_evaluation i d peak ns parts dram lts)
  exact ⟨r, ⟨run, positive⟩, fun _ h => RustM.ok_injective (h.1.symm.trans run)⟩

end SamplingProof
