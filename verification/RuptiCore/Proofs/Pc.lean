import RuptiCore.Extraction
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 4000000
namespace PcProof

@[step] theorem reason (key : U8) (bw : Bool) :
    pc.reason key bw ⦃ r => 1 ≤ r.val ∧ r.val ≤ 11 ⦄ := by
  unfold pc.reason
  split <;> split <;> step*

@[step] theorem ampere (x : U64) :
    pc.ampere x ⦃ r => r.key.val < 32 ∧ r.wave.val < 64 ∧ r.reason.val ≤ 11 ⦄ := by
  unfold pc.ampere
  step*
  simp_all
  constructor <;> exact lt_of_le_of_lt (Nat.mod_le ..) (lt_of_le_of_lt Nat.and_le_right (by decide))

@[step] theorem blackwell (x : U64) (y : U8) :
    pc.blackwell x y ⦃ r => r.key.val < 64 ∧ r.wave.val < 64 ∧ r.reason.val ≤ 11 ⦄ := by
  unfold pc.blackwell
  step*
  simp_all
  constructor
  · exact lt_of_le_of_lt (Nat.mod_le ..) (lt_of_le_of_lt Nat.and_le_right (by decide))
  apply lt_of_le_of_lt Nat.or_le_add
  have m := Nat.mod_le (((x.val >>> 6 &&& 3) % 256) <<< 4) U8.size
  have z : (x.val >>> 6 &&& 3) % 256 ≤ 3 := le_trans (Nat.mod_le ..) Nat.and_le_right
  have uy : y.val < 256 := by scalar_tac
  rw [Nat.shiftLeft_eq] at m ⊢
  rw [Nat.shiftRight_eq_div_pow y.val]
  omega

@[step] theorem header (x : U32) :
    pc.header x ⦃ r => ∀ h, r = .Some h → h.len.val ≤ 28 ∧ h.tpc.val < 2048 ⦄ := by
  unfold pc.header
  step*
  simp_all
  apply lt_of_le_of_lt Nat.or_le_add
  exact lt_of_le_of_lt (Nat.add_le_add Nat.and_le_right Nat.and_le_right) (by decide)

@[step] theorem reset (s : pc.Partial) (d : Bool) :
    s.reset d ⦃ r => r = if d then ⟨0#u64,0#u8⟩ else s ⦄ := by
  unfold pc.Partial.reset
  cases d <;> step*

@[step] theorem feed (s : pc.Partial) (x : U8) (bw : Bool) :
    s.feed x bw ⦃ r => r.2.used.val < (if bw then 9 else 8) ⦄ := by
  unfold pc.Partial.feed
  cases bw <;> step* <;> split <;> step* <;> split <;> step* <;> split <;> step*

theorem sat (x y : U64) : x.val ≤ (UScalar.saturating_add x y).val := by
  simp only [UScalar.saturating_add, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
  change x.val ≤ (BitVec.ofNat 64 (min 18446744073709551615 (x.val+y.val))).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  scalar_tac

@[step] theorem credit (h : pc.Hot) (n a i : U64) :
    pc.credit h n a i ⦃ r => h.samples.val ≤ r.samples.val ∧ h.active_lanes.val ≤ r.active_lanes.val ∧
      h.issued_lanes.val ≤ r.issued_lanes.val ⦄ := by
  unfold pc.credit CoreModels.core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
  step*
  exact ⟨sat _ _,sat _ _,sat _ _⟩

@[step] theorem scan (s : Slice pc.Hot) (p k : U64) :
    pc.add_loop s p k 0#usize s.len ⦃ r => r.1.val ≤ s.val.length ⦄ := by
  unfold pc.add_loop
  apply loop.spec_decr_nat (fun r => s.val.length - r.1.val) (fun r => r.1.val ≤ s.val.length)
  · rintro ⟨i,l⟩ h
    unfold pc.add_loop.body CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
    step* <;> split <;> step* <;> split <;> step*
  · scalar_tac

theorem add (s : Slice pc.Hot) (p k n a i : U64) :
    pc.add s p k n a i ⦃ r => r.val.length = s.val.length ⦄ := by
  unfold pc.add CoreModels.core.slice.Slice.is_empty CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  step*
  split <;> step* <;> (try split) <;> step* <;> simp_all

@[step] theorem chunks (d : Array U8 32#usize) (b : Bool) (o : Array pc.Sample 4#usize)
    (l : U32) (s : pc.Partial) :
    pc.packet_loop d b o l s 0#u32 0#usize ⦃ r => r.2.2.val ≤ 4 ⦄ := by
  unfold pc.packet_loop
  apply loop.spec_decr_nat (fun r => 28 - r.2.2.1.val) (fun r => r.2.2.2.val ≤ 4)
  · rintro ⟨out,st,j,n⟩ h
    unfold pc.packet_loop.body
    step* <;> split <;> step*
  · scalar_tac

theorem packet (d : Array U8 32#usize) (b : Bool) (o : Array pc.Sample 4#usize) (s : Slice pc.Partial) :
    pc.packet d s b o ⦃ r => ∀ h n, r.1 = .Some (h,n) → n.val ≤ 4 ∧ h.len.val ≤ 28 ⦄ := by
  unfold pc.packet CoreModels.core.num.U32.from_le_bytes rust_primitives.arithmetic.from_le_bytes_u32
    CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  step*
end PcProof

namespace PcProof

theorem ampere_fields (x : U64) :
    pc.ampere x ⦃ r => r.pc.val = (x.val &&& 35184372088831) <<< 4 % U64.size ∧
    r.key.val = (x.val >>> 45 &&& 31) % 256 ∧ r.wave.val = (x.val >>> 50 &&& 63) % 256 ∧
    (r.active = true ↔ x.val &&& (4611686018427387904 % U64.size) ≠ 0) ⦄ := by
  unfold pc.ampere
  step*

theorem blackwell_fields (x : U64) (y : U8) :
    pc.blackwell x y ⦃ r => r.pc.val = (x.val >>> 8 &&& 9007199254740991) <<< 4 % U64.size ∧
    r.key.val = (x.val &&& 63) % 256 ∧
    r.wave.val = (((x.val >>> 6 &&& 3) % 256) <<< 4 % U8.size ||| y.val >>> 4) ∧
    (r.active = true ↔ y.val &&& 8 ≠ 0) ⦄ := by
  unfold pc.blackwell
  step*

theorem header_fields (x : U32) :
    pc.header x ⦃ r => ∀ h, r = .Some h →
    h.len.val = x.val &&& 31 ∧ h.tpc.val = (x.val >>> 8 &&& 255 ||| x.val >>> 17 &&& 1792) ∧
    (h.dropped = true ↔ x.val &&& 268435456 ≠ 0) ⦄ := by
  unfold pc.header
  step*

def stream (b : Bool) : List U8 → pc.Partial → RustM pc.Partial
 | [], s => ok s
 | x :: xs, s => do
   let (_,t) ← s.feed x b
   stream b xs t

theorem leftover (s : pc.Partial) (b : Bool) (xs : List U8)
    (h : s.used.val < (if b then 9 else 8)) :
    stream b xs s ⦃ t => t.used.val < (if b then 9 else 8) ⦄ := by
  induction xs generalizing s with
  | nil => exact (spec_ok _).mpr h
  | cons x xs ih =>
    simp only [stream]
    apply spec_bind (feed s x b)
    rintro ⟨_,t⟩ ht
    exact ih t ht

theorem dropped (s : pc.Partial) (b : Bool) (xs : List U8) :
    (do let t ← s.reset true; stream b xs t) = stream b xs ⟨0#u64,0#u8⟩ := by
  simp [pc.Partial.reset]

end PcProof

namespace PcProof
def octet (data : Array U8 32#usize) (j : Nat) (h : j < 28) : U8 :=
  data.val[if j < 4 then j else j+4]'(by simp; split <;> omega)

/-- Trace in wire order. The four header bytes never reach the decoder. -/
inductive Bytes (d : Array U8 32#usize) (b : Bool) (s : pc.Partial) (o : Array pc.Sample 4#usize) :
    Nat → pc.Partial → Array pc.Sample 4#usize → Nat → Prop where
  | start : Bytes d b s o 0 s o 0
  | absorb {j t a n u} (prev : Bytes d b s o j t a n) (h : j < 28)
      (stepByte : t.feed (octet d j h) b = ok (.None,u)) :
      Bytes d b s o (j+1) u a n
  | emit {j t a u v} {n : Usize} (prev : Bytes d b s o j t a n.val) (h : j < 28)
      (space : n.val < 4) (stepByte : t.feed (octet d j h) b = ok (.Some v,u)) :
      Bytes d b s o (j+1) u (a.set n v) (n.val+1)

@[local step] theorem feed_result (s : pc.Partial) (x : U8) (b : Bool) :
    s.feed x b ⦃ r => s.feed x b = ok r ⦄ := by
  obtain ⟨r,h,_⟩ := spec_imp_exists (feed s x b)
  simp [h]

theorem packet_bytes (d : Array U8 32#usize) (b : Bool) (o : Array pc.Sample 4#usize)
    (l : U32) (s : pc.Partial) :
    pc.packet_loop d b o l s 0#u32 0#usize ⦃ r => ∃ j, j ≤ 28 ∧ j ≤ l.val ∧
      (j = 28 ∨ j = l.val ∨ r.2.2.val = 4) ∧ Bytes d b s o j r.2.1 r.1 r.2.2.val ⦄ := by
  unfold pc.packet_loop
  apply loop.spec_decr_nat (fun r => 28 - r.2.2.1.val)
    (fun r => r.2.2.1.val ≤ 28 ∧ r.2.2.1.val ≤ l.val ∧ r.2.2.2.val ≤ 4 ∧
      Bytes d b s o r.2.2.1.val r.2.1 r.1 r.2.2.2.val)
  · rintro ⟨out,st,pos,n⟩ h
    unfold pc.packet_loop.body
    step* <;> split <;> step*
    all_goals simp_all [global_simps]
    all_goals first
      | refine ⟨Bytes.absorb h.2.2.2 (by omega) ?_,by omega⟩; simp_all [octet]
      | refine ⟨Bytes.emit h.2.2.2 (by omega) (by omega) ?_,by omega⟩; simp_all [octet]
    all_goals grind
  · simp [Bytes.start]
end PcProof

namespace PcProof
attribute [local step] packet_bytes

theorem packet_trace (d : Array U8 32#usize) (b : Bool) (o : Array pc.Sample 4#usize)
    (s : Slice pc.Partial) :
    pc.packet d s b o ⦃ r =>
      (r.1 = .None → r.2 = (s,o)) ∧
      ∀ h n, r.1 = .Some (h,n) →
      ∃ hi : h.tpc.val < s.val.length, ∃ t j,
        r.2.1.val = s.val.set h.tpc.val t ∧ j ≤ h.len.val ∧
        (j = h.len.val ∨ n.val = 4) ∧
        Bytes d b (if h.dropped then ⟨0#u64,0#u8⟩ else s.val[h.tpc.val]) o j t r.2.2 n.val ⦄ := by
  unfold pc.packet CoreModels.core.num.U32.from_le_bytes rust_primitives.arithmetic.from_le_bytes_u32
    CoreModels.core.slice.Slice.len rust_primitives.slice.slice_length
  step*; simp_all [global_simps]; grind
end PcProof

namespace PcProof

@[local step] theorem emit8 (x : U64) : pc.ampere x ⦃ r => pc.ampere x = ok r ⦄ := by
  obtain ⟨r,eq,_⟩ := spec_imp_exists (ampere x)
  simp [eq]

@[local step] theorem emit9 (x : U64) (y : U8) :
    pc.blackwell x y ⦃ r => pc.blackwell x y = ok r ⦄ := by
  obtain ⟨r,eq,_⟩ := spec_imp_exists (blackwell x y)
  simp [eq]

-- The ninth byte contributes the high fields directly. The low word retains
-- all previously collected bytes, including when a packet ends mid-sample.
theorem assemble (s : pc.Partial) (x : U8) (bw : Bool) :
    s.feed x bw ⦃ r =>
      let size : Nat := if bw then 9 else 8
      let used := if s.used.val ≥ size then 0 else s.used.val
      let old := if s.used.val ≥ size then 0 else s.bits.val
      let word := if used < 8 then old ||| ((x.val <<< (used*8)) % U64.size) else old
      if used + 1 < size then
        r.1 = .None ∧ r.2.used.val = used+1 ∧ r.2.bits.val = word
      else r.2.used.val = 0 ∧ r.2.bits.val = 0 ∧ ∃ bits : U64, bits.val = word ∧
        ∃ sample, r.1 = .Some sample ∧
          (if bw then pc.blackwell bits x else pc.ampere bits) = ok sample ⦄ := by
  unfold pc.Partial.feed
  cases bw <;> step* <;> split <;> step* <;> split <;> step* <;> split <;> step*
  simp_all [global_simps]; grind
end PcProof

theorem PcProof.enable (v : pma.Variant) :
    pma.pc_enable_value v ⦃ r => r.val =
      match v with
      | .Gb100 => 15
      | .Gb20b => 11
      | _ => 1 ⦄ := by
  cases v <;> simp [pma.pc_enable_value, global_simps]
