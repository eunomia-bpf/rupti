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
