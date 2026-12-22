import RuptiCore.Proofs.Storage
import RuptiCore.Proofs.Activity
import RuptiCore.Proofs.Event
import RuptiCore.Proofs.Protocol
open Aeneas Aeneas.Std RustM WP rupti_core CoreModels
set_option maxHeartbeats 6000000
namespace DispatchProof

theorem init (n : Usize) :
    event.Pool.new n ⦃ p => p.tick.val = 0 ∧ p.dropped.val = 0 ∧ p.slots = Array.repeat n event.Event.EMPTY ⦄ := by
  unfold event.Pool.new
  step*

theorem empty : correlation.Stack.empty ⦃ s => s.used.val = 0 ∧ s.free.val = 0 ∧
    s.heads = Array.repeat 6#usize 0#u8 ⦄ := by
  unfold correlation.Stack.empty
  step*

theorem peek (s : correlation.Stack) (k : Usize) :
    s.peek k ⦃ r => ∀ id, r = .Some id → 0 < k.val ∧ k.val < 6 ∧
      ∃ i : U8, s.heads.val[k.val]? = some i ∧ s.ids.val[i.val]? = some id ⦄ := by
  unfold correlation.Stack.peek
  step*; simp_all [global_simps]

theorem stage (w : activity.Work) (b : Bool) :
    (do let s ← timeline.Slot.empty; s.stage w b) ⦃ r => r.work = .Some w ∧ r.chained = b ⦄ := by
  simp [timeline.Slot.empty, timeline.Slot.stage]

theorem flush (q : timeline.Fifo) :
    q.scan true ⦃ r => r.1 = q.len ∧ r.2.chain = false ⦄ := by
  simp [timeline.Fifo.scan]

theorem chain (q : timeline.Fifo) (u : U64) (a b : activity.Work)
    (link : q.chain = true) (space : q.len.val < 16383) (live : q.len ≠ 0#usize)
    (timed : a.kind = 1#u32 ∨ a.kind = 2#u32 ∨ a.kind = 3#u32 ∨ a.kind = 10#u32)
    (prior : b.kind = 1#u32 ∨ b.kind = 2#u32 ∨ b.kind = 3#u32 ∨ b.kind = 10#u32)
    (stream : b.stream = a.stream) :
    q.prepare u a (.Some b) ⦃ r => r.1 = .Some (decide (q.stream = u)) ∧ r.2.chain = false ⦄ := by
  unfold timeline.Fifo.prepare
  rcases timed with h|h|h|h <;> rcases prior with j|j|j|j <;>
    by_cases eq : q.stream = u <;>
    simp [global_simps,Nat.not_le.mpr space,link,eq,live,h,j,stream]

theorem break_chain (q : timeline.Fifo) :
    q.break_chain ⦃ r => r = {q with chain := false} ⦄ := by
  simp [timeline.Fifo.break_chain]

theorem sync_gap (q : timeline.Fifo) (u : U64) (w : activity.Work)
    (last : core.option.Option activity.Work) (room : q.len.val < 16383) :
    (do let r ← q.break_chain; r.prepare u w last) ⦃ r => r.1 = .Some false ⦄ := by
  simp [timeline.Fifo.break_chain,timeline.Fifo.prepare,global_simps,Nat.not_le.mpr room]

theorem route (x o p i : U64) :
    (do let b ← graph.owned p o i x
        let path ← graph.route x o p i true false
        ok (b,path)) ⦃ r => (r.2.val = 1 ↔ r.1) ∧ (r.2.val = 0 ↔ x.val = 0) ⦄ := by
  unfold graph.route graph.owned
  by_cases he : i = x <;> split_ifs <;> simp_all [global_simps]

@[step] theorem find (nodes : Array U64 32#usize) (n : Usize) (k : U64) :
    graph.find nodes n k ⦃ r => ∀ i, r = .Some i → i.val < 32 ∧ i.val < n.val ∧ nodes.val[i.val]? = some k ⦄ := by
  unfold graph.find graph.find_loop
  apply loop.spec_decr_nat (fun i => 32 - i.val) (fun _ => True)
  · intro i _
    unfold graph.find_loop.body
    step*; simp_all [global_simps]
  · trivial

theorem connect (nodes : Array U64 32#usize) (n : Usize) (edges : Array U32 32#usize) (a b : U64) :
    graph.connect nodes n edges a b ⦃ r => ¬r.1 → r.2 = edges ⦄ := by
  unfold graph.connect
  step*

theorem rank (plan : Array U64 96#usize) (k : U64) :
    graph.rank plan k ⦃ r => ∀ i, r = .Some i → i.val < 32 ∧ plan.val[3*i.val+1]? = some k ⦄ := by
  unfold graph.rank graph.rank_loop
  apply loop.spec_decr_nat (fun i => 32 - i.val) (fun _ => True)
  · intro i _
    unfold graph.rank_loop.body
    step*; simp_all [global_simps]
  · trivial

theorem tpc (x : U32) :
    pc.decode_tpc_id x ⦃ r => r.1.val = x.val >>> 5 ∧ r.2.1.val = x.val >>> 1 &&& 15 ∧
      r.2.2.val = x.val &&& 1 ⦄ := by
  unfold pc.decode_tpc_id
  step*

theorem gpfifo (lo hi : U32) :
    report.gpfifo lo hi ⦃ r =>
      r.1.val = ((hi.val &&& 255) <<< 32 % U64.size ||| lo.val &&& 0xfffffffc) ∧
      r.2.val = hi.val >>> 10 &&& 2097151 ⦄ := by
  unfold report.gpfifo
  step*

theorem tpc_inverse (x : U32) :
    pc.decode_tpc_id x ⦃ r => r.1.val * 32 + r.2.1.val * 2 + r.2.2.val = x.val ⦄ := by
  apply spec_mono (tpc x)
  rintro r ⟨hg,ht,hs⟩
  rw [hg,ht,hs,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    show ∀ x : Nat, x &&& 15 = x % 16 from fun x => Nat.and_two_pow_sub_one_eq_mod x 4,
    show ∀ x : Nat, x &&& 1 = x % 2 from fun x => Nat.and_two_pow_sub_one_eq_mod x 1]
  omega

def registers (r : core.option.Option (U32 × U32)) : Option (Nat × Nat) :=
  match r with
  | .None => none
  | .Some (a,v) => some (a.val,v.val)

set_option maxHeartbeats 3000000 in
theorem global (b : Bool) (i n : U32) :
    pma.global_write b i n ⦃ r =>
      (r ≠ .None ↔ 0 < n.val ∧ n.val ≤ 63 ∧ (if b then i.val < 12 else i.val ≤ n.val*2)) ∧
      registers r = if n.val = 0 ∨ n.val > 63 then none else
        if b then
          if i.val ≤ 9 then some (0x2b1128 + i.val*4, if i.val &&& 1 = 0 then 480 else 0x80000000)
          else if i.val = 10 then some (0x2b0a24, 0x04000001)
          else if i.val = 11 then some (0x2b0a10, 0x80000002) else none
        else if i.val < n.val*2 then some (0x24a65c + i.val*4, 0xffffffff)
        else if i.val = n.val*2 then some (0x24a620, 0x2000007) else none ⦄ := by
  unfold pma.global_write
  split
  · simp_all [global_simps,registers]
  split
  · simp_all [global_simps,registers]
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    step* <;> simp_all [global_simps,registers,U32.rMax] <;> scalar_tac
  · simp only [ite_true]
    have hi : 0#u32 ≤ i := by scalar_tac
    rw [ite_eq_left hi]
    split
    · step* <;> simp_all [global_simps,registers] <;> scalar_tac
    split <;> simp_all [global_simps, registers, show (10#32#uscalar : U32).val = 10 by rfl,
      show (11#32#uscalar : U32).val = 11 by rfl] <;> scalar_tac

theorem sm (b : Bool) (g t s i : U32) :
    pma.sm_write b g t s i ⦃ r =>
      (r ≠ .None ↔ g.val < 63 ∧ t.val < 16 ∧ s.val < 2 ∧ i.val < (if b then 9 else 8)) ∧
      registers r = if g.val ≥ 63 ∨ t.val ≥ 16 ∨ s.val ≥ 2 then none else
        match i.val with
        | 0 => some (0x128, g.val <<< 5 % U32.size ||| t.val <<< 1 % U32.size ||| s.val)
        | 1 => some (0x40, 0x19181716)
        | 2 => some (0x48, 0x1d1c1b1a)
        | 3 => some (0x50, 0x1e201f)
        | 4 => some (0xec, 1)
        | 5 => some (0x6c, 2)
        | 6 => some (0x9c, 5)
        | 7 => some (0x108, if b then 0xa0 else 0x20)
        | 8 => if b then some (0x120, 0x100000) else none
        | _ => none ⦄ := by
  unfold pma.sm_write
  split
  · simp_all [global_simps, registers]
  split
  · simp_all [global_simps, registers]
  split
  · simp_all [global_simps, registers]; omega
  split <;> cases b <;> simp [global_simps] <;> step*
  all_goals simp_all [registers,global_simps,show (0#32#uscalar : U32).val = 0 by rfl,
    show (1#32#uscalar : U32).val = 1 by rfl,
    show (2#32#uscalar : U32).val = 2 by rfl,
    show (3#32#uscalar : U32).val = 3 by rfl,
    show (4#32#uscalar : U32).val = 4 by rfl,
    show (5#32#uscalar : U32).val = 5 by rfl,
    show (6#32#uscalar : U32).val = 6 by rfl,
    show (7#32#uscalar : U32).val = 7 by rfl,
    show (8#32#uscalar : U32).val = 8 by rfl]
  all_goals omega
end DispatchProof

namespace DispatchProof
/-- Flags and privilege bits are outside the address and length fields. -/
theorem fifo_fields (lo hi : U32) :
    report.gpfifo lo hi ⦃ r =>
      r.1.val % 2^32 = lo.val &&& 0xfffffffc ∧
      r.1.val >>> 32 = hi.val &&& 255 ∧
      r.2.val = hi.val >>> 10 &&& 0x1fffff ⦄ := by
  apply spec_mono (gpfifo lo hi)
  rintro r ⟨h,k⟩
  have hh : hi.val &&& 255 ≤ 255 := Nat.and_le_right
  have hl : lo.val &&& 0xfffffffc < 2^32 :=
    lt_of_le_of_lt Nat.and_le_right (by decide)
  have width : (hi.val &&& 255) <<< 32 < U64.size := by
    rw [Nat.shiftLeft_eq]; scalar_tac
  rw [h,Nat.mod_eq_of_lt width,Nat.or_mod_two_pow,Nat.mod_eq_of_lt hl,
    Nat.shiftLeft_eq, Nat.mul_mod_left, Nat.zero_or, Nat.shiftRight_eq_div_pow]
  refine ⟨rfl,?_,k⟩
  have upper := Nat.or_le_add (a := (hi.val &&& 255)*2^32) (b := lo.val &&& 0xfffffffc)
  have lower : (hi.val &&& 255)*2^32 ≤ ((hi.val &&& 255)*2^32 ||| lo.val &&& 0xfffffffc) :=
    Nat.left_le_or
  omega
end DispatchProof

namespace DispatchProof
-- Exactly the retained fields form the canonical wire representation.
theorem sameDescriptor (a b c d : U32) :
    (do let x ← report.gpfifo a b
        let y ← report.gpfifo c d
        ok (x,y)) ⦃ r =>
      r.1 = r.2 ↔ a.val &&& 0xfffffffc = c.val &&& 0xfffffffc ∧
        b.val &&& 255 = d.val &&& 255 ∧
        b.val >>> 10 &&& 0x1fffff = d.val >>> 10 &&& 0x1fffff ⦄ := by
  apply spec_bind (fifo_fields a b)
  intro x hx
  apply spec_bind (fifo_fields c d)
  intro y hy
  apply (spec_ok _).mpr
  simp only [← hx.1,← hy.1,← hx.2.1,← hy.2.1,← hx.2.2,← hy.2.2]
  constructor
  · rintro rfl; simp
  · rintro ⟨lo,hi,len⟩
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at hi
    apply Prod.ext
    · have a := Nat.mod_add_div x.1.val (2^32)
      have b := Nat.mod_add_div y.1.val (2^32)
      scalar_tac
    · scalar_tac
end DispatchProof
