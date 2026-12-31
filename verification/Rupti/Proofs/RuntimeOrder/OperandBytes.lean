import Lean.Elab.Term
import Rupti.Proofs.RuntimeOrder.Common

namespace Flow.RuntimeOrder

-- Avoid the quadratic sequence of array pushes in the kernel's reduction
-- of string literals. The list of UTF-8 bytes is exactly the same.
private def operationString (cs : List Char) : String :=
  ⟨⟨⟨cs.flatMap String.utf8EncodeChar⟩⟩, .intro cs (by
    apply ByteArray.ext
    simp [List.utf8Encode])⟩

theorem literal_code (f : Body) (blocks : List (String × List Nat × List Char))
    (same : f.code = blocks.map fun (ev, edges, cs) => (⟨ev, edges, String.ofList cs⟩ : Block)) :
    f.code = blocks.map fun (ev, edges, cs) => (⟨ev, edges, operationString cs⟩ : Block) := by
  have eq (cs : List Char) : operationString cs = String.ofList cs := by
    apply String.toByteArray_inj.mp
    apply ByteArray.ext
    simp [operationString, List.utf8Encode]
  simpa only [eq] using same

-- Quote the extracted blocks, then require the kernel to check the entire
-- list by reflexivity before rewriting. No block indices are hard-coded.
macro "literal_ops " f:ident : tactic =>
  `(tactic| set_option maxRecDepth 16384 in
      rw [literal_code $f (by_elab
        return Lean.toExpr (($f).code.map fun b => (b.event, b.next, b.operations.toList))) rfl])

end Flow.RuntimeOrder
