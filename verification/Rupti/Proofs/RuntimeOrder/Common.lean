import Rupti.Runtime

namespace Flow.RuntimeOrder

open Flow Flow.Runtime

theorem requires_of_cut (f : Body) (pc : Nat) (ev req : String) (region : List Nat)
    (hev : (f.code[pc]?).map Block.event = some ev)
    (hcut : cut f req pc region = true) : Requires f pc ev req :=
  ⟨hev, fun _ path => Flow.precedes f req pc region hcut path⟩

-- Check every successor from a selected branch, including unwind paths.
def regionAll (f : Body) (region : List Nat) (test : Block → Bool) : Bool :=
  region.all fun i =>
    match f.code[i]? with
    | none => false
    | some b => test b && b.next.all region.contains

theorem regionAll_walk {f : Body} {test : Block → Bool} (region : List Nat)
    (checked : regionAll f region test = true) {i trace k}
    (path : Walk f i trace k) (start : i ∈ region) :
    ∀ b ∈ trace, test b = true := by
  simp only [regionAll, List.all_eq_true] at checked
  induction path with
  | nil => simp
  | @step i j k b t atBlock edge _ ih =>
    have h := checked i start
    simp [atBlock] at h
    exact List.forall_mem_cons.mpr ⟨h.1, ih (h.2 j edge)⟩

theorem excludes_walk {f : Body} {event : String} (region : List Nat)
    (checked : regionAll f region (fun b => b.event != event) = true) {i trace k}
    (path : Walk f i trace k) (start : i ∈ region) :
    ∀ b ∈ trace, b.event ≠ event := by
  simpa using regionAll_walk region checked path start

-- Binary branches list the matching target first, then the alternative.
-- For Boolean tests this is [true, false], for Option here it is [Some, None].
def branchTarget (f : Body) (pc : Nat) (condition : Bool) : Nat :=
  match f.code[pc]? with
  | some ⟨"Switch", [yes, no], _⟩ => if condition then yes else no
  | _ => f.code.length

-- Match the exact operand bytes, so closing one descriptor cannot certify
-- the other. MIR operand tokens are ASCII and need no Unicode decoding.
def hasOperand (operand : List UInt8) : List UInt8 → Bool
  | [] => false
  | c :: cs => operand.isPrefixOf (c :: cs) || hasOperand operand cs

def containsOperand (operand : String) (b : Block) : Bool :=
  hasOperand operand.toByteArray.data.toList b.operations.toByteArray.data.toList

def chipCall (event operand : String) (b : Block) : Bool :=
  b.event == event && containsOperand operand b

-- Check the call, its successors (including unwind), and the operands
-- connecting the tested value to the branch or callback.
def blockMatches (f : Body) (pc : Nat) (event : String) (edges : List Nat)
    (operands : List String) : Bool :=
  (f.code[pc]?).any fun b =>
    b.event == event && b.next == edges && operands.all (fun op => containsOperand op b)

def onlyMapStatus (b : Block) : Bool :=
  !containsOperand "(*" b && (b.event == "rupti::cupti_ops::profiler_pm_status" ||
    ((b.event == "Goto" || b.event == "Return" || b.event == "UnwindResume") && !containsOperand "_0 =" b))

-- Repeated calls with the same event must cross the specified block.
def siteCut (f : Body) (site pc : Nat) (region : List Nat) : Bool :=
  region.contains 0 && region.all fun i =>
    match f.code[i]? with
    | none => false
    | some b => i != pc && (i == site || b.next.all region.contains)

theorem requires_of_site (f : Body) (pc : Nat) (ev req : String)
    (site : Nat) (operand : String) (region : List Nat)
    (hev : (f.code[pc]?).map Block.event = some ev)
    (hsite : (f.code[site]?).map (chipCall req operand) = some true)
    (hcut : siteCut f site pc region = true) : Requires f pc ev req := by
  refine ⟨hev, ?_⟩
  simp only [siteCut, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcut
  intro trace path
  suffices ∀ i, Walk f i trace pc → i ∈ region → ∃ b ∈ trace, b.event = req from
    this 0 path hcut.1
  clear path
  intro i walk
  generalize eq : pc = k at walk
  induction walk with
  | nil i =>
    intro mem
    have h := hcut.2 i mem
    subst i
    cases hx : f.code[pc]? <;> simp [hx] at h
  | @step i j k b t block edge _ ih =>
    intro mem
    by_cases found : i = site
    · subst i
      simp [block, chipCall] at hsite
      exact ⟨b, by simp, hsite.1⟩
    have h := hcut.2 i mem
    simp [block, found] at h
    obtain ⟨x, hx, he⟩ := ih eq (h.2 _ edge)
    exact ⟨x, List.mem_cons_of_mem _ hx, he⟩

end Flow.RuntimeOrder
