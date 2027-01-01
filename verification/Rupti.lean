import Rupti.Verification.Graph
import Rupti.Verification.MasterNonDestruction
import Lean
import Rupti.Proofs.Refinement
import Rupti.Proofs.Concurrency
import Rupti.Proofs.MemorySafety
import Rupti.Proofs.LoaderSafety
import Rupti.Proofs.Redlines
import Rupti.Proofs.Blackwell
import Rupti.Proofs.PmStream
import Rupti.Proofs.HwStamp
import Rupti.Proofs.RingAtomicFfi
import Rupti.Proofs.RmGraphFfi
import Rupti.Proofs.ProfilerFfi
import Rupti.Proofs.CountersFfi
import Rupti.Proofs.CuptiOps
import Rupti.Proofs.ActivityConfig
import Rupti.Proofs.PcSampling.StreamTop
import Rupti.RuntimeOrder

open Lean

private def sourceModule (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

-- Start from theorem statements. Follow definitions in the proof and
-- extraction modules, including specifications and generated loop bodies.
private partial def visit (env : Environment) (seen : NameSet) (n : Name) : NameSet := Id.run do
  if seen.contains n then return seen
  let m := sourceModule env n
  unless (`Rupti.Proofs).isPrefixOf m || (`Rupti.Verification).isPrefixOf m || (`Rupti.Extraction).isPrefixOf m do return seen
  let some info := env.find? n | return seen
  let seen := seen.insert n
  let .defnInfo d := info | return seen
  return d.value.getUsedConstants.foldl (visit env) seen

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut proofs : Nat := 0
  let mut seen : NameSet := {}
  -- Equation lemmas and generated step specifications have a declaration
  -- as their parent. They cannot serve as proof roots.
  let mut functions : Array Name := #[]
  for (n, info) in env.constants do
    let m := sourceModule env n
    let proof := (`Rupti.Proofs).isPrefixOf m || (`Rupti.Verification).isPrefixOf m ||
      m == `Rupti.Flow || m == `Rupti.RuntimeOrder
    if proof || m == `Rupti.Runtime || (`Rupti.Assumptions).isPrefixOf m || (`Rupti.Extraction).isPrefixOf m then
      audited := audited + 1
      for ax in ← Lean.collectAxioms n do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{n} relies on {ax}"
      if !n.isInternal && !n.isImplementationDetail then
        if proof && info.isTheorem && !env.contains n.getPrefix then
          proofs := proofs + 1
          seen := info.type.getUsedConstants.foldl (visit env) seen
        if m == `Rupti.Extraction.Funs && info.isDefinition &&
            !n.components.contains `Insts && info.type.getUsedConstants.contains `Aeneas.Std.RustM then
          functions := functions.push n
  let production := functions.filter fun n =>
    !n.components.any fun c => c.toString.endsWith "_loop" ||
      c.toString.endsWith "_loop0" || c.toString.endsWith "_loop1"
  let covered := production.filter seen.contains
  let missing := functions.filter (!seen.contains ·)
  logInfo m!"Audited {audited} declarations, {proofs} theorems, covered {covered.size}/{production.size} production functions ({functions.size - missing.size}/{functions.size} including loops)"
  if production.isEmpty || proofs == 0 || !missing.isEmpty then
    throwError "Missing proof coverage: {missing}"

#print axioms NonDestruction.universal_non_destruction
#print axioms Refinement.lifecycle
#print axioms Refinement.teardownSafe
#print axioms Refinement.eventBudget
#print axioms TimelineProof.once
#print axioms WeakMemory.forkHandler
#print axioms Redlines.seven
