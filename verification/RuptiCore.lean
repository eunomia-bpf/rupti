import RuptiCore.Proofs.Activity
import RuptiCore.Proofs.Dma
import RuptiCore.Proofs.Protocol
import RuptiCore.Proofs.Pc
import Lean
import RuptiCore.Proofs.Clock
import RuptiCore.Proofs.Event
import RuptiCore.Proofs.Ring
import RuptiCore.Proofs.Rm

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for entry in env.constants do
    let decl := entry.1
    if [`ProtocolProof, `DmaProof, `PcProof, `rupti_core, `RingProof, `EventProof, `ActivityProof, `RmProof, `ClockProof].any
        (fun root => root.isPrefixOf decl) then
      count := count + 1
      for ax in ← Lean.collectAxioms decl do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{decl} relies on {ax}"
  if count == 0 then throwError "Missing declarations"
  logInfo m!"Checked dependencies of {count} declarations"
