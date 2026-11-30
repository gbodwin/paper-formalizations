import DirectedFlowCutGap.AddressedProjectionPullbacks

open DirectedFlowCutGap
open EncodedUnitCostReplication (Clone)
open EncodedPortPreparation (encodePort)

def main : IO Unit := do
  let ports : Vector (Fin (3*2)) 4 := #v[
    encodePort (TerminalPorts.source (0 : Fin 2)),
    encodePort (TerminalPorts.core (1 : Fin 2)),
    encodePort (TerminalPorts.core (0 : Fin 2)),
    encodePort (TerminalPorts.core (1 : Fin 2))]
  let flags := #v[true,false,true,true]
  let core := AddressedProjectionPullbacks.core ports id flags
  let prior := BinaryMaskProjections.coreFromLabels ports id flags 0
  unless core.1.1.toList == [true,true] && core.1.1 == prior.1.1 && core.1.2 == prior.1.2 &&
      core.2 > 0 do
    throw (IO.userError "the addressed core pullback changed its mask or reference fee")
  IO.println "PASS the addressed core projection preserves repeated labels, the entire mask and the reference fee"
  let counts : Vector ℕ 2 := #v[2,1]
  let labels : Vector (Clone counts) 3 := #v[⟨0,⟨0,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨1,⟨0,by decide⟩⟩]
  let flags := #v[true,false,true]
  let fiber := AddressedProjectionPullbacks.fiber labels flags
  let prior := BinaryMaskProjections.fiber labels flags 0
  unless fiber.1.1.toList == [false,true] && fiber.1.1 == prior.1.1 && fiber.1.2 == prior.1.2 &&
      fiber.2 > 0 do
    throw (IO.userError "the addressed whole-fiber pullback changed its mask or reference fee")
  IO.println "PASS the addressed whole-fiber projection rejects an incomplete fiber and retains the exact fee"
