import DirectedFlowCutGap.MachineSolverClampedControls

open DirectedFlowCutGap BinaryArithmetic
open MachineNaturalMaximum (fuel input observe)

private def maximum (left right expected suffix : Bits) : IO Unit := do
  let seen := observe (input left right ++ suffix) (fuel (left.length + right.length))
  unless seen.1 == some (expected,suffix) && seen.2 > 0 &&
      seen.2 ≤ MachineNaturalMaximum.budget (left.length + right.length) do
    throw (IO.userError "the addressed maximum changed padding, suffix or budget")

private def controls (edge : Bool) (n κ : ℕ) : IO Unit := do
  let prior := if edge then BinarySolverOuterControls.edgeWithMachineArithmetic n κ
    else BinarySolverOuterControls.vertexWithMachineArithmetic n κ
  let revised := if edge then MachineSolverClampedControls.edge n κ
    else MachineSolverClampedControls.vertex n κ
  let size := (MachineNaturalSize.runNat n).1
  let clamp := MachineNaturalMaximum.runNat 1 size
  unless revised.draws == prior.draws && revised.extra == prior.extra &&
      revised.confidence == prior.confidence && revised.paid == prior.paid + clamp.2 &&
      revised.paid ≤ MachineSolverClampedControls.budget (n.size + κ.size) do
    throw (IO.userError "the addressed width clamp changed an original setup control")

def main : IO Unit := do
  let tail := [false,true,true]
  maximum [false,true,false,true,false] [true,false,false] [false,true,false,true,false] tail
  maximum [true,false,false] [false,true] [false,true] tail
  maximum [true] [true,false,false] [true,false,false] tail
  IO.println "PASS addressed maximum preserves literal padding, right ties and the exact unread suffix"
  controls false 0 1
  controls false 3 2
  controls true 3 2
  IO.println "PASS the addressed width clamp preserves all original setup controls and adds exactly its recorded fee"
