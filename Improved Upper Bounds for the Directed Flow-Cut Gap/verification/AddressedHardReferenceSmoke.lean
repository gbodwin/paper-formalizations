import DirectedFlowCutGap.AddressedCompactPackedRounding

open DirectedFlowCutGap BinaryArithmetic RetainedGridState

def main : IO Unit := do
  let tape : Bits := [true,false,true,true,false]
  let adjacency : PairFlags 0 := #v[]
  let words := PhysicalIntegerRounding.boundaryWords 0 1 0
  let input := RawGraphInputStore.prepare (GraphRelaxationRefinement.matrix adjacency)
    words.dimension words.level words.trials tape
  let fuel := RawGraphControllerProgram.instructionBound 0 1
    (OriginalGraphCostEnvelope.preparedCells 0 1 0+1) (0 : ℕ).bits
  let some (reached,paid) := GuardedReferenceExecution.execute RawGraphControllerProgram.program (fuel+1) input.1 0 |
    throw (IO.userError "the original logical hard table did not return a terminal state")
  let mask := PhysicalCoverAccess.readWord reached.heap reached.registers.d
  unless mask.1 == some [] && reached.source == tape && paid > 0 do
    throw (IO.userError "the logical hard table changed its mask, unread tape or charge")
  IO.println "PASS the complete logical hard table returns the empty mask and exact literal tape"
