import DirectedFlowCutGap.MachineNaturalHalf

open DirectedFlowCutGap BinaryArithmetic

private def check (word : Bits) (valueHalf : ℕ) (suffix : Bits) : IO Unit := do
  let found := MachineNaturalHalf.observe (SelfDelimitedWordProgram.encode word ++ suffix)
    (MachineNaturalHalf.fuel word.length)
  let some (output,unread) := found.1 | throw (IO.userError "the addressed shift did not halt")
  unless output == word.tail && value output == valueHalf && unread == suffix &&
      found.2 ≤ MachineNaturalHalf.observationBudget word.length do
    throw (IO.userError "the addressed shift changed the quotient, padding or unread tape")

def main : IO Unit := do
  let suffix := [true,false,true]
  check [] 0 suffix
  check [true] 0 suffix
  check [true,false,true,true,true,false,false] 14 suffix
  IO.println "PASS the addressed right shift handles empty, single-bit and padded inputs with the exact unread suffix"
