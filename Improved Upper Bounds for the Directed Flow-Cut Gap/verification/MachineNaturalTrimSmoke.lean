import DirectedFlowCutGap.MachineNaturalTrim

open DirectedFlowCutGap
open BinaryArithmetic (Bits)

private def checkWord (input expected : Bits) : IO Unit := do
  let suffix : Bits := [false,true,false,true]
  let source := SelfDelimitedWordProgram.encode input ++ suffix
  let returned := MachineNaturalTrim.observe source (MachineNaturalTrim.fuel input.length)
  let computed := MachineNaturalTrim.runWord input
  unless returned.1 == some (expected,suffix) && computed.1 == expected &&
      returned.2 ≤ MachineNaturalTrim.observationBudget input.length &&
      computed.2 ≤ MachineNaturalTrim.budget input.length do
    throw (IO.userError "addressed trim changed the word, suffix or recorded charge")

def main : IO Unit := do
  checkWord [true,false,true,false,false,false] [true,false,true]
  checkWord [false,true,false,true] [false,true,false,true]
  IO.println "PASS the addressed machine strips only upper padding and leaves the unread suffix"
  checkWord [] []
  checkWord [false,false,false,false] []
  IO.println "PASS empty and all-zero words both emit the canonical zero and preserve the suffix"
