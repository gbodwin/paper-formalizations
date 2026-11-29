import DirectedFlowCutGap.AddressedRawSourceFraming

open DirectedFlowCutGap
open BinaryArithmetic ImmutableReferenceSimulation

def main : IO Unit := do
  let suffix : Bits := [true,false,true]
  let raw := PackingSourceInput.encode [] [] [] ++ suffix
  let (parsed,paid) := AddressedRawSourceFraming.read raw
  let some framed := parsed | throw (IO.userError "empty framed tables were rejected")
  unless framed.pc == 51 && framed.physical.source == suffix && framed.stack == [] && paid > 0 do
    throw (IO.userError "the addressed source entry lost the exact terminal or suffix")
  for reference in [framed.registers.a,framed.registers.b,framed.registers.d] do
    let some root := AddressedCachedCellRead.read framed.physical .r1 framed.base reference |
      throw (IO.userError "an addressed source table did not return its live root")
    unless root.cell == some .nil do
      throw (IO.userError "an empty addressed source table is not nil")
  IO.println "PASS the original framed source builds three readable empty tables in the live cache and keeps the exact tape"
  let (invalid,work) := AddressedRawSourceFraming.read []
  unless invalid.isNone && work > 0 do
    throw (IO.userError "an empty literal source was accepted as three padded tables")
  IO.println "PASS the actual addressed request count rejects a truncated literal source"
