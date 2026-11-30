import DirectedFlowCutGap.AddressedCompactPackedRounding

open DirectedFlowCutGap BinaryArithmetic RetainedGridState

def main : IO Unit := do
  let tape : Bits := [true,false,true,true,false]
  let adj : PairFlags 0 := #v[]
  let result := AddressedCompactPackedRounding.hard 0 adj 1 (by decide) tape
  let some (mask,suffix) := result.1 |
    throw (IO.userError "the complete addressed hard table returned no mask")
  unless mask.toList.isEmpty && suffix == tape && result.2 > 0 do
    throw (IO.userError "the complete addressed hard table changed the mask, tape, or recorded work")
  IO.println "PASS the complete compact addressed hard table reads the exact empty mask and unread tape"
