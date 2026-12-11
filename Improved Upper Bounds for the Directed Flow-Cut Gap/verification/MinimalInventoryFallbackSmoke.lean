import DirectedFlowCutGap.MachineCheckedFallbackInventory

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (toCut)

def main : IO Unit := do
  let A : Adjacency 3 := #v[#v[true,true,false],#v[false,true,false],#v[false,false,true]]
  let demands : List (Edge 3) := [(0,1)]
  let reached := MachineCheckedFallbackInventory.build A demands ∅
  let exhaustive := MeasuredFallbackCutEnumeration.buildPreparedMasks A demands ∅
  unless reached.1 == exhaustive.1 && reached.1.map toCut == [{(0,1)}] do
    throw (IO.userError "feasible prefixes changed the packed minimal cut inventory")
  IO.println s!"PASS the single forced arc remains the only minimal cut, recorded {reached.2}"
  let idle := MachineCheckedFallbackInventory.build A [] ∅
  unless idle.1.map toCut == [∅] do
    throw (IO.userError "zero demands did not return the empty cut")
  IO.println s!"PASS accepting the empty mask omits all its strict completions, recorded {idle.2}"
