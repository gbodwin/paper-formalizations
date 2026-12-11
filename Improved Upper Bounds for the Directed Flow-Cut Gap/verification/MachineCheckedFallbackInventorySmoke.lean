import DirectedFlowCutGap.MachineCheckedFallbackInventory

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (toCut)

def main : IO Unit := do
  let A : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
  let first : Edge 3 := (0,1)
  let second : Edge 3 := (1,2)
  let demands : List (Edge 3) := [(0,2)]
  let ready := MachineCheckedFallbackInventory.build A demands ∅
  let original := MeasuredFallbackCutEnumeration.buildPreparedMasks A demands ∅
  unless ready.1 == original.1 && ready.1.length == 2 && ready.2 > 0 && ready.2 < 143930022 &&
      (ready.1.map toCut).all (fun cut => cut == {first} || cut == {second}) do
    throw (IO.userError "the addressed inventory changed the ordered minimal masks")
  IO.println s!"PASS addressed checks preserve two ordered singleton masks, recorded {ready.2}"

  let only := MachineCheckedFallbackInventory.build A demands {first}
  let idle := MachineCheckedFallbackInventory.build A [] ∅
  unless only.1.map toCut == [{second}] && idle.1.map toCut == [∅] && idle.2 < 4730444 do
    throw (IO.userError "the addressed inventory changed the excluded arc or empty demands")
  IO.println s!"PASS excluded arc and empty-demand inventories, recorded {only.2} and {idle.2}"
