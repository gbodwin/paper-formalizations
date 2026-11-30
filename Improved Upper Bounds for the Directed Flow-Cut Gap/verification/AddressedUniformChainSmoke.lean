import DirectedFlowCutGap.AddressedUniformChain

open DirectedFlowCutGap EncodedUnitCostReplication RawNonnegativeRational BinaryArithmetic

private def checkMatrix : IO Unit := do
  let source : Input 1 := ⟨#v[#v[true]],#v[Code.one],#v[Code.one]⟩
  let counts := #v[2]
  let old := EncodedUniformChain.materializeWith source Code.one counts 1
  let now := AddressedUniformChain.materialize source Code.one counts 1
  let adjacency := now.1.data.adjacency.toList.map Vector.toList
  unless now.1.size == 2 && adjacency == [[false,true],[true,false]] &&
      adjacency == old.data.adjacency.toList.map Vector.toList &&
      now.1.cutoff == old.cutoff && now.1.work == old.work && now.2 > 0 do
    throw (IO.userError "measured chain changed a label, adjacency entry, cutoff or work field")
  IO.println "PASS addressed uniform-chain adjacency reads preserve clone successors, wraparound arcs and the original graph layout"

private def checkCounts : IO Unit := do
  let source : Input 3 := ⟨#v[#v[false,false,false],#v[false,true,true],#v[false,true,false]],
    Vector.replicate 3 Code.one,Vector.replicate 3 Code.one⟩
  let counts := #v[0,2,3]
  let old := EncodedUniformChain.materializeWith source Code.one counts 2
  let result := AddressedUniformChain.materialize source Code.one counts 2
  let coordinates := result.1.labels.toList.map fun c => (c.1.val,c.2.val)
  let values := #v[0,257,4097]
  let retained := ClosedNaturalVector.encode values
  let actual := (List.finRange 3).map (ClosedNaturalVector.read retained.1)
  unless coordinates == [(1,0),(1,1),(2,0),(2,1),(2,2)] &&
      result.1.data.adjacency.toList.map Vector.toList == old.data.adjacency.toList.map Vector.toList &&
      result.1.work == old.work && actual.map Prod.fst == [0,257,4097] &&
      actual.all (fun word => word.2 > 0) do
    throw (IO.userError "closed reads changed a count, binary coordinate, or retained chain")
  IO.println "PASS the addressed chain preserves multibit naturals, zero multiplicities and both clone coordinates"


def main : IO Unit := do
  checkMatrix
  checkCounts
