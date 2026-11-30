import DirectedFlowCutGap.AddressedClosedChainWires

open DirectedFlowCutGap EncodedUnitCostReplication RawNonnegativeRational BinaryArithmetic

private def checkMatrix : IO Unit := do
  let source : Input 1 := ⟨#v[#v[true]],#v[Code.one],#v[Code.one]⟩
  let counts := #v[2]
  let old := EncodedUniformChain.materializeWith source Code.one counts 1
  let now := BinaryUniformChainControl.materializeClosed source Code.one counts 1
  let adjacency := now.1.data.adjacency.toList.map Vector.toList
  unless now.1.size == 2 && adjacency == [[false,true],[true,false]] &&
      adjacency == old.data.adjacency.toList.map Vector.toList &&
      now.1.cutoff == old.cutoff && now.1.work == old.work && now.2 > 0 do
    throw (IO.userError "measured chain changed a label, adjacency entry, cutoff or work field")
  IO.println "PASS closed uniform-chain reads preserve clone successors, wraparound arcs and the original graph layout"

private def checkCounts : IO Unit := do
  let source : Input 3 := ⟨#v[#v[false,false,false],#v[false,true,true],#v[false,true,false]],
    Vector.replicate 3 Code.one,Vector.replicate 3 Code.one⟩
  let counts := #v[0,2,3]
  let old := EncodedUniformChain.materializeWith source Code.one counts 2
  let result := BinaryUniformChainControl.materializeClosed source Code.one counts 2
  let coordinates := result.1.labels.toList.map fun c => (c.1.val,c.2.val)
  let values := #v[0,257,4097]
  let retained := ClosedNaturalVector.encode values
  let actual := (List.finRange 3).map (ClosedNaturalVector.read retained.1)
  unless coordinates == [(1,0),(1,1),(2,0),(2,1),(2,2)] &&
      result.1.data.adjacency.toList.map Vector.toList == old.data.adjacency.toList.map Vector.toList &&
      result.1.work == old.work && actual.map Prod.fst == [0,257,4097] &&
      actual.all (fun word => word.2 > 0) do
    throw (IO.userError "closed reads changed a count, binary coordinate, or retained chain")
  IO.println "PASS retained words preserve multibit naturals, zero multiplicities and both clone coordinates"

private def retain : PaidVertexRounding.Cutoff := fun {n} _ _ _ tape =>
  (some (⟨Vector.replicate n true,tape.drop 1,1⟩,1),2)

private def reject : PaidVertexRounding.Cutoff := fun _ _ _ _ => (none,7)

private def path (n : ℕ) (weight : Code) : Input n :=
  ⟨Vector.ofFn (fun i => Vector.ofFn (fun j => i.val+1 == j.val)),
   Vector.replicate n weight,Vector.replicate n Code.one⟩

private def checkRunner {n : ℕ} (mode : ChargedVertexModes.Mode) (name : String) (D : Input n) : IO Unit := do
  let tape : Bits := [true,false,true]
  let before := PaidVertexRounding.runnerUsing retain mode 1 D tape
  let after := PaidVertexRounding.runnerUsingWithBuilder BinaryUniformChainControl.materializeClosed retain mode 1 D tape
  let observe (r : PhysicalIntegerRounding.Result n) := (r.mask.toList,r.suffix,r.paid)
  unless before.1.map observe == after.1.map observe &&
      (after.1.map fun r => r.suffix) == some [false,true] && after.2 > before.2 do
    throw (IO.userError s!"{name}: measured construction changed the cut or missed the chain charge")
  let earlier := PaidVertexRounding.runnerUsing reject mode 1 D tape
  let reached := PaidVertexRounding.runnerUsingWithBuilder BinaryUniformChainControl.materializeClosed reject mode 1 D tape
  unless earlier.1.isNone && reached.1.isNone && reached.2 > earlier.2 do
    throw (IO.userError s!"{name}: failed cutoff lost the preceding measured chain charge")
  IO.println s!"PASS {name} runners preserve the cutoff result and retain closed chain work on success and rejection"

private def checkTruncation : IO Unit := do
  let tape : Bits := [true,false,true]
  let vertex := AddressedClosedChainWires.vertex 0 .size [true] tape
  let edge := AddressedClosedChainWires.edge 0 .mass [true] tape
  unless vertex.1.isNone && edge.1.isNone && vertex.2 > 0 && edge.2 > 0 do
    throw (IO.userError "a closed chain wire accepted truncated input or lost its framing charge")
  IO.println "PASS both original closed chain wires reject truncated source and retain the framing charge"

def main : IO Unit := do
  checkMatrix
  checkCounts
  checkRunner .mass "mass" (path 3 ⟨2,5,by decide⟩)
  checkRunner .size "size" (path 8 ⟨1,10,by decide⟩)
  checkTruncation
