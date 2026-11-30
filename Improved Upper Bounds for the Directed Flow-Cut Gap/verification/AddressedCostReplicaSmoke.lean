import DirectedFlowCutGap.AddressedCostReplica

open DirectedFlowCutGap EncodedUnitCostReplication
open RawNonnegativeRational (Code)

private def words (values : List Code) : List (ℕ × ℕ) :=
  values.map fun code => (code.num,code.den)

def main : IO Unit := do
  let input : Input 2 :=
    ⟨#v[#v[false,true],#v[false,false]],#v[Code.one,Code.ofNat 2],#v[Code.ofNat 3,Code.one]⟩
  let copies : Vector ℕ 2 := #v[2,1]
  let reached := AddressedCostReplica.build input copies
  let expected := materialize input copies
  unless reached.1.labels.toList.map (fun x => (x.1.val,x.2.val)) == [(0,0),(0,1),(1,0)] &&
      reached.1.adjacency.toList.map Vector.toList ==
        [[false,false,true],[false,false,true],[false,false,false]] &&
      words reached.1.weights.toList == [(1,1),(1,1),(2,1)] &&
      words reached.1.costs.toList == [(1,1),(1,1),(1,1)] &&
      reached.1.work == expected.work && 0 < reached.2 do
    throw (IO.userError "parallel materialization lost a clone, label, edge, weight, unit price or fee")
  IO.println "PASS addressed replication expands two vertices to three labels with the exact adjacency, weights, unit prices and reference fee"
  let dropped := AddressedCostReplica.build input #v[0,0]
  unless dropped.1.labels.toList.isEmpty && dropped.1.adjacency.toList.isEmpty && 0 < dropped.2 do
    throw (IO.userError "zero multiplicities changed the empty replica")
  IO.println "PASS zero multiplicities give an empty addressed replica"
