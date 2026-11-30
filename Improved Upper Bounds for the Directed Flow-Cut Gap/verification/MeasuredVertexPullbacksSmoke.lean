import DirectedFlowCutGap.MeasuredVertexPullbacks

open DirectedFlowCutGap EncodedUnitCostReplication
open RawNonnegativeRational (Code)

def main : IO Unit := do
  let prepared : EncodedUnitCostPreparation.Prepared 2 :=
    ⟨3,#v[0,1,2],⟨Vector.replicate 3 (Vector.replicate 3 false),
      Vector.replicate 3 Code.one,Vector.replicate 3 Code.one⟩,0⟩
  let coreMask : Vector Bool prepared.size := #v[false,true,true]
  let core := MeasuredVertexPullbacks.core prepared coreMask
  unless core.1.1.toList == [false,true] && core.1 == prepared.pullbackMaskWithCost coreMask &&
      core.2 > 0 do
    throw (IO.userError "the measured core lookup changed the original mask or fee")
  IO.println "PASS measured core lookup ignores a selected noncore port and preserves exact reference work"
  let counts : Vector ℕ prepared.size := #v[1,2,0]
  let replica := materialize prepared.data counts
  let incomplete : Vector Bool (cloneList counts).length :=
    Vector.ofFn fun i => decide (i.val ≠ 1)
  let complete : Vector Bool (cloneList counts).length := Vector.replicate _ true
  let left := MeasuredVertexPullbacks.sample prepared counts replica incomplete
  let right := MeasuredVertexPullbacks.sample prepared counts replica complete
  unless left.1.1.toList == [true,false] && right.1.1.toList == [true,true] &&
      left.1 == prepared.pullbackSampleWithCost counts replica incomplete &&
      right.1 == prepared.pullbackSampleWithCost counts replica complete &&
      left.2 > 0 && right.2 > 0 do
    throw (IO.userError "the measured projection changed a full or partial clone fiber")
  IO.println "PASS measured fiber and core pullbacks preserve full and partial clone outcomes and exact reference work"
