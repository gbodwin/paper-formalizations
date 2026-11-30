import DirectedFlowCutGap.AddressedFinalPullbacks

open DirectedFlowCutGap EncodedUnitCostReplication
open RawNonnegativeRational (Code)

private def blankInput (n : ℕ) : Input n :=
  ⟨Vector.replicate n (Vector.replicate n false),Vector.replicate n Code.one,Vector.replicate n Code.one⟩

def main : IO Unit := do
  let counts : Vector ℕ (3*2) := #v[2,1,0,0,0,0]
  let chain := EncodedUniformChain.materializeWith (blankInput _) Code.one counts 1
  let chainMask : Vector Bool chain.size := Vector.ofFn fun i => decide (i.val=1)
  let chainCut := AddressedFinalPullbacks.chain chain chainMask
  unless chainCut.1.1.toList == [true,false] &&
      chainCut.1 == EncodedUniformOutput.originalMaskWithCost chain chainMask && 0 < chainCut.2 do
    throw (IO.userError "the uniform return changed the any-selected-copy rule or its reference fee")
  IO.println "PASS direct chain label lookup returns the core for one selected copy and preserves its reference fee"
  let residual : EncodedHeavyVertexPreparation.Residual 3 :=
    ⟨2,#v[true,false,false],#v[1,2],blankInput 2,0⟩
  let residualMask : Vector Bool residual.size := #v[false,true]
  let lifted := AddressedFinalPullbacks.heavy residual residualMask
  unless lifted.1.1.toList == [true,false,true] &&
      lifted.1 == EncodedHeavyVertexPreparation.combinedMaskWithCost residual residualMask && 0 < lifted.2 do
    throw (IO.userError "the addressed residual lift changed the original mask, heavy union or reference fee")
  IO.println "PASS direct residual label lookup joins the retained cut with the heavy mask and preserves its reference fee"
