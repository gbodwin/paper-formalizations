import DirectedFlowCutGap.MeasuredComputedPotentialWire

open DirectedFlowCutGap BinaryArithmetic
open BinaryRational (Fraction zero one)

private def fraction (a b : Nat) (positive : 0 < b) : Fraction :=
  ⟨a.bits,b.bits,by rwa [value_bits]⟩

private def checkCoordinates : IO Unit := do
  for mask in List.range 16 do
    let graph : Vector (Vector Bool 2) 2 := Vector.ofFn fun u => Vector.ofFn fun v =>
      mask.testBit (2*u.val+v.val)
    let lengths := fun e : Fin 2 × Fin 2 => 1+3*e.1.val+e.2.val
    let old := ComputedPotential.coordinates graph lengths
    let current := ComputedPotential.cachedCoordinates graph lengths
    unless (List.finRange 2).all (fun v => current.1 v == old v) &&
        current.2 ≤ 2*(ComputedPotential.cachedPathBudget 2+4)+4 do
      throw (IO.userError "cached target search changed the coordinates on a two-vertex graph")
  IO.println "PASS cached target paths preserved signed coordinates on all sixteen Boolean two-vertex graphs"

private def checkWire : IO Unit := do
  let reverseTriangle : Vector (Vector Bool 3) 3 :=
    #v[#v[false,false,false],#v[true,false,false],#v[true,true,false]]
  let weights : RationalEdgeThresholds.Weights 3 :=
    #v[#v[zero,zero,zero],#v[fraction 2 3 (by decide),zero,zero],#v[one,fraction 1 3 (by decide),zero]]
  let source := MeasuredRescaleWire.encode reverseTriangle weights
  let suffix := [true,false,true]
  let tape := List.replicate (FairBitWords.width 9) false ++ suffix
  let prepared := MeasuredComputedPotentialWire.drawWithCachedPaths source tape
  let reference := MeasuredComputedPotentialWire.draw source tape
  let some ⟨3,.cut mask,unread⟩ := prepared.1.bind MeasuredPairedOutputCodec.readEdge |
    throw (IO.userError "cached literal branch failed to produce a cut")
  let cut := EncodedEdgeRounding.selectedEdges mask
  unless prepared.1 == reference.1 && unread == suffix && (2,0) ∈ cut &&
      ((2,1) ∈ cut || (1,0) ∈ cut) && reference.2 < prepared.2 &&
      prepared.2 ≤ MeasuredComputedPotentialWire.cachedPreparationBudget 3 source.length do
    throw (IO.userError "cached literal cut or its measured preparation changed")
  IO.println s!"PASS cached mixed-denominator literal cut and exact unread tape, preparation fee {prepared.2}"
  let invalid := weights.set 2 (weights[2].set 0 (fraction 2 3 (by decide)))
  let refused := MeasuredComputedPotentialWire.drawWithCachedPaths (MeasuredRescaleWire.encode reverseTriangle invalid) tape
  unless refused.1.isNone && (MeasuredComputedPotentialWire.drawWithCachedPaths [] tape).1.isNone do
    throw (IO.userError "an invalid source or potential was accepted")
  IO.println "PASS cached literal wire preserved rejection for inconsistent lengths and malformed input"

def main : IO Unit := do
  checkCoordinates
  checkWire
