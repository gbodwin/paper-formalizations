import DirectedFlowCutGap.MeasuredNearUnitEdgePreparation

open DirectedFlowCutGap BinaryArithmetic BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def cycle : Adjacency 4 :=
  #v[#v[false,true,false,false],#v[false,false,true,false],#v[true,false,false,false],#v[false,false,false,false]]

private def cycleWeights (turn : ℚ≥0) : RationalEdgeThresholds.Weights 4 :=
  #v[#v[zero,word (1/8),zero,zero],#v[zero,zero,word (7/8),zero],
     #v[word turn,zero,zero,zero],#v[zero,zero,zero,zero]]

def main : IO Unit := do
  let selected := MeasuredNearUnitEdgePreparation.prepare cycle (cycleWeights (1/8))
  let some cuts := selected.1 | throw (IO.userError "the exact upper endpoint was rejected")
  unless decide (cuts = List.replicate 14 ({(1,2)} : Finset (Fin 4 × Fin 4))) &&
      decide (cuts = RationalNearUnitEdgeFamily.cuts cycle (cycleWeights (1/8))) && selected.2 > 0 do
    throw (IO.userError "the charged preparation changed the ordered quotas")
  IO.println s!"PASS exact near-unit boundary produces fourteen original singleton quotas with {selected.2} preparation work"
  let raised := MeasuredNearUnitEdgePreparation.prepare cycle (cycleWeights (1/8+1/(2^40)))
  unless raised.1.isNone && raised.2 > 0 do
    throw (IO.userError "preparation accepted a weight one numerator unit above the boundary")
  IO.println s!"PASS one numerator unit above the boundary stops after {raised.2} work"
  let pad := List.replicate 80 false
  let some mass := (BinaryRational.fromBits ([true,false,false,true] ++ pad) ([false,false,false,true] ++ pad)).1 |
    throw (IO.userError "padded positive denominator was rejected")
  let guarded := MeasuredNearUnitEdgePreparation.check ([false,false,true] ++ pad) mass
  unless guarded.1 && guarded.2 > 0 do throw (IO.userError "padded upper endpoint was rejected")
  IO.println s!"PASS padded exact endpoint accepts with {guarded.2} guard work"
  let dense : Adjacency 4 := Vector.ofFn fun u => Vector.ofFn fun v => decide (u ≠ v)
  let weights : RationalEdgeThresholds.Weights 4 := Vector.replicate 4 (Vector.replicate 4 (word (3/32)))
  let empty := MeasuredNearUnitEdgePreparation.prepare dense weights
  let noVertices := MeasuredNearUnitEdgePreparation.prepare (#v[] : Adjacency 0) (#v[] : RationalEdgeThresholds.Weights 0)
  unless decide (empty.1 = some [∅]) && empty.2 > 0 && noVertices.1.isNone && noVertices.2 == 4 do
    throw (IO.userError "empty-cut or zero-vertex branch changed")
  IO.println s!"PASS dense no-demand graph returns the empty cut with {empty.2} preparation work and zero dimension rejects"
