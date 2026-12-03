import DirectedFlowCutGap.ActualGroupedMarginal

open DirectedFlowCutGap
open BinaryRational (one zero)

private def dense : BinaryFractionalWalkOracle.Adjacency 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => u != v
private def weights : RationalEdgeThresholds.Weights 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if u == 0 && v == 1 then zero else one
private def triangleArc (u v : Fin 3) : Bool := (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 0)
private def triangle : BinaryFractionalWalkOracle.Adjacency 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => triangleArc u v
private def half : BinaryRational.Fraction := ⟨[true],[false,true],by decide⟩
private def triangleWeights : RationalEdgeThresholds.Weights 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if triangleArc u v then half else zero

def main : IO Unit := do
  let earlier := TwoSidedGroupedDistanceCover.bestAllowance dense weights
  let actual := ActualGroupedMarginal.allowance dense weights
  let exact := ActualGroupedMarginal.exactSmall dense weights
  unless earlier > 1 && actual == 1 && exact == some 1 &&
      (TwoSidedGroupedDistanceCover.exactFactor dense weights).isNone &&
      (TwoSidedGroupedDistanceCover.family dense weights).length == 2 do
    throw (IO.userError s!"dense output did not improve the allowance {earlier}, actual {actual}, exact {exact}")
  IO.println s!"PASS actual dense family certifies exact factor one with two cuts where summed increments give {earlier}"
  let tri := ActualGroupedMarginal.exactSmall triangle triangleWeights
  let empty : BinaryFractionalWalkOracle.Adjacency 0 := #v[]
  let emptyWeights : RationalEdgeThresholds.Weights 0 := #v[]
  unless tri == some 2 && (ActualGroupedMarginal.exactSmall empty emptyWeights) == some 0 do
    throw (IO.userError "actual grouped certificates did not preserve exact factors two and zero")
  IO.println "PASS actual grouped frequency also certifies the half-length triangle at factor two and the empty graph at zero"
