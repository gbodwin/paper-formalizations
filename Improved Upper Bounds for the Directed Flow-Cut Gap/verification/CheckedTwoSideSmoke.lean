import DirectedFlowCutGap.RationalCheckedTwoSideOracle

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)

private def cycle : Adjacency 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide ((u.val + 1) % 4 = v.val)

private def halfWeights : Weights 4 :=
  let half := (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (1 / 2))).1
  Vector.ofFn fun u => Vector.ofFn fun v => if cycle[u.val][v.val] then half else BinaryRational.zero

private def zeroWeights : Weights 4 :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => BinaryRational.zero

private def alternating (edge : Edge 4) : Bool := decide (edge.1.val % 2 = 1)

def main : IO Unit := do
  let checked := RationalCheckedTwoSideOracle.prepareChecked cycle halfWeights alternating
  let some levels := checked.1 | throw (IO.userError "alternating certificate refused the half-weight cycle")
  let factor := RationalCheckedTwoSideOracle.checkedFactor cycle halfWeights alternating
  let prior := RationalInstanceEdgeFactor.leastSupported cycle halfWeights
  unless levels.cuts.length == 11 && factor.1 == some 1 && prior == 1 &&
      RationalInstanceEdgeFactor.endpointCap cycle halfWeights == 4 do
    throw (IO.userError "the four-cycle must have endpoint cap four and exact factor one")
  unless (RationalCheckedTwoSideOracle.checkedFactor cycle halfWeights (fun _ => false)).1.isNone do
    throw (IO.userError "uniform side labels must refuse the half-weight cycle")
  unless (RationalCheckedTwoSideOracle.checkedFactor cycle zeroWeights alternating).1 == some 0 do
    throw (IO.userError "the zero-weight cycle must have factor zero")
  IO.eprintln s!"PASS four-cycle checked 11 levels, factor {prior}, endpoint cap 4, validation work {factor.2}"
  IO.eprintln "PASS uniform labels refused and zero-weight cycle accepted with factor zero"
