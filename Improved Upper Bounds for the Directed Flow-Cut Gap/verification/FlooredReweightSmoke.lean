import DirectedFlowCutGap.RationalFlooredEdgeWeights
import DirectedFlowCutGap.RationalBudgetedRescaleEdgeFamily

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction)
open RationalEdgeThresholds (Weights)

private def fraction (value : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat value)).1

private def affordable : Adjacency 4 :=
  #v[#v[false,true,true,false],#v[false,false,false,true],
    #v[false,false,false,true],#v[false,false,false,false]]

private def weightsAffordable : Weights 4 :=
  #v[#v[fraction 0,fraction (49/100),fraction (99/100),fraction 0],
    #v[fraction 0,fraction 0,fraction 0,fraction (51/100)],
    #v[fraction 0,fraction 0,fraction 0,fraction (1/100)],
    #v[fraction 0,fraction 0,fraction 0,fraction 0]]

private def sharedTiny : Adjacency 4 :=
  #v[#v[false,true,false,false],#v[false,false,true,true],
    #v[false,false,false,false],#v[false,false,false,false]]

private def weightsShared : Weights 4 :=
  #v[#v[fraction 0,fraction (1/100),fraction 0,fraction 0],
    #v[fraction 0,fraction 0,fraction (99/100),fraction (99/100)],
    #v[fraction 0,fraction 0,fraction 0,fraction 0],
    #v[fraction 0,fraction 0,fraction 0,fraction 0]]

def main : IO Unit := do
  unless RationalEdgeDecomposition.originalTotal affordable weightsAffordable == 2 &&
      RationalEdgeThresholds.far affordable weightsAffordable (0,3) &&
      !(RationalBudgetedRescaleEdgeFamily.eligible affordable weightsAffordable) do
    throw (IO.userError "test input failed to isolate the proportional rescaling obstruction")
  let some q := RationalFlooredEdgeWeights.find affordable weightsAffordable |
    throw (IO.userError "the independent coordinate reweighting was missed")
  let edgeLength := RationalEdgeFactorRegions.length q
  unless edgeLength (0,2) == 1 && edgeLength (2,3) == 0 && edgeLength (0,1) + edgeLength (1,3) == 1 do
    throw (IO.userError "the returned weights did not exactly redirect weight within the original budget")
  IO.println "PASS a two-route demand keeps budget two by replacing one tiny edge where proportional rescaling fails"

  unless RationalEdgeDecomposition.originalTotal sharedTiny weightsShared == 199/100 &&
      RationalEdgeThresholds.far sharedTiny weightsShared (0,2) &&
      RationalEdgeThresholds.far sharedTiny weightsShared (0,3) &&
      (RationalFlooredEdgeWeights.find sharedTiny weightsShared).isNone do
    throw (IO.userError "the shared tiny edge case should fail the fixed floor and original budget")
  IO.println "PASS a shared tiny edge cannot be removed within the fixed floor and original budget"
