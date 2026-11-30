import DirectedFlowCutGap.RationalFlooredEdgeWeights

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction)
open RationalEdgeThresholds (Weights)
open RationalFlooredEdgeWeights

private def fraction (weight : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat weight)).1

private def routes : Adjacency 4 :=
  #v[#v[false,true,false,false],#v[false,false,true,true],
    #v[false,false,false,false],#v[false,false,false,false]]

private def capacities (shared : ℚ≥0) : Weights 4 :=
  #v[#v[fraction 0,fraction shared,fraction 0,fraction 0],
    #v[fraction 0,fraction 0,fraction (1-shared),fraction (1-shared)],
    #v[fraction 0,fraction 0,fraction 0,fraction 0],
    #v[fraction 0,fraction 0,fraction 0,fraction 0]]

def main : IO Unit := do
  let old := capacities (1/10)
  unless RationalEdgeThresholds.far routes old (0,2) &&
      RationalEdgeThresholds.far routes old (0,3) &&
      (find routes old).isNone &&
      (eligibleForFloor routes old).contains (0,1) do
    throw (IO.userError "the input did not isolate a feasible alternative support")
  let some q := findAny routes old | throw (IO.userError "eligible shared arc was missed")
  let w := RationalEdgeFactorRegions.length q
  unless 1/8 ≤ w (0,1) && w (0,1) ≤ 1/5 &&
      1 ≤ w (0,1)+w (1,2) && 1 ≤ w (0,1)+w (1,3) &&
      w (0,1)+w (1,2)+w (1,3) ≤ 19/10 do
    throw (IO.userError "the returned weights violate the floor, original demands or budget")
  IO.println "PASS retaining an eligible below-floor shared arc finds a reweighting where the fixed rule fails"
  let tiny := capacities (1/100)
  unless !(eligibleForFloor routes tiny).contains (0,1) && (findAny routes tiny).isNone do
    throw (IO.userError "the shared arc exceeded the allowed upper bound")
  IO.println "PASS the infeasible shared tiny arc remains infeasible across all eligible supports"
