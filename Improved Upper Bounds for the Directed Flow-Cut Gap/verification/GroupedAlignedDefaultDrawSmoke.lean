import DirectedFlowCutGap.GroupedAlignedDefaultDraw

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (checkDemandCut)
open scoped NNRat

private def corridor : Adjacency 19 :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    decide ((u.val < 17 ∧ v.val = 17) ∨ (u.val = 17 ∧ v.val = 18))

private def weights : Weights 19 :=
  let half : Fraction := (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (1/2))).1
  Vector.ofFn fun u => Vector.ofFn fun v => if (corridor.get u).get v then half else zero

def main : IO Unit := do
  let some cuts := DistancePotentialCover.Grouped.edgeCheckedAlignedFamily corridor weights |
    throw (IO.userError "the grouped family guard refused the corridor")
  let demands := RationalEdgeThresholds.demands corridor weights
  let tail := [true,false,true]
  let budget := GroupedAlignedDefaultDraw.tapeBudget 19
  let tape := List.replicate budget true ++ tail
  let some (some ((cut,defaulted),(rest,used))) := GroupedAlignedDefaultDraw.draw corridor weights tape |
    throw (IO.userError "the sufficient tape did not produce an aligned cut")
  unless cuts.length == 20 && budget == 25 && defaulted && used == budget &&
      rest == tail && cuts.head? == some cut && checkDemandCut corridor demands cut do
    throw (IO.userError "the grouped default draw changed the cut or exact tape partition")
  let low := GroupedAlignedDefaultDraw.draw corridor weights (List.replicate 24 true)
  unless low == some none do
    throw (IO.userError "a depleted tape was confused with structural refusal")
  IO.println "PASS grouped draw selects the first valid cut after 25 rejected bits, preserves the suffix, and reports depletion separately"
