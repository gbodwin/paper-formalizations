import DirectedFlowCutGap.MeasuredBinaryCorridorTrial

open DirectedFlowCutGap
open scoped NNRat
open RationalExactEdgeOracle (Edge)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredCheckedCorridor (Proposal)
open MeasuredBinaryCorridorTrial (history trial budget)
open MeasuredCheckedPriceLoop (Step)
open MeasuredCheckedPriceRows (pack gains gainBudget)

private def weights (e : Edge 2) : ℚ≥0 := if e = (0,1) then 1/2 else 0

private def observeStep : Step 2 := fun c =>
  let price := c (0,1)
  if c (1,0) != price+1 then ((∅,101),false)
  else if price == 1 || price == 5/4 then (({(0,1)},7),true)
  else if price == 25/16 then ((∅,11),false)
  else ((∅,109),false)

private def A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
private def unit : Weights 2 := Vector.replicate 2 (Vector.replicate 2 BinaryRational.one)
private def good : Proposal 2 := fun _ => (⟨[],by decide⟩,3)
private def bad : Proposal 2 := fun _ => (⟨[(0,1)],by decide⟩,7)

def main : IO Unit := do
  let first := history weights 4 2 2 observeStep
  let some snapshot := first.1.1 | throw (IO.userError "the first two quotes must pass")
  let failed := history weights 4 2 3 observeStep
  let stopped := history weights 4 2 5 observeStep
  unless snapshot.costs (0,1) == 25/16 && snapshot.costs (1,0) == 1 &&
      snapshot.cuts.length == 2 && first.1.2 == 14 && failed.1.1.isNone && failed.1.2 == 25 &&
      stopped.1.1.isNone && stopped.1.2 == 25 && failed.2 == stopped.2 && first.2 < failed.2 &&
      failed.2 ≤ MeasuredBinaryCorridorTrial.allowance 2 4 3 do
    throw (IO.userError "binary prices, penalty, rejection fee or termination changed")
  IO.println "PASS two binary price updates reach 25/16 and the third refusal retains its fee without later work"
  let accepted := trial A unit 1 1 good
  let refused := trial A unit 1 1 bad
  unless decide (accepted.1 = MeasuredCheckedCorridor.run A unit 1 1 good ∧
      refused.1 = MeasuredCheckedCorridor.run A unit 1 1 bad) && accepted.1.1.isSome &&
      refused.1.1.isNone && 0 < refused.2 && refused.2 < accepted.2 &&
      accepted.1.2 + accepted.2 ≤ budget A unit 1 1 1 3 &&
      refused.1.2 + refused.2 ≤ budget A unit 1 1 1 7 do
    throw (IO.userError "the checked trial or its combined charges changed")
  IO.println "PASS successful and refused binary trials preserve prior cuts and fees and stay within the combined budget"
