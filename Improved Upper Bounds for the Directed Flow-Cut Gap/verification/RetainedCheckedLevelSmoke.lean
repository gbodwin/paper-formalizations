import DirectedFlowCutGap.RetainedCheckedLevelPrices
import DirectedFlowCutGap.MeasuredFallbackBinaryControls

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (zero one)
open RationalEdgeThresholds (Weights)

private def A : Adjacency 2 := #v[#v[false, true], #v[false, false]]
private def w : Weights 2 := #v[#v[zero, one], #v[zero, zero]]

def main : IO Unit := do
  let some entry := (RationalCheckedTwoSideOracle.prepareChecked A w (fun _ => false)).1
    | throw (IO.userError "the one-arc certificate should pass")
  let params := MeasuredFallbackBinaryControls.parameters 1 1
  let reference := MeasuredCheckedLevelPrices.history A w 1 entry params.cutoff params.rate params.step
  let retained := RetainedCheckedLevelPrices.history A w 1 entry params.cutoff params.rate params.step
  let expected := reference.1.1.1.cuts
  let actual := retained.1.1.1.1.cuts
  unless actual == expected && retained.1.1.2.priceChecks == reference.1.2.priceChecks &&
      retained.1.1.2.closureChecks == 0 && 0 < retained.2 do
    throw (IO.userError "the retained masks must preserve the entire stored cut sequence and counters")
  IO.eprintln s!"PASS retained masks preserve {actual.length} stored cuts, {retained.1.1.2.priceChecks} price checks, and the one-time {retained.2}-unit mask setup"
