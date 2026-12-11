import DirectedFlowCutGap.MeasuredCheckedLevelPrices
import DirectedFlowCutGap.MeasuredFallbackBinaryControls

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction one zero)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)

private def unitAdjacency : Adjacency 2 := #v[#v[false, true], #v[false, false]]
private def unitWeights : Weights 2 := #v[#v[zero, one], #v[zero, zero]]

def main : IO Unit := do
  let A := unitAdjacency
  let w := unitWeights
  let some prepared := (RationalCheckedTwoSideOracle.prepareChecked A w (fun _ => false)).1
    | throw (IO.userError "the one-arc certificate should pass")
  let retained := MeasuredCheckedLevelPrices.eligibleCuts A w 1 prepared
  let avoid := RationalOriginalEdgeFamily.light A w 1 1
  let logical := RationalOriginalEdgeFamily.buildUsing A w 1 1
    (CheckedTwoSidePricedFamily.select prepared avoid)
  let controls := MeasuredFallbackBinaryControls.parameters 1 1
  let stored := MeasuredCheckedLevelPrices.history A w 1 prepared controls.cutoff controls.rate controls.step
  unless stored.1.1.1.cuts == logical.cuts && stored.1.2.closureChecks == 0 &&
      stored.1.2.priceChecks == retained.length * logical.cuts.length && 0 < stored.1.2.priceUnits do
    throw (IO.userError "stored sequential pricing must preserve cuts and meter reached price checks")
  let zeroRow : Vector Fraction 4 := Vector.replicate 4 zero
  let sample : Finset (Edge 2) := {(0, 1)}
  unless ((MeasuredCheckedLevelPrices.minimumOn zeroRow [sample, ∅]).map
      BinaryCutPriceSelection.Choice.value) == some sample do
    throw (IO.userError "equal stored scores must retain the earlier eligible cut")
  IO.eprintln s!"PASS {logical.cuts.length} stored cuts, {stored.1.2.priceChecks} checked prices, exact order, first tie, and zero per-round closures"
