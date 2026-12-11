import DirectedFlowCutGap.RationalOffDiagonalUnitResidual
import DirectedFlowCutGap.MeasuredFallbackLooplessResidual

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights demands)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def graph : Adjacency 5 :=
  #v[#v[true,true,false,false,false],#v[false,false,true,false,false],#v[false,false,false,true,false],
     #v[false,false,false,false,true],#v[false,false,false,false,false]]

private def weights (last : ℚ≥0) : Weights 5 :=
  #v[#v[word (3/25),word (1/2),zero,zero,zero],#v[zero,zero,word (1/5),zero,zero],
     #v[zero,zero,zero,word (3/20),zero],#v[zero,zero,zero,zero,word last],#v[zero,zero,zero,zero,zero]]

private def checked (w : Weights 5) (bound : Nat) : IO Nat := do
  let some cuts := RationalOffDiagonalUnitResidual.choose graph w
    | throw (IO.userError "the quota route declined the residual budget")
  let required := demands graph w
  let original : Fin 5 × Fin 5 := (0,4)
  let paid : Fin 5 × Fin 5 := (0,1)
  unless required.contains original && !cuts.isEmpty && cuts.length ≤ bound &&
      cuts.all (fun X => decide (paid ∈ X) && RationalExactEdgeOracle.checkDemandCut graph required X) do
    throw (IO.userError "the quota family failed an original demand, paid arc or horizon check")
  return cuts.length

def main : IO Unit := do
  let unit := weights (3/20)
  let unitCheck := MeasuredFallbackLooplessResidual.run graph unit
  unless unitCheck.lower == 2 && (BinaryRational.decode unitCheck.mass).value == 1 &&
      !unitCheck.small && !RationalResidualGuardedEdgeFamily.useResidualBudget graph unit &&
      !RationalGuardedLargeBudgetEdgeFamily.useLargeBudget graph unit do
    throw (IO.userError "the unit residual test did not exercise the new route")
  let count ← checked unit 10
  IO.println s!"PASS unit off-diagonal residual produces {count} original-valid quota cuts containing the paid arc"

  let near := weights (17/100)
  let nearCheck := MeasuredFallbackLooplessResidual.run graph near
  unless nearCheck.lower == 2 && (BinaryRational.decode nearCheck.mass).value == (26/25 : ℚ≥0) &&
      !RationalResidualGuardedEdgeFamily.useResidualBudget graph near do
    throw (IO.userError "the near-unit test did not exercise the new route")
  let count ← checked near 22
  IO.println s!"PASS near-unit off-diagonal residual produces {count} original-valid quota cuts containing the paid arc"
