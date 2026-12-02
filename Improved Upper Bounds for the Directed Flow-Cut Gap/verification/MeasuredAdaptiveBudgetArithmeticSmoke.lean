import DirectedFlowCutGap.MeasuredAdaptiveBudgetArithmetic
open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational RawNonnegativeRational
open scoped NNRat

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : RationalEdgeThresholds.Weights 2 :=
    #v[#v[one,(BinaryRawRational.encode (Code.ofNat 2)).1],#v[one,one]]
  let budget := MeasuredAdaptiveBudgetArithmetic.total A w
  let scaled := MeasuredAdaptiveBudgetArithmetic.scale 9 budget.1
  unless budget.1.value == 2 && scaled.1.value == (20/9 : ℚ≥0) &&
      0 < budget.2 && budget.2 ≤ MeasuredAdaptiveBudgetArithmetic.totalBudget 2 2 && 0 < scaled.2 do
    throw (IO.userError "the arc filter, original binary sum or exact rescaling changed the budget")
  IO.println s!"PASS charged actual edge budget two and scaled twenty ninths, charges {budget.2} and {scaled.2}"
