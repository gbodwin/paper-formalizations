import DirectedFlowCutGap.RationalLooplessResidualBudget
import DirectedFlowCutGap.MeasuredFallbackInventoryLower

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights demands)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower useLargeBudget)
open RationalResidualGuardedEdgeFamily (useResidualBudget)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def graph : Adjacency 3 :=
  #v[#v[true,true,false],#v[false,false,true],#v[false,false,false]]

private def weights : Weights 3 :=
  #v[#v[word (3/10),word (3/5),zero],#v[zero,zero,word (2/5)],#v[zero,zero,zero]]

def main : IO Unit := do
  let lower := certifiedLower graph weights
  let budget := RationalEdgeDecomposition.originalTotal graph weights
  let prior := RationalResidualBudgetEdgeFamily.residualTotal graph weights lower
  let residual := RationalLooplessResidualBudget.residualTotal graph weights lower
  unless lower == 1 && budget == (13/10 : ℚ≥0) && prior == (7/5 : ℚ≥0) &&
      residual == (4/5 : ℚ≥0) && !useResidualBudget graph weights && !useLargeBudget graph weights &&
      residual ≤ budget do
    throw (IO.userError "excluding loops failed to extend the original-budget certificate")
  IO.println "PASS at original mass 13/10, removing a positive residual loop lowers the certificate mass from 7/5 to 4/5"
  let family := (RationalLargeBudgetEdgeFamily.family graph weights).cuts
  let required := demands graph weights
  let target : Fin 3 × Fin 3 := (0,2)
  unless required.contains target && !family.isEmpty &&
      family.length ≤ RationalWeakFamily.edgeRounds 3 budget &&
      family.all (RationalExactEdgeOracle.checkDemandCut graph required) do
    throw (IO.userError "the compact family failed the original-demand checks")
  IO.println s!"PASS the extended certificate supplies {family.length} compact cuts, checked on the original graph"
  let all := MeasuredFallbackInventoryLower.complete (n := 2)
  let both := MeasuredFallbackInventoryLower.completeLoopless (n := 2)
  let dense := MeasuredFallbackCutEnumeration.buildPreparedMasks all [] ∅
  let loopless := MeasuredFallbackCutEnumeration.buildPreparedMasks both [] ∅
  unless dense.2 ≥ 16 && loopless.2 ≥ 4 && dense.2 > loopless.2 do
    throw (IO.userError "the inventory did not cover all eligible masks")
  IO.println s!"PASS dense and loopless two-vertex inventories record {dense.2} and {loopless.2} units"
