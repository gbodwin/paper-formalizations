import DirectedFlowCutGap.RationalMandatoryQuotaFamily
import DirectedFlowCutGap.RationalNearUnitEdgeFamily

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def originalGraph : Adjacency 6 :=
  #v[#v[false,true,false,false,false,false],#v[false,false,true,false,false,false],
     #v[false,false,false,true,false,false],#v[false,false,false,false,false,false],
     #v[false,false,false,false,false,true],#v[false,false,false,false,false,false]]

private def lengths : RationalEdgeThresholds.Weights 6 :=
  #v[#v[zero,word (3/10),zero,zero,zero,zero],#v[zero,zero,word (3/5),zero,zero,zero],
     #v[zero,zero,zero,word (3/10),zero,zero],#v[zero,zero,zero,zero,zero,zero],
     #v[zero,zero,zero,zero,zero,word (1/2)],#v[zero,zero,zero,zero,zero,zero]]

def main : IO Unit := do
  let total := RationalEdgeDecomposition.originalTotal originalGraph lengths
  let arcs := RationalMandatoryQuotaFamily.common originalGraph lengths
  let expected : Finset (Fin 6 × Fin 6) := {(0,1),(1,2),(2,3)}
  unless decide (total = 17/10 ∧ ¬ RationalNearUnitEdgeFamily.NearBudget 6 total) &&
      decide (RationalNearUnitEdgeFamily.mandatory originalGraph lengths = ∅ ∧ arcs = expected) &&
      RationalMandatoryQuotaFamily.eligible originalGraph lengths arcs do
    throw (IO.userError "the original threshold demands did not certify the three chain arcs")
  IO.println "PASS threshold tests find three common arcs at original total 17/10, outside the near-unit guard"
  let reweighted := RationalMandatoryQuotaFamily.normalize originalGraph lengths arcs
  let some family := RationalMandatoryQuotaFamily.select originalGraph lengths |
    throw (IO.userError "the certified singleton cover was not selected")
  let expectedFamily : List (Finset (Fin 6 × Fin 6)) :=
    List.replicate 3 {(0,1)} ++ List.replicate 6 {(1,2)} ++ List.replicate 3 {(2,3)}
  unless decide (RationalEdgeDecomposition.originalTotal originalGraph reweighted = 1 ∧ family = expectedFamily) &&
      !RationalMandatoryQuotaFamily.eligible originalGraph lengths {(4,5)} do
    throw (IO.userError "normalization or the original-demand guard changed the quota family")
  IO.println "PASS normalization preserves the original demands and selects twelve ordered quota cuts"
  let tiny : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let tinyWeights : RationalEdgeThresholds.Weights 2 := #v[#v[zero,word (1/2)],#v[zero,zero]]
  unless (RationalMandatoryQuotaFamily.select tiny tinyWeights).isNone do
    throw (IO.userError "the original-factor selector accepted a half-weight graph")
  IO.println "PASS half-weight graph refuses the original-factor selector before normalization"
