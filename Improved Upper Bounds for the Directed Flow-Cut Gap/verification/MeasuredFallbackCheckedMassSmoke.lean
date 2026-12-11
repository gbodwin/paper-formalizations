import DirectedFlowCutGap.MeasuredFallbackLargeBudgetDispatch

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def sparse : Adjacency 2 := #v[#v[false,true],#v[false,false]]

private def dense : Adjacency 2 := #v[#v[true,true],#v[true,true]]

private def hiddenWeights : Weights 2 := #v[#v[word 2,word (1/2)],#v[word 3,word 4]]

private def graph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]

private def weights : Weights 3 :=
  let fifth := word (1/5)
  #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]

def main : IO Unit := do
  let scanned := MeasuredFallbackCheckedMass.build sparse hiddenWeights
  let all := MeasuredFallbackCheckedMass.build dense hiddenWeights
  let oldMass := MeasuredUnitBudgetPreparation.arcMass sparse hiddenWeights
  unless (BinaryRational.decode scanned.mass).value == (1/2 : ℚ≥0) &&
      scanned.mass.num == oldMass.1.num && scanned.mass.den == oldMass.1.den &&
      scanned.arithmeticWork == oldMass.2 &&
      scanned.addressWork > 0 && scanned.addressWork < all.addressWork do
    throw (IO.userError "checked weight reads changed the stored mass or reached absent entries")
  IO.println s!"PASS checked reads preserve the exact stored mass, sparse/dense address units {scanned.addressWork}/{all.addressWork}"

  let empty := MeasuredFallbackResidualGuard.runChecked sparse hiddenWeights
  let before := MeasuredFallbackResidualGuard.run sparse hiddenWeights
  let output := MeasuredFallbackLargeBudgetDispatch.cutsChecked sparse hiddenWeights
  let old := MeasuredFallbackLargeBudgetDispatch.cuts sparse hiddenWeights
  unless empty.singleton == some ∅ && empty.useResidual == before.useResidual &&
      empty.work == before.work+scanned.addressWork && output == (old.1,old.2+scanned.addressWork) do
    throw (IO.userError "the subunit branch reached the residual mass or changed the frame selection")
  IO.println "PASS the subunit branch pays only its checked original mass reads"

  let original := MeasuredFallbackCheckedMass.build graph weights
  let baseline := MeasuredFallbackLargeBudgetDispatch.cuts graph weights
  let measured := MeasuredFallbackLargeBudgetDispatch.cutsChecked graph weights
  unless measured.1 == baseline.1 && measured.1.length == 31 && measured.2 > baseline.2+original.addressWork do
    throw (IO.userError "the checked residual mass changed the processed cut history or omitted address work")
  IO.println s!"PASS both checked scans preserve 31 ordered cuts, adding {measured.2-baseline.2} address units"

  let malformed := MeasuredFallbackLargeBudgetDispatch.drawCheckedSource [] [true]
  unless malformed.1.1.isNone && malformed.2 == 0 do
    throw (IO.userError "malformed source reached checked mass reads")
  IO.println "PASS malformed source reaches no checked mass reads"
