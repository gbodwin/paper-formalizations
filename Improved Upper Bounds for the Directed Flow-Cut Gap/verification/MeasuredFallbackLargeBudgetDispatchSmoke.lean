import DirectedFlowCutGap.MeasuredFallbackLargeBudgetDispatch

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def dense : Adjacency 2 := #v[#v[true,true],#v[true,true]]

private def denseWeights : Weights 2 :=
  let light := word (49/100)
  #v[#v[light,word 1],#v[light,light]]

private def cycle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]

private def cycleWeights : Weights 3 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if cycle[s.val][t.val] then word (9/20) else zero

private def unitArc : Adjacency 2 := #v[#v[false,true],#v[false,false]]

private def unitWeights : Weights 2 := #v[#v[zero,word 1],#v[zero,zero]]

private def residualGraph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]

private def residualWeights : Weights 3 :=
  let fifth := word (1/5)
  #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]

private def sameRecorded {n : Nat} (A : Adjacency n) (w : Weights n) (fee : Nat) : Bool :=
  let before := MeasuredFallbackResidualDispatch.cuts A w
  let after := MeasuredFallbackLargeBudgetDispatch.cuts A w
  after.1 == before.1 && after.2 == before.2+fee

def main : IO Unit := do
  let residual := MeasuredFallbackResidualGuard.run dense denseWeights
  let guard := MeasuredFallbackLargeBudgetCheck.withOriginal 2 residual.original
  unless residual.singleton.isNone && !residual.useResidual && guard.1 && guard.2 > 0 &&
      sameRecorded dense denseWeights guard.2 do
    throw (IO.userError "the measured large-budget acceptance changed the ordered fallback")
  let selected := MeasuredFallbackLargeBudgetDispatch.cuts dense denseWeights
  IO.println s!"PASS large budget accepts the same {selected.1.length} ordered cuts using {guard.2} new guard units"

  let rejected := MeasuredFallbackResidualGuard.run cycle cycleWeights
  let guard := MeasuredFallbackLargeBudgetCheck.withOriginal 3 rejected.original
  unless rejected.singleton.isNone && !rejected.useResidual && !guard.1 && guard.2 > 0 &&
      sameRecorded cycle cycleWeights guard.2 do
    throw (IO.userError "large-budget refusal did not preserve the ordinary fallback")
  IO.println s!"PASS large-budget refusal preserves the ordinary fallback using {guard.2} new guard units"

  unless sameRecorded unitArc unitWeights 0 && sameRecorded residualGraph residualWeights 0 do
    throw (IO.userError "a preceding branch evaluated the large-budget test")
  IO.println "PASS unit and residual acceptance skip the large-budget test"

  let malformed := MeasuredFallbackLargeBudgetDispatch.drawSource [] [true]
  unless malformed.1.1.isNone && malformed.2 == 0 do
    throw (IO.userError "malformed input reached large-budget work")
  IO.println "PASS malformed source reaches no large-budget work"
