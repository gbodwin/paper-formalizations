import DirectedFlowCutGap.MeasuredFallbackResidualDispatch

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def arc : Adjacency 2 := #v[#v[false,true],#v[false,false]]

private def arcWeight (q : ℚ≥0) : Weights 2 := #v[#v[zero,word q],#v[zero,zero]]

private def graph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]

private def graphWeights : Weights 3 :=
  let fifth := word (1/5)
  #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]

private def cycle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]

private def cycleWeights (q : ℚ≥0) : Weights 3 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if cycle[s.val][t.val] then word q else zero

private def sameCuts {n : Nat} (A : Adjacency n) (w : Weights n) : Bool :=
  let guard := MeasuredFallbackResidualGuard.run A w
  let before := MeasuredFallbackBudgetDispatch.cuts A w
  let after := MeasuredFallbackResidualDispatch.cuts A w
  after.1 == before.1 && after.2 == before.2+guard.work

def main : IO Unit := do
  let subunit := MeasuredFallbackResidualGuard.run arc (arcWeight (1/2))
  let heavy := MeasuredFallbackResidualGuard.run arc (arcWeight 2)
  let expected := RationalResidualGuardedEdgeFamily.singleton arc (arcWeight 2)
  unless subunit.singleton == some ∅ && subunit.work > 0 && sameCuts arc (arcWeight (1/2)) &&
      heavy.singleton == expected && expected.isSome && heavy.work > subunit.work &&
      sameCuts arc (arcWeight 2) do
    throw (IO.userError "the stored mass changed a singleton result")
  IO.println s!"PASS subunit and heavy singleton use {subunit.work} and {heavy.work} recorded units"

  let accepted := MeasuredFallbackResidualGuard.run graph graphWeights
  let cuts := MeasuredFallbackResidualDispatch.cuts graph graphWeights
  unless accepted.singleton.isNone && accepted.useResidual && sameCuts graph graphWeights &&
      cuts.1.length == 31 do
    throw (IO.userError "the residual budget did not select the same ordered processed history")
  IO.println s!"PASS residual equality selects the same 31 processed cuts for {accepted.work} guard units"

  let refusedWeights := cycleWeights (9/20)
  let refused := MeasuredFallbackResidualGuard.run cycle refusedWeights
  unless refused.singleton.isNone && !refused.useResidual && refused.work > 0 &&
      sameCuts cycle refusedWeights do
    throw (IO.userError "residual excess changed the downstream fallback")
  IO.println s!"PASS residual excess preserves the subsequent cut selection for {refused.work} guard units"

  let malformed := MeasuredFallbackResidualDispatch.drawSource [] [true]
  unless malformed.1.1.isNone && malformed.2 == 0 do
    throw (IO.userError "a malformed input reached the residual guard")
  IO.println "PASS malformed source reaches no residual guard"
