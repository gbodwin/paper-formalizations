import DirectedFlowCutGap.MeasuredFallbackCheckedShortDraw

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def arc : Adjacency 2 := #v[#v[false,true],#v[false,false]]

private def weights (q : ℚ≥0) : Weights 2 := #v[#v[zero,word q],#v[zero,zero]]

def main : IO Unit := do
  let unit := MeasuredFallbackShortMassDispatch.prepare arc (weights 1)
  let unitReference := RationalUnitBudgetEdgeFamily.cuts arc (weights 1)
  let unitDraw := MeasuredFallbackCheckedShortDraw.cuts arc (weights 1)
  unless unit.1 == some unitReference && unitReference.length == 4 &&
      unitDraw == (unitReference,unit.2) && unit.2 > 0 do
    throw (IO.userError "the shared checked mass changed the unit output")
  IO.println s!"PASS checked short mass retains the 4 ordered unit cuts for {unit.2} units"

  let near := MeasuredFallbackShortMassDispatch.prepare arc (weights (9/8))
  let nearReference := RationalNearUnitEdgeFamily.cuts arc (weights (9/8))
  let nearDraw := MeasuredFallbackCheckedShortDraw.cuts arc (weights (9/8))
  unless near.1 == some nearReference && nearReference.length == 9 &&
      nearDraw == (nearReference,near.2) && near.2 > 0 do
    throw (IO.userError "the shared checked mass changed the near-unit output")
  IO.println s!"PASS checked short mass retains the 9 ordered near-unit cuts for {near.2} units"

  let outside := MeasuredFallbackShortMassDispatch.prepare arc (weights 2)
  let earlier := MeasuredFallbackLargeBudgetDispatch.cutsChecked arc (weights 2)
  let actual := MeasuredFallbackCheckedShortDraw.cuts arc (weights 2)
  let shortOld := MeasuredFallbackShortGuard.prepare arc (weights 2)
  unless outside.1.isNone && actual.1 == earlier.1 && actual.2+shortOld.2 == earlier.2+outside.2 do
    throw (IO.userError "a short refusal changed the earlier fallback or its non-short fee")
  IO.println s!"PASS the shared refusal preserves the fallback, with {outside.2} short guard units"

  let malformed := MeasuredFallbackCheckedShortDraw.drawSource [] [true]
  unless malformed.1.1.isNone && malformed.2 == 0 do
    throw (IO.userError "malformed input reached short-family preparation")
  IO.println "PASS malformed source reaches no short mass preparation"
