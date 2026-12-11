import DirectedFlowCutGap.MeasuredFallbackBudgetDispatch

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
  let unit := MeasuredFallbackShortGuard.prepare arc (weights 1)
  let exactUnit := RationalUnitBudgetEdgeFamily.cuts arc (weights 1)
  let fullUnit := MeasuredFallbackBudgetDispatch.cuts arc (weights 1)
  unless unit.1 == some exactUnit && exactUnit.length > 1 && fullUnit == (exactUnit,unit.2) && unit.2 > 0 do
    throw (IO.userError "the unit guard changed the ordered list or reached fallback work")
  IO.println s!"PASS unit mass preserves {exactUnit.length} ordered unit cuts using {unit.2} guard units"

  let near := MeasuredFallbackShortGuard.prepare arc (weights (9/8))
  let exactNear := RationalNearUnitEdgeFamily.cuts arc (weights (9/8))
  let fullNear := MeasuredFallbackBudgetDispatch.cuts arc (weights (9/8))
  unless near.1 == some exactNear && exactNear.length > 1 && fullNear == (exactNear,near.2) && near.2 > unit.2 do
    throw (IO.userError "the near-unit guard skipped the unit refusal or changed the cut list")
  IO.println s!"PASS near-unit mass preserves {exactNear.length} ordered cuts using {near.2} guard units"

  let outside := MeasuredFallbackShortGuard.prepare arc (weights 2)
  let before := MeasuredFallbackBisectionConstruction.cuts arc (weights 2)
  let after := MeasuredFallbackBudgetDispatch.cuts arc (weights 2)
  unless outside.1.isNone && outside.2 > 0 && after == (before.cuts,outside.2+before.recorded) do
    throw (IO.userError "guard refusal changed the reached fallback")
  IO.println s!"PASS outside both bands preserves the fallback result and records {outside.2} guard units"

  let malformed := MeasuredFallbackBudgetDispatch.drawSource [] [true]
  unless malformed.1.1.isNone && malformed.2 == 0 do
    throw (IO.userError "a malformed input reached the budget guards")
  IO.println "PASS malformed source reaches no fallback budget guard"
