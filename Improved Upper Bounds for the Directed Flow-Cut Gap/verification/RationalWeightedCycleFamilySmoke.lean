import DirectedFlowCutGap.RationalWeightedCycleFamily

open DirectedFlowCutGap
open UniformCycleEdgeFactor (arc)
open RationalWeightedCycleFamily (family scale total)
open scoped NNRat

def main : IO Unit := do
  let weights (i : Fin 4) : ℚ≥0 := (#v[1/3,1/2,4/5,1/7] : Vector ℚ≥0 4).get i
  let cuts := family weights
  let wraps := [arc (2 : Fin 4),arc (3 : Fin 4),arc (0 : Fin 4)]
  let meets := cuts.all (fun X => wraps.any (fun e => decide (e ∈ X)))
  let bounded := (List.finRange 4).all fun i =>
    (cuts.countP (fun X => decide (arc i ∈ X)) : ℚ≥0) ≤ 4*(cuts.length : ℚ≥0)*weights i
  unless 1 < total weights && total weights < 2 && 1 < scale weights &&
      cuts.length > 0 && cuts.length ≤ 10 && meets && bounded do
    throw (IO.userError "the rational cycle family failed its original-weight checks")
  IO.println s!"PASS the nonintegral rational cycle hits the original wraparound demand in all {cuts.length} slots"

  let small (_ : Fin 3) : ℚ≥0 := 1/5
  let trivial := family small
  unless trivial == [∅] do
    throw (IO.userError "the below-unit cycle should have one empty cut")
  IO.println "PASS the below-unit rational cycle returns one empty cut"
