import DirectedFlowCutGap.WeightedCycleThresholdCut

open DirectedFlowCutGap
open WeightedCycleThresholdCut (cut shortFamily)
open UniformCycleEdgeFactor (arc)

def main : IO Unit := do
  let weights (i : Fin 4) : ℕ := (#v[1,2,4,3] : Vector ℕ 4).get i
  let full := (List.range 5).map (cut weights 5)
  let counts := (List.finRange 4).map fun i => full.countP (fun X => decide (arc i ∈ X))
  unless counts == [1,2,4,3] do
    throw (IO.userError s!"unexpected phase marginal counts {counts}")
  IO.println "PASS the unequal four-cycle has exact phase counts 1, 2, 4, 3"

  let family := shortFamily weights 5
  let wraps := [arc (3 : Fin 4),arc (0 : Fin 4),arc (1 : Fin 4)]
  let shortCounts := (List.finRange 4).map fun i => family.countP (fun X => decide (arc i ∈ X))
  unless family.length > 0 && family.length ≤ 10 &&
      family.all (fun cut => wraps.any (fun e => decide (e ∈ cut))) &&
      (List.finRange 4).all (fun i =>
        5*family.countP (fun X => decide (arc i ∈ X)) ≤ 2*family.length*weights i) do
    throw (IO.userError "short family failed the wraparound demand or marginal allowance")
  IO.println s!"PASS the short family hits the wraparound path in all {family.length} slots, with counts {shortCounts}"

  let withZero (i : Fin 4) : ℕ := (#v[0,2,4,4] : Vector ℕ 4).get i
  let skipped := shortFamily withZero 5
  unless skipped.length > 0 && skipped.all (fun X => decide (arc (0 : Fin 4) ∉ X)) do
    throw (IO.userError "a zero-weight arc was selected")
  IO.println s!"PASS all {skipped.length} short slots avoid the zero-weight arc"
