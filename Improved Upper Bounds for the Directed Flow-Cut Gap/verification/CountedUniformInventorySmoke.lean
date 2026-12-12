import DirectedFlowCutGap.RationalInstanceConstrainedUniform

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open RationalInstanceConstrainedUniform (constraints minimalInventory searchAtByCounts)

def main : IO Unit := do
  let path : Adjacency 7 := Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val+1 = t.val)
  let sixth : Fraction := ⟨[true],[false,true,true],by decide⟩
  let w : Weights 7 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if s.val+1 = t.val then sixth else zero
  let choices := minimalInventory path w
  let some family := searchAtByCounts path w 1
    | throw (IO.userError "no counted uniform family on the six-arc path")
  unless choices.length == 6 && (constraints path w 1).card == 6 && family.length == 3 &&
      family.all (fun C => C.card == 1 && C ∈ choices &&
        RationalExactEdgeOracle.checkDemandCut path (RationalEdgeThresholds.demands path w) C) &&
      (RetainedTapeInput.allPairs 7).all
        (fun e => 3 * family.countP (fun C => decide (e ∈ C)) ≤ family.length) do
    throw (IO.userError "the counted family failed its demands, caps or horizon")
  IO.println "PASS six active caps yield three valid singleton cuts by constraining counts"
