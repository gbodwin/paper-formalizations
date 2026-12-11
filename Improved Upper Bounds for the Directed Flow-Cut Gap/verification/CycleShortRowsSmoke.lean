import DirectedFlowCutGap.CycleCardinalityLP

open DirectedFlowCutGap
open scoped NNRat

def main : IO Unit := do
  let arcWeight (i : Fin 5) : ℚ≥0 := if i.val % 2 = 0 then 1 else 1/2
  let before := (CycleCardinalityLP.rows arcWeight 1).length
  let after := (CycleCardinalityLP.shortRows arcWeight 1).length
  unless before == 235 && after == 115 do
    throw (IO.userError "the five-cycle row counts did not match the full and shortest systems")
  IO.println s!"PASS the unequal-weight five-cycle builds {after} shortest-demand rows instead of {before} full rows"
