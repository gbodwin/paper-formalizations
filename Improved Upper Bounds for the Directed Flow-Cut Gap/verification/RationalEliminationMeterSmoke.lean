import DirectedFlowCutGap.RationalFourierMotzkin

open DirectedFlowCutGap.RationalFourierMotzkin

private def row (a b c : ℚ) : Row 2 := ⟨fun i => if i.val = 0 then a else b,c⟩

def main : IO Unit := do
  let feasible := [row 1 (-1) 0, row (-1) (-1) 3, row 0 1 (-1), row 1 0 0]
  let result := solveCounted 2 feasible
  let some old := solve 2 feasible | throw (IO.userError "the reference system is unexpectedly infeasible")
  let some point := result.1 | throw (IO.userError "the counted system is unexpectedly infeasible")
  unless point 0 == old 0 && point 1 == old 1 && point 0 == 1 && point 1 == 1 &&
      decide (result.2 ≤ solveBudget 2 feasible.length) do
    throw (IO.userError "the exact returned rational endpoints or fee disagree")
  IO.println s!"PASS counted elimination returns the same rational point (1, 1), {result.2} recorded units"

  let infeasible := row (-1) 0 0 :: feasible
  let absent := solveCounted 2 infeasible
  unless absent.1.isNone && (solve 2 infeasible).isNone && decide (absent.2 ≤ solveBudget 2 infeasible.length) do
    throw (IO.userError "the counted system did not match exact infeasibility")
  IO.println s!"PASS counted elimination returns exact infeasibility without back-substitution, {absent.2} recorded units"

  let impossible : Row 0 := ⟨Fin.elim0,-1⟩
  let constants := solveCounted 0 (List.replicate 5 impossible)
  unless constants.1.isNone && constants.2 == 2 do
    throw (IO.userError "the constant gate continued after the first negative row")
  IO.println "PASS the first negative constant stops the reached zero-dimensional scan"
