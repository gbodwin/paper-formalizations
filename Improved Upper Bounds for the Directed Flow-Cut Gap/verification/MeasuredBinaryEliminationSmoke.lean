import DirectedFlowCutGap.MeasuredBinaryElimination

open DirectedFlowCutGap
open MeasuredSignedRational (encode)
open MeasuredRationalRows (Row)

private def row (a b c : ℚ) : Row 2 := ⟨#v[(encode a).1,(encode b).1],(encode c).1⟩

def main : IO Unit := do
  let rows := [row 1 (-1) 0,row (-1) (-1) 3,row 0 1 (-1),row 1 0 0]
  let measured := MeasuredBinaryElimination.solve 2 rows
  let some point := measured.1 | throw (IO.userError "binary elimination lost a feasible system")
  let some expected := RationalFourierMotzkin.solve 2 (rows.map Row.decode) |
    throw (IO.userError "the reference did not solve the feasible system")
  unless point 0 == 1 && point 1 == 1 && point 0 == expected 0 && point 1 == expected 1 && measured.2 > 0 &&
      decide (measured.2 ≤ MeasuredBinaryElimination.workBudget 2 rows.length 2) do
    throw (IO.userError "the returned point or scalar fee differs from the expected values")
  IO.println s!"PASS binary elimination returns the exact reference point (1, 1), charged {measured.2} binary arithmetic steps"

  let inconsistent := row (-1) 0 0 :: rows
  let stopped := MeasuredBinaryElimination.solve 2 inconsistent
  unless stopped.1.isNone && (RationalFourierMotzkin.solve 2 (inconsistent.map Row.decode)).isNone &&
      decide (stopped.2 ≤ MeasuredBinaryElimination.workBudget 2 inconsistent.length 2) do
    throw (IO.userError "binary elimination accepted an inconsistent system")
  IO.println s!"PASS binary elimination preserves exact infeasibility, charged {stopped.2} binary arithmetic steps"

  let bad : Row 0 := ⟨#v[],(encode (-1)).1⟩
  let repeated := MeasuredBinaryElimination.solve 0 (List.replicate 8 bad)
  let first := MeasuredBinaryElimination.solve 0 [bad]
  unless repeated.1.isNone && repeated.2 == first.2 do
    throw (IO.userError "binary elimination charged work after the first negative constant")
  IO.println "PASS binary elimination stops as soon as the zero-dimensional gate finds a negative constant"
