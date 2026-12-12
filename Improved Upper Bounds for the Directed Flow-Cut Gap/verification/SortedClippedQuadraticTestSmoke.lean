import DirectedFlowCutGap.SortedClippedQuadraticTest
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Field.Rat

open scoped NNRat
open DirectedFlowCutGap.SortedClippedQuadraticTest

private def reweighted (scale : ℚ≥0) (i : Fin 61) : ℚ≥0 :=
  scale * if i.val = 0 then (3 : ℚ≥0)/125 else (61 : ℚ≥0)/3750

def main : IO Unit := do
  let all : Finset (Fin 61) := Finset.univ
  let normal := reweighted ((81 : ℚ≥0)/80)
  let doubled := reweighted 2
  unless checkedTest all normal 1 1 == (true,1) && direct all normal 1 1 do
    throw (IO.userError "the first of the repeated small thresholds should accept")
  unless checkedTest all doubled 1 1 == (false,61) && !direct all doubled 1 1 do
    throw (IO.userError "refusal should check each weight once")
  unless checkedTest all normal 2 1 == (true,0) do
    throw (IO.userError "the initial budget comparison should bypass the threshold scan")
  unless checkedTest ({0} : Finset (Fin 1)) (fun _ => 1) 0 1 == (true,1) do
    throw (IO.userError "an exact equality at the clipping boundary should pass")
  IO.println "PASS sorted clipping agrees on duplicates, exact boundary, refusal, and budget bypass"
