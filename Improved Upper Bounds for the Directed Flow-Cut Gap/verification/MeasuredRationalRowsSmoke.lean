import DirectedFlowCutGap.MeasuredRationalRows

open DirectedFlowCutGap
open MeasuredSignedRational (decode encode stepBudget)
open MeasuredRationalRows (Row endpoint sub eval evalBudget)

private def row : Row 2 := ⟨#v[(encode 2).1,(encode (-3)).1],(encode 5).1⟩

def main : IO Unit := do
  let projected := endpoint row
  let cancelled := sub row row
  let point := #v[(encode (1/4)).1,(encode (-2)).1]
  let evaluated := eval row point
  unless decode (projected.1.coeff.get 0) == 3/2 && decode projected.1.constant == -5/2 &&
      decode cancelled.1.constant == 0 && decode (cancelled.1.coeff.get 0) == 0 &&
      decode (cancelled.1.coeff.get 1) == 0 && decode evaluated.1 == 23/2 &&
      decide (projected.2 ≤ 2*stepBudget 3 ∧ cancelled.2 ≤ 3*stepBudget 3 ∧ evaluated.2 ≤ evalBudget 2 3) do
    throw (IO.userError "the binary affine row operations differ from exact values or their recorded bounds")
  IO.println s!"PASS exact signed projection, subtraction and evaluation, charged {projected.2}/{cancelled.2}/{evaluated.2} binary steps"
