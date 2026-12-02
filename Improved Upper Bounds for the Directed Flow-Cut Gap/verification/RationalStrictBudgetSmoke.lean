import DirectedFlowCutGap.RationalStrictBudget

open DirectedFlowCutGap.RationalFourierMotzkin DirectedFlowCutGap.RationalStrictBudget

private def interval (left : ℚ) : List (Row 1) :=
  [⟨fun _ => 1, -left⟩, ⟨fun _ => -1, 1⟩]

def main : IO Unit := do
  let positive : Fin 1 → ℚ := fun _ => 1
  let negative : Fin 1 → ℚ := fun _ => -1
  let excluded := threshold (interval 0) positive negative (-1/2)
  let included := threshold (interval (1/4)) positive positive (1/2)
  let impossible := threshold (interval (1/4)) positive positive (1/4)
  unless decide (excluded = some ⟨1/2, false⟩ ∧ included = some ⟨1/4, true⟩ ∧ impossible = none) do
    throw (IO.userError "the rational threshold or endpoint flag was incorrect")
  IO.println "PASS rational threshold at one half open, one quarter closed, and impossible strict test"
