import DirectedFlowCutGap.MeasuredClippedBandCut

open DirectedFlowCutGap

private def dense : Vector (Vector Bool 3) 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def positions (group : Fin 2) (v : Fin 3) : Nat :=
  if group == 0 then [0,2,4][v.val]! else [4,1,0][v.val]!

def main : IO Unit := do
  let period : BinaryArithmetic.Bits := [false,false,true]
  for shift in [0,1,2,3] do
    let got := MeasuredClippedBandCut.unionCut dense positions period shift
    unless got.1 == MultiplePotentialBands.unionCut dense positions 4 shift do
      throw (IO.userError "the direct band scan changed a valid original cut")
  IO.println "PASS bounded binary band scans match the original union cuts at all four shifts"
  have limited : ∀ j v, positions j v ≤ BinaryArithmetic.value period := by decide
  let full := MeasuredClippedBandCut.family dense positions period 4 (by decide) (by decide) limited
  unless full.1 == MultiplePotentialBands.family dense positions 4 do
    throw (IO.userError "the measured output changed the ordered family")
  unless full.2 ≤ MeasuredClippedBandCut.budget 3 2 period.length do
    throw (IO.userError "the measured construction exceeded its recorded budget")
  IO.println s!"PASS complete ordered family with recorded schedule and scan fee {full.2}"
