import DirectedFlowCutGap.MeasuredWeightedCycleFamily

open DirectedFlowCutGap
open BinaryArithmetic (Bits value)
open UniformCycleEdgeFactor (arc)

def main : IO Unit := do
  let words : Vector Bits 4 := #v[[true,false],[false,true,false],[false,false,true],[true,true,false]]
  let period : Bits := [true,false,true,false]
  let reached := MeasuredWeightedCycleFamily.family words period (by decide)
  let expected := WeightedCycleThresholdCut.shortFamily (fun i => value (words.get i)) (value period)
  let seam := [arc (3 : Fin 4),arc (0 : Fin 4),arc (1 : Fin 4)]
  unless reached.1 == expected && reached.1.length == 6 && reached.2 > 0 &&
      reached.1.all (fun X => seam.any (fun e => decide (e ∈ X))) do
    throw (IO.userError "addressed emission changed the ordered cuts or the wraparound demand")
  IO.println s!"PASS addressed preparation and emission preserve six ordered cuts and the wraparound demand, recorded {reached.2}"

  let zeroWords : Vector Bits 3 := #v[[],[false],[false,false]]
  let empty := MeasuredWeightedCycleFamily.family zeroWords period (by decide)
  unless empty.1 == [∅,∅] && empty.2 > 0 do
    throw (IO.userError "the measured all-zero cycle emitted a nonempty cut or an incorrect horizon")
  IO.println s!"PASS the padded all-zero cycle emits two empty cuts, recorded {empty.2}"
