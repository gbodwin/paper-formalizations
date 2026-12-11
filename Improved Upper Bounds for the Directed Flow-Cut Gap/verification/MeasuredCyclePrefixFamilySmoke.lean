import DirectedFlowCutGap.MeasuredCyclePrefixFamily
import DirectedFlowCutGap.MachineShiftedPrefixBucket

open DirectedFlowCutGap
open BinaryArithmetic (Bits value)

def main : IO Unit := do
  let words : Vector Bits 4 := #v[[true,false],[false,true,false],[false,false,true],[true,true,false]]
  let period : Bits := [true,false,true,false]
  let reached := MeasuredCyclePrefixFamily.family words period (by decide)
  let expected := WeightedCycleThresholdCut.shortFamily (fun i => value (words.get i)) (value period)
  unless reached.1 == expected && reached.1.length == 6 && reached.2 > 0 do
    throw (IO.userError "the measured phase schedule changed the ordered cut list")
  IO.println s!"PASS the measured prefix and phase schedule preserves all six ordered cuts, recorded {reached.2}"

  let phase : Bits := [false,false,true,false]
  let divided := (MachinePrefixDivision.scan [] period words.toList).1
  let buckets := divided.map (fun part => MachineShiftedPrefixBucket.bucket period phase part.quotient part.remainder)
  let measured := (buckets.map Prod.snd).sum
  unless (buckets.map fun part => value part.1) == [0,1,1,2,2] && measured > 0 do
    throw (IO.userError "the addressed shifted buckets changed the wraparound prefix transitions")
  IO.println s!"PASS addressed phase-four buckets are 0, 1, 1, 2, 2 across the aligned seam, recorded {measured}"
