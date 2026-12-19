import DirectedFlowCutGap.SequentialCutFrame
import DirectedFlowCutGap.SequentialMaskBridge
open DirectedFlowCutGap BinaryArithmetic
open SequentialMaskRead (exactRead grid bound gridBound)
open SequentialMaskBridge (extent)

private def check (data : List Bits) (dim : Bits) (valid : Bool) : IO Unit := do
  let result := grid data dim
  let expected := if valid then some data else none
  let size := extent data dim
  unless result.1 == expected && result.2 ≤ gridBound size size do
    throw (IO.userError s!"matrix mismatch, height {data.length}, count width {dim.length}")

def main : IO Unit := do
  for i in List.range 16 do
    let row := (List.range 4).map i.testBit
    let bits := exactRead row (Nat.bits 4)
    unless bits.1 == some row && bits.2 ≤ bound 4 3 do
      throw (IO.userError s!"word mismatch at {i}")
    let data := [row.take 2,row.drop 2]
    check data [false,true] true
    check data [false,true,false,false] true
    check data [true] false
    check data [true,true] false
    check [row.take 1,row.drop 2] [false,true] false
    check [row.take 2,row.drop 1] [false,true] false
  check [] [] true
  check [] [false,false] true
  check [[]] [true] false
  check [[false]] [true] true
  let huge := List.replicate 512 false ++ [true]
  check [[true]] huge false
  let rejected := SequentialResultScan.scan [true] huge
  unless rejected.1.isNone && rejected.2 ≤ SequentialResultScan.step 1 huge.length do
    throw (IO.userError "oversized count did not stop on the first lookup")
  IO.println s!"PASS 16 words, 101 grids, and prefix scan refusal on its first lookup at 2^512 with {rejected.2} recorded units"
  for tail in [[],[true,false,true]] do
    for count in [huge,[false],[false,true]] do
      let w := SequentialCutFrame.vertex [true] count tail
      let m := SequentialCutFrame.edge [[true]] count tail
      unless w.1.isNone && m.1.isNone do throw (IO.userError "bad dimension accepted")
    let m := SequentialCutFrame.edge [[true,false],[true]] [false,true,false] tail
    unless m.1.isNone do throw (IO.userError "ragged matrix accepted")
  IO.println "PASS 14 invalid cut frames, including oversized dimensions and ragged storage"
