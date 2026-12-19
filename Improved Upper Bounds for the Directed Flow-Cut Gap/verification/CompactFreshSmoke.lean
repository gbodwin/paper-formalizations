import DirectedFlowCutGap.CompactFreshBits

open DirectedFlowCutGap BinaryArithmetic BinaryRandomWord

private def nextBit : StateM Nat Bool := do
  let i ← get
  set (i+1)
  return i % 3 == 1

def main : IO Unit := do
  let mut casesChecked := 0
  for len in ([0,1,2,3,4,7,8,15,16,31,32,63,64,127,128,255,256,511,512] : List Nat) do
    for high in [0,1,5] do
      let width := len.bits ++ List.replicate high false
      let (r,after) := (word nextBit width).run 0
      let expected := (List.range len).map (fun i => i % 3 == 1)
      unless after == len && r.bits == expected && r.steps > 0 && r.steps ≤ instructionBound width do
        throw (IO.userError "counter, order or work mismatch")
      casesChecked := casesChecked+1
  IO.println s!"PASS {casesChecked} binary word loops, including high zeroes and power-of-two boundaries"
  -- A zero-size request exercises the full wrapper without materializing a large tape.
  let trial := CompactFreshBits.run nextBit (fun _ _ t => (some (true::t),9)) [] []
  let (report,after) := trial.run 0
  unless report.tape.isEmpty && after == 0 && report.frame == some [true] && report.work > 9 do
    throw (IO.userError "zero-request wrapper mismatch")
  IO.println "PASS zero-size request with a mock solver"
