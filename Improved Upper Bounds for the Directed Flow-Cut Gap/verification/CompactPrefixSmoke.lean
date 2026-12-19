import DirectedFlowCutGap.CompactPrefixLoop

open DirectedFlowCutGap BinaryArithmetic CompactPrefixLoop

private def nextBit : StateM Nat Bool := do
  let i ← get
  set (i+1)
  return i % 3 == 1

private def threshold (n : Nat) : Probe := fun t =>
  (if n ≤ t.length then some (true::t) else none,7 + t.length)

def main : IO Unit := do
  let mut checked := 0
  for cap in ([0,1,2,3,4,7,8,15,16,31,32] : List Nat) do
    for high in [0,5] do
      for stop in [0,1,cap/2,cap,cap+1] do
        let width := cap.bits ++ List.replicate high false
        let (r,after) := (loop nextBit (threshold stop) width [] 12).run 0
        let used := min cap stop
        let expected := (List.range used).map (fun i => i % 3 == 1)
        let out := if stop ≤ cap then some (true::expected) else none
        let mut work := 12
        let mut left := width
        for i in List.range used do
          work := work + (7+i) + (isZero left).2 + (predecessor left).2 + (4*i+3) + 16
          left := (predecessor left).1
        work := work + (7+used) + (if stop ≤ cap then 4 else (isZero left).2+8)
        unless after == used && r.tape == expected && r.frame == out && r.work == work do
          throw (IO.userError s!"prefix mismatch {cap} {high} {stop}")
        checked := checked+1
  IO.println s!"PASS {checked} mock stopping, exhaustion, order and work checks"
  let source := List.replicate 64 false
  let k := [true,true]
  let (r,count) := (run nextBit (threshold 3) source k).run 0
  unless count == 3 && r.tape == [false,true,false] && r.frame == some [true,false,true,false]
      && value (CompactTapeRequest.request source k).1 > 10^128 do
    throw (IO.userError "large-cap wrapper mismatch")
  IO.println "PASS three bit requests with a binary cap above 10^128 and a mock probe"
