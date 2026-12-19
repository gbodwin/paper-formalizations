import DirectedFlowCutGap.PrefixStateChecked

open DirectedFlowCutGap BinaryArithmetic CompactPrefixLoop PrefixStateStore

private def nextBit : StateM Nat Bool := do
  let i ← get
  set (i+1)
  return i % 3 == 1

private def threshold (n : Nat) : Probe := fun t =>
  (if n ≤ t.length then some (true::t) else none,7 + t.length)

def main : IO Unit := do
  let mut checks := 0
  for cap in ([0,1,2,3,4,7,8,15,16,31,32] : List Nat) do
    for high in [0,5] do
      for stop in [0,1,cap/2,cap,cap+1] do
        let width := cap.bits ++ List.replicate high false
        let (r,after) := (PrefixStateLoop.drive nextBit (threshold stop) (save width []) 12 0).run 0
        let (q,count) := (loop nextBit (threshold stop) width [] 12).run 0
        let used := min cap stop
        let mut expected := 0
        let mut left := width
        for i in List.range (used+1) do
          let word := q.tape.take i
          let a := save left word
          let b := restore a.1
          unless b.1 == (left,word) && a.1.slots.length == 2 && value a.1.next == 2 do
            throw (IO.userError "stored state mismatch")
          expected := expected+a.2+b.2+8
          left := (predecessor left).1
        unless after == used && count == used && r.report.tape == q.tape &&
            r.report.frame == q.frame && r.report.work == q.work && r.storage == expected &&
            r.storage ≤ (cap+1)*(bound width.length cap+8) do
          throw (IO.userError s!"stored loop mismatch {cap} {high} {stop}")
        checks := checks+1
  IO.println s!"PASS {checks} stored-state retries and exact transfer bills with a mock solver"
  let src := List.replicate 64 false
  let k := [true,true]
  let (r,count) := (PrefixStateLoop.run nextBit (threshold 3) src k).run 0
  unless count == 3 && r.report.tape == [false,true,false] &&
      r.report.frame == some [true,false,true,false] && r.storage > 0 do
    throw (IO.userError "stored wrapper mismatch")
  IO.println s!"PASS three draws on a mock probe with {r.storage} transfer units"
