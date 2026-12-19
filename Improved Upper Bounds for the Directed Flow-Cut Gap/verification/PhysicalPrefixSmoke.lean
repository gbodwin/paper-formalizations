import DirectedFlowCutGap.PhysicalPrefixLoop

open DirectedFlowCutGap BinaryArithmetic CompactPrefixLoop PhysicalPrefixRead

private def nextBit : StateM Nat Bool := do
  let i ← get
  set (i+1)
  return i % 3 == 1

private def threshold (n : Nat) : Probe := fun t =>
  (if n ≤ t.length then some (true::t) else none,7 + t.length)

def main : IO Unit := do
  for (a,b) in [([],[]),([],[true]),([false],[]),([true,false,false],[true,false]),
      ([false,true],[true,false,false]),([true,true,true],[true,true,true])] do
    let actual := transfer a b
    unless actual.1 == (a,b) && actual.2 > 16 && actual.2 ≤ bound (a.length+b.length) do
      throw (IO.userError "transfer mismatch")
    IO.println s!"PASS {a} {b}, fee {actual.2}"
    (← IO.getStdout).flush
  for (cap,stop) in [(0,1),(2,0),(2,1),(2,2),(2,3),(3,3)] do
    let width := cap.bits ++ [false]
    let (r,after) := (PhysicalPrefixLoop.drive nextBit (threshold stop) (transfer width []) 12 0).run 0
    let (q,count) := (loop nextBit (threshold stop) width [] 12).run 0
    let used := min cap stop
    unless after == used && count == used && r.report.tape == q.tape &&
        r.report.frame == q.frame && r.report.work == q.work && r.storage > 0 &&
        r.storage ≤ (cap+1)*(bound (width.length+cap)+8) do
      throw (IO.userError s!"physical loop mismatch {cap} {stop}")
    IO.println s!"PASS cap {cap}, target {stop}, draws {after}, work {r.report.work}, storage {r.storage}"
    (← IO.getStdout).flush
