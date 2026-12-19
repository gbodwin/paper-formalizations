import DirectedFlowCutGap.PrefixStateChecked

/-! Tabulate a deterministic teaching fixture. The first successful
probe is a mock threshold, never a graph solver. -/
open DirectedFlowCutGap BinaryArithmetic CompactPrefixLoop PrefixStateStore

private def nextBit : StateM Nat Bool := do
  let i ← get
  set (i+1)
  return i % 3 == 1

private def display (bits : Bits) : String :=
  String.ofList (bits.map fun b => if b then '1' else '0')

def main : IO Unit := do
  for cap in List.range 9 do
    for stop in List.range 10 do
      let probe : Probe := fun t =>
        (if stop ≤ t.length then some (true::t) else none,7 + t.length)
      let (r,c) := (PrefixStateLoop.drive nextBit probe (save cap.bits []) 12 0).run 0
      let (p,j) := (loop nextBit probe cap.bits [] 12).run 0
      unless c == min cap stop && j == c && p.tape == r.report.tape &&
          p.frame == r.report.frame && p.work == r.report.work &&
          p.frame.isSome == (stop ≤ cap) && p.tape.length == c do
        throw (IO.userError "example mismatch")
      let result := (p.frame.map display).getD "-"
      IO.println s!"{cap},{stop},{c},{display p.tape},{result},{p.work},{r.storage}"
