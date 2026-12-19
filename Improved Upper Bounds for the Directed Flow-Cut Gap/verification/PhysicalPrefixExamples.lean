import DirectedFlowCutGap.PhysicalPrefixLoop
import DirectedFlowCutGap.PrefixStateChecked

/-! Compare the two retry stores using identical mock probes. Record the
last pair of addressed words and recompute all transfer bills separately. -/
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
      let (u,j) := (PhysicalPrefixLoop.drive nextBit probe
        (PhysicalPrefixRead.transfer cap.bits []) 12 0).run 0
      let p := u.report
      unless c == min cap stop && j == c && p.tape == r.report.tape &&
          p.frame == r.report.frame && p.work == r.report.work &&
          p.frame.isSome == (stop ≤ cap) && p.tape.length == c do
        throw (IO.userError "example mismatch")
      let mut sum := 0
      let mut last : Bits × Bits := ([],[])
      for step in List.range (c+1) do
        let stored := PhysicalPrefixRead.transfer (cap-step).bits (p.tape.take step)
        unless stored.1 == ((cap-step).bits,p.tape.take step) do
          throw (IO.userError "readback mismatch")
        last := stored.1
        sum := sum+stored.2+8
      unless sum == u.storage do throw (IO.userError "billing mismatch")
      let result := (p.frame.map display).getD "-"
      IO.println s!"{cap},{stop},{c},{display p.tape},{result},{p.work},{r.storage},{u.storage},{display last.1},{display last.2}"
    (← IO.getStdout).flush
