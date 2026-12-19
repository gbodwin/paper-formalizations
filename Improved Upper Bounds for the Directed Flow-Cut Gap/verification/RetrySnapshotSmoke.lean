import DirectedFlowCutGap.RetrySnapshotBudget

open DirectedFlowCutGap BinaryArithmetic MachineSnapshots
open ImmutableReferenceSimulation (Program BitState)
open PhysicalPrefixWrite (script blank write)
open PreparedPayloadTrieArrayBatch (pack)
open AddressedCompactReadback (query)

private def inspect {C : ℕ} (p : Program C) (cap : ℕ) (s : BitState C) : IO (ℕ × ℕ) := do
  let states := capture p cap s
  let some out := AddressedExecutionReadback.execute p cap s |
    throw (IO.userError "instruction cap")
  let sizeSum := (states.map size).sum
  unless states.getLast? == some out.state && states.length ≤ cap+1 &&
      states.head? == some s && sizeSum ≥ size out.state do
    throw (IO.userError "boundary mismatch")
  return (states.length,sizeSum)

private def readCheck (s : BitState 244) (key : Bits) :=
  inspect PayloadTrieEmitProgram.program (7*key.length+4*s.heap.length+6)
    (AddressedPayloadObservation.prepare s .r1 key).1

def main : IO Unit := do
  for fuel in [[],[false,false],[true,false],[false,true,false],[true,true]] do
    let tape := [false,true,false].take (value fuel)
    let some totals := RetrySnapshotTape.replay fuel [] tape |
      throw (IO.userError "reconstruction failed")
    unless totals.length == tape.length+1 do throw (IO.userError "wrong probe count")
    for i in List.range totals.length do
      let f := if i == 0 then fuel else (value fuel-i).bits
      let seen := tape.take i
      let init := (pack blank (script f seen) []).1
      let w ← inspect PayloadTrieReserveCommandProgram.program 3434 init
      let some s := write f seen | throw (IO.userError "bad write")
      let a ← readCheck s.state []
      let some r := query s.state [] | throw (IO.userError "bad first read")
      let b ← readCheck r.state [true]
      let some q := query r.state [true] | throw (IO.userError "bad second read")
      let amount := w.2+a.2+b.2
      unless r.payload == some f && q.payload == some seen && totals[i]? == some amount &&
          amount ≤ RetrySnapshots.bound (f.length+seen.length) do
        throw (IO.userError "snapshot mismatch")
      IO.println s!"{fuel.length},{value fuel},{i},{w.1},{a.1},{b.1},{w.2},{a.2},{b.2},{amount}"
    (← IO.getStdout).flush
