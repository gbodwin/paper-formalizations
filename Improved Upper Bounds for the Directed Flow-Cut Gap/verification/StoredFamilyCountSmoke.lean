import DirectedFlowCutGap.StoredCountLaw
open DirectedFlowCutGap BinaryArithmetic ImmutableReferenceSimulation
open StoredCountCost (ones records instructions)
open BinaryLengthProgram (scanSteps scanCells)
open StoredCountExecution (input gas)

private def check (rows : List Bits) (tape : Bits) : IO Unit := do
  let n := rows.length
  let initial := (input rows tape).1
  let steps := instructions n
  let run := fun cap => PhysicalCoverExecution.executeCached StoredCountProgram.program cap initial 0
  let some (out,fee) := run (steps+1) | throw (IO.userError s!"missing halt at length {n}")
  unless (PhysicalCoverAccess.readWord out.heap out.registers.b).1 == some n.bits &&
      (PhysicalCoverAccess.readWord out.heap out.registers.d).1 == some n.size.bits &&
      out.source == tape && out.pc == 45 && out.stack.isEmpty &&
      out.heap.take initial.heap.length == initial.heap &&
      out.heap.length == initial.heap.length + records n && value out.next == out.heap.length &&
      steps ≤ 21*n+19*n.size+9 && steps ≤ gas initial.heap.length &&
      records n ≤ 4*n+5*n.size+n.size.size+2 && (run steps).isNone && 0 < fee do
    throw (IO.userError s!"wrong pair, tape, fuel or space bound at length {n}")

def main : IO Unit := do
  let tape := [true,false,true,true]
  for n in [:33] do
    check ((List.range n).map (fun i => (i%4).bits ++ [false])) tape
  IO.println "PASS the 48-slot binary reference program counts all lengths zero through 32 and their exact digit widths"
  let mixed : List Bits := [[],[],[true],[false,true,false],[],[true],[true,false,false]]
  check mixed []
  check (List.replicate 7 (List.replicate 16 true)) tape
  IO.println "PASS empty, duplicate and padded payloads and long uniform rows preserve the heap prefix and tape"
  for n in [:257] do
    unless scanSteps n [] + 8*ones n.bits + 2*n.size == 21*n+1 &&
        scanCells n [] + 2*ones n.bits == 4*n+n.size do
      throw (IO.userError s!"wrong exact carry balance at {n}")
  IO.println "PASS both exact carry identities through 256 including every power of two"
  unless (StoredCountWire.draw [] tape).1.isNone do throw (IO.userError "malformed graph")
  let counted := StoredCountExecution.measure [] tape
  unless counted.1 == some ⟨[],[],tape⟩ && 0 < counted.2 do
    throw (IO.userError "addressed zero-count execution")
  IO.println "PASS addressed import, two length calls and both word reads return zero counts with the source untouched"
