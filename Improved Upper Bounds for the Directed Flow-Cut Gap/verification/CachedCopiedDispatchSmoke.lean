import DirectedFlowCutGap.CachedCopiedDispatch

open DirectedFlowCutGap DispatchCore

private def toy (pc : Fin 12) : Instruction 12 :=
  match pc.val with
  | 0 => .call 1 8 .r0
  | 1 => .request .r1 2
  | 2 => .make .r2 (.pair .r1 .r1) 3
  | 3 => .branch .r2 10 10 10 4
  | 4 => .field .r2 .r2 false 5
  | 5 => .move .r3 .r2 6
  | 6 => .ret .r3
  | 8 => .emit .r0 9
  | _ => .halt

def main : IO Unit := do
  let table := Vector.ofFn toy
  let tape := [true,false,true,false]
  let reference := CopiedMemoryDispatch.run table 1 9 0 tape
  let cached := CachedCopiedDispatch.run table 1 9 0 tape
  let [.emit true,.request true] := cached.1.eventsReversed |
    throw (IO.userError "reused program records changed the event trace")
  unless cached.1.reason == reference.1.reason && cached.1.ticks == reference.1.ticks &&
      cached.1.state.pc == reference.1.state.pc && cached.1.state.heap == reference.1.state.heap &&
      cached.1.state.stack == reference.1.state.stack && cached.1.state.registers == reference.1.state.registers &&
      cached.1.state.source == reference.1.state.source && cached.2 == reference.2 do
    throw (IO.userError "reused program records changed the run or its charge")
  IO.println s!"PASS cached and repeated installation lookups agree on the nine-opcode run and charge {cached.2}"

  let wide : Vector (Instruction 13384) 13384 := Vector.replicate _ (.move .r0 .r0 13383)
  let spent := CachedCopiedDispatch.run wide 1 0 13383 tape
  let once := CachedCopiedDispatch.run wide 1 1 13383 tape
  let fuel := 100000
  let long := CachedCopiedDispatch.run wide 1 fuel 13383 tape
  unless long.1.reason == .fuel && long.1.ticks == fuel && long.1.state.heap.isEmpty &&
      long.1.state.stack.isEmpty && long.1.state.source == tape && long.1.eventsReversed.isEmpty &&
      spent.2 < once.2 && long.2 == spent.2+fuel*(once.2-spent.2) do
    throw (IO.userError "reusing a large installed table changed the long run")
  IO.println s!"PASS reused a 13384-slot installed table with the last address for {fuel} steps, charge {long.2}"

  let allocating : Vector (Instruction 1) 1 := #v[.make .r0 .nil 0]
  let referenceHeap := CopiedMemoryDispatch.run allocating 3 40 0 tape
  let cachedHeap := CachedCopiedDispatch.run allocating 3 40 0 tape
  unless cachedHeap.1.reason == .fuel && cachedHeap.1.ticks == 40 &&
      cachedHeap.1.state.heap == referenceHeap.1.state.heap &&
      cachedHeap.1.state.heap.size < 40 &&
      cachedHeap.1.state.registers == referenceHeap.1.state.registers &&
      cachedHeap.1.state.source == tape && cachedHeap.2 == referenceHeap.2 do
    throw (IO.userError "cached heap accounting changed repeated collection")
  IO.println s!"PASS cached and copied heap runs agree across repeated collection, charge {cachedHeap.2}"

  let allocations := 50000
  let grown := CachedCopiedDispatch.run allocating 1048576 allocations 0 tape
  unless grown.1.reason == .fuel && grown.1.ticks == allocations &&
      grown.1.state.heap.size == allocations && grown.1.state.registers.a == allocations-1 &&
      grown.1.state.source == tape && grown.1.eventsReversed.isEmpty && 0 < grown.2 do
    throw (IO.userError "reusing heap charges changed a growing bank")
  IO.println s!"PASS cached dispatch appended {allocations} cells and retained the complete tape, charge {grown.2}"
