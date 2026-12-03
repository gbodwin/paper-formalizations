import DirectedFlowCutGap.ReservedTypedCollector

open DirectedFlowCutGap DispatchCore

private def bank (extent live : Nat) : Array Cell :=
  ((List.range live).map fun i => if i = 0 then .nil else .pair (i-1) 0).toArray ++
    Array.replicate (extent-live) (.flag true)

private def summarize (state : State 1) : Nat × Nat × Nat :=
  (state.heap.size,state.registers.a,state.registers.d)

def main : IO Unit := do
  let small : State 1 := ⟨bank 256 96,⟨95,3,12,77⟩,[],0,[]⟩
  let old := CheckedCopiedPrepare.prepareCopied 256 small
  let oldSummary := summarize old.1
  let oldFee := old.2
  IO.println s!"PASS BASE comparison {oldSummary}, copied fee {oldFee}"
  let faster := ReservedTypedCollector.prepare 256 small
  IO.println s!"PASS RESERVED comparison {summarize faster.1}, reserved fee {faster.2}"
  unless oldSummary == summarize faster.1 && faster.1.heap.size == 96 && oldFee ≤ faster.2 do
    throw (IO.userError "the collector changed the observed layout or lost its budget")
  IO.println "PASS compacted 256 to 96 records with a covering reservation"
  let large : State 1 := ⟨bank 1048576 16384,⟨16383,3,12,77⟩,[],0,[true,false]⟩
  let boundary := ReservedTypedCollector.prepare 1048576 large
  IO.println s!"PASS BOUNDARY comparison {summarize boundary.1}, reserved fee {boundary.2}"
  unless boundary.1.heap.size == 16384 && boundary.1.source == [true,false] do
    throw (IO.userError "the collection boundary did not preserve the source and live extent")
  IO.println "PASS canonical collection from 1048576 to 16384 live cells"
