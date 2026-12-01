import DirectedFlowCutGap.IndexedReadCharge

open DirectedFlowCutGap

def main : IO Unit := do
  let mut checked := 0
  for extent in List.range 22 do
    let records := (List.range extent).toArray
    for index in List.range 31 do
      for address in [index.bits,index.bits++[false], index.bits++[false,false,false]] do
        let direct := IndexedReadCharge.read records address
        let original := BitIndexedRecords.read records.toList address
        unless direct == original do
          throw (IO.userError s!"lookup result or charge changed at extent {extent} and address {address}")
        checked := checked+1
  IO.println s!"PASS exact charge agrees on {checked} canonical and padded record reads including misses"
