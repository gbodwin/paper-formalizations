import DirectedFlowCutGap.MeasuredFamilySampler

open DirectedFlowCutGap BinaryArithmetic

def main : IO Unit := do
  let family : List ℕ := [11,22,33,44]
  let rest : Bits := [true,false,true,false]
  let shortTape : Bits := [true,true,true,false]
  let short := MeasuredFamilySampler.draw family 2 shortTape
  let expected := (BinaryNaturalView.encode 4).2 + (BinaryNaturalView.encode 2).2 +
    548 + 8 + BinaryFamilySampler.listCharge 4
  unless short.1.isNone && short.1 == EncodedSolverBits.run (BinaryFamilySampler.choose family 2) shortTape &&
      short.2 == expected do
    throw (IO.userError "the family sampler changed an incomplete draw or discarded its fee")
  IO.println s!"PASS truncated family draw preserves the earlier optional result and all reached work {short.2}"
  let longTape := [true,true,true,false,false,false] ++ rest
  let complete := MeasuredFamilySampler.draw family 2 longTape
  let some ((some first,originalFee),(suffix,used)) := complete.1 |
    throw (IO.userError "the second index did not select a family element")
  unless first == 11 && suffix == rest && used == 6 && complete.2 == originalFee &&
      complete.1 == EncodedSolverBits.run (BinaryFamilySampler.choose family 2) longTape do
    throw (IO.userError "the reached result, exact suffix or original draw fee changed")
  IO.println s!"PASS complete family draw selects the same element and retains its suffix and fee {complete.2}"
  let empty := MeasuredFamilySampler.draw ([] : List ℕ) 2 rest
  unless empty == (some ((none,16),(rest,0)),16) do
    throw (IO.userError "the empty family consumed tape or changed its layout charge")
  IO.println "PASS the empty family returns its original fee without reading any tape"
