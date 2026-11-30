import DirectedFlowCutGap.AddressedRationalFields

open DirectedFlowCutGap BinaryArithmetic
open RawNonnegativeRational (Code)

def main : IO Unit := do
  let entries : Vector Code 3 := #v[⟨2,4,by decide⟩,⟨0,16,by decide⟩,⟨65537,4096,by decide⟩]
  let tape : Bits := [false,true,true,false]
  let some out := AddressedRationalFields.gather entries [2,0,2,1] tape |
    throw (IO.userError "the addressed rational fields did not decode")
  let words := out.codes.map fun q => (q.num,q.den)
  unless words==[(65537,4096),(2,4),(65537,4096),(0,16)] && out.state.source==tape && out.operations>0 do
    throw (IO.userError "addressed fields changed a numerator, denominator or the source")
  IO.println "PASS addressed rational reads keep unreduced fields, ordered repeats, a zero numerator and the original source"
  let out := AddressedRationalFields.readVector entries (#v[1,0] : Vector (Fin 3) 2)
  unless out.1.toList.map (fun q => (q.num,q.den))==[(0,16),(2,4)] && out.2>0 do
    throw (IO.userError "addressed rational vector reconstruction changed a raw record")
  IO.println "PASS addressed rational vector reconstruction preserves exact raw records"
