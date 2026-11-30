import DirectedFlowCutGap.AddressedCompactSourceInput

open DirectedFlowCutGap BinaryArithmetic

def main : IO Unit := do
  let costs : EncodedVertexInput.Table := [([true,false,false],[true,false])]
  let matrix : EncodedVertexInput.Table := [([false,true,false],[])]
  let demands : EncodedVertexInput.Table := []
  let suffix : Bits := [true,false,true]
  let source := PackingSourceInput.encode costs matrix demands ++ suffix
  let measured := AddressedCompactSourceInput.tables source
  unless measured.1 == some (costs,matrix,demands,suffix) && measured.2 > 0 do
    throw (IO.userError "the compact source reader changed the padded table words, suffix or charge")
  IO.println "PASS compact source framing and heap lookup return the original padded tables and literal suffix"
  let none := (AddressedCompactSourceInput.tables [true]).1 |
    throw (IO.userError "the compact source reader accepted truncated literal bits")
  unless (AddressedCompactSourceInput.tables [true]).2 > 0 do
    throw (IO.userError "the truncated source check has no charge")
  IO.println "PASS compact framing rejects truncated literal source with its charge"
