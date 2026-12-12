import DirectedFlowCutGap.PackedUpperCertificateWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (zero one)
open RationalEdgeThresholds (Weights)
open LeastFactorCertificateWire (Packet parse encode generateSource runAssemblyRecorded)
open LeastCertificatePolynomialBound (recordedFee)
open PackedUpperCertificateWire (run observed)

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let graph := MeasuredRescaleWire.encode A w
  let tail := [true,false,true]
  let some wire := generateSource graph | throw (IO.userError "no generated certificate")
  let some (p,_) := parse (n := 2) wire | throw (IO.userError "no parsed packet")
  let invalid : Packet 2 := { p with
    upper := p.upper.map (fun entry => (Vector.replicate 4 false,entry.2)) }
  let ceiling := MeasuredUpperCertificateGuard.extraMaskBudget 2 p.upper.length
  for (source,answer) in [(wire, true), (encode invalid, false)] do
    let literal := source ++ tail
    let fast := run graph literal
    let original := runAssemblyRecorded graph literal
    unless observed fast == some (1,answer,tail) && observed fast == observed original &&
        recordedFee fast > recordedFee original && recordedFee fast ≤ recordedFee original+ceiling do
      throw (IO.userError "packed mask checking changed the outcome or its charge exceeded the envelope")
  let malformed := run graph []
  unless (observed malformed).isNone && recordedFee malformed == recordedFee (runAssemblyRecorded graph []) do
    throw (IO.userError "malformed certificate made it to the packed mask checker")
  IO.println "PASS direct upper mask reads preserve acceptance, semantic refusal and suffix and charge no mask reads on malformed framing"
