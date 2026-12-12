import DirectedFlowCutGap.PackedUpperCertificateWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (zero one)
open RationalEdgeThresholds (Weights)
open LeastFactorCertificateWire (Packet parse encode generateSource)
open LeastCertificatePolynomialBound (recordedFee)
open PackedUpperCertificateWire (runMasks runAddresses observed)

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let graph := MeasuredRescaleWire.encode A w
  let tail := [false,true,false]
  let some wire := generateSource graph | throw (IO.userError "no generated certificate")
  let some (p,_) := parse (n := 2) wire | throw (IO.userError "no parsed packet")
  let invalid : Packet 2 := { p with
    upper := p.upper.map (fun entry => (Vector.replicate 4 false,entry.2)) }
  let ceiling := MeasuredUpperCertificateGuard.addressedMaskBudget 2 p.upper.length
  for (source,answer) in [(wire,true),(encode invalid,false)] do
    let literal := source ++ tail
    let checked := runAddresses graph literal
    let previous := runMasks graph literal
    unless observed checked == some (1,answer,tail) && observed checked == observed previous &&
        recordedFee checked > recordedFee previous &&
        recordedFee checked ≤ recordedFee previous+ceiling do
      throw (IO.userError "checked upper addresses changed the result or exceeded their ledger")
  unless (observed (runAddresses graph [])).isNone &&
      recordedFee (runAddresses graph []) == recordedFee (runMasks graph []) do
    throw (IO.userError "malformed source reached checked mask addressing")
  IO.println "PASS checked upper mask addresses preserve the decision and suffix and charge only parsed packets"
