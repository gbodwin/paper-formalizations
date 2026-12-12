import DirectedFlowCutGap.PackedUpperCertificateWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (zero one)
open RationalEdgeThresholds (Weights)
open LeastFactorCertificateWire (Packet parse encode generateSource)
open LeastCertificatePolynomialBound (recordedFee)
open PackedUpperCertificateWire (run runMasks observed)

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let graph := MeasuredRescaleWire.encode A w
  let tail := [false,true,false]
  let some wire := generateSource graph | throw (IO.userError "no generated certificate")
  let some (p,_) := parse (n := 2) wire | throw (IO.userError "no parsed packet")
  let bad : Packet 2 := { p with tree := .impossible }
  let ceiling := fun packet : Packet 2 =>
    MeasuredFactorRefutation.refutationMaskBudget 2 (MeasuredFactorRefutation.nodeCount packet.tree)
  for (source,packet,answer) in [(wire,p,true), (encode bad,bad,false)] do
    let literal := source ++ tail
    let checked := runMasks graph literal
    let previous := run graph literal
    unless observed checked == some (1,answer,tail) && observed checked == observed previous &&
        recordedFee checked > recordedFee previous &&
        recordedFee checked ≤ recordedFee previous + ceiling packet do
      throw (IO.userError "charged predecessor masks changed the result or exceeded their fee")
  let empty : Adjacency 2 := #v[#v[false,false],#v[false,false]]
  let emptyGraph := MeasuredRescaleWire.encode empty w
  let some zeroWire := generateSource emptyGraph | throw (IO.userError "no zero certificate")
  let zeroCheck := runMasks emptyGraph (zeroWire++tail)
  let zeroPrior := run emptyGraph (zeroWire++tail)
  unless observed zeroCheck == some (0,true,tail) && recordedFee zeroCheck == recordedFee zeroPrior do
    throw (IO.userError "zero factor unexpectedly reached the predecessor check")
  IO.println "PASS charged predecessor masks preserve acceptance and refusal and skip lower work at zero factor"
