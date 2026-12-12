import DirectedFlowCutGap.PackedUpperCertificateWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (zero one)
open RationalEdgeThresholds (Weights)
open LeastFactorCertificateWire (Packet parse encode generateSource)
open LeastCertificatePolynomialBound (recordedFee)
open PackedUpperCertificateWire (runMasks runPhysical observed)

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let graph := MeasuredRescaleWire.encode A w
  let suffix := [true,false,true]
  let some wire := generateSource graph | throw (IO.userError "no generated certificate")
  let some (p,_) := parse (n := 2) wire | throw (IO.userError "no parsed packet")
  let invalid : Packet 2 := { p with
    upper := p.upper.map (fun entry => (#v[false,false,true,false],entry.2)) }
  let cap := MeasuredUpperCertificateGuard.physicalUpperBudget 2 p.upper.length
  for (bytes,answer) in [(wire,true),(encode invalid,false)] do
    let input := bytes++suffix
    let actual := runPhysical graph input
    let previous := runMasks graph input
    unless observed actual == some (1,answer,suffix) && observed actual == observed previous &&
        recordedFee actual > recordedFee previous &&
        recordedFee actual ≤ recordedFee previous+cap do
      throw (IO.userError "physical upper check changed the decision, suffix or fee bound")
  unless (observed (runPhysical graph [])).isNone &&
      recordedFee (runPhysical graph []) == recordedFee (runMasks graph []) do
    throw (IO.userError "malformed input reached physical upper checking")
  IO.println "PASS literal physical upper checker preserves acceptance, asymmetric refusal and unread suffix"
