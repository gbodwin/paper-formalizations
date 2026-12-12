import DirectedFlowCutGap.LeastFactorCertificateWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (zero one)
open RationalEdgeThresholds (Weights)
open EdgeFactorRefutation (Proof)

def main : IO Unit := do
  let tree : Proof 2 := .split (0,1) .expensive .impossible
  let literal := RefutationTreeWire.encode tree
  let tail := [true,false,true,true]
  let (result,fee) := RefutationTreeWire.parsePaid (n := 2) (literal++tail)
  let some (_,rest) := result
    | throw (IO.userError "the recorded tree reader rejected an encoded tree")
  let (short,shortFee) := RefutationTreeWire.parsePaid (n := 2) (literal.take 8)
  let (padded,padFee) := RefutationTreeWire.parsePaid (n := 2) ([true,true,false,false]++literal.drop 2)
  let (outside,outsideFee) := RefutationTreeWire.parsePaid (n := 1) literal
  let rate := RefutationTreeWire.parserRate 2
  unless rest == tail && fee > 0 && fee ≤ rate*literal.length+2 &&
      short.isNone && shortFee > 0 && shortFee ≤ rate*8+2 &&
      padded.isNone && padFee > 0 && outside.isNone && outsideFee > 0 do
    throw (IO.userError "recorded prefix reads, refusal or the consumed-bit budget failed")
  IO.println "PASS charged tree parser preserves the suffix and pays reached work on three malformed inputs"

  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let graph := MeasuredRescaleWire.encode A w
  let some certificate := LeastFactorCertificateWire.generateSource graph
    | throw (IO.userError "the original graph produced no certificate")
  let (checked,framing) := LeastFactorCertificateWire.runTreeRecorded graph (certificate++tail)
  let (old,oldFraming) := LeastFactorCertificateWire.runRecorded graph (certificate++tail)
  let some (factor,(valid,_),unread) := checked
    | throw (IO.userError "the full recorded packet failed")
  let truncated := certificate.take (certificate.length-1)
  let failed := LeastFactorCertificateWire.runTreeRecorded graph truncated
  let originalFailure := LeastFactorCertificateWire.runRecorded graph truncated
  unless factor == 1 && valid && unread == tail && checked == old &&
      framing > oldFraming && failed.1.isNone && failed.2 > originalFailure.2 do
    throw (IO.userError "the source checker did not retain its result and charge tree parsing")
  IO.println "PASS full certificate reader adds recorded tree charges on both acceptance and truncated refusal"
