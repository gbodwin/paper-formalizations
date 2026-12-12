import DirectedFlowCutGap.LeastFactorCertificateWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
open RationalEdgeThresholds (Weights)
open EdgeFactorRefutation (Proof)
open LeastFactorCertificateWire (Packet)

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let included := fun i : Fin (2*2) => decide
    ((finProdFinEquiv.symm i : Fin 2 × Fin 2) = (0,1))
  let mask : Vector Bool (2*2) := Vector.ofFn included
  let prices : Vector Fraction (2*2) := Vector.ofFn fun i => if included i then one else zero
  let packet : Packet 2 := ⟨1,[(mask,one)],prices,.split (0,1) .expensive .impossible⟩
  let graphSource := MeasuredRescaleWire.encode A w
  let wire := LeastFactorCertificateWire.encode packet
  let tail := [true,false,true]
  let (result,framing) := LeastFactorCertificateWire.runRecorded graphSource (wire++tail)
  let some (factor,(accepted,fee),rest) := result
    | throw (IO.userError "the complete certificate did not parse")
  let wrong := LeastFactorCertificateWire.encode { packet with factor := 2 }
  let some (claimed,(refused,_),unread) := LeastFactorCertificateWire.run graphSource (wrong++tail)
    | throw (IO.userError "the well-framed incorrect claim did not reach checking")
  unless factor == 1 && accepted && fee > 0 && framing > 0 &&
      framing ≤ (MeasuredRescaleWire.unpackPaid graphSource).2 + (35*(wire++tail).length+34) &&
      rest == tail && claimed == 2 &&
      !refused && unread == tail && (LeastFactorCertificateWire.run [] wire).isNone &&
      (LeastFactorCertificateWire.run graphSource (wire.take (wire.length-1))).isNone do
    throw (IO.userError "original graph, complete certificate and preserved suffix did not agree")
  IO.println "PASS complete binary least-factor certificate accepts one, refuses two and retains the exact suffix"
  IO.println "PASS complete certificate entry refuses a malformed graph and a truncated certificate"
  let some generated := LeastFactorCertificateWire.generateSource graphSource
    | throw (IO.userError "the original graph produced no complete certificate")
  let some (least,(pass,_),keep) := LeastFactorCertificateWire.run graphSource (generated++tail)
    | throw (IO.userError "the complete generated wire could not be read back")
  let zeros : Weights 2 := #v[#v[zero,zero],#v[zero,zero]]
  let zeroSource := MeasuredRescaleWire.encode A zeros
  let some generatedZero := LeastFactorCertificateWire.generateSource zeroSource
    | throw (IO.userError "the zero-weight graph produced no certificate")
  let some (leastZero,(passZero,_),keepZero) :=
      LeastFactorCertificateWire.run zeroSource (generatedZero++tail)
    | throw (IO.userError "the complete zero-factor wire could not be read back")
  unless least == 1 && pass && keep == tail && leastZero == 0 && passZero && keepZero == tail do
    throw (IO.userError "the generated certificate did not verify with its expected factor and suffix")
  IO.println "PASS generated complete certificates verify at positive and zero least factors"
