import DirectedFlowCutGap.PackedUpperCertificateWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
open RationalEdgeThresholds (Weights)
open LeastFactorCertificateWire (Packet parse encode generateSource)
open LeastCertificatePolynomialBound (recordedFee)
open PackedUpperCertificateWire (runPhysicalPrices runPhysicalTree observed)

private theorem value_pad (bits : BinaryArithmetic.Bits) :
    BinaryArithmetic.value (bits ++ [false]) = BinaryArithmetic.value bits := by
  induction bits with
  | nil => rfl
  | cons b rest ih => simp only [List.cons_append,BinaryArithmetic.value,ih]

private def padded (a : Fraction) : Fraction :=
  ⟨a.num ++ [false],a.den ++ [false],by
    simpa only [value_pad] using a.den_pos⟩

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let graph := MeasuredRescaleWire.encode A w
  let suffix := [true,false,true]
  let some wire := generateSource graph | throw (IO.userError "no generated certificate")
  let some (p,_) := parse (n := 2) wire | throw (IO.userError "no parsed packet")
  let revised : Packet 2 := { p with prices := p.prices.map padded }
  let broken : Packet 2 := { revised with tree := .expensive }
  for (candidate,answer) in [(revised,true),(broken,false)] do
    let input := encode candidate ++ suffix
    let actual := runPhysicalTree graph input
    let previous := runPhysicalPrices graph input
    unless observed actual == some (1,answer,suffix) && observed actual == observed previous &&
        recordedFee actual > recordedFee previous do
      throw (IO.userError "addressed predecessor prices changed validity or bypassed lower work")
  let examplePrices : Vector Fraction 4 := #v[zero,padded one,padded zero,one]
  let ready := AddressedRefutationPrices.prepare (n := 2) examplePrices suffix
  let some (forward,_) := AddressedRefutationPrices.lookup ready ((0,1) : Fin 2 × Fin 2)
    | throw (IO.userError "forward query failed")
  let some (backward,_) := AddressedRefutationPrices.lookup ready ((1,0) : Fin 2 × Fin 2)
    | throw (IO.userError "backward query failed")
  unless forward.num == [true,false] && forward.den == [true,false] &&
      backward.num == [false] && backward.den == [true,false] do
    throw (IO.userError "addressed read changed orientation or input padding")
  let emptyGraph := MeasuredRescaleWire.encode (#v[#v[false,false],#v[false,false]] : Adjacency 2) w
  let some emptyCert := generateSource emptyGraph | throw (IO.userError "missing zero certificate")
  let emptyPacket := emptyCert++suffix
  unless observed (runPhysicalTree emptyGraph emptyPacket) == some (0,true,suffix) &&
      recordedFee (runPhysicalTree emptyGraph emptyPacket) == recordedFee (runPhysicalPrices emptyGraph emptyPacket) &&
      (observed (runPhysicalTree graph [])).isNone &&
      recordedFee (runPhysicalTree graph []) == recordedFee (runPhysicalPrices graph []) do
    throw (IO.userError "zero or malformed branch unexpectedly charged predecessor reads")
  let triangle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]
  let half : Fraction := ⟨[true],[false,true],by decide⟩
  let weights : Weights 3 := #v[#v[zero,half,zero],#v[zero,zero,half],#v[half,zero,zero]]
  let triangleSource := MeasuredRescaleWire.encode triangle weights
  let some triangleCert := generateSource triangleSource | throw (IO.userError "missing factor-two certificate")
  let some (trianglePacket,_) := parse (n := 3) triangleCert | throw (IO.userError "missing factor-two packet")
  let input := encode { trianglePacket with prices := trianglePacket.prices.map padded } ++ suffix
  let physical := runPhysicalTree triangleSource input
  let legacy := runPhysicalPrices triangleSource input
  unless observed physical == some (2,true,suffix) && observed physical == observed legacy &&
      recordedFee physical > recordedFee legacy do
    throw (IO.userError "nonzero predecessor price multiplier changed the result")
  let readyMask := PhysicalRefutationMasks.prepare A suffix
  let changed := PhysicalRefutationMasks.edit readyMask.1 ((0,1) : Fin 2 × Fin 2) false
  let readOld := PhysicalRefutationMasks.read readyMask.1 ((0,1) : Fin 2 × Fin 2)
  unless readOld.1 && !changed.1[0][1] && !changed.1[1][0] do
    throw (IO.userError "addressed edit changed orientation or the prior retained mask")
  IO.println "PASS addressed predecessor masks preserve prior state, factor-two decisions, bypass, and suffix"
