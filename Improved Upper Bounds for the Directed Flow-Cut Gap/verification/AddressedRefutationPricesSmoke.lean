import DirectedFlowCutGap.PackedUpperCertificateWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
open RationalEdgeThresholds (Weights)
open LeastFactorCertificateWire (Packet parse encode generateSource)
open LeastCertificatePolynomialBound (recordedFee)
open PackedUpperCertificateWire (runPhysical runPhysicalPrices observed)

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
    let actual := runPhysicalPrices graph input
    let previous := runPhysical graph input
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
  unless observed (runPhysicalPrices emptyGraph emptyPacket) == some (0,true,suffix) &&
      recordedFee (runPhysicalPrices emptyGraph emptyPacket) == recordedFee (runPhysical emptyGraph emptyPacket) &&
      (observed (runPhysicalPrices graph [])).isNone &&
      recordedFee (runPhysicalPrices graph []) == recordedFee (runPhysical graph []) do
    throw (IO.userError "zero or malformed branch unexpectedly charged predecessor reads")
  IO.println "PASS literal addressed predecessor prices preserve padding, decision, bypass, and unread suffix"
