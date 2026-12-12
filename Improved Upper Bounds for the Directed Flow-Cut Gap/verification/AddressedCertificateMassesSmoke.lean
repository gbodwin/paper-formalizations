import DirectedFlowCutGap.FlatCertificateGraphWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open LeastFactorCertificateWire (Packet parse encode generateSource)
open LeastCertificatePolynomialBound (recordedFee)
open PackedUpperCertificateWire (observed)

private theorem value_pad (bits : BinaryArithmetic.Bits) :
    BinaryArithmetic.value (bits ++ [false]) = BinaryArithmetic.value bits := by
  induction bits with
  | nil => rfl
  | cons b rest ih => simp only [List.cons_append,BinaryArithmetic.value,ih]

private def padded (a : Fraction) : Fraction :=
  ⟨a.num ++ [false],a.den ++ [false],by
    simpa only [value_pad] using a.den_pos⟩

private def half : Fraction := ⟨[true],[false,true],by decide⟩
private def quarter : Fraction := ⟨[true],[false,false,true],by decide⟩

def main : IO Unit := do
  let triangle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]
  let w : Weights 3 :=
    #v[#v[zero,padded half,zero],#v[padded quarter,zero,half],#v[padded half,zero,zero]]
  let graph := MeasuredRescaleWire.encode triangle w
  let suffix := [true,false,true]
  let some original := generateSource graph | throw (IO.userError "missing graph certificate")
  let some (raw,_) := parse (n := 3) original | throw (IO.userError "missing factor-two packet")
  let p : Packet 3 := { raw with
    prices := raw.prices.map padded
    upper := raw.upper.map fun (mask,mass) => (mask,padded mass) }
  let broken : Packet 3 := { p with tree := .expensive }
  let zeroMass : Packet 3 := { p with upper := p.upper.map fun (mask,_) => (mask,padded zero) }
  for (checked,expected) in [(p,true),(broken,false),(zeroMass,false)] do
    let input := encode checked ++ suffix
    let actual := FlatCertificateGraphWire.runPhysicalMasses graph input
    let old := FlatCertificateGraphWire.run graph input
    unless observed actual == some (2,expected,suffix) && observed actual == observed old && recordedFee actual > recordedFee old do
      throw (IO.userError "addressed mass reads changed accepted output or bypassed fees")
  let entries : Vector Fraction 3 := #v[padded half,padded quarter,padded zero]
  let cached := AddressedFractionFieldCache.prepare entries graph
  for i in List.finRange 3 do
    let expected := entries.get i
    let got := AddressedFractionFieldCache.observe cached i
    unless got.1.num == expected.num && got.1.den == expected.den && got.2 > 0 do
      throw (IO.userError "mass vector cache changed order or raw fraction fields")
  let blank : Adjacency 3 := #v[#v[false,false,false],#v[false,false,false],#v[false,false,false]]
  let graph0 := MeasuredRescaleWire.encode blank w
  let some wire0 := generateSource graph0 | throw (IO.userError "missing zero-factor certificate")
  unless observed (FlatCertificateGraphWire.runPhysicalMasses graph0 (wire0++suffix)) == some (0,true,suffix) do
    throw (IO.userError "addressed masses changed zero-factor verifier")
  for (g,c) in [([],original),(graph,[])] do
    let actual := FlatCertificateGraphWire.runPhysicalMasses g c
    let previous := FlatCertificateGraphWire.run g c
    unless (observed actual).isNone && recordedFee actual == recordedFee previous do
      throw (IO.userError "malformed input unexpectedly reached addressed mass reads")
  IO.println "PASS addressed certificate masses preserve padded fields, normalization decisions, bypass, and suffix"
