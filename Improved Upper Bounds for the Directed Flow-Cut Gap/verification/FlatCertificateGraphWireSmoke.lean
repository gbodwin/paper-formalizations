import DirectedFlowCutGap.FlatCertificateGraphWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open LeastFactorCertificateWire (Packet parse encode generateSource)
open LeastCertificatePolynomialBound (recordedFee)
open PackedUpperCertificateWire (runPhysicalDistances observed)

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

private def sameRaw (a b : Option Fraction) : Bool :=
  (a.map fun q => (q.num,q.den)) == (b.map fun q => (q.num,q.den))

private def sameRows (a b : RationalClippedThresholdDistance.Rows 3) : Bool :=
  (List.finRange 3).all fun s =>
    (List.finRange 3).all fun t => sameRaw ((a.get s).get t) ((b.get s).get t)

def main : IO Unit := do
  let triangle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]
  let w : Weights 3 :=
    #v[#v[zero,padded half,zero],#v[padded quarter,zero,half],#v[padded half,zero,zero]]
  let graph := MeasuredRescaleWire.encode triangle w
  let suffix := [true,false,true]
  let some original := generateSource graph | throw (IO.userError "missing graph certificate")
  let some (raw,_) := parse (n := 3) original | throw (IO.userError "missing factor-two packet")
  let p : Packet 3 := { raw with prices := raw.prices.map padded }
  let broken : Packet 3 := { p with tree := .expensive }
  for (checked,expected) in [(p,true),(broken,false)] do
    let input := encode checked ++ suffix
    let actual := FlatCertificateGraphWire.run graph input
    let old := runPhysicalDistances graph input
    unless observed actual == some (2,expected,suffix) && actual.1 == old.1 && recordedFee actual < recordedFee old do
      throw (IO.userError "addressed distance reads changed verifier outcome")
  let ready := AddressedCertificateWeights.prepare w graph
  let observedTable := AddressedCertificateDistances.table triangle (AddressedRefutationPrices.observe ready)
  let reference := RationalClippedThresholdDistance.prepareRows triangle w
  unless observedTable.2 > reference.2 do
    throw (IO.userError "distance relaxation did not record reached addressed reads")
  unless sameRows observedTable.1 reference.1 do
    throw (IO.userError "distance table changed unreduced fractions or orientation")
  let rebuilt := (AddressedCertificateWeights.materialize (n := 3) ready).1
  for i in List.finRange 3 do
    for j in List.finRange 3 do
      let f := w[i.val][j.val]
      let r := rebuilt[i.val][j.val]
      unless r.num == f.num && r.den == f.den do
        throw (IO.userError "addressed graph lengths changed orientation or padding")
  let blank : Adjacency 3 := #v[#v[false,false,false],#v[false,false,false],#v[false,false,false]]
  let graph0 := MeasuredRescaleWire.encode blank w
  let some wire0 := generateSource graph0 | throw (IO.userError "missing zero-factor certificate")
  unless observed (FlatCertificateGraphWire.run graph0 (wire0++suffix)) == some (0,true,suffix) do
    throw (IO.userError "addressed lengths changed zero-factor verifier")
  for (g,c) in [([],original),(graph,[])] do
    let actual := FlatCertificateGraphWire.run g c
    let previous := runPhysicalDistances g c
    unless (observed actual).isNone && recordedFee actual ≤ recordedFee previous do
      throw (IO.userError "malformed input unexpectedly reached addressed weight reads")
  IO.println "PASS flat graph verifier preserves the full certificate output and avoids graph reshaping"
