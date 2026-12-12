import DirectedFlowCutGap.PackedUpperCertificateWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open LeastFactorCertificateWire (Packet parse encode generateSource)
open LeastCertificatePolynomialBound (recordedFee)
open PackedUpperCertificateWire (runPhysicalTree runPhysicalWeights observed)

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
  let p : Packet 3 := { raw with prices := raw.prices.map padded }
  let broken : Packet 3 := { p with tree := .expensive }
  for (checked,expected) in [(p,true),(broken,false)] do
    let input := encode checked ++ suffix
    let actual := runPhysicalWeights graph input
    let old := runPhysicalTree graph input
    unless observed actual == some (2,expected,suffix) && observed actual == observed old &&
        recordedFee actual > recordedFee old do
      throw (IO.userError "addressed weights changed verifier outcome or bypassed reached work")
  let ready := AddressedCertificateWeights.prepare w graph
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
  unless observed (runPhysicalWeights graph0 (wire0++suffix)) == some (0,true,suffix) do
    throw (IO.userError "addressed lengths changed zero-factor verifier")
  for (g,c) in [([],original),(graph,[])] do
    let actual := runPhysicalWeights g c
    let previous := runPhysicalTree g c
    unless (observed actual).isNone && recordedFee actual == recordedFee previous do
      throw (IO.userError "malformed input unexpectedly reached addressed weight reads")
  IO.println "PASS addressed graph weights preserve unreduced fields, checker decisions, bypass, and suffix"
