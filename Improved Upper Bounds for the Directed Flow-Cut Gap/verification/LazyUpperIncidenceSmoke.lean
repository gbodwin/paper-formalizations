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
    #v[#v[padded half,padded half,zero],#v[padded quarter,zero,half],#v[padded half,zero,zero]]
  let graph := MeasuredRescaleWire.encode triangle w
  let suffix := [true,false,true]
  let some original := generateSource graph | throw (IO.userError "missing graph certificate")
  let some (raw,_) := parse (n := 3) original | throw (IO.userError "missing factor-two packet")
  let p : Packet 3 := { raw with
    prices := raw.prices.map padded
    upper := raw.upper.map fun (mask,mass) => (mask,padded mass) }
  let foreignArc : Packet 3 := { p with upper := p.upper.map fun (mask,mass) =>
    (Vector.ofFn fun i => if i.val = 0 then true else mask[i.val],mass) }
  let demand := (RationalClippedThresholdDistance.demandsPrepared
    (RationalClippedThresholdDistance.prepareRows triangle w).1).1
  let mass := fun i : Fin foreignArc.upper.length => (foreignArc.upper.get i).2
  let cut := fun i : Fin foreignArc.upper.length => LeastFactorCertificateWire.cutOfMask (foreignArc.upper.get i).1
  unless (BinaryCertificateGuard.normalize mass).1 &&
      (RetainedTapeInput.allPairs 3).all (fun e => (BinaryCertificateGuard.marginal w 2 cut mass e).1) &&
      (List.finRange foreignArc.upper.length).all (fun i =>
        (MeasuredDirectDemandClosure.packedChecks triangle demand (DirectDemandWire.mask (cut i))).1) do
    throw (IO.userError "foreign-arc fixture also fails a non-incidence check")
  for (checked,expected,fee) in [(p,true,159577056),(foreignArc,false,35834198)] do
    let input := encode checked ++ suffix
    let result := FlatCertificateGraphWire.runCachedBoth graph input
    unless observed result == some (2,expected,suffix) && recordedFee result == fee do
      throw (IO.userError "upper incidence changed the expected literal result or recorded fee")
  IO.println "PASS foreign upper arc skips closure with the exact literal rejection and suffix"
