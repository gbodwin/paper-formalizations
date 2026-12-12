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

private def sameRaw (a b : Option Fraction) : Bool :=
  (a.map fun q => (q.num,q.den)) == (b.map fun q => (q.num,q.den))

private def sameRows (a b : RationalClippedThresholdDistance.Rows 3) : Bool :=
  (List.finRange 3).all fun s =>
    (List.finRange 3).all fun t => sameRaw ((a.get s).get t) ((b.get s).get t)

private def hasImpossible {n : Nat} : EdgeFactorRefutation.Proof n → Bool
  | .expensive => false
  | .impossible => true
  | .split _ included excluded => hasImpossible included || hasImpossible excluded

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
  let broken : Packet 3 := { p with tree := .expensive }
  let zeroMass : Packet 3 := { p with upper := p.upper.map fun (mask,_) => (mask,padded zero) }
  let emptyCuts : Packet 3 := { p with upper := p.upper.map fun (_,mass) => (Vector.replicate 9 false,mass) }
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
  unless hasImpossible p.tree do
    throw (IO.userError "accepted predecessor fixture lacks a reached impossibility leaf")
  let forcedImpossible : Packet 3 := { p with tree := .impossible }
  for (checked,expected) in
      [(p,true),(broken,false),(forcedImpossible,false),(zeroMass,false),(emptyCuts,false),(foreignArc,false)] do
    let input := encode checked ++ suffix
    let actual := FlatCertificateGraphWire.runCachedBoth graph input
    let old := FlatCertificateGraphWire.runPhysicalMasses graph input
    let previouslyPhysical := FlatCertificateGraphWire.runCachedUpper graph input
    unless observed actual == some (2,expected,suffix) && observed actual == observed old && observed actual == observed previouslyPhysical do
      throw (IO.userError "cached predecessor closure changed the verified decision")
  let cachedWeights := AddressedCertificateWeights.prepare w graph
  let read := AddressedRefutationPrices.observe (n := 3) cachedWeights
  let cachedAdj := (PhysicalRefutationMasks.prepare triangle graph).1
  let actualRows := AddressedGraphRelaxation.table cachedAdj read
  let oldRows := AddressedCertificateDistances.table triangle read
  unless sameRows actualRows.1 oldRows.1 && actualRows.2 > oldRows.2 do
    throw (IO.userError "addressed graph flags changed original distance rows or skipped charged reads")
  let blank : Adjacency 3 := #v[#v[false,false,false],#v[false,false,false],#v[false,false,false]]
  let graph0 := MeasuredRescaleWire.encode blank w
  let some wire0 := generateSource graph0 | throw (IO.userError "missing zero-factor certificate")
  unless observed (FlatCertificateGraphWire.runCachedBoth graph0 (wire0++suffix)) == some (0,true,suffix) do
    throw (IO.userError "addressed flags changed zero-factor verifier")
  for (g,c) in [([],original),(graph,[])] do
    let actual := FlatCertificateGraphWire.runCachedBoth g c
    let previous := FlatCertificateGraphWire.runPhysicalMasses g c
    unless (observed actual).isNone && recordedFee actual == recordedFee previous do
      throw (IO.userError "malformed input unexpectedly reached addressed graph reads")
  IO.println "PASS cached predecessor closure preserves reached impossibility leaves and literal outcomes"
