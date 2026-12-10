import DirectedFlowCutGap.MeasuredFallbackFactorSearch

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)

private def cycle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]

private def half : BinaryRational.Fraction := ⟨[true],[false,true],by decide⟩
private def quarter : BinaryRational.Fraction := ⟨[true],[false,false,true],by decide⟩

private def weights (q : BinaryRational.Fraction) : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if cycle[s.val][t.val] then q else BinaryRational.zero

private def sameRows {m : Nat} (actual expected : List (RationalFourierMotzkin.Row m)) : Bool :=
  actual.length == expected.length && (actual.zip expected).all (fun (a,b) =>
    a.constant == b.constant && (List.finRange m).all (fun i => a.coeff i == b.coeff i))

def main : IO Unit := do
  let w := weights half
  let cuts := RationalInstanceEdgeFactor.supportedMinimalCutsLocal cycle w
  let coordinates := RationalInstanceEdgeFactor.supportCoordinates cycle w
  let support := MeasuredFallbackSupport.build cycle w
  let masks := (MeasuredFallbackCutEnumeration.buildPreparedMasks cycle (demands cycle w) support.zero).1
  unless masks.map StoredCorridorCutMask.toCut == cuts do
    throw (IO.userError "the measured mask inventory changed the exact ordered cuts")
  let prepared := MeasuredFallbackTrialRows.buildMasks cycle w coordinates masks 2
  unless sameRows (prepared.1.map MeasuredRationalRows.Row.decode)
      (RationalInstanceEdgeFactor.supportedRows cycle w cuts 2) && prepared.2 > 0 do
    throw (IO.userError "preparing the stored trial changed a coefficient, bound, or row order")
  IO.eprintln s!"PASS exact trial coefficients and bounds on all {prepared.1.length} rows, charged {prepared.2} units"

  let reached := MeasuredFallbackFactorSearch.run cycle w
  let ordinary := RationalInstanceEdgeFactor.leastSupportedWithBinaryWork cycle w
  unless reached.factor == 2 && reached.factor == ordinary.1 && reached.calls == ordinary.2.1 &&
      reached.setup > 0 && reached.trialWork > 0 do
    throw (IO.userError "the prepared binary path changed the exact factor or reached trial count")
  IO.eprintln s!"PASS factor two after {reached.calls} trials, charged {reached.setup}/{reached.trialWork} setup/trial units"

  let short := MeasuredFallbackFactorSearch.run cycle (weights quarter)
  unless short.factor == 0 && short.calls == 0 && short.trialWork == 0 && short.setup > 0 do
    throw (IO.userError "an empty demand set did not bypass exact-factor trial allocation")
  IO.eprintln s!"PASS empty demand set stopped before row construction at {short.setup} setup units"
