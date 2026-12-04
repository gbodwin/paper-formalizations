import DirectedFlowCutGap.RationalDemandLightFamily
import DirectedFlowCutGap.RationalWeightedTriangleFactor

open DirectedFlowCutGap
open RationalEdgeThresholds (Weights demands)
open RationalWeightedTriangleFactor (triangle)
open RationalDemandLightFamily (tryCuts tryCutsUsingExactFactor)
open RationalExactEdgeOracle (checkDemandCut)

private def sixtyFourth : BinaryRational.Fraction :=
  ⟨[true], [false, false, false, false, false, false, true], by decide⟩

private def cycleWeights : Weights 3 :=
  let z := BinaryRational.zero
  let unit := BinaryRational.one
  #v[#v[z,sixtyFourth,z],#v[z,z,unit],#v[unit,z,z]]

private def zeroWeights : Weights 3 :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => BinaryRational.zero

def main : IO Unit := do
  let some cuts := tryCutsUsingExactFactor triangle cycleWeights 3 1 |
    throw (IO.userError "light-count certificate should build a cyclic cut family")
  let D := demands triangle cycleWeights
  unless 0 < cuts.length && cuts.all (checkDemandCut triangle D) do
    throw (IO.userError "every returned cyclic cut must satisfy original demands")
  IO.println s!"PASS computed exact factor and emitted {cuts.length} cuts satisfying all original cyclic demands"
  unless decide (some cuts = tryCuts triangle cycleWeights 3 1 2) do
    throw (IO.userError "computed and supplied exact factors should produce identical cut lists")
  IO.println "PASS the computed and supplied exact factors emit identical lists"
  unless (tryCuts triangle cycleWeights 3 0 2).isNone do
    throw (IO.userError "zero light allowance should decline the cyclic family")
  IO.println "PASS insufficient light allowance returns no cut family"
  unless decide (tryCutsUsingExactFactor triangle zeroWeights 3 0 = some [∅]) do
    throw (IO.userError "zero original factor should emit a singleton empty cut")
  IO.println "PASS zero factor emits the singleton empty family"
  let A : BinaryFractionalWalkOracle.Adjacency 3 :=
    #v[#v[true,true,false],#v[true,true,true],#v[true,false,true]]
  let light : BinaryRational.Fraction :=
    ⟨[true], [false, false, false, false, false, true], by decide⟩
  let unit := BinaryRational.one
  let z := BinaryRational.zero
  let weighted : Weights 3 := #v[#v[light,light,z],#v[light,light,unit],#v[unit,z,light]]
  unless decide (1/4 < RationalOriginalEdgeFamily.lightMass A weighted 2 3) do
    throw (IO.userError "expected the paid rescaling branch")
  let some rescaled := tryCutsUsingExactFactor A weighted 3 1 |
    throw (IO.userError "the light budget should pay for the rescaled family")
  unless 0 < rescaled.length && rescaled.all (checkDemandCut A (demands A weighted)) do
    throw (IO.userError "every rescaled cut must satisfy original demands")
  IO.println s!"PASS paid rescaling emitted {rescaled.length} cuts satisfying all original demands"
