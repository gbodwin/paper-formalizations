import DirectedFlowCutGap.AddressedRationalCycleFamily

open DirectedFlowCutGap
open scoped NNRat
open BinaryArithmetic (value)
open BinaryRational (Fraction)
open UniformCycleEdgeFactor (arc)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

def main : IO Unit := do
  let input : Vector Fraction 4 := #v[word (1/3),word (1/2),word (4/5),word (1/7)]
  let (packed, packWork) := MachineRationalCyclePacking.pack input
  let some ready := packed | throw (IO.userError "the addressed pack omitted a nontrivial rational cycle")
  let numerators := (List.finRange 4).map fun i => value (ready.numerators.get i)
  unless value ready.denominator == 373 && numerators == [140,210,336,60] && packWork > 0 do
    throw (IO.userError "the addressed pack changed the compact denominator or the aligned numerators")
  let rendered := AddressedRationalCycleFamily.family input
  let reference := RationalWeightedCycleFamily.family (RationalCycleIntegerPacking.weights input)
  let seamIndices : List (Fin 4) := [2,3,0]
  let seam := seamIndices.map arc
  let seamMass := (seamIndices.map (RationalCycleIntegerPacking.weights input)).sum
  unless rendered.1 == reference && rendered.1.length == 6 && packWork < rendered.2 &&
      decide (1 ≤ seamMass) && rendered.1.all (fun cut => seam.any (fun edge => decide (edge ∈ cut))) do
    throw (IO.userError "the addressed chain changed the six-cut fixture or the wraparound demand")
  IO.println s!"PASS addressed denominator 373 and six ordered cuts, pack {packWork}, packed construction {rendered.2}"
  let small : Vector Fraction 3 := #v[word (1/5),word (1/5),word (1/5)]
  let rejected := MachineRationalCyclePacking.pack small
  let empty := AddressedRationalCycleFamily.family small
  unless rejected.1.isNone && empty.1 == [∅] && empty.2 == rejected.2+1 do
    throw (IO.userError "a below-unit input did not stop after the addressed pack")
  IO.println s!"PASS below-unit cycle leaves only the empty cut, recorded {empty.2}"

  let unit : Vector Fraction 2 := #v[word 1,word 0]
  let minimal := AddressedRationalCycleFamily.family unit
  unless minimal.1.length > 0 && minimal.1.all (fun cut => cut == {arc (0 : Fin 2)}) do
    throw (IO.userError "an exact-unit total lost its sole positive arc")
  IO.println s!"PASS unit total includes the sole positive arc in every cut, recorded {minimal.2}"
