import DirectedFlowCutGap.MeasuredFallbackBitAddressedDraw

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def sparse : Adjacency 2 := #v[#v[false,true],#v[false,false]]

private def hiddenWeights : Weights 2 := #v[#v[word 2,word (1/2)],#v[word 3,word 4]]

private def graph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]

private def weights : Weights 3 :=
  let fifth := word (1/5)
  #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]

def main : IO Unit := do
  let bank : List (List Nat) := [[10,20],[30,40]]
  let found := FallbackBitMatrixRead.read bank [true] []
  let invalid := FallbackBitMatrixRead.read bank [false,true] []
  unless found.1 == some 30 && invalid.1.isNone && found.2 > 0 && invalid.2 > 0 do
    throw (IO.userError "binary record traversal returned the wrong cell or skipped its fee")
  IO.println s!"PASS binary row lookup yields the exact cell and out-of-range refusal, fees {found.2}/{invalid.2}"

  let scanned := MeasuredFallbackAddressedMass.build sparse hiddenWeights
  let reference := MeasuredUnitBudgetPreparation.arcMass sparse hiddenWeights
  unless scanned.mass.num == reference.1.num && scanned.mass.den == reference.1.den &&
      scanned.arithmeticWork == reference.2 && (BinaryRational.decode scanned.mass).value == (1/2 : ℚ≥0) &&
      scanned.addressWork > 0 do
    throw (IO.userError "the addressed sparse bank changed the exact mass")
  IO.println s!"PASS sparse bit-record mass preserves stored fraction and arithmetic fees using {scanned.addressWork} address units"

  let measured := MeasuredFallbackBitAddressedDraw.cuts graph weights
  let baseline := MeasuredFallbackCheckedShortDraw.cuts graph weights
  unless measured.1 == baseline.1 && measured.1.length == 31 && measured.2 > 0 do
    throw (IO.userError "the binary banks changed the downstream 31-cut output")
  IO.println s!"PASS the bit-addressed literal fallback preserves all 31 ordered cuts with {measured.2} recorded units"

  let malformed := MeasuredFallbackBitAddressedDraw.drawSource [] [true]
  unless malformed.1.1.isNone && malformed.2 == 0 do
    throw (IO.userError "malformed source reached the bit-record banks")
  IO.println "PASS malformed source reaches no bit-addressed mass scan"
