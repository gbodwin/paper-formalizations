import DirectedFlowCutGap.MeasuredFallbackAddressedStepConstruction
import DirectedFlowCutGap.MeasuredFallbackAddressedArithmeticConstruction

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction one zero)
open RationalEdgeThresholds (Weights)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def cycle : Adjacency 3 := Vector.ofFn fun s => Vector.ofFn fun t => decide ((s.val+1)%3 = t.val)

private def halfLengths : Weights 3 :=
  let half := word (1/2)
  Vector.ofFn fun s => Vector.ofFn fun t => if cycle[s.val][t.val] then half else zero

private def graph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]

private def lengths : Weights 3 :=
  let fifth := word (1/5)
  #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]

def main : IO Unit := do
  let split := MeasuredFallbackFactorSearch.runWithControl
    MeasuredFallbackFactorSearch.addressedArithmeticControl cycle halfLengths
  let fused := MeasuredFallbackFactorSearch.runWithControl
    MeasuredFallbackFactorSearch.addressedStepControl cycle halfLengths
  unless fused.factor == 2 && fused.calls == 2 && split.factor == fused.factor &&
      split.calls == fused.calls && split.trialWork == fused.trialWork && fused.trialWork > 0 &&
      fused.setup < split.setup do
    throw (IO.userError s!"odd-cycle trial or setup mismatch ({fused.setup}, {split.setup})")
  IO.println "PASS one addressed midpoint frame preserves both odd-cycle oracle charges and lowers the recorded setup fee"

  let old := MeasuredFallbackAddressedArithmeticConstruction.processed graph lengths
  let actual := MeasuredFallbackAddressedStepConstruction.processed graph lengths
  unless actual.cuts == old.cuts && actual.cuts.length == 31 && actual.factorSetup < old.factorSetup &&
      actual.trialWork == old.trialWork && actual.historyWork == old.historyWork do
    throw (IO.userError s!"processed history or setup mismatch ({actual.factorSetup}, {old.factorSetup})")
  IO.println "PASS one addressed midpoint frame preserves the 31 ordered processed cuts and lowers the recorded setup fee"

  let chain : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let unitWeights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let source := MeasuredRescaleWire.encode chain unitWeights
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget source.length) false ++ [true,false]
  let reached := MeasuredFallbackAddressedStepConstruction.drawSource source tape
  let some ⟨2,result⟩ := reached.1.1 | throw (IO.userError "the original literal source was rejected")
  let some frame := result.frame | throw (IO.userError "the original literal frame was absent")
  let some ⟨2,some expected⟩ := GuardedAlignedDefaultDraw.drawBits source tape |
    throw (IO.userError "the baseline literal frame was absent")
  let malformed := MeasuredFallbackAddressedStepConstruction.drawSource [] tape
  unless frame.bits == expected.bits && frame.remaining == expected.remaining &&
      frame.defaulted == expected.defaulted && reached.2 == 0 && malformed.1.1.isNone && malformed.2 == 0 do
    throw (IO.userError "literal frame, unread tape or bypass ledger mismatch")
  IO.println "PASS the short and malformed literal routes preserve their result and skip the bisection"
