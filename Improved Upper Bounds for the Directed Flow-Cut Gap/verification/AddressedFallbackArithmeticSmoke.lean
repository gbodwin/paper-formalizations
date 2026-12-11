import DirectedFlowCutGap.MeasuredFallbackAddressedArithmeticConstruction

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction one zero)
open RationalEdgeThresholds (Weights)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def graph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]

private def lengths : Weights 3 :=
  let fifth := word (1/5)
  #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]


private def cycle : Adjacency 3 := Vector.ofFn fun s => Vector.ofFn fun t => decide ((s.val+1)%3 = t.val)

private def halfLengths : Weights 3 :=
  let half := word (1/2)
  Vector.ofFn fun s => Vector.ofFn fun t => if cycle[s.val][t.val] then half else zero

def main : IO Unit := do
  let indexed := MeasuredFallbackFactorSearch.runWithIndexedCoordinates cycle halfLengths
  let addressed := MeasuredFallbackFactorSearch.runWithControl
    MeasuredFallbackFactorSearch.addressedArithmeticControl cycle halfLengths
  unless addressed.factor == 2 && addressed.calls == 2 && addressed.factor == indexed.factor &&
      addressed.calls == indexed.calls && addressed.trialWork == indexed.trialWork &&
      addressed.trialWork > 0 && addressed.setup > indexed.setup do
    throw (IO.userError "the scalar search changed the odd-cycle factor or its trial ledger")
  IO.println "PASS the addressed scalar search returns the exact odd-cycle factor and preserves both oracle charges"
  let actual := MeasuredFallbackAddressedArithmeticConstruction.processed graph lengths
  let prior := MeasuredFallbackBisectionConstruction.processed graph lengths
  unless actual.cuts == prior.cuts && actual.cuts.length == 31 && actual.factorSetup > prior.factorSetup &&
      actual.trialWork == prior.trialWork && actual.historyWork == prior.historyWork do
    throw (IO.userError "the addressed scalar search changed the processed cut order or trial ledger")
  IO.println "PASS the addressed scalar search preserves 31 processed cuts and the full oracle work"
  let chain : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let unitWeights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let source := MeasuredRescaleWire.encode chain unitWeights
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget source.length) false ++ [true,false]
  let reached := MeasuredFallbackAddressedArithmeticConstruction.drawSource source tape
  let some ⟨2,result⟩ := reached.1.1 | throw (IO.userError "the original literal source was rejected")
  let some frame := result.frame | throw (IO.userError "the original literal frame was absent")
  let some ⟨2,some expected⟩ := GuardedAlignedDefaultDraw.drawBits source tape |
    throw (IO.userError "the baseline literal frame was absent")
  let malformed := MeasuredFallbackAddressedArithmeticConstruction.drawSource [] tape
  unless frame.bits == expected.bits && frame.remaining == expected.remaining &&
      frame.defaulted == expected.defaulted && reached.2 == 0 && malformed.1.1.isNone && malformed.2 == 0 do
    throw (IO.userError "the literal entry changed a frame or charged an unreached fallback")
  IO.println "PASS the short literal route retains the exact frame and suffix and malformed input skips fallback"
