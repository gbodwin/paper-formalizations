import DirectedFlowCutGap.MeasuredFallbackAddressedHalfConstruction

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

def main : IO Unit := do
  let actual := MeasuredFallbackAddressedHalfConstruction.processed graph lengths
  let prior := MeasuredFallbackBisectionConstruction.processed graph lengths
  unless actual.cuts == prior.cuts && actual.cuts.length == 31 && actual.factorSetup > prior.factorSetup &&
      actual.trialWork == prior.trialWork && actual.historyWork == prior.historyWork do
    throw (IO.userError "the addressed midpoint changed the processed cut order or trial ledger")
  IO.println "PASS the addressed midpoint preserves 31 processed cuts and the full oracle work"
  let chain : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let unitWeights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let source := MeasuredRescaleWire.encode chain unitWeights
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget source.length) false ++ [true,false]
  let reached := MeasuredFallbackAddressedHalfConstruction.drawSource source tape
  let some ⟨2,result⟩ := reached.1.1 | throw (IO.userError "the original literal source was rejected")
  let some frame := result.frame | throw (IO.userError "the original literal frame was absent")
  let some ⟨2,some expected⟩ := GuardedAlignedDefaultDraw.drawBits source tape |
    throw (IO.userError "the baseline literal frame was absent")
  let malformed := MeasuredFallbackAddressedHalfConstruction.drawSource [] tape
  unless frame.bits == expected.bits && frame.remaining == expected.remaining &&
      frame.defaulted == expected.defaulted && reached.2 == 0 && malformed.1.1.isNone && malformed.2 == 0 do
    throw (IO.userError "the literal entry changed a frame or charged an unreached fallback")
  IO.println "PASS the short literal route retains the exact frame and suffix and malformed input skips fallback"
