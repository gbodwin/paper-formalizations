import DirectedFlowCutGap.MeasuredFallbackRawFactorConstruction

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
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
  let oracle := MeasuredRawFactorSearch.decisionOnly
  let prior := MeasuredRawFactorSearch.run cycle halfLengths
  let actual := MeasuredRawFactorSearch.runWithOracle oracle cycle halfLengths
  unless actual.factor == 2 && actual.calls == 2 && prior.factor == actual.factor &&
      prior.calls == actual.calls && actual.setup == prior.setup && actual.trialWork < prior.trialWork do
    throw (IO.userError s!"decision-only trial mismatch, work {actual.trialWork} versus {prior.trialWork}")
  IO.println s!"PASS decision-only odd-cycle bisection keeps factor {actual.factor} and {actual.calls} trials, using {actual.trialWork} trial units versus {prior.trialWork}"

  let old := MeasuredFallbackRawFactorConstruction.processed graph lengths
  let checked := MeasuredFallbackRawFactorConstruction.processedWithOracle oracle graph lengths
  unless checked.cuts == old.cuts && checked.cuts.length == 31 && checked.trialWork ≤ old.trialWork &&
      checked.historyWork == old.historyWork && checked.factorSetup == old.factorSetup do
    throw (IO.userError s!"decision-only processed history mismatch, work {checked.trialWork} versus {old.trialWork}")
  IO.println s!"PASS decision-only oracle retains {checked.cuts.length} ordered processed cuts with trial work {checked.trialWork} versus {old.trialWork}"

  let source := MeasuredRescaleWire.encode graph lengths
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget source.length) false ++ [true,false]
  let reached := MeasuredFallbackRawFactorConstruction.drawSourceDecision source tape
  let expect := MeasuredFallbackRawFactorConstruction.drawSource source tape
  let some ⟨3,result⟩ := reached.1.1 | throw (IO.userError "the decision-only literal source was rejected")
  let some ⟨3,reference⟩ := expect.1.1 | throw (IO.userError "the original raw literal source was rejected")
  let some frame := result.frame | throw (IO.userError "the decision-only literal frame was absent")
  let some priorFrame := reference.frame | throw (IO.userError "the original raw literal frame was absent")
  unless frame.bits == priorFrame.bits && frame.remaining == priorFrame.remaining &&
      frame.defaulted == priorFrame.defaulted && frame.writerWork == priorFrame.writerWork &&
      reached.1.2 == expect.1.2 && reached.2 ≤ expect.2 do
    throw (IO.userError "decision-only literal frame, unread tape or fee mismatch")
  IO.println s!"PASS decision-only literal sampler keeps the entire frame and unread suffix, fallback ledger {reached.2} versus {expect.2}"
