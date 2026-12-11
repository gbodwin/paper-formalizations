import DirectedFlowCutGap.MeasuredFallbackStoredCapConstruction

open DirectedFlowCutGap
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def cycle : Adjacency 3 :=
  Vector.ofFn fun s => Vector.ofFn fun t => (s.val+1)%3 == t.val

private def lengths : Weights 3 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if cycle[s.val][t.val] then word (1/2) else zero

private def processedGraph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]

private def processedWeights : Weights 3 :=
  let fifth := word (1/5)
  #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]

def main : IO Unit := do
  let reply (argument : Bits) : AddressedBisectionScheduler.Reply :=
    ⟨decide (5 ≤ value argument),2*value argument,0⟩
  let upper : Bits := [true,true,true,false,false]
  let some stored := AddressedBisectionScheduler.searchWords reply upper |
    throw (IO.userError "padded upper bound was refused")
  let some numeric := AddressedBisectionScheduler.searchResponding reply 7 |
    throw (IO.userError "numeric comparison control refused")
  unless stored.factor == 5 && stored.factor == numeric.factor && stored.trials == numeric.trials &&
      stored.trialWork == numeric.trialWork &&
      stored.controlWork ≤ AddressedBisectionScheduler.searchWordsBudget upper.length do
    throw (IO.userError "padded upper bound changed the exact reached trial ledger")
  IO.println "PASS padded stored cap matches the numerical search and retains all trial work"

  let oracle := MeasuredRawFactorSearch.decisionOnly
  let raw := MeasuredRawFactorSearch.runWithStoredCap oracle cycle lengths
  let prior := MeasuredRawFactorSearch.runWithOracle oracle cycle lengths
  let empty := MeasuredRawFactorSearch.runWithStoredCap oracle (#v[] : Adjacency 0) (#v[] : Weights 0)
  unless raw.factor == 2 && raw.calls == 2 && raw.trialWork == prior.trialWork &&
      raw.setup ≤ prior.setup+MeasuredRawFactorSearch.storedCapBudget 3 &&
      empty.factor == 0 && empty.calls == 0 do
    throw (IO.userError "stored endpoint guards or exact odd-cycle bisection disagreed")
  IO.println s!"PASS stored cap keeps factor {raw.factor}, {raw.calls} trials and {raw.trialWork} trial units, setup {raw.setup} versus {prior.setup}"

  let obtained := MeasuredFallbackStoredCapConstruction.processed oracle processedGraph processedWeights
  let expected := MeasuredFallbackRawFactorConstruction.processedWithOracle oracle processedGraph processedWeights
  unless obtained.cuts == expected.cuts && obtained.cuts.length == 31 &&
      obtained.trialWork == expected.trialWork && obtained.historyWork == expected.historyWork do
    throw (IO.userError "stored cap changed the exact processed history")
  let source := MeasuredRescaleWire.encode processedGraph processedWeights
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget source.length) false ++ [true,false]
  let literal := MeasuredFallbackStoredCapConstruction.drawSource oracle source tape
  let reference := MeasuredFallbackRawFactorConstruction.drawSourceWithOracle oracle source tape
  match literal.1.1,reference.1.1 with
  | some ⟨3,out⟩,some ⟨3,ref⟩ =>
    let some observedFrame := out.frame | throw (IO.userError "stored cap returned no frame")
    let some expectedFrame := ref.frame | throw (IO.userError "numeric cap returned no frame")
    unless observedFrame.bits == expectedFrame.bits && observedFrame.remaining == expectedFrame.remaining &&
        observedFrame.defaulted == expectedFrame.defaulted && observedFrame.writerWork == expectedFrame.writerWork do
      throw (IO.userError "literal frame or suffix changed")
  | _,_ => throw (IO.userError "literal parser refused the processed input")
  IO.println s!"PASS stored cap retains 31 ordered cuts and the full literal frame, fallback ledger {literal.2} versus {reference.2}"
