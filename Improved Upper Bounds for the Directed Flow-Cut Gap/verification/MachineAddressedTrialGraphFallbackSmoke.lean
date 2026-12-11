import DirectedFlowCutGap.MachineAddressedTrialGraphFallback

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction one zero)
open RationalEdgeThresholds (Weights)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

def main : IO Unit := do
  let engine := MachineAddressedTrialGraphFallback.engine
  let triangle : Adjacency 3 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let half : Fraction := ⟨[true,false],[false,true,false],by decide⟩
  let weights : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if triangle[s.val][t.val] then half else zero
  let source := MeasuredRescaleWire.encode triangle weights
  let some reached := MachineAddressedTrialGraphFallback.evaluateSource source |
    throw (IO.userError "source entry refused the padded triangle")
  let reference := MachineGraphFactorSearch.run triangle weights
  unless reached.factor == 2 && reached.calls == 2 && reached.factor == reference.factor &&
      reached.calls == reference.calls && reached.trialWork > 1000000 do
    throw (IO.userError "the addressed trial path changed the padded graph result")
  IO.println s!"PASS addressed row construction and projection find factor 2 in two trials, recorded {reached.trialWork}"

  let ordinary := MachineGraphFactorFallback.ordinaryUsing engine triangle weights
  let ordinaryReference := MeasuredFallbackIndexedConstruction.ordinary triangle weights
  unless ordinary.cuts == ordinaryReference.cuts && ordinary.cuts.length == 43 &&
      ordinary.trialWork == reached.trialWork && ordinary.historyWork == ordinaryReference.historyWork do
    throw (IO.userError "the addressed ordinary branch changed the ordered histories or trial ledger")
  IO.println s!"PASS the addressed ordinary branch retains 43 ordered cuts, recorded trial work {ordinary.trialWork}"

  let graph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]
  let fifth := word (1/5)
  let lengths : Weights 3 := #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]
  let processed := MachineGraphFactorFallback.processedUsing engine graph lengths
  let processedReference := MeasuredFallbackIndexedConstruction.processed graph lengths
  unless processed.cuts == processedReference.cuts && processed.cuts.length == 31 &&
      processed.trialWork > 0 && processed.historyWork == processedReference.historyWork do
    throw (IO.userError "the addressed processed branch changed the ordered histories or trial ledger")
  IO.println s!"PASS the addressed processed branch retains 31 ordered cuts, recorded trial work {processed.trialWork}"

  let chain : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let units : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let frame := MeasuredRescaleWire.encode chain units
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget frame.length) false ++ [true,false]
  let observed := MachineAddressedTrialGraphFallback.drawSource frame tape
  let some ⟨2,result⟩ := observed.1.1 | throw (IO.userError "the framed chain was refused")
  let some cut := result.frame | throw (IO.userError "the cut frame was absent")
  let some ⟨2,some expected⟩ := GuardedAlignedDefaultDraw.drawBits frame tape |
    throw (IO.userError "the reference cut frame was absent")
  let invalid := MachineAddressedTrialGraphFallback.drawSource [] tape
  unless cut.bits == expected.bits && cut.remaining == expected.remaining && cut.defaulted == expected.defaulted &&
      observed.2 == 0 && invalid.1.1.isNone && invalid.2 == 0 do
    throw (IO.userError "the addressed trial entry changed the short route or malformed input")
  IO.println "PASS the literal short route preserves the frame and unread suffix, and malformed input skips the fallback"
