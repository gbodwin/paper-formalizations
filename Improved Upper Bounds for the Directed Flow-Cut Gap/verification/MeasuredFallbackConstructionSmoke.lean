import DirectedFlowCutGap.MeasuredFallbackConstruction

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
open RationalEdgeThresholds (Weights)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def graph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]
private def weights : Weights 3 :=
  let fifth := word (1/5)
  #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]

private def chain : Adjacency 2 := #v[#v[false,true],#v[false,false]]
private def unitWeights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]

def main : IO Unit := do
  let adjusted := MeasuredFallbackConstruction.processed graph weights
  let exactFamily := RationalLargeBudgetEdgeFamily.family graph weights
  unless adjusted.cuts == exactFamily.cuts && adjusted.cuts.length == 31 &&
      adjusted.cuts.all (fun X => decide ((0,0) ∉ X)) &&
      decide (adjusted.weightPreparation > 0 ∧ adjusted.factorSetup > 0 ∧ adjusted.trialWork > 0 ∧ adjusted.historyWork > 0) &&
      decide (adjusted.recorded ≤ MeasuredFallbackConstruction.processedBudget graph weights 5) do
    throw (IO.userError "the measured processed construction changed an ordered cut or omitted a reached ledger")
  IO.eprintln s!"PASS processed route has 31 exact cuts, no zero loop, and {adjusted.weightPreparation}/{adjusted.factorSetup}/{adjusted.trialWork}/{adjusted.historyWork} recorded units"

  let original := MeasuredFallbackConstruction.ordinary chain unitWeights
  unless original.cuts == (RationalDerivedEdgeFamily.family chain unitWeights).cuts &&
      original.historyWork > 0 && original.trialWork == 0 && original.weightPreparation == 0 &&
      decide (original.recorded ≤ MeasuredFallbackConstruction.ordinaryBudget chain unitWeights 2) do
    throw (IO.userError "the original-weight route changed its exact cuts or allocated unnecessary trial work")
  IO.eprintln s!"PASS original route has {original.cuts.length} exact cuts, charged {original.factorSetup}/{original.historyWork} setup/history units"

  let source := MeasuredRescaleWire.encode chain unitWeights
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget source.length) false ++ [true,false]
  let measured := MeasuredFallbackConstruction.drawSource source tape
  let some ⟨2,raw⟩ := measured.1.1 | throw (IO.userError "the literal source was rejected")
  let some frame := raw.frame | throw (IO.userError "the result frame was absent")
  let some ⟨2,some expected⟩ := GuardedAlignedDefaultDraw.drawBits source tape |
    throw (IO.userError "the baseline frame was absent")
  unless frame.bits == expected.bits && frame.remaining == expected.remaining &&
      frame.writerWork == expected.writerWork && frame.defaulted == expected.defaulted && measured.2 == 0 do
    throw (IO.userError "the literal short route changed the frame or reached fallback work")
  let malformed := MeasuredFallbackConstruction.drawSource [] tape
  unless malformed.1.1.isNone && malformed.2 == 0 do
    throw (IO.userError "malformed data reached the fallback")
  IO.eprintln "PASS literal frame, flag, writer fee and suffix match, malformed input reaches no fallback"
