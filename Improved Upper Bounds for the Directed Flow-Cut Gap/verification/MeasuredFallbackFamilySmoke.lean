import DirectedFlowCutGap.MeasuredFallbackFamilyDispatch
import DirectedFlowCutGap.MeasuredFallbackProcessedWeights
import DirectedFlowCutGap.MeasuredFallbackCutEnumeration

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def sparseGraph : Adjacency 2 := #v[#v[false,true],#v[false,false]]
private def sparseWeights : Weights 2 := #v[#v[zero,word (2/5)],#v[zero,zero]]

private def graph : Adjacency 3 := #v[#v[false,true,true],#v[false,false,true],#v[true,false,false]]
private def loopGraph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]
private def weights : Weights 3 :=
  let fifth := word (1/5)
  #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]

private def same {n : Nat} (a b : RationalWeakFamily.History (Edge n)) : Bool :=
  a.cuts == b.cuts && (RetainedTapeInput.allPairs n).all (fun e => a.costs e == b.costs e)

def main : IO Unit := do
  let normalized := MeasuredFallbackProcessedWeights.build weights
  let adjusted := RationalLargeBudgetEdgeFamily.processed weights
  unless (RetainedTapeInput.allPairs 3).all (fun e =>
      let actualCell := normalized.1[e.1.val][e.2.val]
      let expectedCell := adjusted[e.1.val][e.2.val]
      actualCell.num == expectedCell.num && actualCell.den == expectedCell.den) && normalized.2 > 0 do
    throw (IO.userError "drop-and-double lost the reference's exact binary fields")
  IO.eprintln s!"PASS adjusted matrix has the exact normalized binary fields and {normalized.2} recorded units"

  let candidates := MeasuredFallbackCutEnumeration.build graph weights
  unless candidates.1 == RationalInstanceEdgeFactor.supportedMinimalCutsLocal graph weights && candidates.2 > 0 do
    throw (IO.userError "term-by-term feasibility changed the ordered positive minimal cuts")
  IO.eprintln s!"PASS exact ordered inventory has {candidates.1.length} minimal cuts with {candidates.2} recorded units"

  let original := MeasuredFallbackFamilyDispatch.original sparseGraph sparseWeights 1
  let expected := RationalOriginalEdgeFamily.adaptive sparseGraph sparseWeights 1
  unless same original.1 expected && original.2.recorded > 0 do
    throw (IO.userError "the original stored family changed its mask order, prices, or the reached ledger")
  IO.eprintln s!"PASS original typed case keeps {original.1.cuts.length} ordered cuts and all prices, with {original.2.recorded} recorded units"

  let actual := MeasuredFallbackFamilyDispatch.cuts graph weights
  let reference := RationalEliminationFamilyDispatch.cutsWithBinaryWork graph weights
  let some work := actual.historyWork | throw (IO.userError "the instance did not reach a fallback history")
  unless actual.cuts == reference.1 && actual.cuts.length == 31 && actual.factorWork == reference.2 &&
      decide (work.priceAndCalls.visits > 0 ∧ work.closures > 0 ∧ work.updates > 0 ∧ work.setup > 0) do
    throw (IO.userError "the measured processed fallback changed the ordered family or prior scalar fee")
  IO.eprintln s!"PASS processed typed case has 31 exact cuts, {actual.factorWork} factor units, {work.setup}/{work.updates}/{work.priceAndCalls.priceUnits}/{work.closures} history units"

  let factor : ℚ≥0 := RationalLargeBudgetEdgeFamily.factor graph weights
  let withLoop := MeasuredProcessedFallbackFamily.build loopGraph weights factor
  unless withLoop.1.cuts == actual.cuts && withLoop.1.cuts.all (fun X => decide ((0,0) ∉ X)) do
    throw (IO.userError "the zero adjusted loop changed the exact sequence or was selected")
  IO.eprintln "PASS the positive adjusted support excludes an actual zero-weight loop"

  let input := MeasuredRescaleWire.encode graph weights
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget input.length) false ++ [true,false]
  let measured := MeasuredFallbackFamilyDispatch.drawSource input tape
  let some ⟨3,out⟩ := measured.1.1 | throw (IO.userError "the literal input was refused")
  let some got := out.frame | throw (IO.userError "the literal input lost its frame")
  let some ⟨3,some expected⟩ := GuardedAlignedDefaultDraw.drawBits input tape |
    throw (IO.userError "no reference frame")
  unless got.bits == expected.bits && got.remaining == expected.remaining &&
      got.defaulted == expected.defaulted && got.writerWork == expected.writerWork && measured.2 == 0 do
    throw (IO.userError "the literal admitted route changed the frame or reached fallback")
  let invalid := MeasuredFallbackFamilyDispatch.drawSource [] tape
  unless invalid.1.1.isNone && invalid.2 == 0 do
    throw (IO.userError "the malformed source reached the fallback")
  IO.eprintln "PASS admitted literal frame and exact suffix, malformed parser-only"
