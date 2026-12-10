import DirectedFlowCutGap.MeasuredGuardedAlignedDraw

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def graph : Adjacency 3 := #v[#v[false,true,true],#v[false,false,true],#v[true,false,false]]

private def weights : Weights 3 :=
  let fifth := word (1/5)
  #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]

def main : IO Unit := do
  let counted := RationalEliminationFamilyDispatch.cuts graph weights
  let reference := RationalOriginalEdgeSampler.cuts graph weights
  unless counted.1 == reference && !counted.1.isEmpty && counted.2 > 0 &&
      decide (counted.2 ≤ RationalInstanceEdgeFactor.eliminationBudget 3) do
    throw (IO.userError "the processed exact-factor branch did not preserve its ordered cuts and record elimination")
  IO.println s!"PASS the original-budget fallback preserves {counted.1.length} ordered cuts with {counted.2} recorded elimination units"

  let input := MeasuredRescaleWire.encode graph weights
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget input.length) false ++ [true,false]
  let measured := MeasuredGuardedAlignedDraw.drawSourceWithEliminationWork input tape
  let some ⟨3,recorded⟩ := measured.1.1 | throw (IO.userError "the draw did not parse the graph")
  let some actual := recorded.frame | throw (IO.userError "the draw did not write a frame")
  let some ⟨3,some expected⟩ := GuardedAlignedDefaultDraw.drawBits input tape |
    throw (IO.userError "the reference did not supply a frame")
  unless actual.bits == expected.bits && actual.remaining == expected.remaining &&
      actual.defaulted == expected.defaulted && actual.writerWork == expected.writerWork && measured.2 == 0 do
    throw (IO.userError "the admitted short draw changed its output or charged fallback elimination")
  IO.println "PASS the admitted short literal draw preserves all mask bits and the tape suffix with zero elimination work"

  let bad := MeasuredGuardedAlignedDraw.drawSourceWithEliminationWork [] tape
  unless bad.1.1.isNone && bad.2 == 0 do
    throw (IO.userError "malformed input must stop at parsing without elimination")
  IO.println "PASS malformed literal input does not reach elimination"
