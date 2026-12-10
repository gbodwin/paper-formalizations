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
  let binary := RationalEliminationFamilyDispatch.cutsWithBinaryWork graph weights
  let reference := RationalEliminationFamilyDispatch.cuts graph weights
  unless binary.1 == reference.1 && binary.1.length == 31 && binary.2 > 0 &&
      decide (binary.2 ≤ RationalEliminationFamilyDispatch.binaryCutsBudget graph weights 5) do
    throw (IO.userError "binary factor queries changed the exact processed fallback cuts or exceeded their budget")
  IO.println s!"PASS the binary fallback returns the same 31 ordered cuts, charged {binary.2} scalar binary steps"

  let input := MeasuredRescaleWire.encode graph weights
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget input.length) false ++ [true,false]
  let measured := MeasuredGuardedAlignedDraw.drawSourceWithBinaryWork input tape
  let some ⟨3,recorded⟩ := measured.1.1 | throw (IO.userError "the draw refused its well-formed source")
  let some actual := recorded.frame | throw (IO.userError "the draw did not write its admitted mask")
  let some ⟨3,some expected⟩ := GuardedAlignedDefaultDraw.drawBits input tape |
    throw (IO.userError "the reference did not supply its frame")
  unless actual.bits == expected.bits && actual.remaining == expected.remaining &&
      actual.defaulted == expected.defaulted && actual.writerWork == expected.writerWork && measured.2 == 0 do
    throw (IO.userError "the admitted literal draw changed its frame or invoked the binary factor")
  IO.println "PASS the short literal route preserves the exact mask and unread tape with zero binary factor work"

  let bad := MeasuredGuardedAlignedDraw.drawSourceWithBinaryWork [] tape
  unless bad.1.1.isNone && bad.2 == 0 do
    throw (IO.userError "a malformed source invoked the binary factor")
  IO.println "PASS malformed literal input pays no binary factor work"
