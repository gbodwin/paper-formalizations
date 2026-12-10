import DirectedFlowCutGap.GuardedAlignedDefaultDraw
import DirectedFlowCutGap.RationalExactEdgeOracle

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (checkDemandCut)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def graph : Adjacency 21 :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide (
    (u.val < 9 ∧ (v.val = 9 ∨ v.val = u.val + 12)) ∨
    (u.val = 9 ∧ v.val = 10) ∨ (u.val = 10 ∧ v.val = 11))

private def weights : Weights 21 :=
  let half := word (1/2)
  let quarter := word (1/4)
  let one := word 1
  Vector.ofFn fun u => Vector.ofFn fun v =>
    if u.val < 9 ∧ v.val = u.val + 12 then one
    else if u.val = 9 ∧ v.val = 10 then quarter
    else if (u.val < 9 ∧ v.val = 9) ∨ (u.val = 10 ∧ v.val = 11) then half
    else zero

def main : IO Unit := do
  let input := MeasuredRescaleWire.encode graph weights
  let families := GuardedAlignedEdgeFamily.cuts graph weights
  let some first := families.head? |
    throw (IO.userError "the short family is empty")
  let nativeBudget := DefaultFamilySampler.tapeBudget families.length
  let bound := AddressedResidualDefaultTapeBudget.tapeBudget input.length
  unless families.length == 22 && nativeBudget == 25 && decide (nativeBudget ≤ bound) do
    throw (IO.userError "unexpected exact or source-length allocation")

  let tape := List.replicate bound true ++ [false,true]
  let reached := GuardedAlignedDefaultDraw.drawBits input tape
  let some ⟨21,some output⟩ := reached |
    throw (IO.userError "the sufficient tape did not return a cut")
  unless output.defaulted && output.remaining == (tape.drop nativeBudget,nativeBudget) &&
      output.bits.length == 441 && decide (output.writerWork ≤ MeasuredCorridorMaskOutput.budget 21) &&
      AddressedResidualDefaultReadback.decode 21 reached == some first &&
      checkDemandCut graph (RationalEdgeThresholds.demands graph weights) first do
    throw (IO.userError "the typed and literal default results or unread suffix disagree")
  IO.println s!"PASS static allocation {bound} covers the 25-bit default and retains the exact suffix through all 441 cut bits"

  let depleted := GuardedAlignedDefaultDraw.drawBits input (List.replicate 24 true)
  unless (match depleted with | some ⟨21,none⟩ => true | _ => false) &&
      (GuardedAlignedDefaultDraw.drawBits [] tape).isNone do
    throw (IO.userError "tape depletion and malformed input lost their distinction")
  IO.println "PASS tape depletion and malformed input retain distinct literal outcomes"
