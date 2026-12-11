import DirectedFlowCutGap.MeasuredFallbackLooplessResidual

/-! Express the accepted or refused off-diagonal singleton entry's
recorded parser and certificate budget using only its source length. -/
namespace DirectedFlowCutGap.MeasuredLooplessLiteralBudget

open BinaryArithmetic (Bits)
open MeasuredFallbackLooplessResidual (drawWithParsingFee budget)

private theorem massWidth_le {n m width wider : Nat} (vertices : n ≤ m) (fit : width ≤ wider) :
    n*n*(MeasuredFallbackResidualScan.adjustedWidth n width+1)+1 ≤
      m*m*(MeasuredFallbackResidualScan.adjustedWidth m wider+1)+1 := by
  unfold MeasuredFallbackResidualScan.adjustedWidth MeasuredFallbackProcessedWeights.widthFor
  gcongr

theorem budget_mono {n m width wider : Nat} (vertices : n ≤ m) (fit : width ≤ wider) :
    budget n width ≤ budget m wider := by
  have original := MeasuredFallbackResidualMass.budget_mono vertices fit
  have table := MeasuredFallbackOffDiagonal.budget_mono vertices fit
  have residual := MeasuredFallbackResidualScan.budget_mono vertices fit
  have address := MeasuredFallbackSequentialMass.backend.budgetMono vertices fit
  have mass := massWidth_le vertices fit
  unfold budget
  gcongr
  exact mass

private theorem parser_mono {n m width : Nat} (vertices : n ≤ m) :
    MeasuredRescaleWire.unpackBudget n width ≤ MeasuredRescaleWire.unpackBudget m width := by
  change ChargedSourceAssembly.parseBudget width+(20*n*n+12*n+8)+5 ≤
    ChargedSourceAssembly.parseBudget width+(20*m*m+12*m+8)+5
  gcongr

def sourceBudget (length : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget length length+budget length (length+1)

theorem drawSource_paid (source tape : Bits) :
    (drawWithParsingFee source tape).2 ≤ sourceBudget source.length := by
  cases decoded : MeasuredRescaleWire.unpack source with
  | none =>
    rw [MeasuredFallbackLooplessResidual.drawWithParsingFee_invalid decoded]
    have parser := MeasuredRescaleWire.unpackPaid_paid source
    rw [MeasuredRescaleWire.unpackPaid_value,decoded,Option.map_none,Option.getD_none] at parser
    exact parser.trans ((parser_mono (Nat.zero_le source.length)).trans (Nat.le_add_right _ _))
  | some input =>
    rcases input with ⟨n,A,w⟩
    have vertices := (MeasuredRescaleWire.unpack_fields decoded).1
    exact (MeasuredFallbackLooplessResidual.drawWithParsingFee_paid decoded).trans
      (Nat.add_le_add (parser_mono vertices) (budget_mono vertices (Nat.le_refl _)))

end DirectedFlowCutGap.MeasuredLooplessLiteralBudget
