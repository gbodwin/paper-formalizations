import DirectedFlowCutGap.RowPreparedTrial
import DirectedFlowCutGap.AddressedResidualHopSourcePolynomial

/-! Bound just the corridor construction. The older charged graph
guard also pays for a path-span test after this step. -/
namespace DirectedFlowCutGap.RowPreparationBound

open AddressedResidualHopSourcePolynomial (tableEnvelope table_exact table_eval table_mono)

private def arrayCost {R : Type*} [Semiring R] (n : R) : R :=
  n^2+15*n+2

private def matrixCost {R : Type*} [Semiring R] (n row cell : R) : R :=
  n*(row+(n*cell+arrayCost n))+arrayCost n

private def lightCell {R : Type*} [Semiring R] (width : R) : R :=
  512*(width+1)^2+16*(2*width+1)+4

private def lightCost {R : Type*} [Semiring R] (n width : R) : R :=
  512*(width+7)^2 + matrixCost n 17 (18+lightCell (width+6))+3

private def comparisonCost {R : Type*} [Semiring R] (width : R) : R :=
  2048*(width+1)^2+2

private def demandCost {R : Type*} [Semiring R] (n width : R) : R :=
  let cell := 17+comparisonCost (n*(width+2)+1)
  let projection := n*(n*cell+arrayCost n+2)+arrayCost n
  tableEnvelope n width + projection + 3

private def reachCost {R : Type*} [Semiring R] (n : R) : R :=
  AddressedClosureRows.budget n+
    MeasuredDirectDemandMask.tableBudget n (MeasuredDirectDemandMask.comparisonCap n+21)+3

private def productCost {R : Type*} [Semiring R] (n : R) : R :=
  matrixCost n 2 16 + matrixCost n 9 (n*27+1) + matrixCost n 9 (n*27+1) +
    matrixCost n 17 17 + 6

private theorem reachCost_mono {n m : ℕ} (dim : n ≤ m) : reachCost n ≤ reachCost m := by
  unfold reachCost AddressedClosureRows.budget MeasuredDirectDemandMask.tableBudget
    MeasuredDirectDemandMask.comparisonCap BinaryArrayBatch.childCeiling
  have flagPack := AddressedFlagVector.packBudget_mono dim
  have flagRead := AddressedFlagVector.readBudget_mono dim
  change AddressedFlagVector.packBudget n+
    ClosedShortcutMatrix.budgetWithFlags n (n*AddressedFlagVector.packBudget n+(n^2+15*n+2))
      (AddressedFlagVector.readBudget n+8) (AddressedFlagVector.readBudget n) + 4 + _ + 3 ≤
    AddressedFlagVector.packBudget m+
    ClosedShortcutMatrix.budgetWithFlags m (m*AddressedFlagVector.packBudget m+(m^2+15*m+2))
      (AddressedFlagVector.readBudget m+8) (AddressedFlagVector.readBudget m) + 4 + _ + 3
  have rowsPack : n*AddressedFlagVector.packBudget n+(n^2+15*n+2) ≤
      m*AddressedFlagVector.packBudget m+(m^2+15*m+2) := by gcongr
  have closure := ClosedShortcutMatrix.budgetWithFlags_mono dim rowsPack
    (Nat.add_le_add_right flagRead 8) flagRead
  gcongr

def cost {R : Type*} [Semiring R] (n width : R) : R :=
  lightCost n width + demandCost n width + reachCost n + productCost n + 5

theorem cost_eq (n width : ℕ) :
    AddressedReflexiveCorridor.preparationRowsBudget n width = cost n width := by rfl

theorem cost_mono {n m width bound : ℕ} (dim : n ≤ m) (fields : width ≤ bound) :
    cost n width ≤ cost m bound := by
  have reachable := reachCost_mono dim
  have first := table_mono dim fields
  simp only [table_exact] at first
  dsimp only [cost,lightCost,lightCell,demandCost,productCost,comparisonCost,matrixCost,arrayCost]
  gcongr

open Polynomial in
noncomputable def overhead : Polynomial ℕ := X*(cost X X+2)

theorem overhead_eval (len : ℕ) : overhead.eval len = len*(cost len len+2) := by
  simp only [overhead,cost,lightCost,lightCell,demandCost,comparisonCost,table_eval,
    reachCost,AddressedClosureRows.budget_eval,MeasuredDirectDemandMask.tableBudget,
    MeasuredDirectDemandMask.comparisonCap,BinaryArrayBatch.childCeiling,productCost,matrixCost,arrayCost,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_X,
    Polynomial.eval_zero,Polynomial.eval_one]

end DirectedFlowCutGap.RowPreparationBound
