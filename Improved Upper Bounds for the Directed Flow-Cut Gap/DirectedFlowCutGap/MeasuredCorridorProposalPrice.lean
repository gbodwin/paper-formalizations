import DirectedFlowCutGap.RationalCheckedCorridorOracle
import DirectedFlowCutGap.BinaryEdgeFamilyArithmetic
import DirectedFlowCutGap.DirectDemandWire

/-! Evaluate the exact rational price test on canonical query words using
two binary sum-of-products scans, a factor multiplication and comparison. -/
namespace DirectedFlowCutGap.MeasuredCorridorProposalPrice

open scoped NNRat BigOperators
open RawNonnegativeRational (Code)
open RationalExactEdgeOracle (Edge)
open BinaryEdgeFamilyArithmetic (Row read Fits sums sums_bounds sums_objective sums_paid sumBudget)
open BinaryVertexReductionArithmetic (batch batch_value batch_paid)
open NNRatStoredBounds (Bounded)

private def row {n : ℕ} (q : Edge n → ℚ≥0) : Row n × ℕ :=
  batch fun i => (Code.ofNNRat (q (finProdFinEquiv.symm i)),4)

private theorem row_value {n : ℕ} (q : Edge n → ℚ≥0) (e : Edge n) :
    (read (row q).1 e).value = q e := by
  simp only [row,BinaryEdgeFamilyArithmetic.read,batch_value,Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply,Code.value_ofNNRat]

private theorem row_fits {n B : ℕ} {q : Edge n → ℚ≥0} (fits : ∀ e, Bounded (q e) B) :
    Fits (row q).1 B := by
  intro i
  simp only [row,batch_value,Vector.getElem_ofFn,Fin.eta]
  exact fits _

private def rowBudget (n : ℕ) : ℕ := n*n*4+8*(n*n)+4

private theorem row_paid {n : ℕ} (q : Edge n → ℚ≥0) : (row q).2 ≤ rowBudget n :=
  batch_paid _ (fun _ => le_rfl)

private def indicator {n : ℕ} (mask : BinaryFractionalWalkOracle.Adjacency n) (e : Edge n) : ℚ≥0 :=
  if mask[e.1.val][e.2.val] then 1 else 0

def check {n : ℕ} (w c : Edge n → ℚ≥0) (factor : ℕ)
    (mask : BinaryFractionalWalkOracle.Adjacency n) : Bool × ℕ :=
  let weights := row w
  let prices := row c
  let picked := row (indicator mask)
  let left := sums picked.1 prices.1
  let right := sums weights.1 prices.1
  let scaled := BinaryRawRational.mul (Code.ofNat factor) right.1.objective
  let result := BinaryRawRational.le left.1.objective scaled.1
  (result.1,weights.2+prices.2+picked.2+left.2+right.2+scaled.2+result.2+6)

theorem check_value {n : ℕ} (w c : Edge n → ℚ≥0) (factor : ℕ) (X : Finset (Edge n)) :
    (check w c factor (DirectDemandWire.mask X)).1 = decide ((∑ e ∈ X,c e) ≤ (factor : ℚ≥0)*∑ e,c e*w e) := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,BinaryRawRational.le_value,Code.le_eq_true,BinaryRawRational.mul_value,
    Code.value_mul,Code.value_ofNat,sums_objective,row_value,decide_eq_true_eq]
  have left : (∑ e, c e * indicator (DirectDemandWire.mask X) e) = ∑ e ∈ X, c e := by
    simp only [indicator,DirectDemandWire.mask,Vector.getElem_ofFn,Fin.eta,decide_eq_true_eq,mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    simp
  rw [left]

def width (n B : ℕ) : ℕ := B+n*n*(2*B+1)

def budget (n B : ℕ) : ℕ :=
  3*rowBudget n + 2*sumBudget n B + 2*BinaryRawRational.budget (width n B) + 6

attribute [local irreducible] sums BinaryRawRational.mul BinaryRawRational.le in
theorem check_paid {n B : ℕ} (w c : Edge n → ℚ≥0) (factor : ℕ)
    (mask : BinaryFractionalWalkOracle.Adjacency n)
    (weightsFit : ∀ e, Bounded (w e) B) (pricesFit : ∀ e, Bounded (c e) B)
    (factorFit : factor.size ≤ B) :
    (check w c factor mask).2 ≤ budget n B := by
  have selected : ∀ e, Bounded (indicator mask e) B := by
    intro e
    unfold indicator
    split
    · exact NNRatStoredBounds.mono NNRatStoredBounds.one_bounded (Nat.zero_le _)
    · exact NNRatStoredBounds.mono NNRatStoredBounds.zero_bounded (Nat.zero_le _)
  have stored : (Code.ofNat factor).Bounded B :=
    ⟨Nat.le_of_lt (Nat.size_le.mp factorFit),Nat.one_le_two_pow⟩
  have left := (sums_bounds _ _ (row_fits selected) (row_fits pricesFit)).2
  have right := (sums_bounds _ _ (row_fits weightsFit) (row_fits pricesFit)).2
  have rightFit := Code.bounded_mono right (Nat.le_add_left _ B)
  have leftFit := Code.bounded_mono left (Nat.le_add_left _ B)
  let scaled := BinaryRawRational.mul (Code.ofNat factor) (sums (row w).1 (row c).1).1.objective
  have scaledFit : scaled.1.Bounded (width n B) := by
    simp only [scaled,BinaryRawRational.mul_value]
    exact Code.bounded_mul stored right
  have scaledFee : scaled.2 ≤ BinaryRawRational.budget (width n B) :=
    BinaryRawRational.mul_paid (Code.bounded_mono stored (Nat.le_add_right ..)) rightFit
  have compared := BinaryRawRational.le_paid leftFit scaledFit
  have lhs := sums_paid _ _ (row_fits selected) (row_fits pricesFit)
  have rhs := sums_paid _ _ (row_fits weightsFit) (row_fits pricesFit)
  have wx := row_paid w
  have cx := row_paid c
  have ix := row_paid (indicator mask)
  change _ ≤ BinaryRawRational.budget (width n B) at compared
  simp only [check,budget]
  dsimp only [scaled] at scaledFee compared
  omega

end DirectedFlowCutGap.MeasuredCorridorProposalPrice
