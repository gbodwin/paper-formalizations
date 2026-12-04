import DirectedFlowCutGap.RationalCheckedCorridorFamily
import DirectedFlowCutGap.MeasuredUnitBudgetPreparation

/-! Classify the original mass with stored binary comparisons. The factor is
only a proved lower bound. The Boolean shortcut tests sufficient conditions
for the deterministic paid cut. -/
namespace DirectedFlowCutGap.MeasuredCertifiedPaidFactor

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open BinaryRational (StoredBounded)
open RationalCheckedCorridorFamily (lowerFactor)

def prepare {n : ℕ} (A : Adjacency n) (w : Weights n) : (ℕ × Bool) × ℕ :=
  let mass := MeasuredUnitBudgetPreparation.arcMass A w
  let lower := BinaryRational.le BinaryRational.one mass.1
  let upper := BinaryRational.le mass.1 BinaryRational.one
  let factor := if decide (4 ≤ n) && !upper.1 then 2 else if decide (2 ≤ n) && lower.1 then 1 else 0
  let shortcut := !lower.1 || decide (n-1 ≤ 8 * factor)
  ((factor, shortcut), mass.2 + lower.2 + upper.2 + 20*n*n + 12*n + 12)

theorem prepare_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (prepare A w).1 = (lowerFactor n (originalTotal A w),
      decide (originalTotal A w < 1 ∨ n-1 ≤ 8 * lowerFactor n (originalTotal A w))) := by
  let mass := (MeasuredUnitBudgetPreparation.arcMass A w).1
  have lower : (BinaryRational.le BinaryRational.one mass).1 = decide (1 ≤ originalTotal A w) := by
    apply Bool.eq_iff_iff.mpr
    simp only [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true, BinaryRational.decode_one,
      RawNonnegativeRational.Code.value_one, decide_eq_true_eq, mass, MeasuredUnitBudgetPreparation.arcMass_value]
  have upper : (BinaryRational.le mass BinaryRational.one).1 = decide (originalTotal A w ≤ 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true, BinaryRational.decode_one,
      RawNonnegativeRational.Code.value_one, decide_eq_true_eq, mass, MeasuredUnitBudgetPreparation.arcMass_value]
  unfold prepare lowerFactor
  dsimp only
  change ((if decide (4 ≤ n) && !(BinaryRational.le mass BinaryRational.one).1 then 2
      else if decide (2 ≤ n) && (BinaryRational.le BinaryRational.one mass).1 then 1 else 0), _) = _
  rw [lower, upper]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_le]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_le]

def budget (n width : ℕ) : ℕ :=
  BinaryFractionalRows.sumBound (n*n) width + 4096*(n*n*(width+1)+2)^2 + 20*n*n + 12*n + 12

theorem prepare_paid {n width : ℕ} (A : Adjacency n) (w : Weights n) (positive : 1 ≤ width)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) : (prepare A w).2 ≤ budget n width := by
  obtain ⟨mass, cost⟩ := MeasuredUnitBudgetPreparation.arcMass_bounds A w positive (fun e => fit e.1 e.2)
  have one : StoredBounded BinaryRational.one (n*n*(width+1)+1) :=
    BinaryFractionalWalkBounds.stored_mono (by simp [StoredBounded, BinaryRational.one] :
      StoredBounded BinaryRational.one 1) (by omega)
  have lower := BinaryRational.le_charge one mass
  have upper := BinaryRational.le_charge mass one
  rw [show n*n*(width+1)+1+1 = n*n*(width+1)+2 by omega] at lower upper
  change (MeasuredUnitBudgetPreparation.arcMass A w).2 +
    (BinaryRational.le BinaryRational.one (MeasuredUnitBudgetPreparation.arcMass A w).1).2 +
    (BinaryRational.le (MeasuredUnitBudgetPreparation.arcMass A w).1 BinaryRational.one).2 +
      20 * n * n + 12 * n + 12 ≤ _
  unfold budget
  omega

end DirectedFlowCutGap.MeasuredCertifiedPaidFactor
