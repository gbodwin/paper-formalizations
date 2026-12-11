import DirectedFlowCutGap.MeasuredFallbackCoordinateReads
import DirectedFlowCutGap.MachineRowMajorMaskRead

/-! Read the original adjacency, rational weight and packed cut mask
through checked binary indices while assembling a trial. -/
namespace DirectedFlowCutGap.MachineTrialAccess

open BinaryRational (Fraction zero)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)

def weight {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) : Fraction × ℕ :=
  let present := BinaryVectorAccess.readMatrix A e.1 e.2
  if present.1 then
    let stored := BinaryVectorAccess.readMatrix w e.1 e.2
    (stored.1,present.2+stored.2+2)
  else (zero,present.2+2)

theorem weight_words {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    (weight A w e).1 = MeasuredUnitBudgetPreparation.arcFraction A w e := by
  simp only [weight,BinaryVectorAccess.readMatrix_value,MeasuredUnitBudgetPreparation.arcFraction]
  split <;> rfl

def weightBudget (width : ℕ) : ℕ := 4*BinaryVectorAccess.budget width+2

theorem weightBudget_mono {a b : ℕ} (fits : a ≤ b) : weightBudget a ≤ weightBudget b := by
  unfold weightBudget BinaryVectorAccess.budget
  gcongr

theorem weight_paid {n width : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) (fits : n.size ≤ width) :
    (weight A w e).2 ≤ weightBudget width := by
  have present := BinaryVectorAccess.readMatrix_paid A e.1 e.2 fits fits
  have stored := BinaryVectorAccess.readMatrix_paid w e.1 e.2 fits fits
  simp only [weight,weightBudget]
  split <;> omega

def access {n : ℕ} (A : Adjacency n) (w : Weights n) : MeasuredFallbackTrialRows.Access A w where
  weight := weight A w
  flag := MachineRowMajorMaskRead.read
  weightBudget := weightBudget n.size
  flagBudget := MachineRowMajorMaskRead.budget n.size
  weight_words := weight_words A w
  flag_words := MachineRowMajorMaskRead.read_value
  weight_paid := fun e => weight_paid A w e (Nat.le_refl _)
  flag_paid := fun mask e => MachineRowMajorMaskRead.read_paid mask e (Nat.le_refl _)

theorem recordedWeight_le (width : ℕ) : 0 ≤ weightBudget width := Nat.zero_le _

theorem recordedFlag_le (width : ℕ) : 7 ≤ MachineRowMajorMaskRead.budget width := by
  have first : 1 ≤ width+1 := by omega
  have squared := Nat.pow_le_pow_left first 2
  have charge := Nat.mul_le_mul_left 48 squared
  unfold MachineRowMajorMaskRead.budget
  omega

end DirectedFlowCutGap.MachineTrialAccess
