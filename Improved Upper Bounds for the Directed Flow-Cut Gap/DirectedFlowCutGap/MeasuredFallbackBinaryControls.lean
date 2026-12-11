import DirectedFlowCutGap.MeasuredFallbackLight
import DirectedFlowCutGap.RationalDemandLightFamily

/-! Build the original fallback controls with binary arithmetic. -/
namespace DirectedFlowCutGap.MeasuredFallbackBinaryControls

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalDemandLightFamily
  (binaryLightCutoffWithWork binaryLightCutoff_value binaryLightCutoff_width_and_work binaryLightCutoffBudget
    cutoffInputWidth priceParameters priceParameters_value priceParameters_paid storedPriceParameterBudget)

structure Parameters where
  cutoff : Fraction
  rate : Fraction
  step : Fraction
  work : Nat

def parameters (k factor : Nat) : Parameters :=
  let cutoff := binaryLightCutoffWithWork k factor
  let updates := priceParameters k factor
  ⟨cutoff.1,updates.1.1,updates.1.2,cutoff.2+updates.2⟩

theorem parameters_value (k factor : Nat) :
    let result := parameters k factor
    (decode result.cutoff).value = RationalOriginalEdgeFamily.floor k (factor : ℚ≥0) ∧
      (decode result.rate).value = 2*(factor : ℚ≥0) ∧
      (decode result.step).value = RationalOriginalEdgeFamily.scale k :=
  ⟨binaryLightCutoff_value k factor,priceParameters_value k factor⟩

def parameterBudget (width : Nat) : Nat :=
  binaryLightCutoffBudget width+storedPriceParameterBudget width

theorem parameters_paid (k factor : Nat) :
    let width := cutoffInputWidth k factor
    let result := parameters k factor
    StoredBounded result.cutoff (3*width+1) ∧ StoredBounded result.rate (3*width+1) ∧
      StoredBounded result.step (3*width+1) ∧ result.work ≤ parameterBudget width := by
  obtain ⟨cutoffFit, cutoffFee⟩ := binaryLightCutoff_width_and_work k factor
  obtain ⟨rateFit, stepFit, priceFee⟩ := priceParameters_paid k factor
  exact ⟨cutoffFit,BinaryFractionalWalkBounds.stored_mono rateFit (by omega),
    BinaryFractionalWalkBounds.stored_mono stepFit (by omega),Nat.add_le_add cutoffFee priceFee⟩

def choose {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) : Nat × Nat :=
  let factorBits := BinaryRawRational.encode (RawNonnegativeRational.Code.ofNat factor)
  let cutoff := binaryLightCutoffWithWork n factor
  let chosen := MeasuredFallbackLight.choose A w factorBits.1 cutoff.1
  (chosen.1,factorBits.2+cutoff.2+chosen.2)

theorem choose_value {n : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat) :
    (choose A w factor).1 = RationalOriginalEdgeFamily.chooseScale A w (factor : ℚ≥0) := by
  simp only [choose]
  let word := (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNat factor)).1
  have value : (decode word).value = (factor : ℚ≥0) := by simp [word]
  rw [MeasuredFallbackLight.choose_value A w word _ (by rw [value]; exact binaryLightCutoff_value n factor),value]

def chooseBudget (n width : Nat) : Nat :=
  40*(width+2)^2+binaryLightCutoffBudget width+MeasuredFallbackLight.chooseBudget n width

theorem choose_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (factor : Nat)
    (control : 3*cutoffInputWidth n factor+1 ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (choose A w factor).2 ≤ chooseBudget n width := by
  have positive : 1 ≤ width := (Nat.le_add_left 1 _).trans control
  have base : cutoffInputWidth n factor ≤ width := by omega
  have factorWidth : factor.size+1 ≤ width := by
    unfold cutoffInputWidth at control
    omega
  have natFit : (RawNonnegativeRational.Code.ofNat factor).Bounded factor.size :=
    ⟨(Nat.lt_size_self factor).le,Nat.one_le_two_pow⟩
  obtain ⟨cutoffFit,cutoffFee⟩ := binaryLightCutoff_width_and_work n factor
  have factorSmall : factor.size ≤ width := (Nat.le_succ _).trans factorWidth
  have encodeFee := (BinaryRawRational.encode_paid natFit).trans
    (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left (Nat.add_le_add_right factorSmall 2) 2))
  have stepMono {a b : Nat} (h : a ≤ b) : BinaryRawRational.budget a ≤ BinaryRawRational.budget b :=
    Nat.mul_le_mul_left 8192 (Nat.pow_le_pow_left (Nat.add_le_add_right h 3) 2)
  have twice := Nat.mul_le_mul_left 2 base
  have triple := Nat.mul_le_mul_left 3 base
  have word := Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left (Nat.add_le_add_right triple 2) 2)
  have cutoffMono : binaryLightCutoffBudget (cutoffInputWidth n factor) ≤ binaryLightCutoffBudget width := by
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (stepMono base) (stepMono twice)) (stepMono triple)) word) 6
  have cutoffPaid := cutoffFee.trans cutoffMono
  exact Nat.add_le_add (Nat.add_le_add encodeFee cutoffPaid) (MeasuredFallbackLight.choose_paid A w _ _ positive fit
    (BinaryFractionalWalkBounds.stored_mono (BinaryRawRational.encode_width natFit) factorWidth)
    (BinaryFractionalWalkBounds.stored_mono cutoffFit control))

end DirectedFlowCutGap.MeasuredFallbackBinaryControls
