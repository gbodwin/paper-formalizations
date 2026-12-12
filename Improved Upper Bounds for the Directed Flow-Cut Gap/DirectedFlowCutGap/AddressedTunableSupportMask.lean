import DirectedFlowCutGap.AddressedOptimalPositiveSupport

/-! The positive support of the tunable reweighting depends only on
the original threshold comparison. Its exact reweighted fractions
are unnecessary for the support search. -/
namespace DirectedFlowCutGap.AddressedTunableSupportMask

open scoped NNReal NNRat
open BinaryArithmetic (Bits value addCanonical mulCanonical)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights weights)
open RationalTunableEdgeFamily (cutoff processed processed_value)

private def cutoffDenominator (vertices precision : Bits) : Bits × ℕ :=
  let successor := addCanonical precision [true]
  let product := mulCanonical vertices successor.1
  (product.1,successor.2+product.2+3)

def binaryCutoff (vertices precision : Bits) : Fraction × ℕ :=
  let den := cutoffDenominator vertices precision
  let built := BinaryRational.fromBits [true] den.1
  (built.1.getD BinaryRational.zero,den.2+built.2+3)

private theorem denominator_value (vertices precision : Bits) :
    value (cutoffDenominator vertices precision).1 = value vertices * (value precision+1) := by
  simp only [cutoffDenominator,(BinaryArithmetic.canonical_values _ _).2.1,
    (BinaryArithmetic.canonical_values _ _).1]
  rfl

theorem binaryCutoff_value (vertices precision : Bits) :
    (decode (binaryCutoff vertices precision).1).value = cutoff (value vertices) (value precision) := by
  let den := cutoffDenominator vertices precision
  change (decode ((BinaryRational.fromBits [true] den.1).1.getD BinaryRational.zero)).value = _
  cases built : (BinaryRational.fromBits [true] den.1).1 with
  | none =>
    have zero := (BinaryRational.fromBits_none [true] den.1).mp built
    change value (cutoffDenominator vertices precision).1 = 0 at zero
    rw [denominator_value] at zero
    have zeroQ : (value vertices : ℚ≥0) * ((value precision : ℚ≥0)+1) = 0 := by
      exact_mod_cast zero
    rw [Option.getD_none,BinaryRational.decode_zero,RawNonnegativeRational.Code.value_zero,cutoff,zeroQ,inv_zero]
  | some q =>
    obtain ⟨num,denominator⟩ := BinaryRational.fromBits_fields [true] den.1 built
    change ((value q.num : ℚ≥0) / (value q.den : ℚ≥0)) = _
    rw [num,denominator]
    change ((value [true] : ℚ≥0) / (value (cutoffDenominator vertices precision).1 : ℚ≥0)) = _
    rw [denominator_value]
    simp [cutoff, BinaryArithmetic.value, one_div]

def cutoffWidth (stored : ℕ) : ℕ := 2*stored+2

def cutoffBudget (stored : ℕ) : ℕ :=
  32*(stored+4) + 512*(cutoffWidth stored+1)^2 + 12*(cutoffWidth stored+1) + 6

theorem binaryCutoff_bounds (vertices precision : Bits) {stored : ℕ}
    (verticesFit : vertices.length ≤ stored) (precisionFits : precision.length ≤ stored) :
    StoredBounded (binaryCutoff vertices precision).1 (cutoffWidth stored) ∧
      (binaryCutoff vertices precision).2 ≤ cutoffBudget stored := by
  let successor := addCanonical precision [true]
  let den := cutoffDenominator vertices precision
  have precisionPadded : precision.length ≤ stored+2 := by omega
  have unitPadded : ([true] : Bits).length ≤ stored+2 := by simp
  have successorFits : successor.1.length ≤ stored+2 := by
    have raw := (BinaryArithmetic.add_spec false precision [true]).2.1
    have canonical := (BinaryArithmetic.trim_spec (BinaryArithmetic.add false precision [true]).1).2.2.1
    change successor.1.length ≤ _ at canonical
    have widest : max precision.length ([true] : Bits).length ≤ stored+1 :=
      max_le (precisionFits.trans (by omega)) (by simp)
    omega
  have denFits : den.1.length ≤ cutoffWidth stored := by
    change (mulCanonical vertices successor.1).1.length ≤ _
    rw [(BinaryArithmetic.canonical_values vertices successor.1).2.2.2]
    have raw := CandidateEnumeration.size_mul_le (value vertices) (value successor.1)
    have left := Nat.size_le.mpr (BinaryArithmetic.value_lt vertices)
    have right := Nat.size_le.mpr (BinaryArithmetic.value_lt successor.1)
    unfold cutoffWidth
    omega
  constructor
  · change StoredBounded ((BinaryRational.fromBits [true] den.1).1.getD BinaryRational.zero) _
    cases built : (BinaryRational.fromBits [true] den.1).1 with
    | none => simp [StoredBounded,BinaryRational.zero,cutoffWidth]
    | some q =>
      obtain ⟨num,denominator⟩ := BinaryRational.fromBits_fields [true] den.1 built
      change q.num.length ≤ cutoffWidth stored ∧ q.den.length ≤ cutoffWidth stored
      rw [num,denominator]
      exact ⟨by simp [cutoffWidth],denFits⟩
  · have sumPaid := (BinaryArithmetic.canonical_charges precisionPadded unitPadded).1
    have verticesPadded : vertices.length ≤ cutoffWidth stored := by unfold cutoffWidth; omega
    have successorPadded : successor.1.length ≤ cutoffWidth stored := by unfold cutoffWidth; omega
    have productPaid := (BinaryArithmetic.canonical_charges verticesPadded successorPadded).2
    have packed := (BinaryRational.fromBits_charge [true] den.1).trans
      (Nat.mul_le_mul_left 12 (Nat.add_le_add_right denFits 1))
    change successor.2 ≤ _ at sumPaid
    change (mulCanonical vertices successor.1).2 ≤ _ at productPaid
    change (successor.2+(mulCanonical vertices successor.1).2+3) +
      (BinaryRational.fromBits [true] den.1).2+3 ≤ _
    unfold cutoffBudget
    omega

private def row {n : ℕ} (limit : Fraction) (input : Vector Fraction n) :
    Vector Fraction n × ℕ :=
  EncodedRoundingInput.tabulate fun j =>
    let field := EncodedArrayStorage.readCallback input j
    let small := BinaryRational.le field.1 limit
    (if small.1 then BinaryRational.zero else BinaryRational.one, field.2+small.2+2)

def mark {n : ℕ} (limit : Fraction) (w : Weights n) : Weights n × ℕ :=
  EncodedRoundingInput.tabulate fun i =>
    let input := EncodedArrayStorage.readCallback w i
    let flags := row limit input.1
    (flags.1,input.2+flags.2+2)

private theorem mark_cell {n : ℕ} (limit : Fraction) (w : Weights n) (s t : Fin n) :
    (mark limit w).1[s.val][t.val] =
      if (BinaryRational.le w[s.val][t.val] limit).1 then BinaryRational.zero else BinaryRational.one := by
  simp only [mark,row,EncodedRoundingInput.tabulate_get,EncodedArrayStorage.readCallback]
  rfl

theorem mark_width {n : ℕ} (limit : Fraction) (w : Weights n) (s t : Fin n) :
    StoredBounded (mark limit w).1[s.val][t.val] 1 := by
  rw [mark_cell]
  split <;> simp [StoredBounded,BinaryRational.zero,BinaryRational.one]

theorem mark_positive_iff {n : ℕ} (limit : Fraction) (w : Weights n) (e : Fin n × Fin n) :
    0 < weights (mark limit w).1 e ↔ ((decode limit).value : ℝ≥0) < weights w e := by
  obtain ⟨s,t⟩ := e
  change 0 < ((decode ((mark limit w).1[s.val][t.val])).value : ℝ≥0) ↔
    ((decode limit).value : ℝ≥0) < ((decode w[s.val][t.val]).value : ℝ≥0)
  rw [mark_cell, NNRat.cast_lt]
  have tested : (BinaryRational.le w[s.val][t.val] limit).1 = true ↔
      (decode w[s.val][t.val]).value ≤ (decode limit).value := by
    rw [BinaryRational.le_decode,RawNonnegativeRational.Code.le_eq_true]
  by_cases small : (decode w[s.val][t.val]).value ≤ (decode limit).value
  · rw [ite_eq_left (tested.mpr small),BinaryRational.decode_zero,RawNonnegativeRational.Code.value_zero,
      NNRat.cast_zero]
    exact iff_of_false (lt_irrefl (0 : ℝ≥0)) (not_lt_of_ge small)
  · rw [ite_eq_right (fun h => small (tested.mp h)),BinaryRational.decode_one,RawNonnegativeRational.Code.value_one,
      NNRat.cast_one]
    exact iff_of_true (zero_lt_one : (0 : ℝ≥0) < 1) (lt_of_not_ge small)

theorem mark_processed_support {n : ℕ} (vertices precision : Bits) (w : Weights n)
    (dimension : value vertices = n) (positive : 0 < value precision) (e : Fin n × Fin n) :
    0 < weights (mark (binaryCutoff vertices precision).1 w).1 e ↔
      0 < weights (processed (value precision) w) e := by
  rw [mark_positive_iff,binaryCutoff_value,dimension,processed_value]
  simp only [cutoff, ExactFlowCutGap.budgetReweight, NNRat.cast_inv, NNRat.cast_mul,
    NNRat.cast_add, NNRat.cast_natCast, NNRat.cast_one]
  by_cases small : weights w e ≤ ((n : ℝ≥0) * ((value precision : ℝ≥0)+1))⁻¹
  · rw [ite_eq_left small]
    exact iff_of_false (not_lt_of_ge small) (lt_irrefl (0 : ℝ≥0))
  · rw [ite_eq_right small]
    have scalePositive : 0 < ExactFlowCutGap.budgetScale (value precision) := by
      have precisionPositive : (0 : ℝ≥0) < (value precision : ℝ≥0) := by exact_mod_cast positive
      unfold ExactFlowCutGap.budgetScale
      positivity
    have weightPositive : 0 < weights w e := zero_le.trans_lt (lt_of_not_ge small)
    exact iff_of_true (lt_of_not_ge small) (mul_pos scalePositive weightPositive)

private def rowBudget (n width : ℕ) : ℕ :=
  n*(9 + 2048*(width+1)^2) + EncodedRoundingInput.arrayBound n

def markBudget (n width : ℕ) : ℕ :=
  n*(9 + rowBudget n width) + EncodedRoundingInput.arrayBound n

private theorem row_paid {n width : ℕ} (limit : Fraction) (input : Vector Fraction n)
    (limitFits : StoredBounded limit width)
    (inputFits : ∀ t : Fin n, StoredBounded input[t.val] width) :
    (row limit input).2 ≤ rowBudget n width := by
  unfold row rowBudget
  apply EncodedRoundingInput.tabulate_bound
  intro t
  have comparison := BinaryRational.le_charge (inputFits t) limitFits
  change 7 + (BinaryRational.le input[t.val] limit).2 + 2 ≤ _
  omega

theorem mark_paid {n width : ℕ} (limit : Fraction) (w : Weights n)
    (limitFits : StoredBounded limit width)
    (inputFits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (mark limit w).2 ≤ markBudget n width := by
  unfold mark markBudget
  apply EncodedRoundingInput.tabulate_bound
  intro s
  have rowPaid := row_paid limit w[s.val] limitFits (inputFits s)
  change 7 + (row limit w[s.val]).2 + 2 ≤ _
  omega

def build {n : ℕ} (vertices precision : Bits) (w : Weights n) : Weights n × ℕ :=
  let threshold := binaryCutoff vertices precision
  let support := mark threshold.1 w
  (support.1,threshold.2+support.2+3)

theorem build_positive_iff {n : ℕ} (vertices precision : Bits) (w : Weights n)
    (dimension : value vertices = n) (positive : 0 < value precision) (e : Fin n × Fin n) :
    0 < weights (build vertices precision w).1 e ↔ 0 < weights (processed (value precision) w) e :=
  mark_processed_support vertices precision w dimension positive e

theorem build_paid {n width : ℕ} (vertices precision : Bits) (w : Weights n)
    (verticesFit : vertices.length ≤ width) (precisionFits : precision.length ≤ width)
    (inputFits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (build vertices precision w).2 ≤ cutoffBudget width + markBudget n (cutoffWidth width) + 3 := by
  obtain ⟨limitFits,cutoffPaid⟩ := binaryCutoff_bounds vertices precision verticesFit precisionFits
  have padded : width ≤ cutoffWidth width := by unfold cutoffWidth; omega
  have tablePaid := mark_paid _ w limitFits fun s t =>
    BinaryFractionalWalkBounds.stored_mono (inputFits s t) padded
  exact Nat.add_le_add_right (Nat.add_le_add cutoffPaid tablePaid) 3

theorem build_width {n : ℕ} (vertices precision : Bits) (w : Weights n) (s t : Fin n) :
    StoredBounded (build vertices precision w).1[s.val][t.val] 1 :=
  mark_width (binaryCutoff vertices precision).1 w s t

end DirectedFlowCutGap.AddressedTunableSupportMask
