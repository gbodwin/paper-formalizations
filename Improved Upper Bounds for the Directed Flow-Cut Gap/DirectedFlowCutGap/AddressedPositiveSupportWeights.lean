import DirectedFlowCutGap.RationalPositiveSupportSearch
import DirectedFlowCutGap.EncodedRoundingInput

/-! Materialize the zero or one distances' input costs with charged
array reads, numerator scans and row allocation. -/
namespace DirectedFlowCutGap.AddressedPositiveSupportWeights

open scoped NNReal NNRat
open RationalEdgeThresholds (Weights weights)
open BinaryRational (Fraction StoredBounded)

private def encodeRow {n : ℕ} (row : Vector Fraction n) : Vector Fraction n × ℕ :=
  EncodedRoundingInput.tabulate fun t =>
    let entry := EncodedArrayStorage.readCallback row t
    let tested := BinaryArithmetic.isZero entry.1.num
    (if tested.1 then BinaryRational.zero else BinaryRational.one, entry.2 + tested.2 + 2)

def prepare {n : ℕ} (q : Weights n) : Weights n × ℕ :=
  EncodedRoundingInput.tabulate fun s =>
    let entry := EncodedArrayStorage.readCallback q s
    let row := encodeRow entry.1
    (row.1, entry.2 + row.2 + 2)

private theorem prepare_cell {n : ℕ} (q : Weights n) (s t : Fin n) :
    (prepare q).1[s.val][t.val] =
      if (BinaryArithmetic.isZero q[s.val][t.val].num).1 then BinaryRational.zero else BinaryRational.one := by
  simp only [prepare, encodeRow, EncodedRoundingInput.tabulate_get, EncodedArrayStorage.readCallback]
  rfl

theorem preparedWeight_stored {n : ℕ} (q : Weights n) (s t : Fin n) :
    StoredBounded (prepare q).1[s.val][t.val] 1 := by
  rw [prepare_cell]
  split <;> simp [StoredBounded,BinaryRational.zero,BinaryRational.one]

noncomputable def metric {n : ℕ} (q : Weights n) (e : Fin n × Fin n) : ℝ≥0 :=
  if 0 < weights q e then 1 else 0

theorem prepare_value {n : ℕ} (q : Weights n) : weights (prepare q).1 = metric q := by
  funext e
  have zero : (BinaryArithmetic.isZero q[e.1.val][e.2.val].num).1 = true ↔ weights q e = 0 := by
    rw [(BinaryArithmetic.isZero_spec _).1]
    change BinaryArithmetic.value q[e.1.val][e.2.val].num = 0 ↔
      (((BinaryRational.decode q[e.1.val][e.2.val]).value : ℝ≥0) = 0)
    rw [← NNRat.cast_zero (α := ℝ≥0), NNRat.cast_inj, RawNonnegativeRational.Code.value_eq_zero]
    rfl
  change (((BinaryRational.decode (prepare q).1[e.1.val][e.2.val]).value : ℝ≥0)) = _
  rw [prepare_cell]
  by_cases empty : (BinaryArithmetic.isZero q[e.1.val][e.2.val].num).1 = true
  · have weightZero := zero.mp empty
    simp [empty,metric,weightZero]
  · have weightPositive : 0 < weights q e := pos_iff_ne_zero.mpr ((not_congr zero).mp empty)
    simp [empty,metric,weightPositive]

private def rowBudget (n width : ℕ) : ℕ :=
  n * (9 + 4*(width+1)) + EncodedRoundingInput.arrayBound n

def budget (n width : ℕ) : ℕ :=
  n * (9 + rowBudget n width) + EncodedRoundingInput.arrayBound n

private theorem row_paid {n width : ℕ} (row : Vector Fraction n)
    (bounded : ∀ t : Fin n, row[t.val].num.length ≤ width) :
    (encodeRow row).2 ≤ rowBudget n width := by
  unfold encodeRow rowBudget
  apply EncodedRoundingInput.tabulate_bound
  intro t
  dsimp only [EncodedArrayStorage.readCallback]
  have scan := (BinaryArithmetic.isZero_spec row[t.val].num).2.trans
    (Nat.mul_le_mul_left 4 (Nat.succ_le_succ (bounded t)))
  omega

theorem prepare_paid {n width : ℕ} (q : Weights n)
    (bounded : ∀ s t : Fin n, q[s.val][t.val].num.length ≤ width) :
    (prepare q).2 ≤ budget n width := by
  unfold prepare budget
  apply EncodedRoundingInput.tabulate_bound
  intro s
  dsimp only [EncodedArrayStorage.readCallback]
  have row := row_paid q[s.val] (bounded s)
  omega

end DirectedFlowCutGap.AddressedPositiveSupportWeights
