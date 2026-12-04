import DirectedFlowCutGap.RationalEdgeThresholds
import DirectedFlowCutGap.BinaryVectorAccess

/-! Read and compare the actual stored binary fractions for the half-weight
recognizer. A leading low bit shifts the numerator, and the comparison
allows padded and unreduced fractions. -/
namespace DirectedFlowCutGap.HalfWeightScan

open scoped NNRat
open BinaryArithmetic (value)
open BinaryRational (Fraction decode StoredBounded)
open RationalEdgeThresholds (Weights)

abbrev Edge (n : ℕ) := Fin n × Fin n

/-- Test half weight by comparing twice the stored numerator against the
stored denominator. No rational normalization is used. -/
def isHalf (q : Fraction) : Bool × ℕ :=
  let result := BinaryArithmetic.compare (false :: q.num) q.den
  (result.equal, result.steps + 6)

theorem isHalf_value (q : Fraction) : (isHalf q).1 = true ↔ (decode q).value = 1 / 2 := by
  change (BinaryArithmetic.compare (false :: q.num) q.den).equal = true ↔ _
  rw [(BinaryArithmetic.compare_spec _ _).2.1]
  simp only [BinaryArithmetic.value, Bool.toNat_false, zero_add, RawNonnegativeRational.Code.value, decode]
  have denom : (value q.den : ℚ≥0) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  rw [div_eq_iff denom]
  constructor
  · intro h
    have shifted : (2 : ℚ≥0) * (value q.num : ℚ≥0) = (value q.den : ℚ≥0) := by exact_mod_cast h
    rw [← shifted]
    ring
  · intro h
    have shifted : (2 : ℚ≥0) * (value q.num : ℚ≥0) = (value q.den : ℚ≥0) := by rw [h]; ring
    exact_mod_cast shifted

theorem isHalf_paid {q : Fraction} {width : ℕ} (fits : StoredBounded q width) :
    (isHalf q).2 ≤ 16 * (width + 2) + 6 := by
  have comparison := (BinaryArithmetic.compare_spec (false :: q.num) q.den).2.2
  have lengths : max (false :: q.num).length q.den.length + 1 ≤ width + 2 := by
    simp only [List.length_cons]
    have num := fits.1
    have den := fits.2
    omega
  exact Nat.add_le_add_right (comparison.trans (Nat.mul_le_mul_left _ lengths)) _

/-- Check the supplied actual-arc list, stopping at the first non-half
weight. The modeled charge includes reached binary matrix reads and bit
comparisons. The caller provides the list of actual arcs. -/
def check {n : ℕ} (w : Weights n) : List (Edge n) → Bool × ℕ
  | [] => (true, 4)
  | e :: rest =>
    let read := BinaryVectorAccess.readMatrix w e.1 e.2
    let checked := isHalf read.1
    if checked.1 then
      let suffix := check w rest
      (suffix.1, read.2 + checked.2 + suffix.2 + 8)
    else (false, read.2 + checked.2 + 8)

theorem check_value {n : ℕ} (w : Weights n) (arcs : List (Edge n)) :
    (check w arcs).1 = true ↔ ∀ e ∈ arcs, (decode w[e.1.val][e.2.val]).value = 1 / 2 := by
  induction arcs with
  | nil => simp [check]
  | cons e rest ih =>
    rcases e with ⟨u,v⟩
    simp only [check, BinaryVectorAccess.readMatrix_value, List.mem_cons]
    split
    · rename_i half
      rw [ih]
      exact ⟨fun tail e member => member.elim (fun equal => equal ▸ (isHalf_value _).mp half) (tail e),
        fun all e member => all e (.inr member)⟩
    · rename_i nonhalf
      simp only [Bool.false_eq_true, false_iff]
      exact fun all => nonhalf ((isHalf_value _).mpr (all (u,v) (.inl rfl)))

/-- Polynomial budget for the reached guard with bounded source fields. -/
def checkBudget {R : Type*} [Semiring R] (entries indexWidth fieldWidth : R) : R :=
  entries * (2 * BinaryVectorAccess.budget indexWidth + (16 * (fieldWidth + 2) + 6) + 8) + 4

theorem check_paid {n fieldWidth : ℕ} (w : Weights n) (arcs : List (Edge n))
    (fits : ∀ e ∈ arcs, StoredBounded w[e.1.val][e.2.val] fieldWidth) :
    (check w arcs).2 ≤ checkBudget arcs.length n.size fieldWidth := by
  induction arcs with
  | nil => simp [check, checkBudget]
  | cons e rest ih =>
    let read := BinaryVectorAccess.readMatrix w e.1 e.2
    have readPaid := BinaryVectorAccess.readMatrix_paid w e.1 e.2 (le_refl n.size) (le_refl n.size)
    have testPaid : (isHalf read.1).2 ≤ 16 * (fieldWidth + 2) + 6 := isHalf_paid (by
      rw [show read.1 = w[e.1.val][e.2.val] from BinaryVectorAccess.readMatrix_value w _ _]
      exact fits e List.mem_cons_self)
    change (isHalf (BinaryVectorAccess.readMatrix w e.1 e.2).1).2 ≤ 16 * (fieldWidth + 2) + 6 at testPaid
    have suffix := ih (fun f member => fits f (List.mem_cons_of_mem _ member))
    simp only [check, List.length_cons, checkBudget, Nat.add_mul, Nat.one_mul] at suffix ⊢
    split <;> dsimp only <;> omega

end DirectedFlowCutGap.HalfWeightScan
