import DirectedFlowCutGap.MachineCanonicalWordArithmetic
import DirectedFlowCutGap.MachineNaturalCompare
import DirectedFlowCutGap.BinaryRational

/-! Divide nonnegative rational words using an addressed numerator test
and two addressed canonical products. -/
namespace DirectedFlowCutGap.MachineCanonicalRationalArithmetic

open BinaryArithmetic (value)
open BinaryRational (Fraction StoredBounded)
open MachineCanonicalWordArithmetic (product productBudget product_spec productBudget_mono)

private def zero (b : Fraction) := MachineNaturalCompare.runWords b.num []

private theorem zero_flag (b : Fraction) : (zero b).1 = (BinaryArithmetic.isZero b.num).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [zero,(MachineNaturalCompare.runWords_spec _ _).1,(BinaryArithmetic.lessEqual_spec _ _).1,
    (BinaryArithmetic.isZero_spec _).1]
  change value b.num ≤ 0 ↔ value b.num = 0
  omega

def div (a b : Fraction) : Fraction × ℕ :=
  let checked := zero b
  if checkedZero : checked.1 then (BinaryRational.zero,checked.2+4) else
    let num := product a.num b.den
    let den := product a.den b.num
    (⟨num.1,den.1,by
      change 0 < value (product a.den b.num).1
      rw [(product_spec _ _).1,(BinaryArithmetic.canonical_values _ _).2.1]
      apply Nat.mul_pos a.den_pos
      exact Nat.pos_of_ne_zero (fun h => checkedZero ((zero_flag b).trans ((BinaryArithmetic.isZero_spec _).1.mpr h)))⟩,
      checked.2+num.2+den.2+12)

theorem div_words (a b : Fraction) : (div a b).1 = (BinaryRational.div a b).1 := by
  have same := zero_flag b
  unfold div BinaryRational.div
  dsimp only
  simp only [same]
  split
  · rfl
  · simp only [(product_spec _ _).1]

theorem div_width {a b : Fraction} {leftWidth rightWidth : ℕ}
    (leftFit : StoredBounded a leftWidth) (rightFit : StoredBounded b rightWidth) :
    StoredBounded (div a b).1 (leftWidth+rightWidth+1) := by
  have decoded (q : Fraction) (w : ℕ) (fit : StoredBounded q w) : (BinaryRational.decode q).Bounded w :=
    ⟨(BinaryArithmetic.value_lt q.num).le.trans (Nat.pow_le_pow_right (by decide) fit.1),
      (BinaryArithmetic.value_lt q.den).le.trans (Nat.pow_le_pow_right (by decide) fit.2)⟩
  rw [div_words]
  exact BinaryRational.div_stored_bounded (decoded a leftWidth leftFit) (decoded b rightWidth rightFit)

def divBudget (width : ℕ) : ℕ :=
  MachineNaturalCompare.wordBudget width+2*productBudget (2*width)+12

theorem div_paid {a b : Fraction} {width : ℕ}
    (leftFit : StoredBounded a width) (rightFit : StoredBounded b width) :
    (div a b).2 ≤ divBudget width := by
  have checked : (zero b).2 ≤ MachineNaturalCompare.wordBudget width :=
    (MachineNaturalCompare.runWords_spec b.num []).2.trans
      (MachineNaturalCompare.wordBudget_mono (by simpa only [List.length_nil,add_zero] using rightFit.1))
  have numerator := (product_spec a.num b.den).2.trans (productBudget_mono (Nat.add_le_add leftFit.1 rightFit.2))
  have denominator := (product_spec a.den b.num).2.trans (productBudget_mono (Nat.add_le_add leftFit.2 rightFit.1))
  unfold div
  dsimp only
  split <;> dsimp only <;> unfold divBudget <;> simp only [Nat.two_mul] <;> omega

end DirectedFlowCutGap.MachineCanonicalRationalArithmetic
