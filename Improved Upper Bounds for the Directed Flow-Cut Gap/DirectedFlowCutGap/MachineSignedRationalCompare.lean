import DirectedFlowCutGap.MachineRationalCrossCompare
import DirectedFlowCutGap.MeasuredSignedRational

/-! Compare signed rational words with the addressed multiplication and
comparison tables. Opposite signs avoid multiplication and check for zero
only when the negative left operand could be a signed zero. -/
namespace DirectedFlowCutGap.MachineSignedRationalCompare

open BinaryArithmetic (value)
open MeasuredSignedRational (SignedFraction decode)

private def compareMagnitudes (a b : SignedFraction) : (Bool × Bool) × ℕ :=
  MachineRationalCrossCompare.runWords a.fields.num a.fields.den b.fields.num b.fields.den

private def checkZero (a : SignedFraction) : Bool × ℕ := MachineNaturalCompare.runWords a.fields.num []

def less (a b : SignedFraction) : Bool × ℕ :=
  if a.negative then
    if b.negative then
      let seen := compareMagnitudes a b
      (!seen.1.1,seen.2+4)
    else
      let left := checkZero a
      let right := checkZero b
      (!(left.1 && right.1),left.2+right.2+4)
  else
    if b.negative then (false,4)
    else
      let seen := compareMagnitudes a b
      (!seen.1.2,seen.2+4)

private def magnitude (a : SignedFraction) : ℚ := (value a.fields.num : ℚ)/value a.fields.den

private theorem decode_eq (a : SignedFraction) : decode a = if a.negative then -magnitude a else magnitude a := by
  cases sign : a.negative <;> simp [decode,BinarySigned.decode,sign,magnitude,neg_div]

private theorem denom_pos (a : SignedFraction) : (0 : ℚ) < value a.fields.den := by exact_mod_cast a.fields.den_pos

private theorem magnitude_nonnegative (a : SignedFraction) : 0 ≤ magnitude a := by
  unfold magnitude
  positivity

private theorem checkZero_value (a : SignedFraction) : (checkZero a).1 = true ↔ magnitude a = 0 := by
  have check : (checkZero a).1 = true ↔ value a.fields.num = 0 := by
    rw [checkZero,(MachineNaturalCompare.runWords_spec _ _).1,(BinaryArithmetic.lessEqual_spec _ _).1]
    change value a.fields.num ≤ 0 ↔ value a.fields.num = 0
    omega
  refine check.trans ⟨?_,?_⟩
  · intro zero
    simp [magnitude,zero]
  · intro zero
    by_contra! notZero
    have pos : (0 : ℚ) < value a.fields.num := by exact_mod_cast Nat.pos_of_ne_zero notZero
    exact (ne_of_gt (div_pos pos (denom_pos a))) zero

private theorem magnitudes_le (a b : SignedFraction) :
    magnitude a ≤ magnitude b ↔ value a.fields.num * value b.fields.den ≤ value b.fields.num * value a.fields.den := by
  unfold magnitude
  rw [div_le_div_iff₀ (denom_pos a) (denom_pos b)]
  simp only [← Nat.cast_mul,Nat.cast_le]

private theorem invertFlag {f : Bool} {P : Prop} (flag : f = true ↔ P) : (!f) = true ↔ ¬P := by
  cases f <;> simp_all

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem less_value (a b : SignedFraction) : (less a b).1 = true ↔ decode a < decode b := by
  let width := a.fields.num.length+a.fields.den.length+b.fields.num.length+b.fields.den.length
  obtain ⟨forward,backward,_⟩ := MachineRationalCrossCompare.runWords_spec
    a.fields.num a.fields.den b.fields.num b.fields.den (le_refl width)
  have flagForward : (compareMagnitudes a b).1.1 = true ↔ magnitude a ≤ magnitude b :=
    forward.trans (magnitudes_le a b).symm
  have flagBackward : (compareMagnitudes a b).1.2 = true ↔ magnitude b ≤ magnitude a :=
    backward.trans (magnitudes_le b a).symm
  rw [decode_eq a,decode_eq b]
  cases aSign : a.negative <;> cases bSign : b.negative
  · simpa only [less,aSign,bSign,Bool.false_eq_true,ite_false,not_le] using invertFlag flagBackward
  · have notLess : ¬ magnitude a < -magnitude b := by
      linarith [magnitude_nonnegative a,magnitude_nonnegative b]
    simp [less,aSign,bSign,notLess]
  · have zeros : (((checkZero a).1 && (checkZero b).1) = true) ↔ magnitude a = 0 ∧ magnitude b = 0 :=
      (Iff.of_eq (Bool.and_eq_true _ _)).trans (and_congr (checkZero_value a) (checkZero_value b))
    have signs : ¬ (magnitude a = 0 ∧ magnitude b = 0) ↔ -magnitude a < magnitude b := by
      constructor
      · intro notZero
        by_contra! ordered
        have left := magnitude_nonnegative a
        have right := magnitude_nonnegative b
        exact notZero ⟨by linarith,by linarith⟩
      · rintro ordered ⟨az,bz⟩
        rw [az,bz] at ordered
        exact (lt_irrefl _) ordered
    simpa only [less,aSign,bSign,ite_true,Bool.false_eq_true,ite_false] using (invertFlag zeros).trans signs
  · simpa only [less,aSign,bSign,ite_true,not_le,neg_lt_neg_iff] using invertFlag flagForward

def budget (width : ℕ) : ℕ := MachineRationalCrossCompare.budget width+2*MachineNaturalCompare.wordBudget width+4

theorem less_paid {width : ℕ} (a b : SignedFraction)
    (fits : a.fields.num.length+a.fields.den.length+b.fields.num.length+b.fields.den.length ≤ width) :
    (less a b).2 ≤ budget width := by
  obtain ⟨_,_,cross⟩ := MachineRationalCrossCompare.runWords_spec a.fields.num a.fields.den b.fields.num b.fields.den fits
  have compared : (compareMagnitudes a b).2 ≤ MachineRationalCrossCompare.budget width := cross
  have aZero : (checkZero a).2 ≤ MachineNaturalCompare.wordBudget width :=
    (MachineNaturalCompare.runWords_spec a.fields.num []).2.trans
      (MachineNaturalCompare.wordBudget_mono (by simp only [List.length_nil,add_zero]; omega))
  have bZero : (checkZero b).2 ≤ MachineNaturalCompare.wordBudget width :=
    (MachineNaturalCompare.runWords_spec b.fields.num []).2.trans
      (MachineNaturalCompare.wordBudget_mono (by simp only [List.length_nil,add_zero]; omega))
  cases aSign : a.negative <;> cases bSign : b.negative <;>
    simp only [less,aSign,bSign,ite_true,Bool.false_eq_true,ite_false,budget] <;> omega

/-- Sign check specialised to comparison with zero. The addressed word
comparison is reached only for a stored negative sign. -/
def isNegative (a : SignedFraction) : Bool × ℕ :=
  if a.negative then
    let inspected := checkZero a
    (!inspected.1,inspected.2+2)
  else (false,2)

theorem isNegative_value (a : SignedFraction) : (isNegative a).1 = true ↔ decode a < 0 := by
  rw [decode_eq]
  cases sign : a.negative
  · simp [isNegative,sign,not_lt_of_ge (magnitude_nonnegative a)]
  · have neg : ¬ magnitude a = 0 ↔ -magnitude a < 0 := by
      have nonneg := magnitude_nonnegative a
      constructor
      · intro h
        have pos := lt_of_le_of_ne nonneg (fun same => h same.symm)
        linarith
      · intro h zero
        simp [zero] at h
    simpa only [isNegative,sign,ite_true] using (invertFlag (checkZero_value a)).trans neg

def signBudget (width : ℕ) : ℕ := MachineNaturalCompare.wordBudget width+2

theorem isNegative_paid {width : ℕ} (a : SignedFraction) (fits : a.fields.num.length ≤ width) :
    (isNegative a).2 ≤ signBudget width := by
  have inspected : (checkZero a).2 ≤ MachineNaturalCompare.wordBudget width :=
    (MachineNaturalCompare.runWords_spec a.fields.num []).2.trans
      (MachineNaturalCompare.wordBudget_mono (by simpa only [List.length_nil,add_zero] using fits))
  unfold isNegative signBudget
  split <;> dsimp only <;> omega

end DirectedFlowCutGap.MachineSignedRationalCompare
