import DirectedFlowCutGap.BinaryRationalCeiling
import DirectedFlowCutGap.BinaryFractionalGuesses

/-! Compute one integer allowance from the literal joint count, slot count,
and original rational weight. No denominator product is formed. -/
namespace DirectedFlowCutGap.MeasuredAllowanceCeiling

open scoped NNReal
open BinaryArithmetic (Bits value)
open BinaryRational (Fraction StoredBounded decode)
open RawNonnegativeRational (Code)
open BinaryRationalCeiling (ceil ceil_value ceil_width ceil_paid)

def arc (size hits : Bits) (positive : 0 < value size) (weight : Fraction) : Bits × Nat :=
  let proportion : Fraction := ⟨hits,size,positive⟩
  let ratio := BinaryRational.div proportion weight
  let rounded := ceil ratio.1
  (rounded.1,ratio.2+rounded.2+4)

private theorem stored_decode {q : Fraction} {width : Nat} (fits : StoredBounded q width) :
    (decode q).Bounded width :=
  ⟨(BinaryArithmetic.value_lt q.num).le.trans (Nat.pow_le_pow_right (by decide) fits.1),
    (BinaryArithmetic.value_lt q.den).le.trans (Nat.pow_le_pow_right (by decide) fits.2)⟩

def arcBudget (width : Nat) : Nat :=
  2048*(width+1)^2+BinaryRationalCeiling.budget (2*width+1)+4

theorem arc_paid {size hits : Bits} {weight : Fraction} {width : Nat} (positive : 0 < value size)
    (slots : size.length ≤ width) (selected : hits.length ≤ width) (fits : StoredBounded weight width) :
    (arc size hits positive weight).2 ≤ arcBudget width := by
  have input : StoredBounded (⟨hits,size,positive⟩ : Fraction) width := ⟨selected,slots⟩
  have lifted := BinaryRational.div_stored_bounded (stored_decode input) (stored_decode fits)
  have widthEq : width+width+1 = 2*width+1 := by omega
  rw [widthEq] at lifted
  exact Nat.add_le_add_right (Nat.add_le_add (BinaryRational.div_charge input fits) (ceil_paid lifted)) _


theorem arc_width {size hits : Bits} {weight : Fraction} {width : Nat} (positive : 0 < value size)
    (slots : size.length ≤ width) (selected : hits.length ≤ width) (fits : StoredBounded weight width) :
    (arc size hits positive weight).1.length ≤ 2*width+1 := by
  let input : Fraction := ⟨hits,size,positive⟩
  let ratio := (BinaryRational.div input weight).1
  have within : StoredBounded ratio (width+width+1) :=
    BinaryRational.div_stored_bounded (stored_decode (show StoredBounded input width from ⟨selected,slots⟩))
      (stored_decode fits)
  have numerator : (decode ratio).num.size ≤ width+width+1 :=
    (Nat.size_le.mpr (BinaryArithmetic.value_lt ratio.num)).trans within.1
  have noIncrease : (decode ratio).ceil ≤ (decode ratio).num := by
    have rounded : (decode ratio).ceil = (decode ratio).num ⌈/⌉ (decode ratio).den := by
      rw [Nat.ceilDiv_eq_add_pred_div]
      rfl
    rw [rounded,ceilDiv_le_iff_le_mul (decode ratio).positive_den]
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (decode ratio).num (decode ratio).positive_den
  change (ceil ratio).1.length ≤ _
  rw [ceil_width,show 2*width+1 = width+width+1 by omega]
  exact (Nat.size_le_size noIncrease).trans numerator

theorem arc_value (size hits : Bits) (positive : 0 < value size) (weight : Fraction)
    (zero : (decode weight).value = 0 → value hits = 0) (bound : Nat) :
    value (arc size hits positive weight).1 ≤ bound ↔
      (value hits : ℝ≥0) ≤ (value size : ℝ≥0)*(bound : ℝ≥0)*((decode weight).value : ℝ≥0) := by
  have sizePos : (0 : ℝ≥0) < value size := by exact_mod_cast positive
  simp only [arc,ceil_value,BinaryRational.div_decode,Code.ceil_eq,Nat.ceil_le,Code.value_div]
  rw [← NNRat.cast_le (K := ℝ≥0),NNRat.cast_natCast,NNRat.cast_div]
  change (↑((value hits : ℚ≥0) / (value size : ℚ≥0)) : ℝ≥0) / _ ≤ _ ↔ _
  rw [NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_natCast]
  by_cases empty : (decode weight).value = 0
  · simp [empty,zero empty]
  · have weightPos : 0 < ((decode weight).value : ℝ≥0) := by exact_mod_cast (pos_of_ne_zero empty)
    rw [div_le_iff₀ weightPos,div_le_iff₀ sizePos]
    ring_nf

def maxWord : List (Bits × Nat) → Bits × Nat
  | [] => ([],4)
  | word :: rest =>
    let tail := maxWord rest
    let pick := BinaryFractionalGuesses.maximum word.1 tail.1
    (pick.1,word.2+tail.2+pick.2+4)

theorem maxWord_value (words : List (Bits × Nat)) (bound : Nat) :
    value (maxWord words).1 ≤ bound ↔ ∀ word ∈ words, value word.1 ≤ bound := by
  induction words with
  | nil => simp [maxWord,BinaryArithmetic.value]
  | cons word rest ih => simp [maxWord,BinaryFractionalGuesses.maximum_value,ih]

theorem maxWord_paid (words : List (Bits × Nat)) {width fee : Nat}
    (fits : ∀ word ∈ words, word.1.length ≤ width ∧ word.2 ≤ fee) :
    (maxWord words).1.length ≤ width ∧
      (maxWord words).2 ≤ words.length*(fee+17*(width+1)+8)+4 := by
  induction words with
  | nil => simp [maxWord]
  | cons word rest ih =>
    obtain ⟨first,feeFirst⟩ := fits word List.mem_cons_self
    obtain ⟨res,feeRest⟩ := ih (fun w present => fits w (List.mem_cons_of_mem word present))
    have comparison := (BinaryArithmetic.lessEqual_spec word.1 (maxWord rest).1).2.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (max_le first res) 1))
    constructor
    · simp only [maxWord,BinaryFractionalGuesses.maximum]
      split <;> assumption
    · simp only [maxWord,BinaryFractionalGuesses.maximum,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

end DirectedFlowCutGap.MeasuredAllowanceCeiling
