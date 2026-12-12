import DirectedFlowCutGap.RationalOptimalPositiveSupport
import DirectedFlowCutGap.CandidateEnumeration

/-! Exact binary arithmetic for the optimized clipping span. The word
calculation uses the stored fraction directly, including redundant zero bits. -/
namespace DirectedFlowCutGap.AddressedOptimalSpan

open scoped NNRat
open BinaryArithmetic (Bits value predecessor mulCanonical)
open BinaryRational (Fraction StoredBounded decode)

def compute (total : Fraction) (factor multiplier : Bits) : Bits × ℕ :=
  let coefficient := predecessor (false :: factor)
  let square := mulCanonical coefficient.1 coefficient.1
  let scaled := mulCanonical square.1 multiplier
  let numerator := mulCanonical scaled.1 total.den
  let divided := BinaryDivision.divide numerator.1 (false :: total.num)
  (divided.quotient, coefficient.2 + square.2 + scaled.2 + numerator.2 + divided.steps + 12)

theorem compute_value (total : Fraction) (factor multiplier : Bits) :
    value (compute total factor multiplier).1 =
      RationalOptimalPositiveSupport.spanBound (decode total).value (value factor) (value multiplier) := by
  simp only [compute, (BinaryDivision.divide_spec _ _).1,
    (BinaryArithmetic.canonical_values _ _).2.1, (BinaryArithmetic.predecessor_spec _).1,
    BinaryArithmetic.value, Bool.toNat_false, zero_add]
  rw [RationalOptimalPositiveSupport.spanBound, ← NNRat.floor_natCast_div_natCast]
  congr 1
  change _ / _ = _ / (2 * ((value total.num : ℚ≥0) / (value total.den : ℚ≥0)))
  push_cast
  rw [← mul_div_assoc (2 : ℚ≥0) (value total.num : ℚ≥0) (value total.den : ℚ≥0),
    div_div_eq_mul_div]
  ring

private theorem value_width (word : Bits) : (value word).size ≤ word.length :=
  Nat.size_le.mpr (BinaryArithmetic.value_lt word)

private theorem predecessor_width (word : Bits) : (predecessor word).1.length ≤ word.length := by
  rw [(BinaryArithmetic.predecessor_spec word).2.1]
  exact (Nat.size_le_size (Nat.sub_le _ _)).trans (value_width word)

private theorem product_width (left right : Bits) :
    (mulCanonical left right).1.length ≤ left.length + right.length := by
  rw [(BinaryArithmetic.canonical_values left right).2.2.2]
  exact (CandidateEnumeration.size_mul_le (value left) (value right)).trans
    (Nat.add_le_add (value_width left) (value_width right))

def width (stored : ℕ) : ℕ := 4 * stored + 2

def budget (stored : ℕ) : ℕ :=
  32*(stored+2) + 2560*(width stored+1)^2 + 12

theorem compute_bounds (total : Fraction) (factor multiplier : Bits) {stored : ℕ}
    (totalFits : StoredBounded total stored) (factorFits : factor.length ≤ stored)
    (multiplierFits : multiplier.length ≤ stored) :
    (compute total factor multiplier).1.length ≤ width stored ∧
      (compute total factor multiplier).2 ≤ budget stored := by
  let coefficient := predecessor (false :: factor)
  let square := mulCanonical coefficient.1 coefficient.1
  let scaled := mulCanonical square.1 multiplier
  let numerator := mulCanonical scaled.1 total.den
  let denominator := false :: total.num
  have doubled : (false :: factor).length ≤ stored+1 := by simpa using factorFits
  have coefficientFits : coefficient.1.length ≤ stored+1 :=
    (predecessor_width (false :: factor)).trans doubled
  have squareFits : square.1.length ≤ 2*(stored+1) := by
    have sum := product_width coefficient.1 coefficient.1
    change square.1.length ≤ _ at sum
    omega
  have scaledFits : scaled.1.length ≤ 3*stored+2 := by
    have sum := product_width square.1 multiplier
    change scaled.1.length ≤ _ at sum
    omega
  have numeratorFits : numerator.1.length ≤ width stored := by
    have sum := product_width scaled.1 total.den
    change numerator.1.length ≤ _ at sum
    have denFits := totalFits.2
    unfold width
    omega
  have denominatorFits : denominator.length ≤ width stored := by
    have numFits := totalFits.1
    simp only [denominator, List.length_cons, width]
    omega
  refine ⟨?_,?_⟩
  · change (BinaryDivision.divide numerator.1 denominator).quotient.length ≤ _
    rw [(BinaryDivision.divide_spec numerator.1 denominator).2.2.1]
    exact ((Nat.size_le_size (Nat.div_le_self _ _)).trans (value_width numerator.1)).trans numeratorFits
  · have coefficientPaid := (BinaryArithmetic.predecessor_spec (false :: factor)).2.2
    have paddedCoefficient : coefficient.1.length ≤ width stored := coefficientFits.trans (by unfold width; omega)
    have paddedSquare : square.1.length ≤ width stored := squareFits.trans (by unfold width; omega)
    have paddedScale : scaled.1.length ≤ width stored := scaledFits.trans (by unfold width; omega)
    have bigger : stored ≤ width stored := by unfold width; omega
    have squarePaid := (BinaryArithmetic.canonical_charges paddedCoefficient paddedCoefficient).2
    have scaledPaid := (BinaryArithmetic.canonical_charges paddedSquare (multiplierFits.trans bigger)).2
    have numeratorPaid := (BinaryArithmetic.canonical_charges paddedScale (totalFits.2.trans bigger)).2
    have dividedPaid := BinaryDivision.divide_charge_bound numeratorFits denominatorFits
    change coefficient.2 + square.2 + scaled.2 + numerator.2 +
      (BinaryDivision.divide numerator.1 denominator).steps + 12 ≤ _
    change coefficient.2 ≤ _ at coefficientPaid
    change square.2 ≤ _ at squarePaid
    change scaled.2 ≤ _ at scaledPaid
    change numerator.2 ≤ _ at numeratorPaid
    unfold budget
    omega

end DirectedFlowCutGap.AddressedOptimalSpan
