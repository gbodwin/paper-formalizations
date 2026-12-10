import DirectedFlowCutGap.BinaryNaturalView
import DirectedFlowCutGap.RationalComputedPotential

/-! Compute the integer allowance after clearing the original rational denominator. -/
namespace DirectedFlowCutGap.MeasuredAlignedOriginalQuota

open BinaryArithmetic (Bits value value_lt mulCanonical canonical_values canonical_charges)
open BinaryNaturalView (encode encode_bits encode_value encode_paid decode decode_value decode_paid)
open BinaryRational (Fraction)
open RationalEdgeThresholds (Weights)

def quota (period : Bits) (factor : Nat) (weight : Fraction) : Nat × Nat :=
  let quotient := BinaryDivision.divide period weight.den
  let scaled := mulCanonical quotient.quotient weight.num
  let multiplier := encode (4*factor)
  let cap := mulCanonical multiplier.1 scaled.1
  let natural := decode cap.1
  (natural.1, quotient.steps+scaled.2+multiplier.2+cap.2+natural.2+8)

theorem quota_value (period : Bits) (factor : Nat) (weight : Fraction) :
    (quota period factor weight).1 =
      4*factor*((value period/value weight.den)*value weight.num) := by
  simp only [quota, decode_value, (canonical_values _ _).2.1, (BinaryDivision.divide_spec _ _).1, encode_value]

theorem quota_original {n : Nat} (period : Bits) (factor : Nat) (w : Weights n) (e : Fin n × Fin n)
    (periodEq : value period = RationalComputedPotential.period w) :
    (quota period factor w[e.1.val][e.2.val]).1 = 4*factor*RationalComputedPotential.scaled w e := by
  rw [quota_value,periodEq]
  rfl

private theorem mul_width {xs ys : Bits} {a b : Nat} (left : xs.length ≤ a) (right : ys.length ≤ b) :
    (mulCanonical xs ys).1.length ≤ a+b := by
  rw [(canonical_values _ _).2.2.2,Nat.size_le,Nat.pow_add]
  have hleft := (value_lt xs).trans_le (Nat.pow_le_pow_right (by decide) left)
  have hright := (value_lt ys).trans_le (Nat.pow_le_pow_right (by decide) right)
  exact (Nat.mul_le_mul_left _ hright.le).trans_lt (Nat.mul_lt_mul_of_pos_right hleft (Nat.two_pow_pos _))

def budget (width : Nat) : Nat :=
  1024*(width+1)^2+512*(width+1)^2+16*(width+1)^2+
    512*(2*width+1)^2+16*(3*width+1)^2+8

theorem quota_paid {period : Bits} {factor width : Nat} {weight : Fraction} (periodFit : period.length ≤ width)
    (numFit : weight.num.length ≤ width) (denFit : weight.den.length ≤ width)
    (factorFit : (4*factor).size ≤ width) :
    (quota period factor weight).1.size ≤ 3*width ∧ (quota period factor weight).2 ≤ budget width := by
  let quotient := BinaryDivision.divide period weight.den
  let scaled := mulCanonical quotient.quotient weight.num
  let multiplier := encode (4*factor)
  let cap := mulCanonical multiplier.1 scaled.1
  have quotientWidth : quotient.quotient.length ≤ width := by
    rw [(BinaryDivision.divide_spec _ _).2.2.1]
    exact (Nat.size_le_size (Nat.div_le_self _ _)).trans
      ((Nat.size_le.mpr (value_lt period)).trans periodFit)
  have scaledWidth : scaled.1.length ≤ 2*width := by
    simpa only [Nat.two_mul] using mul_width quotientWidth numFit
  have multWidth : multiplier.1.length ≤ width := by
    dsimp only [multiplier]
    rwa [encode_bits,Nat.size_eq_bits_len]
  have capWidth : cap.1.length ≤ 3*width := by
    have fit := mul_width multWidth scaledWidth
    change (mulCanonical multiplier.1 scaled.1).1.length ≤ 3*width
    omega
  have quotientFee := BinaryDivision.divide_charge_bound periodFit denFit
  have scaleFee := (canonical_charges quotientWidth numFit).2
  have multiplierFee : multiplier.2 ≤ 16*(width+1)^2 := (encode_paid _).trans (by gcongr)
  have mulFee := (canonical_charges (multWidth.trans (by omega : width ≤ 2*width)) scaledWidth).2
  have decodeFee : (decode cap.1).2 ≤ 16*(3*width+1)^2 := (decode_paid _).trans (by gcongr)
  refine ⟨?_,?_⟩
  · change (decode cap.1).1.size ≤ 3*width
    rw [decode_value]
    exact (Nat.size_le.mpr (value_lt cap.1)).trans capWidth
  · change quotient.steps+scaled.2+multiplier.2+cap.2+(decode cap.1).2+8 ≤ budget width
    unfold budget
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add quotientFee scaleFee) multiplierFee) mulFee) decodeFee) 8

end DirectedFlowCutGap.MeasuredAlignedOriginalQuota
