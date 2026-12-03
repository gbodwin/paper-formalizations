import DirectedFlowCutGap.FloorFrequencyFamily
import DirectedFlowCutGap.BinaryDivision
import DirectedFlowCutGap.BinaryNaturalOperations

/-! Evaluate a compact support's floor quota with binary doubling,
multiplication and long division. -/
namespace DirectedFlowCutGap.MeasuredFrequencyQuota

open BinaryArithmetic (value mulCanonical canonical_values canonical_charges value_lt)
open BinaryNaturalView (encode encode_bits encode_value encode_paid decode decode_value decode_paid)

def run (support period count : Nat) : Nat × Nat :=
  let supportWord := encode support
  let periodWord := encode period
  let countWord := encode count
  let numerator := mulCanonical (false::supportWord.1) countWord.1
  let quotient := BinaryDivision.divide numerator.1 periodWord.1
  let result := decode quotient.quotient
  (result.1,supportWord.2+periodWord.2+countWord.2+numerator.2+quotient.steps+result.2+8)

theorem run_value (support period count : Nat) :
    (run support period count).1 = FloorFrequencyFamily.quota support period count := by
  simp only [run,decode_value,(BinaryDivision.divide_spec ..).1,(canonical_values ..).2.1,
    encode_value,BinaryArithmetic.value,Bool.toNat_false,zero_add,FloorFrequencyFamily.quota]

def budget (width : Nat) : Nat :=
  48*(width+1)^2+512*(width+2)^2+1040*(2*width+2)^2+8

theorem run_paid {support period count width : Nat}
    (supportFit : support.size ≤ width) (periodFit : period.size ≤ width) (countFit : count.size ≤ width) :
    (run support period count).2 ≤ budget width := by
  let a := encode support
  let b := encode period
  let c := encode count
  have aSize : a.1.length ≤ width := by simpa only [a,encode_bits,Nat.size_eq_bits_len] using supportFit
  have bSize : b.1.length ≤ width := by simpa only [b,encode_bits,Nat.size_eq_bits_len] using periodFit
  have cSize : c.1.length ≤ width := by simpa only [c,encode_bits,Nat.size_eq_bits_len] using countFit
  have paid (x : Nat) (fits : x.size ≤ width) : (encode x).2 ≤ 16*(width+1)^2 :=
    (encode_paid x).trans (by gcongr)
  let numerator := mulCanonical (false::a.1) c.1
  have aWide : (false::a.1).length ≤ width+1 := Nat.succ_le_succ aSize
  have productFee : numerator.2 ≤ 512*(width+1+1)^2 :=
    (canonical_charges aWide (cSize.trans (Nat.le_succ width))).2
  have productSize : numerator.1.length ≤ 2*width+1 := by
    rw [(canonical_values _ _).2.2.2,Nat.size_le,show 2*width+1 = (width+1)+width by omega,Nat.pow_add]
    have left := (value_lt (false::a.1)).trans_le (Nat.pow_le_pow_right (by decide) aWide)
    have right := (value_lt c.1).trans_le (Nat.pow_le_pow_right (by decide) cSize)
    exact Nat.mul_lt_mul_of_lt_of_le left right.le (Nat.two_pow_pos width)
  let q := BinaryDivision.divide numerator.1 b.1
  have quotientFee : q.steps ≤ 1024*(2*width+1+1)^2 :=
    BinaryDivision.divide_charge_bound productSize (bSize.trans (by omega : width ≤ 2*width+1))
  have quotientSize : q.quotient.length ≤ 2*width+1 := by
    rw [(BinaryDivision.divide_spec ..).2.2.1]
    exact (Nat.size_le_size (Nat.div_le_self ..)).trans
      ((Nat.size_le.mpr (value_lt numerator.1)).trans productSize)
  have resultFee := (decode_paid q.quotient).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right quotientSize 1) 2))
  have first : a.2 ≤ 16*(width+1)^2 := paid support supportFit
  have second : b.2 ≤ 16*(width+1)^2 := paid period periodFit
  have third : c.2 ≤ 16*(width+1)^2 := paid count countFit
  rw [show width+1+1 = width+2 by omega] at productFee
  have widthEq : 2*width+1+1 = 2*width+2 := by omega
  rw [widthEq] at quotientFee resultFee
  change a.2+b.2+c.2+numerator.2+q.steps+(decode q.quotient).2+8 ≤ _
  unfold budget
  omega

end DirectedFlowCutGap.MeasuredFrequencyQuota
