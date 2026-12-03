import DirectedFlowCutGap.FloorFrequencyFamily
import DirectedFlowCutGap.BinaryNaturalOperations

/-! Record the binary multiplication and long division used to turn one
bucket frequency into its equal-weight quota. -/
namespace DirectedFlowCutGap.MeasuredFloorQuotas

open BinaryArithmetic (value value_lt mulCanonical canonical_values canonical_charges)
open BinaryNaturalView (encode encode_bits encode_value encode_paid decode decode_value decode_paid)
open BinaryDivision (divide divide_spec divide_charge_bound)

private def double (n : Nat) : BinaryArithmetic.Bits × Nat :=
  let raw := encode n
  (if raw.1.isEmpty then [] else false::raw.1, raw.2+2)

private theorem double_bits (n : Nat) : (double n).1 = (2*n).bits := by
  simp only [double,encode_bits]
  by_cases zero : n = 0
  · simp [zero]
  · rw [Nat.bit0_bits n zero]
    cases found : n.bits with
    | nil =>
      have h := BinaryArithmetic.value_bits n
      rw [found] at h
      exact False.elim (zero h.symm)
    | cons bit rest => rfl

private theorem double_value (n : Nat) : value (double n).1 = 2*n := by
  rw [double_bits,BinaryArithmetic.value_bits]

def quota (supportSize period mass : Nat) : Nat × Nat :=
  let k := double supportSize
  let p := encode period
  let c := encode mass
  let product := mulCanonical k.1 c.1
  let quotient := divide product.1 p.1
  let count := decode quotient.quotient
  (count.1,k.2+p.2+c.2+product.2+quotient.steps+count.2+8)

theorem quota_value (supportSize period mass : Nat) :
    (quota supportSize period mass).1 = FloorFrequencyFamily.quota supportSize period mass := by
  simp only [quota,decode_value,divide_spec,canonical_values,double_value,encode_value,FloorFrequencyFamily.quota]

def budget (width : Nat) : Nat :=
  560*(width+1)^2+1040*(2*width+1)^2+10

private theorem width_encode {a width : Nat} (fits : a.size ≤ width) : (encode a).1.length ≤ width := by
  simpa only [encode_bits,Nat.size_eq_bits_len] using fits

private theorem product_width (xs ys : BinaryArithmetic.Bits) :
    (mulCanonical xs ys).1.length ≤ xs.length+ys.length := by
  rw [(canonical_values xs ys).2.2.2,Nat.size_le,Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (value_lt xs) (value_lt ys).le (Nat.two_pow_pos _)

theorem quota_paid {supportSize period mass width : Nat}
    (slots : (2*supportSize).size ≤ width) (limit : period.size ≤ width) (count : mass.size ≤ width) :
    (quota supportSize period mass).2 ≤ budget width := by
  let k := double supportSize
  let p := encode period
  let c := encode mass
  let product := mulCanonical k.1 c.1
  have kFit : k.1.length ≤ width := by
    simpa only [k,double_bits,Nat.size_eq_bits_len] using slots
  have supportFit : supportSize.size ≤ width :=
    (Nat.size_le_size (by omega : supportSize ≤ 2*supportSize)).trans slots
  have body : product.1.length ≤ 2*width :=
    (product_width k.1 c.1).trans ((Nat.add_le_add kFit (width_encode count)).trans_eq (by omega))
  have pFit : p.1.length ≤ 2*width := (width_encode limit).trans (by omega)
  have first : k.2 ≤ 16*(width+1)^2+2 :=
    Nat.add_le_add_right ((encode_paid supportSize).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right supportFit 1) 2))) 2
  have second := (encode_paid period).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right limit 1) 2))
  have third := (encode_paid mass).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right count 1) 2))
  have mul := (canonical_charges kFit (width_encode count)).2
  have div := divide_charge_bound body pFit
  let out := (divide product.1 p.1).quotient
  have outWidth : out.length ≤ 2*width := by
    rw [(divide_spec product.1 p.1).2.2.1]
    exact (Nat.size_le_size (Nat.div_le_self _ _)).trans
      ((Nat.size_le.mpr (value_lt product.1)).trans body)
  have decode := (decode_paid out).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right outWidth 1) 2))
  change k.2 ≤ _ at first
  change p.2 ≤ _ at second
  change c.2 ≤ _ at third
  change product.2 ≤ _ at mul
  change (divide product.1 p.1).steps ≤ _ at div
  change k.2+p.2+c.2+product.2+(divide product.1 p.1).steps+(BinaryNaturalView.decode out).2+8 ≤ _
  unfold budget
  omega

end DirectedFlowCutGap.MeasuredFloorQuotas
