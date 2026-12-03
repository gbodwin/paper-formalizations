import DirectedFlowCutGap.BinaryDivision
import DirectedFlowCutGap.BinaryNaturalOperations
import Mathlib.Logic.Equiv.Fin.Basic

/-! Split a finite row-major address with actual binary long division.
The returned coordinates have the original finite matrix dimension. -/
namespace DirectedFlowCutGap.MeasuredGridIndexSplit

open BinaryArithmetic (value)
open BinaryNaturalView (encode encode_bits encode_value encode_paid decode decode_value decode_paid)

private theorem positive {n : Nat} (i : Fin (n*n)) : 0 < n := by
  by_contra! empty
  have zero : n = 0 := Nat.eq_zero_of_le_zero empty
  simpa [zero] using i.isLt

private theorem quotient_fit {n : Nat} (i : Fin (n*n)) : i.val/n < n :=
  (Nat.div_lt_iff_lt_mul (positive i)).mpr i.isLt

private theorem remainder_fit {n : Nat} (i : Fin (n*n)) : i.val%n < n :=
  Nat.mod_lt _ (positive i)

def split {n : Nat} (i : Fin (n*n)) : (Fin n × Fin n) × Nat :=
  let index := encode i.val
  let side := encode n
  let answer := BinaryDivision.divide index.1 side.1
  let row := decode answer.quotient
  let column := decode answer.remainder
  let u : Fin n := ⟨row.1,by
    change (decode (BinaryDivision.divide (encode i.val).1 (encode n).1).quotient).1 < n
    rw [decode_value,(BinaryDivision.divide_spec ..).1,encode_value,encode_value]
    exact quotient_fit i⟩
  let v : Fin n := ⟨column.1,by
    change (decode (BinaryDivision.divide (encode i.val).1 (encode n).1).remainder).1 < n
    rw [decode_value,(BinaryDivision.divide_spec ..).2.1,encode_value,encode_value]
    exact remainder_fit i⟩
  ((u,v),index.2+side.2+answer.steps+row.2+column.2+12)

theorem split_value {n : Nat} (i : Fin (n*n)) :
    (split i).1 = (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)).symm i := by
  apply Prod.ext <;> apply Fin.ext
  · change (decode (BinaryDivision.divide (encode i.val).1 (encode n).1).quotient).1 = i.val/n
    rw [decode_value,(BinaryDivision.divide_spec ..).1,encode_value,encode_value]
  · change (decode (BinaryDivision.divide (encode i.val).1 (encode n).1).remainder).1 = i.val%n
    rw [decode_value,(BinaryDivision.divide_spec ..).2.1,encode_value,encode_value]

def budget (width : Nat) : Nat :=
  1040*(2*width+1)^2+48*(width+1)^2+12

theorem split_paid {n width : Nat} (i : Fin (n*n)) (sideFits : n.size ≤ width) :
    (split i).2 ≤ budget width := by
  let index := encode i.val
  let side := encode n
  let answer := BinaryDivision.divide index.1 side.1
  have dimSmall : n < 2^width := Nat.size_le.mp sideFits
  have indexFits : i.val.size ≤ 2*width := by
    apply Nat.size_le.mpr
    rw [show 2*width = width+width by omega,Nat.pow_add]
    exact i.isLt.trans (Nat.mul_lt_mul_of_lt_of_le dimSmall dimSmall.le (Nat.two_pow_pos width))
  have indexStored : index.1.length ≤ 2*width := by
    simpa only [index,encode_bits,Nat.size_eq_bits_len] using indexFits
  have sideStored : side.1.length ≤ width := by
    simpa only [side,encode_bits,Nat.size_eq_bits_len] using sideFits
  have quotient : answer.quotient.length ≤ width := by
    rw [(BinaryDivision.divide_spec ..).2.2.1,encode_value,encode_value]
    exact (Nat.size_le_size (quotient_fit i).le).trans sideFits
  have remainder : answer.remainder.length ≤ width := by
    rw [(BinaryDivision.divide_spec ..).2.2.2,encode_value,encode_value]
    exact (Nat.size_le_size (remainder_fit i).le).trans sideFits
  have costA : index.2 ≤ 16*(2*width+1)^2 := (encode_paid i.val).trans (by gcongr)
  have costB : side.2 ≤ 16*(width+1)^2 := (encode_paid n).trans (by gcongr)
  have longDivision : answer.steps ≤ 1024*(2*width+1)^2 :=
    BinaryDivision.divide_charge_bound indexStored (sideStored.trans (by omega : width ≤ 2*width))
  have rowFee : (decode answer.quotient).2 ≤ 16*(width+1)^2 :=
    (decode_paid answer.quotient).trans (by gcongr)
  have colFee : (decode answer.remainder).2 ≤ 16*(width+1)^2 :=
    (decode_paid answer.remainder).trans (by gcongr)
  change index.2+side.2+answer.steps+(decode answer.quotient).2+(decode answer.remainder).2+12 ≤ _
  unfold budget
  omega

end DirectedFlowCutGap.MeasuredGridIndexSplit
