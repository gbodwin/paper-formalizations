import DirectedFlowCutGap.MachinePrefixDivision

/-! A phase changes a retained prefix quotient by at most one. Use the
addressed word tables for the carry test and the reached increment. -/
namespace DirectedFlowCutGap.MachineShiftedPrefixBucket

open BinaryArithmetic (Bits value canonical_values)
open MachineCanonicalWordArithmetic (sum sum_spec sumBudget sumBudget_mono)
open MachineNaturalCompare (runWords runWords_spec wordBudget wordBudget_mono)

private theorem sum_exact (left right : Bits) : value (sum left right).1 = value left+value right := by
  rw [(sum_spec left right).1,(canonical_values left right).1]

private theorem comparison (left right : Bits) : (runWords left right).1 = true ↔ value left ≤ value right := by
  rw [(runWords_spec left right).1]
  exact (BinaryArithmetic.lessEqual_spec left right).1

def bucket (period shift quotient remainder : Bits) : Bits × ℕ :=
  let shifted := sum remainder shift
  let carry := runWords period shifted.1
  let reached := if carry.1 then sum quotient [true] else (quotient,0)
  (reached.1,shifted.2+carry.2+reached.2+4)

theorem bucket_value (period shift quotient remainder : Bits) :
    value (bucket period shift quotient remainder).1 =
      value quotient+if value period ≤ value remainder+value shift then 1 else 0 := by
  have carry : (runWords period (sum remainder shift).1).1 = true ↔ value period ≤ value remainder+value shift := by
    rw [comparison,sum_exact]
  simp only [bucket,carry]
  split <;> simp [sum_exact,BinaryArithmetic.value]

theorem bucket_of_division (period shift prefixWord : Bits) (positive : 0 < value period)
    (inside : value shift < value period) :
    let divided := MachineNaturalDivision.divide prefixWord period
    value (bucket period shift divided.quotient divided.remainder).1 = (value prefixWord+value shift)/value period := by
  simp only [bucket_value,(MachineNaturalDivision.divide_value prefixWord period).1,
    (MachineNaturalDivision.divide_value prefixWord period).2]
  rw [Nat.add_div positive,Nat.div_eq_of_lt inside,Nat.mod_eq_of_lt inside,Nat.add_zero]

private theorem sum_fits {width : ℕ} {left right : Bits} (a : left.length ≤ width) (b : right.length ≤ width) :
    (sum left right).1.length ≤ width+1 := by
  rw [(sum_spec left right).1,(canonical_values left right).2.2.1]
  have lo := (BinaryArithmetic.value_lt left).trans_le (Nat.pow_le_pow_right (by decide) a)
  have hi := (BinaryArithmetic.value_lt right).trans_le (Nat.pow_le_pow_right (by decide) b)
  apply Nat.size_le.mpr
  rw [Nat.pow_succ]
  omega

theorem bucket_width {width : ℕ} (period shift quotient remainder : Bits)
    (positive : 1 ≤ width) (quotFits : quotient.length ≤ width) :
    (bucket period shift quotient remainder).1.length ≤ width+1 := by
  unfold bucket
  dsimp only
  split
  · exact sum_fits quotFits positive
  · exact quotFits.trans (Nat.le_succ _)

def budget (width : ℕ) : ℕ := sumBudget (2*width)+wordBudget (2*width+1)+sumBudget (width+1)+4

theorem bucket_paid {width : ℕ} (period shift quotient remainder : Bits)
    (periodFits : period.length ≤ width) (shiftFits : shift.length ≤ width)
    (quotFits : quotient.length ≤ width) (remFits : remainder.length ≤ width) :
    (bucket period shift quotient remainder).2 ≤ budget width := by
  let shifted := sum remainder shift
  let carry := runWords period shifted.1
  have shiftedFits : shifted.1.length ≤ width+1 := sum_fits remFits shiftFits
  have addFee : shifted.2 ≤ sumBudget (2*width) :=
    (sum_spec remainder shift).2.trans (sumBudget_mono (by omega))
  have carryFee : carry.2 ≤ wordBudget (2*width+1) :=
    (runWords_spec period shifted.1).2.trans (wordBudget_mono (by omega))
  have incrementFee : (sum quotient [true]).2 ≤ sumBudget (width+1) :=
    (sum_spec quotient [true]).2.trans (sumBudget_mono (by simpa using Nat.add_le_add_right quotFits 1))
  change shifted.2+carry.2+(if carry.1 then sum quotient [true] else (quotient,0)).2+4 ≤ _
  unfold budget
  split <;> omega

end DirectedFlowCutGap.MachineShiftedPrefixBucket
