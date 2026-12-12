import DirectedFlowCutGap.AddressedOptimalSpan

open scoped NNRat
open DirectedFlowCutGap
open BinaryArithmetic (Bits value)

private def bits (n : ℕ) : Bits :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNat n)).1.num

private def fraction (q : ℚ≥0) : BinaryRational.Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def tests : List (ℚ≥0 × ℕ × ℕ × ℕ) :=
  [(1,1,82,41), (1,1,81,40), (3/2,2,3,9), (5/3,2,7,18), (0,2,4,0), (1,0,10,0)]

private theorem pad_value (word : Bits) : value (word ++ [false]) = value word := by
  induction word with
  | nil => rfl
  | cons bit rest ih => simp only [List.cons_append, BinaryArithmetic.value, ih]

def main : IO Unit := do
  for (W,a,m,expected) in tests do
    let total := fraction W
    let padded : BinaryRational.Fraction :=
      ⟨total.num ++ [false,false], total.den ++ [false], by rw [pad_value]; exact total.den_pos⟩
    let factor := bits a ++ [false]
    let multiplier := bits m ++ [false]
    let (span,charge) := AddressedOptimalSpan.compute padded factor multiplier
    let width := max (max padded.num.length padded.den.length) (max factor.length multiplier.length)
    unless value span == expected && decide (span.length ≤ AddressedOptimalSpan.width width) &&
        decide (charge ≤ AddressedOptimalSpan.budget width) do
      throw (IO.userError "binary optimized span disagrees with its value, width or cost")
  IO.println "PASS binary optimized spans preserve exact floors, redundant zeros, and bounded charge"
