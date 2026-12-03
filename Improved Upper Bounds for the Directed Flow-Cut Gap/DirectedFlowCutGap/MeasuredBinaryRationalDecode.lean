import DirectedFlowCutGap.BinaryRationalNormalize

/-! Decode binary fractions with explicit binary Euclid and division.
The decoded coprime fields are installed in Rat directly. -/
namespace DirectedFlowCutGap.MeasuredBinaryRationalDecode

open scoped BigOperators NNRat
open BinaryRational (Fraction StoredBounded)
open RawNonnegativeRational (Code)

private theorem normalized (q : Fraction) :
    (BinaryRawRational.decode (BinaryRationalNormalize.reduce q).1).1 =
      Code.ofNNRat (BinaryRational.decode q).value :=
  (BinaryRawRational.decode_value _).trans (BinaryRationalNormalize.reduce_value q)

def decode (q : Fraction) : ℚ≥0 × Nat :=
  let reduced := BinaryRationalNormalize.reduce q
  let fields := BinaryRawRational.decode reduced.1
  let exact : ℚ := Rat.mk' fields.1.num fields.1.den fields.1.positive_den.ne' (by
    change fields.1.num.Coprime fields.1.den
    have already := ((BinaryRational.decode q).value : ℚ).reduced
    change ((BinaryRawRational.decode (BinaryRationalNormalize.reduce q).1).1).num.Coprime
      (BinaryRawRational.decode (BinaryRationalNormalize.reduce q).1).1.den
    rw [normalized]
    exact already)
  (⟨exact,Rat.num_nonneg.mp (Int.natCast_nonneg _)⟩,reduced.2+fields.2+4)

theorem decode_value (q : Fraction) : (decode q).1 = (BinaryRational.decode q).value := by
  apply NNRat.ext
  apply Rat.ext
  · change ((BinaryRawRational.decode (BinaryRationalNormalize.reduce q).1).1.num : ℤ) =
      ((BinaryRational.decode q).value : ℚ).num
    rw [normalized,NNRat.num_coe]
    rfl
  · change (BinaryRawRational.decode (BinaryRationalNormalize.reduce q).1).1.den =
      ((BinaryRational.decode q).value : ℚ).den
    rw [normalized]
    rfl

def budget (width : Nat) : Nat :=
  BinaryRationalNormalize.budgetBits width+40*(width+1)^2+4

theorem decode_paid {q : Fraction} {width : Nat} (fits : StoredBounded q width) :
    (decode q).2 ≤ budget width := by
  exact Nat.add_le_add_right (Nat.add_le_add (BinaryRationalNormalize.reduce_paid fits)
    (BinaryRawRational.decode_paid (BinaryRationalNormalize.reduce_width fits))) 4

end DirectedFlowCutGap.MeasuredBinaryRationalDecode
