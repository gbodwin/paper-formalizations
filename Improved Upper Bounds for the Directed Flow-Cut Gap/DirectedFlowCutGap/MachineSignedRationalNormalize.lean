import DirectedFlowCutGap.MachineRationalNormalize
import DirectedFlowCutGap.MeasuredSignedRational

/-! Normalize the magnitude in the addressed word programs while retaining
the stored sign, including the signed representation of zero. -/
namespace DirectedFlowCutGap.MachineSignedRationalNormalize

open MeasuredSignedRational (SignedFraction decode)
open BinaryRational (StoredBounded)

def reduce (q : SignedFraction) : SignedFraction × ℕ :=
  let normal := MachineRationalNormalize.reduce q.fields
  (⟨q.negative,normal.1⟩,normal.2)

theorem reduce_words (q : SignedFraction) : (reduce q).1 = (MeasuredSignedRational.reduce q).1 := by
  simp only [reduce,MeasuredSignedRational.reduce,MachineRationalNormalize.reduce_words]

theorem reduce_value (q : SignedFraction) : decode (reduce q).1 = decode q := by
  rw [reduce_words,MeasuredSignedRational.reduce_value]

theorem reduce_paid {q : SignedFraction} {width : ℕ} (fits : StoredBounded q.fields width) :
    StoredBounded (reduce q).1.fields width ∧ (reduce q).2 ≤ MachineRationalNormalize.budget width :=
  ⟨MachineRationalNormalize.reduce_width fits,MachineRationalNormalize.reduce_paid fits⟩

end DirectedFlowCutGap.MachineSignedRationalNormalize
