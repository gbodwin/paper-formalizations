import DirectedFlowCutGap.FastCopiedRecordCharges

/-! At the fixed packed solver threshold, the lower word ends before the
sole one bit of the cutoff. Charge that suffix without constructing it. -/
namespace DirectedFlowCutGap.CanonicalCompactionGate

open BinaryArithmetic (isZero)
open BinaryNaturalView (exactEncodeFee)
open CheckedCompactionLayout (lessNatural fastLessNatural fastLessNatural_eq)

private theorem zeroTail (count : Nat) :
    (isZero (List.replicate count false ++ [true])).2 = 4*count+4 := by
  induction count with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, isZero, ih]
    omega

private theorem cutoffBits : (1048576 : Nat).bits = List.replicate 20 false ++ [true] := by decide

private theorem cutoffSize : (1048576 : Nat).size = 21 := by decide

private def below (n : Nat) : Bool × Nat :=
  (true, exactEncodeFee n.size + exactEncodeFee 21 + (16*n.size + (4*(20-n.size)+4) + 4))

private theorem below_eq {n : Nat} (fits : n < 1048576) : below n = lessNatural n 1048576 := by
  have width : n.size ≤ 20 := Nat.size_le.mpr (show n < 2^20 from fits)
  have span : n.size ≤ 21 := by omega
  let bits := List.replicate 20 false
  have enough : n.size ≤ bits.length := by simpa [bits] using width
  have dropped : (1048576 : Nat).bits.drop n.size = List.replicate (20-n.size) false ++ [true] := by
    rw [cutoffBits]
    change (bits ++ [true]).drop n.size = _
    rw [List.drop_append_of_le_length enough]
    simp only [bits, List.drop_replicate]
  rw [← fastLessNatural_eq]
  simp only [below, fastLessNatural, cutoffSize, span, min_eq_left span, ite_true,
    decide_eq_true fits, dropped, zeroTail]

def evaluate (count threshold : Nat) : Bool × Nat :=
  if threshold = 1048576 && count < threshold then below count
  else lessNatural count threshold

theorem evaluate_eq (count threshold : Nat) : evaluate count threshold = lessNatural count threshold := by
  unfold evaluate
  split
  · rename_i eligible
    simp only [Bool.and_eq_true, decide_eq_true_eq] at eligible
    obtain ⟨rfl, fits⟩ := eligible
    exact below_eq fits
  · rfl

end DirectedFlowCutGap.CanonicalCompactionGate
