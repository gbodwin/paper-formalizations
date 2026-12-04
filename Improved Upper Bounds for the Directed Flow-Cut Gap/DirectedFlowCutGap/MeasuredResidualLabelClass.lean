import DirectedFlowCutGap.MeasuredResidualDegreeCount
import DirectedFlowCutGap.BinaryVectorAccess

namespace DirectedFlowCutGap.MeasuredResidualLabelClass

open BinaryArithmetic (Bits value compare_spec)

private def encodeLabel {n : ℕ} (labels : Vector (Fin n) n) (i : Fin n) : Bits × ℕ :=
  let item := EncodedArrayStorage.readCallback labels i
  let encoded := DirectNaturalView.encode item.1.val
  (encoded.1, item.2 + encoded.2)

theorem encodeLabel_spec {n : ℕ} (labels : Vector (Fin n) n) (i : Fin n) :
    value (encodeLabel labels i).1 = labels[i.val].val ∧
      (encodeLabel labels i).1.length ≤ n.size ∧
      (encodeLabel labels i).2 ≤ 7 + 16*(n.size+1)^2 := by
  let label := labels[i.val]
  have width : label.val.size ≤ n.size := Nat.size_le_size label.isLt.le
  have encoded : (BinaryNaturalView.encode label.val).2 ≤ 16*(n.size+1)^2 :=
    (BinaryNaturalView.encode_paid label.val).trans (by gcongr)
  change value (DirectNaturalView.encode label.val).1 = label.val ∧
    (DirectNaturalView.encode label.val).1.length ≤ n.size ∧
      7 + (DirectNaturalView.encode label.val).2 ≤ 7 + 16*(n.size+1)^2
  rw [DirectNaturalView.encode_eq]
  refine ⟨BinaryNaturalView.encode_value _, ?_, Nat.add_le_add_left encoded 7⟩
  rw [BinaryNaturalView.encode_bits, Nat.size_eq_bits_len]
  exact width

def labelEqual {n : ℕ} (labels : Vector (Fin n) n) (s t : Fin n) : Bool × ℕ :=
  let a := encodeLabel labels s
  let b := encodeLabel labels t
  let equality := BinaryArithmetic.compare a.1 b.1
  (equality.equal, a.2 + b.2 + equality.steps)

def compareBudget (n : ℕ) : ℕ := 2*(7+16*(n.size+1)^2) + 16*(n.size+1)

theorem labelEqual_spec {n : ℕ} (labels : Vector (Fin n) n) (s t : Fin n) :
    (labelEqual labels s t).1 = decide (labels[s.val] = labels[t.val]) ∧
      (labelEqual labels s t).2 ≤ compareBudget n := by
  obtain ⟨a, alen, apa⟩ := encodeLabel_spec labels s
  obtain ⟨b, blen, bpa⟩ := encodeLabel_spec labels t
  obtain ⟨_, equal, paid⟩ := compare_spec (encodeLabel labels s).1 (encodeLabel labels t).1
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [labelEqual, decide_eq_true_eq, equal, a, b, Fin.ext_iff]
  · have stepBound : (BinaryArithmetic.compare (encodeLabel labels s).1 (encodeLabel labels t).1).steps ≤ 16*(n.size+1) :=
      paid.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (max_le alen blen) _))
    unfold compareBudget labelEqual
    exact Nat.add_le_add (by simpa only [two_mul] using Nat.add_le_add apa bpa) stepBound

def classSize {n : ℕ} (labels : Vector (Fin n) n) (s : Fin n) : Bits × ℕ :=
  MeasuredResidualDegreeCount.tallyOn (labelEqual labels s)

theorem classSize_spec {n : ℕ} (labels : Vector (Fin n) n) (s : Fin n) :
    value (classSize labels s).1 = (Finset.univ.filter fun t : Fin n => labels[t.val] = labels[s.val]).card ∧
      (classSize labels s).1.length ≤ n ∧
      (classSize labels s).2 ≤ MeasuredResidualDegreeCount.budget n (compareBudget n) := by
  have bound := MeasuredResidualDegreeCount.tallyOn_spec (labelEqual labels s) (compareBudget n)
    (fun t => (labelEqual_spec labels s t).2)
  have members : (Finset.univ.filter fun t : Fin n => (labelEqual labels s t).1 = true) =
      Finset.univ.filter fun t : Fin n => labels[t.val] = labels[s.val] := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      (labelEqual_spec labels s t).1, decide_eq_true_eq]
    exact eq_comm
  rw [members] at bound
  exact bound

end DirectedFlowCutGap.MeasuredResidualLabelClass
