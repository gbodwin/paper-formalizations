import DirectedFlowCutGap.BinaryCorridorMarginalCheck
import DirectedFlowCutGap.StoredCorridorCutMask
import DirectedFlowCutGap.BinaryNaturalView

namespace DirectedFlowCutGap.StoredCorridorMarginalCount

open scoped NNRat
open BinaryArithmetic (Bits value)
open BinaryRational (Fraction StoredBounded decode)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask toCut)

/-- Count one arc directly in the retained masks and record each reached read. -/
def count {n : ℕ} (edge : Edge n) : List (Mask n) → ℕ × ℕ
  | [] => (0, 0)
  | mask :: rest =>
    let tested := StoredCorridorCutMask.read mask edge
    let counted := count edge rest
    (counted.1 + tested.1.toNat, counted.2 + tested.2 + 3)

theorem count_value {n : ℕ} (edge : Edge n) (masks : List (Mask n)) :
    (count edge masks).1 = (masks.map toCut).countP (fun cut => decide (edge ∈ cut)) := by
  induction masks with
  | nil => rfl
  | cons mask rest ih =>
    simp only [count, List.map_cons, List.countP_cons, StoredCorridorCutMask.mem_toCut,
      Bool.decide_eq_true, ih]
    cases (StoredCorridorCutMask.read mask edge).1 <;> simp

theorem count_paid {n : ℕ} (edge : Edge n) (masks : List (Mask n)) :
    (count edge masks).2 = 10 * masks.length := by
  induction masks with
  | nil => rfl
  | cons mask rest ih =>
    simp only [count, StoredCorridorCutMask.read, EncodedArrayStorage.readCallback, ih, List.length_cons]
    omega

/-- Use the actual stored mask count and an already encoded common allowance. -/
def check {n : ℕ} (edge : Edge n) (masks : List (Mask n)) (allowance : Bits) (weight : Fraction) : Bool × ℕ :=
  let tallied := count edge masks
  let word := BinaryNaturalView.encode tallied.1
  let compared := BinaryCorridorMarginalCheck.compare word.1 allowance weight
  (compared.1, tallied.2 + word.2 + compared.2 + 2)

theorem check_value {n : ℕ} (edge : Edge n) (masks : List (Mask n)) (allowance : Bits) (weight : Fraction) :
    (check edge masks allowance weight).1 = true ↔
      ((masks.map toCut).countP (fun cut => decide (edge ∈ cut)) : ℚ≥0) ≤
        (value allowance : ℚ≥0) * (decode weight).value := by
  simp only [check, BinaryCorridorMarginalCheck.compare_value, BinaryNaturalView.encode_value, count_value]

def budget (slots width : ℕ) : ℕ :=
  10 * slots + 16*(width+1)^2 + BinaryCorridorMarginalCheck.budget width + 2

theorem check_paid {n : ℕ} (edge : Edge n) (masks : List (Mask n)) (allowance : Bits) (weight : Fraction)
    {width : ℕ} (positive : 1 ≤ width) (slotsFit : masks.length.size ≤ width)
    (allowanceFits : allowance.length ≤ width) (weightFits : StoredBounded weight width) :
    (check edge masks allowance weight).2 ≤ budget masks.length width := by
  let tallied := count edge masks
  have atMost : tallied.1 ≤ masks.length := by
    simpa only [tallied, count_value, List.length_map] using
      (List.countP_le_length (p := fun cut => decide (edge ∈ cut)) (l := masks.map toCut))
  have sizeFit : tallied.1.size ≤ width := (Nat.size_le_size atMost).trans slotsFit
  have wordFit : (BinaryNaturalView.encode tallied.1).1.length ≤ width := by
    simpa only [BinaryNaturalView.encode_bits, Nat.size_eq_bits_len] using sizeFit
  have encodeFee : (BinaryNaturalView.encode tallied.1).2 ≤ 16*(width+1)^2 :=
    (BinaryNaturalView.encode_paid tallied.1).trans (by gcongr)
  have compared := BinaryCorridorMarginalCheck.compare_paid (BinaryNaturalView.encode tallied.1).1
    allowance weight positive wordFit allowanceFits weightFits
  change tallied.2 + (BinaryNaturalView.encode tallied.1).2 +
    (BinaryCorridorMarginalCheck.compare (BinaryNaturalView.encode tallied.1).1 allowance weight).2 + 2 ≤ _
  have readFee : tallied.2 = 10*masks.length := count_paid edge masks
  unfold budget
  omega

end DirectedFlowCutGap.StoredCorridorMarginalCount
