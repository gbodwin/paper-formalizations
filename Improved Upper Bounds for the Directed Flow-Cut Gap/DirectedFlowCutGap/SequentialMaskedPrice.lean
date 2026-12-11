import DirectedFlowCutGap.BinaryCutPriceSelection
import DirectedFlowCutGap.BinaryWeightedChoice

/-! Traverse the mask and stored prices together, copying the literal fields
of each selected price into the input of the existing binary summation. -/
namespace DirectedFlowCutGap.SequentialMaskedPrice

open BinaryRational (Fraction StoredBounded zero)
open BinaryFractionalRows (Row get sum sumBound)
open BinaryWeightedChoice (copyBits copyBits_spec)

private def copyPrice (price : Fraction) : Fraction × Nat :=
  let num := copyBits price.num
  let den := copyBits price.den
  (⟨num.1, den.1, by rw [(copyBits_spec price.den).1]; exact price.den_pos⟩, num.2 + den.2)

private theorem copyPrice_value (price : Fraction) : (copyPrice price).1 = price := by
  cases price with
  | mk num den pos => simp only [copyPrice, (copyBits_spec num).1, (copyBits_spec den).1]

private theorem copyPrice_paid {width : Nat} (price : Fraction) (fits : StoredBounded price width) :
    (copyPrice price).2 ≤ 8 * width + 2 := by
  simp only [copyPrice, (copyBits_spec price.num).2, (copyBits_spec price.den).2]
  have num := fits.1
  have den := fits.2
  omega

private def masked (flag : Bool) (price : Fraction) : Fraction :=
  if flag then price else zero

def scan : List Bool → List Fraction → List Fraction × Nat
  | flag :: flags, price :: prices =>
    let selected := if flag then copyPrice price else (zero, 1)
    let rest := scan flags prices
    (selected.1 :: rest.1, selected.2 + rest.2 + 5)
  | _, _ => ([], 1)

private theorem scan_value (flags : List Bool) (prices : List Fraction) :
    (scan flags prices).1 = List.zipWith masked flags prices := by
  induction flags generalizing prices with
  | nil => rfl
  | cons flag rest ih =>
    cases prices with
    | nil => rfl
    | cons price tail =>
      cases flag <;> simp only [scan, List.zipWith_cons_cons, masked, Bool.false_eq_true, ite_false,
        ite_true, copyPrice_value, ih]

theorem scan_paid {width : Nat} (flags : List Bool) (prices : List Fraction)
    (fits : ∀ price ∈ prices, StoredBounded price width) :
    (scan flags prices).2 ≤ flags.length * (8 * width + 7) + 1 := by
  induction flags generalizing prices with
  | nil => simp [scan]
  | cons flag flags ih =>
    cases prices with
    | nil => simp [scan]
    | cons price tail =>
      have head := copyPrice_paid price (fits price List.mem_cons_self)
      have rest := ih tail (fun data h => fits data (List.mem_cons_of_mem _ h))
      cases flag <;> simp only [scan, List.length_cons, Nat.add_mul, Nat.one_mul,
        Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem zip_fields {m : Nat} (flags : Vector Bool m) (prices : Row m) :
    List.zipWith masked flags.toList prices.toList = BinaryCutPriceSelection.fields prices flags := by
  apply List.ext_getElem
  · simp [BinaryCutPriceSelection.fields]
  · intro i left right
    simp only [List.getElem_zipWith, Vector.getElem_toList, BinaryCutPriceSelection.fields,
      List.getElem_ofFn, masked]
    rfl

def score {m : Nat} (flags : Vector Bool m) (prices : Row m) : Fraction × Nat :=
  let chosen := scan flags.toList prices.toList
  let total := sum chosen.1
  (total.1, chosen.2 + total.2)

theorem score_value {m : Nat} (flags : Vector Bool m) (prices : Row m) :
    (score flags prices).1 = (BinaryCutPriceSelection.maskScore prices flags).1 := by
  simp only [score, scan_value, zip_fields, BinaryCutPriceSelection.maskScore]

theorem score_paid {m width : Nat} (flags : Vector Bool m) (prices : Row m)
    (positive : 1 ≤ width) (fits : ∀ i : Fin m, StoredBounded (get prices i) width) :
    StoredBounded (score flags prices).1 (m * (width + 1) + 1) ∧
      (score flags prices).2 ≤ m * (8 * width + 7) + 1 + sumBound m width := by
  have inRow (price : Fraction) (present : price ∈ prices.toList) : StoredBounded price width := by
    obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp present
    exact fits ⟨i, by simpa using inside⟩
  have traversed := scan_paid flags.toList prices.toList inRow
  rw [Vector.length_toList] at traversed
  obtain ⟨size, sumFee⟩ := BinaryCutPriceSelection.maskScore_charge prices flags positive fits
  refine ⟨(score_value flags prices).symm ▸ size, ?_⟩
  simpa only [score, scan_value, zip_fields, BinaryCutPriceSelection.maskScore] using
    Nat.add_le_add traversed sumFee

end DirectedFlowCutGap.SequentialMaskedPrice
