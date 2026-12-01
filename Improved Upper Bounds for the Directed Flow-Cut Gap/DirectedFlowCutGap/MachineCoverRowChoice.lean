import DirectedFlowCutGap.AddressedMachineCutPrices
import DirectedFlowCutGap.ChargedCutSelection
import DirectedFlowCutGap.InputRationalComparisonOutput

/-! Use the framed rational machines to price and compare a rounded cover row. -/
namespace DirectedFlowCutGap.MachineCoverRowChoice

open BinaryRational BinaryFractionalRows
open ChargedCutSelection (Scored)
open RetainedGridState (Flags)

def priceWidth {R : Type*} [Semiring R] (n width : R) : R := n*(width+1)+1

def budget {R : Type*} [Semiring R] (n width : R) : R :=
  AddressedMachineCutPrices.budget n width+InputRationalComparisonOutput.budget (priceWidth n width)+4

private def score {n width : ℕ} (costs : Row n) (mask : Flags n)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get costs i) width) : Scored costs × ℕ :=
  let received := AddressedMachineCutPrices.scoreWithWork costs width (.cut mask)
  (⟨mask,received.1.1,by
    rw [(AddressedMachineCutPrices.scoreWithWork_spec costs (.cut mask) positive fields).1,
      BinaryCutPriceSelection.cutScore_control_value]
    exact BinaryCutPriceSelection.maskScore_decodes costs mask⟩,received.2)

private theorem score_spec {n width : ℕ} (costs : Row n) (mask : Flags n)
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get costs i) width) :
    let result := score costs mask positive fields
    result.1.value = mask ∧ StoredBounded result.1.price (priceWidth n width) ∧
      result.2 ≤ AddressedMachineCutPrices.budget n width := by
  obtain ⟨price,_,paid⟩ := AddressedMachineCutPrices.scoreWithWork_spec costs (.cut mask) positive fields
  refine ⟨rfl,?_,paid⟩
  change StoredBounded (AddressedMachineCutPrices.scoreWithWork costs width (.cut mask)).1.1 (priceWidth n width)
  rw [price,BinaryCutPriceSelection.cutScore_control_value]
  exact (BinaryCutPriceSelection.cutScore_charge costs (.cut mask) positive fields).1

/-- The earlier row wins ties. The previous winning row retains its exact
price so this step reads and sums only the new mask. -/
def choose {n width : ℕ} (costs : Row n) (mask : Flags n) (prior : Option (Scored costs))
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get costs i) width) : Scored costs × ℕ :=
  let head := score costs mask positive fields
  match prior with
  | none => (head.1,head.2+4)
  | some previous =>
    let compared := InputRationalComparisonOutput.compare (priceWidth n width) head.1.price previous.price
    ((if compared.1.getD false then head.1 else previous),head.2+compared.2+4)

theorem choose_spec {n width : ℕ} (costs : Row n) (mask : Flags n) (prior : Option (Scored costs))
    (positive : 1 ≤ width) (fields : ∀ i, StoredBounded (get costs i) width)
    (fit : ∀ previous, prior = some previous → StoredBounded previous.price (priceWidth n width)) :
    let result := choose costs mask prior positive fields
    some result.1.value = (ChargedCutSelection.select (mask,0) (prior,0)).1.map Scored.value ∧
      StoredBounded result.1.price (priceWidth n width) ∧ result.2 ≤ budget n width := by
  let head := score costs mask positive fields
  obtain ⟨headValue,headFit,headPaid⟩ := score_spec costs mask positive fields
  rw [ChargedCutSelection.select_value]
  cases found : prior with
  | none =>
    simp only [choose,Option.map_none,Option.elim_none]
    have work : head.2+4 ≤ budget n width :=
      Nat.add_le_add_right (headPaid.trans (Nat.le_add_right _ _)) 4
    exact ⟨congrArg some headValue,headFit,work⟩
  | some previous =>
    have previousFit := fit previous found
    let compared := InputRationalComparisonOutput.compare (priceWidth n width) head.1.price previous.price
    obtain ⟨result,paid⟩ := InputRationalComparisonOutput.compare_spec headFit previousFit
    have decided : compared.1 = some ((EncodedCutSelection.maskCost (decodeRow costs) mask).le
        (EncodedCutSelection.maskCost (decodeRow costs) previous.value)) := by
      change (InputRationalComparisonOutput.compare (priceWidth n width) head.1.price previous.price).1 = _
      rw [result,le_decode,head.1.correct,previous.correct,headValue]
    have work : head.2+compared.2+4 ≤ budget n width :=
      Nat.add_le_add_right (Nat.add_le_add headPaid paid) 4
    change some (if compared.1.getD false then head.1 else previous).value =
        some (EncodedCutSelection.cheaper (decodeRow costs) mask previous.value) ∧
      StoredBounded (if compared.1.getD false then head.1 else previous).price (priceWidth n width) ∧
      head.2+compared.2+4 ≤ budget n width
    rw [decided]
    simp only [Option.getD_some,EncodedCutSelection.cheaper]
    split
    · exact ⟨congrArg some headValue,headFit,work⟩
    · exact ⟨rfl,previousFit,work⟩

open Polynomial in
theorem budget_eval (n width : Polynomial ℕ) (size : ℕ) :
    (budget n width).eval size = budget (n.eval size) (width.eval size) := by
  simp only [budget,AddressedMachineCutPrices.budget_eval,InputRationalComparisonOutput.budget_eval,
    priceWidth,eval_add,eval_mul,eval_one,eval_ofNat]

theorem budget_mono {n N width W : ℕ} (rows : n ≤ N) (fields : width ≤ W) :
    budget n width ≤ budget N W := by
  have priceWidths : priceWidth n width ≤ priceWidth N W := by
    unfold priceWidth
    gcongr
  have compared : InputRationalComparisonOutput.budget (priceWidth n width) ≤
      InputRationalComparisonOutput.budget (priceWidth N W) := by
    unfold InputRationalComparisonOutput.budget InputRationalComparisonOutput.fuelBudget
      InputRationalRowComparison.preparationBudget
    dsimp only
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add (AddressedMachineCutPrices.budget_mono rows fields) compared) 4

end DirectedFlowCutGap.MachineCoverRowChoice
