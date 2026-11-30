import DirectedFlowCutGap.AddressedFractionFields
import DirectedFlowCutGap.AddressedFlagVector
import DirectedFlowCutGap.BinaryCutPriceSelection

/-! Score a returned mask by reading both its flags and its raw prices from
addressed storage. The binary summation and its reference charge are unchanged. -/
namespace DirectedFlowCutGap.AddressedCutPrices

open BinaryRational (Fraction StoredBounded zero)
open BinaryFractionalRows (Row get sum)
open CachedReferenceExecution (FastState)
open Polynomial

private def select {n : ℕ} (stored : FastState 1) :
    List (Fin n) → List Fraction → Option (List Fraction × ℕ)
  | [], [] => some ([], 4)
  | i :: indices, price :: prices =>
    let flag := AddressedFlagVector.readRetained stored i
    (select stored indices prices).map fun (tail, work) =>
      ((if flag.1 then price else zero) :: tail, flag.2 + work + 4)
  | _, _ => none

private def selectBudget {R : Type*} [Semiring R] (n count : R) : R :=
  count * (AddressedFlagVector.readBudget n + 4) + 4

private theorem select_spec {n : ℕ} (costs : Row n) (mask : Vector Bool n) (points : List (Fin n)) :
    ∃ work ≤ selectBudget n points.length,
      select (AddressedFlagVector.packRetained mask []).1 points (points.map (get costs)) =
        some (points.map (fun i => if mask[i.val] then get costs i else zero), work) := by
  induction points with
  | nil => exact ⟨4, by simp [selectBudget], rfl⟩
  | cons i rest ih =>
    obtain ⟨work, restPaid, restValue⟩ := ih
    let flag := AddressedFlagVector.readRetained (AddressedFlagVector.packRetained mask []).1 i
    have flagValue : flag.1 = mask[i.val] := by
      simp only [flag, AddressedFlagVector.readRetained_pack, AddressedFlagVector.read_value]
    have flagPaid : flag.2 ≤ AddressedFlagVector.readBudget n := by
      simpa only [flag, AddressedFlagVector.readRetained_pack] using AddressedFlagVector.read_paid mask [] i
    refine ⟨flag.2 + work + 4, ?_, ?_⟩
    · rw [List.length_cons]
      unfold selectBudget at *
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · simp only [List.map_cons, select, restValue, Option.map_some]
      change some ((if flag.1 then get costs i else zero) :: _, flag.2 + work + 4) = _
      rw [flagValue]

def maskFields {n : ℕ} (costs : Row n) (mask : Vector Bool n) : Option (List Fraction × ℕ) := do
  let stored := AddressedFlagVector.packRetained mask []
  let points := List.finRange n
  let (prices, priceWork) ← AddressedFractionFields.read costs points []
  let (fields, flagWork) ← select stored.1 points prices
  return (fields, stored.2 + priceWork + flagWork + 8)

def budget {R : Type*} [Semiring R] (n width : R) : R :=
  AddressedFlagVector.packBudget n + AddressedFractionFields.budget n n width + selectBudget n n + 8

theorem maskFields_spec {n width : ℕ} (costs : Row n) (mask : Vector Bool n)
    (stored : ∀ i, StoredBounded (get costs i) width) :
    ∃ work ≤ budget n width, maskFields costs mask = some (BinaryCutPriceSelection.fields costs mask, work) := by
  let points := List.finRange n
  let flags := AddressedFlagVector.packRetained mask []
  obtain ⟨prices, pricesPaid, pricesValue⟩ := AddressedFractionFields.read_spec costs points [] stored
  obtain ⟨maskWork, maskPaid, maskValue⟩ := select_spec costs mask points
  have flagsPaid : flags.2 ≤ AddressedFlagVector.packBudget n := AddressedFlagVector.pack_paid mask []
  have length : points.length = n := List.length_finRange
  have fields : points.map (fun i => if mask[i.val] then get costs i else zero) =
      BinaryCutPriceSelection.fields costs mask := by
    simp only [points, List.finRange, List.map_ofFn, Function.comp_def, BinaryCutPriceSelection.fields]
  refine ⟨flags.2 + prices + maskWork + 8, ?_, ?_⟩
  · rw [length] at pricesPaid maskPaid
    unfold budget
    omega
  · change (AddressedFractionFields.read costs points []).bind (fun row =>
      (select (AddressedFlagVector.packRetained mask []).1 points row.1).bind fun selected =>
        some (selected.1, flags.2 + row.2 + selected.2 + 8)) = _
    rw [pricesValue]
    change (select (AddressedFlagVector.packRetained mask []).1 points (points.map (get costs))).bind
      (fun selected => some (selected.1, flags.2 + prices + selected.2 + 8)) = _
    rw [maskValue]
    change some (points.map (fun i => if mask[i.val] then get costs i else zero),
      flags.2 + prices + maskWork + 8) = _
    rw [fields]

def cutScore {n : ℕ} (costs : Row n) : EncodedVertexSolver.Output n → (Fraction × ℕ) × ℕ
  | .cut mask =>
    match maskFields costs mask with
    | some (selected, work) => (sum selected, work)
    | none => ((zero, 0), 0)
  | .invalid | .infeasible _ => ((zero, 0), 0)

theorem cutScore_spec {n width : ℕ} (costs : Row n) (out : EncodedVertexSolver.Output n)
    (stored : ∀ i, StoredBounded (get costs i) width) :
    (cutScore costs out).1 = BinaryCutPriceSelection.cutScore costs out ∧ (cutScore costs out).2 ≤ budget n width := by
  cases out with
  | cut mask =>
    obtain ⟨fee, paid, arrived⟩ := maskFields_spec costs mask stored
    simpa only [cutScore, arrived, BinaryCutPriceSelection.cutScore, BinaryCutPriceSelection.maskScore, true_and]
      using paid
  | invalid | infeasible _ => exact ⟨rfl, Nat.zero_le _⟩

theorem budget_eval (n width : Polynomial ℕ) (x : ℕ) :
    (budget n width).eval x = budget (n.eval x) (width.eval x) := by
  simp only [budget, selectBudget, AddressedFlagVector.packBudget_eval, AddressedFlagVector.readBudget_eval,
    AddressedFractionFields.budget_eval, eval_add, eval_mul, eval_ofNat]

theorem budget_mono {m n b B : ℕ} (size : m ≤ n) (width : b ≤ B) : budget m b ≤ budget n B := by
  have selection : selectBudget m m ≤ selectBudget n n := by
    unfold selectBudget
    exact Nat.add_le_add_right
      (Nat.mul_le_mul size (Nat.add_le_add_right (AddressedFlagVector.readBudget_mono size) 4)) 4
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (AddressedFlagVector.packBudget_mono size)
      (AddressedFractionFields.budget_mono size size width)) selection) 8

end DirectedFlowCutGap.AddressedCutPrices
