import DirectedFlowCutGap.AddressedVectorSetup
import DirectedFlowCutGap.BinaryFractionalRows

/-! Read the original literal numerator and denominator bits through addressed
storage, preserving their padding and the order of repeated price queries. -/
namespace DirectedFlowCutGap.AddressedFractionFields

open BinaryArithmetic (Bits value)
open BinaryRational (Fraction StoredBounded)
open BinaryFractionalRows (Row get)
open Polynomial

private def restore : List Bits → List Bits → Option (List Fraction × ℕ)
  | [], [] => some ([], 4)
  | numerator :: numerators, denominator :: denominators =>
    let decoded := DirectNaturalView.decode denominator
    if positive : 0 < decoded.1 then
      let valid : 0 < value denominator := by
        simpa only [decoded, DirectNaturalView.decode_eq, BinaryNaturalView.decode_value] using positive
      (restore numerators denominators).map fun (tail, work) =>
        (⟨numerator, denominator, valid⟩ :: tail, decoded.2 + work + 8)
    else none
  | _, _ => none

private def restoreBudget {R : Type*} [Semiring R] (width : R) : R := 16 * (width + 1)^2 + 8

private theorem restore_spec (prices : List Fraction) {width : ℕ}
    (stored : ∀ price ∈ prices, StoredBounded price width) :
    ∃ work ≤ prices.length * restoreBudget width + 4,
      restore (prices.map Fraction.num) (prices.map Fraction.den) = some (prices, work) := by
  induction prices with
  | nil => exact ⟨4, by simp, rfl⟩
  | cons price tail ih =>
    obtain ⟨work, tailPaid, tailValue⟩ := ih
      (fun entry inTail => stored entry (List.mem_cons_of_mem price inTail))
    let decoded := DirectNaturalView.decode price.den
    have correct : decoded.1 = value price.den := by
      simp only [decoded, DirectNaturalView.decode_eq, BinaryNaturalView.decode_value]
    have positive : 0 < decoded.1 := correct ▸ price.den_pos
    have limb : price.den.length ≤ width := (stored price (List.mem_cons_self ..)).2
    have paid : decoded.2 ≤ 16 * (width + 1)^2 := by
      dsimp only [decoded]
      rw [DirectNaturalView.decode_eq]
      exact (BinaryNaturalView.decode_paid _).trans (by gcongr)
    refine ⟨decoded.2 + work + 8, ?_, ?_⟩
    · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      unfold restoreBudget at *
      omega
    · have unchanged : (⟨price.num, price.den, correct ▸ positive⟩ : Fraction) = price := by
        cases price
        rfl
      have checked : 0 < (DirectNaturalView.decode price.den).1 := positive
      simp only [List.map_cons, restore, dite_eq_left checked, tailValue, Option.map_some]
      change some (⟨price.num, price.den, _⟩ :: tail, decoded.2 + work + 8) = _
      rw [unchanged]

def read {n : ℕ} (prices : Row n) (points : List (Fin n)) (source : Bits) :
    Option (List Fraction × ℕ) := do
  let (nums, numWork) ← AddressedVectorSetup.readMany [] (prices.map Fraction.num) points source
  let (dens, denWork) ← AddressedVectorSetup.readMany [] (prices.map Fraction.den) points source
  let (fields, decodeWork) ← restore nums dens
  return (fields, numWork + denWork + decodeWork + 4*n + 8)

def budget {R : Type*} [Semiring R] (n count width : R) : R :=
  2 * AddressedVectorSetup.readManyBudget n count (n+1) width +
    count * restoreBudget width + 4 + 4*n + 8

theorem read_spec {n width : ℕ} (prices : Row n) (points : List (Fin n)) (source : Bits)
    (stored : ∀ i, StoredBounded (get prices i) width) :
    ∃ work ≤ budget n points.length width,
      read prices points source = some (points.map (get prices), work) := by
  let chosen := points.map (get prices)
  have numWidth (i : Fin n) : ((prices.map Fraction.num)[i.val]).length ≤ width := by
    rw [Vector.getElem_map]
    exact (stored i).1
  have denWidth (i : Fin n) : ((prices.map Fraction.den)[i.val]).length ≤ width := by
    rw [Vector.getElem_map]
    exact (stored i).2
  obtain ⟨numWork, numPaid, nums⟩ := AddressedVectorSetup.readMany_spec [] (prices.map Fraction.num)
    points source (Nat.zero_le _) (BinaryNaturalOperations.size_le_self _) numWidth
  obtain ⟨denWork, denPaid, dens⟩ := AddressedVectorSetup.readMany_spec [] (prices.map Fraction.den)
    points source (Nat.zero_le _) (BinaryNaturalOperations.size_le_self _) denWidth
  have restored (price : Fraction) (found : price ∈ chosen) : StoredBounded price width := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp found
    exact stored i
  obtain ⟨decodeWork, decodePaid, decoded⟩ := restore_spec chosen restored
  have rawNum : AddressedVectorSetup.readMany [] (prices.map Fraction.num) points source =
      some (chosen.map Fraction.num, numWork) := by
    simpa only [chosen, List.map_map, Function.comp_def, BinaryFractionalRows.get, Vector.getElem_map] using nums
  have rawDen : AddressedVectorSetup.readMany [] (prices.map Fraction.den) points source =
      some (chosen.map Fraction.den, denWork) := by
    simpa only [chosen, List.map_map, Function.comp_def, BinaryFractionalRows.get, Vector.getElem_map] using dens
  refine ⟨numWork + denWork + decodeWork + 4*n + 8, ?_, ?_⟩
  · unfold budget
    have length : chosen.length = points.length := List.length_map ..
    rw [length] at decodePaid
    omega
  · simp [read, rawNum, rawDen, decoded, Bind.bind]
    rfl

theorem budget_eval (n count width : Polynomial ℕ) (x : ℕ) :
    (budget n count width).eval x = budget (n.eval x) (count.eval x) (width.eval x) := by
  simp only [budget, restoreBudget, AddressedVectorSetup.readManyBudget_eval, eval_add, eval_mul,
    eval_pow, eval_ofNat, eval_one]

theorem budget_mono {m n p q b B : ℕ} (size : m ≤ n) (count : p ≤ q) (width : b ≤ B) :
    budget m p b ≤ budget n q B := by
  unfold budget restoreBudget AddressedVectorSetup.readManyBudget AddressedVectorSetup.packBudget
    AddressedVectorSetup.heapBudget AddressedVectorRead.budget AddressedVectorRead.keyBudget
  dsimp only
  gcongr

end DirectedFlowCutGap.AddressedFractionFields
