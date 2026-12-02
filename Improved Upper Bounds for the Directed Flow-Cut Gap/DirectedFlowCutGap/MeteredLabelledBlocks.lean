import DirectedFlowCutGap.LabelledSurplusDraw
import DirectedFlowCutGap.MeasuredSurplusExcessPreparation

/-! A reached label block uses the existing binary quota preparation.
The below-unit branch obtains the singleton empty family directly. -/
namespace DirectedFlowCutGap.MeteredLabelledBlocks

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open BinaryRational (StoredBounded decode)
open RationalEdgeDecomposition (originalTotal)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open MeasuredUnitBudgetPreparation (arcMass arcMass_bounds arcMass_value)
open MeasuredCommonQuotaPreparation (massWidth)
open SurplusExcessWire (Accepted)

private def ownedAdjacency {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k)
    (owner : Fin k) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => A[s.val][t.val] && decide (label s = owner)

private theorem owned_eq {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) (owner : Fin k) :
    ownedAdjacency A label owner = RefinedSurplusBlocks.restrict A (LabelledSurplusDraw.block A label owner) := by
  apply Vector.ext
  intro s hs
  apply Vector.ext
  intro t ht
  let u : Fin n := ⟨s,hs⟩
  let v : Fin n := ⟨t,ht⟩
  have actual : (u,v) ∈ arcSet A ↔ A[s][t] = true := by
    rw [arcSet_value, mem_graphEdges]
    rfl
  simp only [ownedAdjacency, RefinedSurplusBlocks.restrict, Vector.getElem_ofFn]
  change (A[s][t] && decide (label u = owner)) =
    (A[s][t] && decide ((u,v) ∈ LabelledSurplusDraw.block A label owner))
  simp only [LabelledSurplusDraw.block, Finset.mem_filter, actual]
  cases edge : A[s][t] <;> simp

private def buildBlock {n : Nat} (A : Adjacency n) (w : Weights n) :
    Option (List (Finset (Edge n))) × Nat :=
  let total := arcMass A w
  let tested := BinaryArithmetic.compare total.1.num total.1.den
  let initial := total.2 + tested.steps
  if tested.less then (some [∅], initial+6)
  else
    let prepared := MeasuredSurplusExcessPreparation.prepare A w
    (prepared.1, initial+prepared.2+6)

private def buildBudget (n width : Nat) : Nat :=
  BinaryFractionalRows.sumBound (n*n) width + 16*(massWidth n width+1) +
    MeasuredSurplusExcessPreparation.budget n width + 6

private theorem buildBlock_spec {n width : Nat} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (size : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (buildBlock A w).1 = (if originalTotal A w < 1 then some [∅]
      else if Accepted A w then some (NormalizedSurplusQuota.cuts A w) else none) ∧
    (buildBlock A w).2 ≤ buildBudget n width := by
  let total := arcMass A w
  let compared := BinaryArithmetic.compare total.1.num total.1.den
  have tested : compared.less = true ↔ originalTotal A w < 1 := by
    unfold compared
    rw [(BinaryArithmetic.compare_spec _ _).1, ← arcMass_value A w]
    change BinaryArithmetic.value total.1.num < BinaryArithmetic.value total.1.den ↔
      (BinaryArithmetic.value total.1.num : ℚ≥0) / (BinaryArithmetic.value total.1.den : ℚ≥0) < 1
    rw [div_lt_iff₀ (Nat.cast_pos.mpr total.1.den_pos), one_mul]
    norm_cast
  obtain ⟨fitsTotal, paidTotal⟩ := arcMass_bounds A w positive fits
  change total.2 ≤ BinaryFractionalRows.sumBound (n*n) width at paidTotal
  have paidCompare : compared.steps ≤ 16*(massWidth n width+1) :=
    (BinaryArithmetic.compare_spec total.1.num total.1.den).2.2.trans
    (Nat.mul_le_mul_left 16 (Nat.add_le_add_right (max_le fitsTotal.1 fitsTotal.2) 1))
  have prepared := MeasuredSurplusExcessPreparation.prepare_spec A w positive size fits
  change (if compared.less then (some [∅], total.2+compared.steps+6) else
    ((MeasuredSurplusExcessPreparation.prepare A w).1,
      total.2+compared.steps+(MeasuredSurplusExcessPreparation.prepare A w).2+6)).1 = _ ∧
    (if compared.less then (some [∅], total.2+compared.steps+6) else
    ((MeasuredSurplusExcessPreparation.prepare A w).1,
      total.2+compared.steps+(MeasuredSurplusExcessPreparation.prepare A w).2+6)).2 ≤ _
  unfold buildBudget
  by_cases small : originalTotal A w < 1
  · rw [ite_eq_left small, ite_eq_left (tested.mpr small)]
    exact ⟨rfl, by dsimp only; omega⟩
  · have above : compared.less ≠ true := fun yes => small (tested.mp yes)
    rw [ite_eq_right small, ite_eq_right above]
    exact ⟨prepared.1, by dsimp only; omega⟩

def run {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (owner : Fin k) : Option (List (Finset (Edge n))) × Nat :=
  let output := buildBlock (ownedAdjacency A label owner) w
  (output.1, output.2 + 20*n*n+12*n+8)

def budget (n width : Nat) : Nat := buildBudget n width + 20*n*n+12*n+8

theorem run_spec {n k width : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (owner : Fin k) (positive : 1 ≤ width) (size : n.size ≤ width)
    (fits : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    let S := LabelledSurplusDraw.block A label owner
    let B := RefinedSurplusBlocks.restrict A S
    (run A w label owner).1 = (if originalTotal B w < 1 ∨ Accepted B w then
      some (RefinedSurplusBlocks.localCuts A w S) else none) ∧
      (run A w label owner).2 ≤ budget n width := by
  let S := LabelledSurplusDraw.block A label owner
  let B := RefinedSurplusBlocks.restrict A S
  have prepared := buildBlock_spec B w positive size fits
  have owned : ownedAdjacency A label owner = B := owned_eq A label owner
  change (run A w label owner).1 = (if originalTotal B w < 1 ∨ Accepted B w then
      some (RefinedSurplusBlocks.localCuts A w S) else none) ∧
    (run A w label owner).2 ≤ budget n width
  unfold run budget
  simp only [owned]
  refine ⟨?_, by have paid := prepared.2; omega⟩
  unfold RefinedSurplusBlocks.localCuts
  change (buildBlock B w).1 = (if originalTotal B w < 1 ∨ Accepted B w then
    some (if originalTotal B w < 1 then [∅] else NormalizedSurplusQuota.cuts B w) else none)
  rw [prepared.1]
  by_cases small : originalTotal B w < 1
  · simp [small]
  · simp [small]

end DirectedFlowCutGap.MeteredLabelledBlocks
