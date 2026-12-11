import DirectedFlowCutGap.ChargedEdgeThresholdDemands
import DirectedFlowCutGap.RationalTwoSideOracle
import DirectedFlowCutGap.StoredCorridorClosure

/-! Check a finite family of level cuts to certify the exact integer factor
with a supplied side assignment. -/
namespace DirectedFlowCutGap.RationalCheckedTwoSideOracle

open scoped NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge arcSet)
open RationalTwoSideOracle (cut levels levels_length representative_cut)

variable {n : Nat}

private def validateCuts (A : Adjacency n) (D : List (Edge n)) :
    List (Finset (Edge n)) → Bool × Nat
  | [] => (true, 1)
  | X :: tail =>
    let first := StoredCorridorClosure.check A D X
    if first.1 then
      let rest := validateCuts A D tail
      (rest.1, first.2 + rest.2 + 3)
    else (false, first.2 + 3)

private theorem validateCuts_value (A : Adjacency n) (D : List (Edge n))
    (cuts : List (Finset (Edge n))) :
    (validateCuts A D cuts).1 = true ↔
      ∀ X ∈ cuts, IsIntegralEdgeCut (graph A) X {e | e ∈ D} := by
  induction cuts with
  | nil => simp [validateCuts]
  | cons X tail ih =>
    have head := (Bool.eq_iff_iff.mp (StoredCorridorClosure.check_value A D X)).trans
      (RationalExactEdgeOracle.corridorFeasible_iff A D X)
    simp only [validateCuts, List.forall_mem_cons]
    split
    · rename_i passed
      exact ⟨fun all => ⟨head.mp passed, ih.mp all⟩, fun all => ih.mpr all.2⟩
    · rename_i refused
      simp only [Bool.false_eq_true, false_iff]
      exact fun good => refused (head.mpr good.1)

private theorem validateCuts_paid (A : Adjacency n) (D : List (Edge n))
    (cuts : List (Finset (Edge n))) :
    (validateCuts A D cuts).2 ≤ cuts.length * (StoredCorridorClosure.checkBudget n D.length + 3) + 1 := by
  induction cuts with
  | nil => simp [validateCuts]
  | cons X tail ih =>
    have fee := StoredCorridorClosure.check_paid A D X
    simp only [validateCuts, List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> omega

structure CheckedLevels (n : Nat) where
  cuts : List (Finset (Edge n))
  emptyAccepted : Bool

/-- Validate the finite level cuts once for the supplied side labels. The
recorded fee covers the shared demand construction and reached closure checks. -/
def prepareChecked (A : Adjacency n) (w : Weights n) (side : Edge n → Bool) :
    Option (CheckedLevels n) × Nat :=
  let demands := ChargedEdgeThresholdDemands.demands A w
  let cuts := (levels A w side).map (cut A w side)
  let checked := validateCuts A demands.1 cuts
  if checked.1 then
    let empty := StoredCorridorClosure.check A demands.1 ∅
    (some ⟨cuts, empty.1⟩, demands.2 + checked.2 + empty.2 + 3)
  else (none, demands.2 + checked.2 + 3)

private theorem prepareChecked_fields (A : Adjacency n) (w : Weights n) (side : Edge n → Bool)
    (entry : CheckedLevels n) (accepted : (prepareChecked A w side).1 = some entry) :
    entry.cuts = (levels A w side).map (cut A w side) ∧
    (∀ X ∈ entry.cuts, IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
    entry.emptyAccepted = RationalInstanceEdgeFactor.emptyCutAccepted A w := by
  have demandSet : {e | e ∈ RationalEdgeThresholds.demands A w} = edgeThresholdDemands (graph A) (weights w) := by
    ext e
    exact RationalEdgeThresholds.demands_iff A w e
  have empty : (StoredCorridorClosure.check A (RationalEdgeThresholds.demands A w) ∅).1 =
      RationalInstanceEdgeFactor.emptyCutAccepted A w := by
    apply Bool.eq_iff_iff.mpr
    rw [StoredCorridorClosure.check_value, RationalExactEdgeOracle.corridorFeasible_iff, demandSet,
      RationalInstanceEdgeFactor.emptyCutAccepted_iff]
  unfold prepareChecked at accepted
  simp only [ChargedEdgeThresholdDemands.demands_value] at accepted
  split at accepted
  · rename_i passed
    cases accepted
    refine ⟨rfl, ?_, empty⟩
    simpa only [demandSet] using (validateCuts_value A _ _).mp passed
  · contradiction

/-- Every real level is represented among the checked rational cuts, including
levels at discontinuities. The factor proof uses arbitrary nonnegative prices. -/
theorem prepareChecked_factor (A : Adjacency n) (w : Weights n) (side : Edge n → Bool)
    (entry : CheckedLevels n) (accepted : (prepareChecked A w side).1 = some entry) :
    HasEdgeRoundingFactor (graph A) (weights w) 1 := by
  obtain ⟨family, good, _⟩ := prepareChecked_fields A w side entry accepted
  refine ⟨zero_le_one, fun price => ?_⟩
  obtain ⟨d, hd, paid⟩ := TwoSideEdgeFactor.exists_level_cost (graph A) (weights w) price side
  obtain ⟨q, listed, agrees⟩ := representative_cut A w side hd
  have present : cut A w side q ∈ entry.cuts := family ▸ List.mem_map_of_mem listed
  have actual : cut A w side q ⊆ graphEdges (graph A) := by
    rw [agrees]
    exact TwoSideEdgeFactor.levelCut_actual _ _ _ _
  exact ⟨cut A w side q, actual, good _ present, by simpa only [agrees, one_mul] using paid⟩

def checkedFactor (A : Adjacency n) (w : Weights n) (side : Edge n → Bool) : Option Nat × Nat :=
  let checked := prepareChecked A w side
  (checked.1.map (fun entry => if entry.emptyAccepted then 0 else 1), checked.2)

theorem checkedFactor_spec (A : Adjacency n) (w : Weights n) (side : Edge n → Bool)
    {factor : Nat} (accepted : (checkedFactor A w side).1 = some factor) :
    factor = RationalInstanceEdgeFactor.least A w := by
  unfold checkedFactor at accepted
  cases prepared : (prepareChecked A w side).1 with
  | none => simp [prepared] at accepted
  | some entry =>
    have upper := RationalInstanceEdgeFactor.least_le_of_factor A w 1
      (by simpa only [Nat.cast_one] using prepareChecked_factor A w side entry prepared)
    have empty := (prepareChecked_fields A w side entry prepared).2.2
    simp only [prepared, Option.map_some, empty, Option.some.injEq] at accepted
    by_cases zero : RationalInstanceEdgeFactor.emptyCutAccepted A w = true
    · have value := (RationalInstanceEdgeFactor.emptyCutAccepted_zero A w).mp zero
      simpa only [zero, ite_true, value, eq_comm] using accepted
    · have nonzero : RationalInstanceEdgeFactor.least A w ≠ 0 :=
        fun h => zero ((RationalInstanceEdgeFactor.emptyCutAccepted_zero A w).mpr h)
      simp only [ite_eq_right zero] at accepted
      omega

theorem checkedFactor_paid {width : Nat} (A : Adjacency n) (w : Weights n) (side : Edge n → Bool)
    (fits : ∀ u v : Fin n, BinaryRational.StoredBounded w[u.val][v.val] width) :
    (checkedFactor A w side).2 ≤ ChargedEdgeThresholdDemands.demandBudget n width +
      (2 * (arcSet A).card + 4) *
        (StoredCorridorClosure.checkBudget n (RationalEdgeThresholds.demands A w).length + 3) + 1 := by
  have demand := ChargedEdgeThresholdDemands.demands_paid A w fits
  have checks := validateCuts_paid A (ChargedEdgeThresholdDemands.demands A w).1
    ((levels A w side).map (cut A w side))
  have empty := StoredCorridorClosure.check_paid A (ChargedEdgeThresholdDemands.demands A w).1 ∅
  simp only [ChargedEdgeThresholdDemands.demands_value, List.length_map] at checks empty
  rw [show 2 * (arcSet A).card + 4 = (levels A w side).length + 1 by
    rw [levels_length]]
  simp only [checkedFactor, prepareChecked, ChargedEdgeThresholdDemands.demands_value, Nat.add_mul, Nat.one_mul]
  split <;> omega

end DirectedFlowCutGap.RationalCheckedTwoSideOracle
