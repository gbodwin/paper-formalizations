import DirectedFlowCutGap.RationalBudgetProfile
import DirectedFlowCutGap.RationalEdgeBudgetThreshold
import DirectedFlowCutGap.ExactSmallEdgeFactors
import DirectedFlowCutGap.ExactEdgeWeightPadding
import DirectedFlowCutGap.WeakDecompositionCriticalBudgets

/-! Enumerate the dimension's budget cutovers once. Later rational queries
use a table with one optional rational cutover per possible factor failure. -/
namespace DirectedFlowCutGap.UniversalEdgeBudgetProfile

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeFactorRegions (Edge pairs mem_pairs)
open RationalStrictBudget (Threshold)
open ExactFlowCutGap (EdgeBound efg efg_le efg_round_atMost efg_le_path_length)

private def adjacencyOf {n : Nat} (edges : Finset (Edge n)) : Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v => decide ((u, v) ∈ edges)

private def graphs (n : Nat) : List (Adjacency n) :=
  (pairs n).sublists.map fun edges => adjacencyOf edges.toFinset

private theorem graphs_complete {n : Nat} (G : Digraph (Fin n)) : ∃ A ∈ graphs n, graph A = G := by
  classical
  let edges := (pairs n).filter fun e => decide (G.Adj e.1 e.2)
  refine ⟨adjacencyOf edges.toFinset, List.mem_map.mpr
    ⟨edges, List.mem_sublists.mpr (List.filter_sublist ..), rfl⟩, ?_⟩
  · ext u v
    change (adjacencyOf edges.toFinset)[u.val][v.val] = true ↔ G.Adj u v
    simp [adjacencyOf, edges, mem_pairs]

def dimensionEntry (n factor : Nat) : Option Threshold :=
  RationalBudgetProfile.least (graphs n |>.flatMap fun A =>
    (pairs n).sublists.flatMap fun P => RationalEdgeBudgetThreshold.entries A P factor)

theorem dimensionEntry_spec {n : Nat} (positive : 0 < n) (k : Nat) (W : ℝ≥0) :
    (∃ t, dimensionEntry n k = some t ∧ t.admits (W : ℝ)) ↔ k < efg n W := by
  classical
  rw [dimensionEntry, RationalBudgetProfile.least_admits]
  constructor
  · rintro ⟨t, listed, admits⟩
    obtain ⟨A, _, there⟩ := List.mem_flatMap.mp listed
    obtain ⟨P, _, here⟩ := List.mem_flatMap.mp there
    obtain ⟨w, fits, demands, c, violation⟩ :=
      (RationalEdgeBudgetThreshold.entries_counterprice A P k W).mp ⟨t, here, admits⟩
    by_contra! lower
    have oracle := WeakDecomposition.edge_factor_mono (efg_round_atMost positive (graph A) w fits)
      (show (efg n W : ℝ) ≤ k by exact_mod_cast lower)
    obtain ⟨X, edges, cuts, paid⟩ := oracle.round c
    exact (not_lt_of_ge paid) (violation X edges (fun s t member => cuts s t (demands (s, t) member)))
  · intro fails
    by_contra absent
    apply (not_le_of_gt fails)
    apply efg_le
    intro G w fits
    obtain ⟨A, listed, rfl⟩ := graphs_complete G
    have exactBudget : totalEdgeWeight (graph A) w ≤ W := fits.le
    let P := (pairs n).filter fun p => decide (p ∈ edgeThresholdDemands (graph A) w)
    have same (p : Edge n) : p ∈ P ↔ p ∈ edgeThresholdDemands (graph A) w := by
      simp only [P, List.mem_filter, mem_pairs, true_and, decide_eq_true_eq]
    refine ⟨Nat.cast_nonneg _, fun c => ?_⟩
    by_contra none
    have violation (X : Finset (Edge n)) (arcs : X ⊆ graphEdges (graph A))
        (cuts : IsIntegralEdgeCut (graph A) X {p | p ∈ P}) :
        (k : ℝ) * (weightedEdgeCost (graph A) c w : ℝ) < (edgeCutCost (graph A) c X : ℝ) :=
      not_le.mp (fun paid => none ⟨X, arcs, fun s t demand => cuts s t ((same (s, t)).mpr demand), paid⟩)
    obtain ⟨t, here, admits⟩ := (RationalEdgeBudgetThreshold.entries_counterprice A P k W).mpr
      ⟨w, exactBudget, fun p member => (same p).mp member, c, violation⟩
    have known : P ∈ (pairs n).sublists := List.mem_sublists.mpr (List.filter_sublist ..)
    exact absent ⟨t, List.mem_flatMap.mpr ⟨A, listed, List.mem_flatMap.mpr ⟨P, known, here⟩⟩, admits⟩

private def boundedDimensionEntry (n factor : Nat) : Option Threshold :=
  RationalBudgetProfile.least (graphs n |>.flatMap fun A =>
    (pairs n).sublists.flatMap fun P => RationalEdgeBudgetThreshold.boundedEntries A P factor)

private theorem boundedDimensionEntry_spec {n : Nat} (positive : 0 < n) (k : Nat) (W : ℝ≥0) :
    (∃ t, boundedDimensionEntry n k = some t ∧ t.admits (W : ℝ)) ↔ k < efg n W := by
  rw [← dimensionEntry_spec positive k W]
  simp only [boundedDimensionEntry, dimensionEntry, RationalBudgetProfile.least_admits]
  have same (A : Adjacency n) (P : List (Edge n)) :=
    (RationalEdgeBudgetThreshold.boundedEntries_counterprice A P k W).trans
      (RationalEdgeBudgetThreshold.entries_counterprice A P k W).symm
  constructor
  · rintro ⟨t, listed, admits⟩
    obtain ⟨A, a, there⟩ := List.mem_flatMap.mp listed
    obtain ⟨P, p, entry⟩ := List.mem_flatMap.mp there
    obtain ⟨result, smaller, tested⟩ := (same A P).mp ⟨t, entry, admits⟩
    exact ⟨result, List.mem_flatMap.mpr ⟨A, a, List.mem_flatMap.mpr ⟨P, p, smaller⟩⟩, tested⟩
  · rintro ⟨t, listed, admits⟩
    obtain ⟨A, a, there⟩ := List.mem_flatMap.mp listed
    obtain ⟨P, p, entry⟩ := List.mem_flatMap.mp there
    obtain ⟨result, smaller, tested⟩ := (same A P).mpr ⟨t, entry, admits⟩
    exact ⟨result, List.mem_flatMap.mpr ⟨A, a, List.mem_flatMap.mpr ⟨P, p, smaller⟩⟩, tested⟩

private theorem nonnegative_threshold {n k : Nat} (option : Option Threshold)
    (spec : ∀ W : ℝ≥0, (∃ t, option = some t ∧ t.admits (W : ℝ)) ↔ k < efg n W) :
    ∀ t ∈ option, 0 ≤ t.value := by
  intro t listed
  by_contra! below
  have admitted : t.admits ((0 : ℝ≥0) : ℝ) := Or.inl (by
    rw [NNReal.coe_zero]
    exact Rat.cast_lt_zero.mpr below)
  have impossible := (spec 0).mp ⟨t, by simpa using listed, admitted⟩
  rw [ExactFlowCutGap.efg_zero_of_small_budget (by norm_num : (0 : ℝ≥0) < 1)] at impossible
  omega

private theorem boundedDimensionEntry_eq {n : Nat} (positive : 0 < n) (k : Nat) :
    boundedDimensionEntry n k = dimensionEntry n k := by
  have left := boundedDimensionEntry_spec positive k
  have right := dimensionEntry_spec positive k
  apply RationalBudgetProfile.eq_of_admitsRational (nonnegative_threshold _ left) (nonnegative_threshold _ right)
  intro W sign
  let r : ℚ≥0 := ⟨W, sign⟩
  have value : ((r : ℝ≥0) : ℝ) = (W : ℝ) := rfl
  apply Bool.eq_iff_iff.mpr
  rw [RationalBudgetProfile.admitsRational_spec, RationalBudgetProfile.admitsRational_spec, ← value]
  exact (left (r : ℝ≥0)).trans (right (r : ℝ≥0)).symm

theorem dimensionEntry_width {n k : Nat} (positive : 0 < n) (factor : k ≤ n) {t : Threshold}
    (found : dimensionEntry n k = some t) :
    RationalTightSystemWidths.Fits (2 ^ RationalEdgeBudgetThreshold.thresholdBits n) t.value := by
  have small : boundedDimensionEntry n k = some t := (boundedDimensionEntry_eq positive k).trans found
  obtain ⟨selected, member, value⟩ := RationalBudgetProfile.least_value_mem small
  obtain ⟨A, _, there⟩ := List.mem_flatMap.mp member
  obtain ⟨P, _, entry⟩ := List.mem_flatMap.mp there
  have within := RationalEdgeBudgetThreshold.boundedEntry_width factor entry
  rw [value] at within
  have bound := RationalEdgeBudgetThreshold.thresholdBound_le_two_pow n
  exact ⟨within.1.trans bound, within.2.trans bound⟩

/-- Store one rational boundary and equality flag for each possibly failing
integer factor, with an empty entry for a factor that never fails. -/
def build (n : Nat) : Vector (Option Threshold) (n - 1) :=
  Vector.ofFn fun k => dimensionEntry n k.val

theorem table_entry_width {n : Nat} (i : Fin (n - 1)) {t : Threshold} (found : (build n).get i = some t) :
    RationalTightSystemWidths.Fits (2 ^ RationalEdgeBudgetThreshold.thresholdBits n) t.value := by
  have inRange := i.isLt
  have exactEntry : dimensionEntry n i.val = some t := by
    simpa only [build, Vector.get_ofFn] using found
  exact dimensionEntry_width (n := n) (k := i.val) (by omega) (by omega) exactEntry

def lookup {n : Nat} (table : Vector (Option Threshold) (n - 1)) (W : ℚ≥0) : Nat :=
  ((Finset.range (n - 1)).filter fun k =>
    RationalBudgetProfile.admitsRational (table.toArray[k]?.getD none) (W : ℚ)).card

theorem lookup_build (n : Nat) (W : ℚ≥0) : lookup (build n) W = efg n (W : ℝ≥0) := by
  by_cases positive : 0 < n
  · unfold lookup
    have matching : ((Finset.range (n - 1)).filter fun k =>
        RationalBudgetProfile.admitsRational ((build n).toArray[k]?.getD none) (W : ℚ)) =
        Finset.range (efg n (W : ℝ≥0)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      have test (inside : k < n - 1) :
          RationalBudgetProfile.admitsRational ((build n).toArray[k]?.getD none) (W : ℚ) = true ↔
            k < efg n (W : ℝ≥0) := by
        have arrayBound : k < (build n).toArray.size := by simpa only [Vector.size_toArray] using inside
        rw [Array.getElem?_eq_getElem arrayBound, Option.getD_some]
        simp only [build, Vector.toArray_ofFn, Array.getElem_ofFn, RationalBudgetProfile.admitsRational_spec]
        exact dimensionEntry_spec positive k (W : ℝ≥0)
      exact ⟨fun h => (test h.1).mp h.2, fun lower =>
        let inside := lower.trans_le (efg_le_path_length n (W : ℝ≥0))
        ⟨inside, (test inside).mpr lower⟩⟩
    rw [matching, Finset.card_range]
  · have zero : n = 0 := by omega
    subst n
    simp [lookup, ExactFlowCutGap.efg_zero_of_card_le_one]

/-- A reachable power-of-two level has a rational critical budget.
The equality flag describes whether the level is reached at that budget. -/
theorem critical_budget_eq {n level : Nat} (positive : 0 < n) {record : Threshold}
    (found : dimensionEntry n (2^level - 1) = some record) :
    ExactFlowCutGap.criticalFactorBudget n level = (record.value : ℝ).toNNReal ∧
      (2^level ≤ efg n ((record.value : ℝ).toNNReal) ↔ record.includesEndpoint = true) := by
  let k : Nat := 2^level - 1
  have reachable (W : ℝ≥0) : 2^level ≤ efg n W ↔ record.admits (W : ℝ) := by
    have test : record.admits (W : ℝ) ↔ k < efg n W := by
      simpa only [k, found, Option.some.injEq, exists_eq_left'] using dimensionEntry_spec positive k W
    rw [test]
    have power : (0 : Nat) < 2^level := by positivity
    dsimp [k]
    omega
  have nonnegative : 0 ≤ (record.value : ℝ) := by
    by_contra! below
    have valid := (reachable 0).mpr (Or.inl (by simpa using below))
    rw [ExactFlowCutGap.efg_zero_of_small_budget (W := 0) (by norm_num)] at valid
    have power : (0 : Nat) < 2^level := by positivity
    omega
  let B := (record.value : ℝ).toNNReal
  have exactB : (B : ℝ) = (record.value : ℝ) := Real.coe_toNNReal _ nonnegative
  let S := {W : ℝ≥0 | 2^level ≤ efg n W}
  have reached : B + 1 ∈ S := (reachable _).mpr (Or.inl (by rw [← exactB]; exact_mod_cast (lt_add_of_pos_right B one_pos)))
  have infimum : sInf S = B := by
    apply le_antisymm
    · by_contra! before
      obtain ⟨U, greater, smaller⟩ := exists_between before
      have reachedU : U ∈ S := (reachable _).mpr (Or.inl (by rw [← exactB]; exact_mod_cast greater))
      have lower : sInf S ≤ U := csInf_le ⟨0, fun _ _ => bot_le⟩ reachedU
      exact (not_le_of_gt smaller) lower
    · apply le_csInf (Set.nonempty_of_mem reached)
      intro W hits
      apply NNReal.coe_le_coe.mp
      rw [exactB]
      exact ((reachable W).mp hits).elim le_of_lt (fun eq => eq.2.le)
  refine ⟨infimum, ?_⟩
  rw [reachable B, exactB]
  simp [Threshold.admits]

end DirectedFlowCutGap.UniversalEdgeBudgetProfile
