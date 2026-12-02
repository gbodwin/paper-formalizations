import DirectedFlowCutGap.RationalNearUnitEdgeFamily
import DirectedFlowCutGap.RationalMandatoryQuotaFamily
import DirectedFlowCutGap.ExactFourCycleEdgeFactor

/-! On the small-surplus guard, the arcs heavier than the surplus either
carry at least one quarter of a unit or there is no reachable demand. -/
namespace DirectedFlowCutGap.NormalizedSurplusQuota

open scoped BigOperators NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalTotal originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge)
open RationalNearUnitEdgeFamily (mandatory mandatory_on_path)
open RationalMandatoryQuotaFamily (mass normalize normalize_weight normalize_total normalize_cap_of)
open RationalPositiveArcEdgeFamily (positiveArcs positiveArcs_mem)
open ExactFlowCutGap (efg two_le_efg_of_four_le_of_one_lt)

def Band (n : Nat) (W : ℚ≥0) (commonCount : Nat) : Prop :=
  4 ≤ n ∧ 1 < W ∧ ((n - 1 - commonCount : Nat) : ℚ≥0) * (W - 1) ≤ 3/4

instance (n : Nat) (W : ℚ≥0) (commonCount : Nat) : Decidable (Band n W commonCount) := by
  unfold Band
  infer_instance

private theorem mandatory_mass {n : Nat} (A : Adjacency n) (w : Weights n)
    (band : Band n (originalTotal A w) (mandatory A w).card)
    {s t : Fin n} (path : SimplePath (graph A) s t)
    (far : (s,t) ∈ edgeThresholdDemands (graph A) (weights w)) :
    (1/4 : ℚ≥0) ≤ mass A w (mandatory A w) := by
  let M := mandatory A w
  let W := originalTotal A w
  have within : M ⊆ path.edges := mandatory_on_path A w band.2.1.le path far
  have count : path.edges.card ≤ n - 1 := by
    rw [SimplePath.card_edges]
    have length := path.edgeLength_lt_card
    simp only [Fintype.card_fin] at length
    omega
  have offCount : (path.edges \ M).card ≤ n - 1 - M.card := by
    rw [Finset.card_sdiff_of_subset within]
    exact Nat.sub_le_sub_right count _
  have small : (∑ e ∈ path.edges \ M, originalWeight A w e) ≤ 3/4 := by
    calc
      _ ≤ ∑ _ ∈ path.edges \ M, (W - 1) := by
        apply Finset.sum_le_sum
        intro e member
        have omitted := (Finset.mem_sdiff.mp member).2
        have paid : 1 + originalWeight A w e ≤ W := le_of_not_gt fun above =>
          omitted (Finset.mem_filter.mpr ⟨Finset.mem_univ _, above⟩)
        exact (le_tsub_iff_right band.2.1.le).mpr (by simpa only [add_comm] using paid)
      _ = ((path.edges \ M).card : ℚ≥0) * (W - 1) := by simp
      _ ≤ ((n - 1 - M.card : Nat) : ℚ≥0) * (W - 1) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr offCount) zero_le
      _ ≤ 3/4 := band.2.2
  have values : ((∑ e ∈ path.edges, originalWeight A w e : ℚ≥0) : ℝ≥0) = path.edgeWeight (weights w) := by
    rw [NNRat.cast_sum, SimplePath.edgeWeight]
    exact Finset.sum_congr rfl fun e seen => (originalWeight_eq A w e).trans
      (actualEdgeWeight_of_adj _ _ (path.edge_adj seen))
  have distance := (coe_le_edgeDistance_iff (graph A) (weights w) s t 1).mp far path
  rw [← values] at distance
  have enough : 1 ≤ ∑ e ∈ path.edges, originalWeight A w e := by exact_mod_cast distance
  rw [← Finset.sum_sdiff within (f := originalWeight A w)] at enough
  have total : (3/4 : ℚ≥0) + 1/4 = 1 := by norm_num
  exact (add_le_add_iff_left (3/4 : ℚ≥0)).mp (total.le.trans (enough.trans (add_le_add small le_rfl)))

private theorem normalized_cap {n : Nat} (A : Adjacency n) (w : Weights n)
    (enough : (1/4 : ℚ≥0) ≤ mass A w (mandatory A w)) (e : Edge n) :
    originalWeight A (normalize A w (mandatory A w)) e ≤ 4 * originalWeight A w e := by
  apply normalize_cap_of A w _ ((by norm_num : (0 : ℚ≥0) < 1/4).trans_le enough) _ e
  calc
    _ = 4 * (1/4 : ℚ≥0) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left enough zero_le

private theorem normalized_support {n : Nat} (A : Adjacency n) (w : Weights n) :
    positiveArcs A (normalize A w (mandatory A w)) ⊆ mandatory A w := by
  intro e present
  let q := normalize A w (mandatory A w)
  obtain ⟨arc, positive⟩ := (positiveArcs_mem A q e).mp present
  have weight : (originalWeight A q e : ℝ≥0) = weights q e :=
    (originalWeight_eq A q e).trans (actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp arc))
  by_contra absent
  rw [← weight] at positive
  change 0 < ((originalWeight A (normalize A w (mandatory A w)) e : ℚ≥0) : ℝ≥0) at positive
  rw [normalize_weight, ite_eq_right absent, NNRat.cast_zero] at positive
  exact (lt_irrefl _ positive)

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  let support := mandatory A w
  if (1/4 : ℚ≥0) ≤ mass A w support ∧ support.card ≤ n then
    RationalUnitBudgetEdgeFamily.quotaCuts A (normalize A w support)
  else [∅]

theorem cuts_spec_of_mass {n : Nat} (A : Adjacency n) (w : Weights n)
    (nodes : 4 ≤ n) (aboveOne : 1 < originalTotal A w)
    (forcedMass : ∀ {s t : Fin n} (_path : SimplePath (graph A) s t),
      (s,t) ∈ edgeThresholdDemands (graph A) (weights w) →
      (1/4 : ℚ≥0) ≤ mass A w (mandatory A w)) :
    let L := cuts A w
    0 < L.length ∧ L.length ≤ 2 * n ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        4 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have hn : 0 < n := by omega
  have above : (1 : ℝ≥0) < totalEdgeWeight (graph A) (weights w) := by
    rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast A w]
    exact_mod_cast aboveOne
  have factor := two_le_efg_of_four_le_of_one_lt nodes above
  dsimp only
  by_cases enough : (1/4 : ℚ≥0) ≤ mass A w (mandatory A w) ∧ (mandatory A w).card ≤ n
  · let q := normalize A w (mandatory A w)
    have positive := (by norm_num : (0 : ℚ≥0) < 1/4).trans_le enough.1
    have supported := normalized_support A w
    have few := (Finset.card_le_card supported).trans enough.2
    obtain ⟨nonempty, horizon, single, loss⟩ :=
      RationalUnitBudgetEdgeFamily.quotaCuts_spec hn A q (normalize_total A w _ positive) few
    rw [cuts, ite_eq_left enough]
    refine ⟨nonempty, horizon, ?_, fun e => (loss e).trans ?_⟩
    · intro X member
      obtain ⟨e, present, rfl⟩ := single X member
      have arc := ((positiveArcs_mem A q e).mp present).1
      refine ⟨Finset.singleton_subset_iff.mpr arc, fun s t demand path => ?_⟩
      have within := mandatory_on_path A w aboveOne.le path ((demands_iff A w (s,t)).mp demand)
      exact ⟨e, within (supported present), Finset.mem_singleton_self _⟩
    · have cap : (originalWeight A q e : ℝ) ≤ 4 * (originalWeight A w e : ℝ) := by
        exact_mod_cast normalized_cap A w enough.1 e
      calc
        _ ≤ 2 * (4 * (originalWeight A w e : ℝ)) := mul_le_mul_of_nonneg_left cap (by norm_num)
        _ = (4 * (originalWeight A w e : ℝ)) * 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast factor) (by positivity)
  · rw [cuts, ite_eq_right enough]
    simp only [List.length_singleton, List.mem_singleton, Nat.zero_lt_one, true_and]
    refine ⟨by omega, fun X same => ?_, fun e => ?_⟩
    · subst X
      refine ⟨Finset.empty_subset _, fun s t demand path => ?_⟩
      have far := (demands_iff A w (s,t)).mp demand
      have within := mandatory_on_path A w aboveOne.le path far
      have count := Finset.card_le_card within
      rw [SimplePath.card_edges] at count
      have small : (mandatory A w).card ≤ n := by
        have edgeCount := path.edgeLength_lt_card
        simp only [Fintype.card_fin] at edgeCount
        omega
      exact (enough ⟨forcedMass path far, small⟩).elim
    · simp
      positivity

theorem cuts_spec {n : Nat} (A : Adjacency n) (w : Weights n)
    (band : Band n (originalTotal A w) (mandatory A w).card) :
    let L := cuts A w
    0 < L.length ∧ L.length ≤ 2 * n ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        4 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) :=
  cuts_spec_of_mass A w band.1 band.2.1 (mandatory_mass A w band)

end DirectedFlowCutGap.NormalizedSurplusQuota
