import DirectedFlowCutGap.EdgeFactorResidualBudget
import DirectedFlowCutGap.RationalLargeBudgetEdgeFamily

/-! Certify the compact family using the actual residual budget after the
modified heavy arcs have paid for themselves. -/
namespace DirectedFlowCutGap.RationalResidualBudgetEdgeFamily

open scoped NNRat NNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalTotal originalWeight modifiedWeight modifiedWeight_eq)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open ExactFlowCutGap (efg factor_of_residual_budget heavy_cut_of_small_residual)

def heavy {n : ℕ} (A : Adjacency n) (w : Weights n) (lower : ℕ) : Finset (Edge n) :=
  (arcSet A).filter fun e => 1 ≤ (lower : ℚ≥0)*modifiedWeight A w e

def residualTotal {n : ℕ} (A : Adjacency n) (w : Weights n) (lower : ℕ) : ℚ≥0 :=
  ∑ e ∈ arcSet A \ heavy A w lower, modifiedWeight A w e

private theorem originalTotal_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (originalTotal A w : ℝ≥0) = totalEdgeWeight (graph A) (weights w) := by
  simp only [originalTotal,NNRat.cast_sum,RationalEdgeDecomposition.originalWeight_eq]
  apply NNReal.coe_injective
  rw [NNReal.coe_sum]
  exact WeakDecomposition.sum_actualEdgeWeight (graph A) (weights w)

private theorem actual_value {n : ℕ} (A : Adjacency n) (w : Weights n) {e : Edge n} (arc : e ∈ arcSet A) :
    (modifiedWeight A w e : ℝ≥0) = TinyEdgePreprocessing.weight (weights w) e := by
  have adj := (mem_graphEdges (graph A) e).mp (arcSet_value A ▸ arc)
  rw [modifiedWeight_eq,actualEdgeWeight_of_adj _ _ adj]

theorem residualTotal_value {n : ℕ} (A : Adjacency n) (w : Weights n) (lower : ℕ) :
    (residualTotal A w lower : ℝ≥0) =
      totalEdgeWeight (edgeDeletedGraph (graph A) (heavy A w lower)) (TinyEdgePreprocessing.weight (weights w)) := by
  have arcs : graphEdges (edgeDeletedGraph (graph A) (heavy A w lower)) = arcSet A \ heavy A w lower := by
    rw [arcSet_value]
    ext e
    simp only [mem_graphEdges,edgeDeletedGraph,Finset.mem_sdiff]
  simp only [residualTotal,totalEdgeWeight,NNRat.cast_sum,arcs]
  exact Finset.sum_congr rfl fun e member => actual_value A w (Finset.mem_sdiff.mp member).1

theorem processed_factor_le {n : ℕ} (hn : 0<n) (A : Adjacency n) (w : Weights n) {lower : ℕ}
    (known : lower ≤ efg n (totalEdgeWeight (graph A) (weights w)))
    (fits : residualTotal A w lower ≤ originalTotal A w) :
    RationalLargeBudgetEdgeFamily.factor A w ≤ efg n (totalEdgeWeight (graph A) (weights w)) := by
  let W := totalEdgeWeight (graph A) (weights w)
  let q := TinyEdgePreprocessing.weight (weights w)
  let H := heavy A w lower
  have actual : H ⊆ graphEdges (graph A) := by
    rw [← arcSet_value]
    exact Finset.filter_subset _ _
  have remaining : totalEdgeWeight (edgeDeletedGraph (graph A) H) q ≤ W := by
    dsimp only [H,q,W]
    rw [← originalTotal_value A w,← residualTotal_value A w lower]
    exact NNRat.cast_le.mpr fits
  have accounted (e : Edge n) (member : e ∈ H) : 1 ≤ (efg n W : ℝ≥0)*q e := by
    obtain ⟨arc,paid⟩ := Finset.mem_filter.mp member
    have casted : (1 : ℝ≥0) ≤ (lower : ℝ≥0)*(modifiedWeight A w e : ℝ≥0) := by exact_mod_cast paid
    rw [actual_value A w arc] at casted
    exact casted.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr known) bot_le)
  have bound := factor_of_residual_budget hn (graph A) q H actual accounted remaining
  unfold RationalLargeBudgetEdgeFamily.factor
  rw [RationalInstanceEdgeFactor.leastSupported_eq]
  apply RationalInstanceEdgeFactor.least_le_of_factor A (RationalLargeBudgetEdgeFamily.processed w)
  rw [RationalLargeBudgetEdgeFamily.processed_value]
  exact bound

theorem family_at_original_factor {n : ℕ} (hn : 0<n) (A : Adjacency n) (w : Weights n) {lower : ℕ}
    (known : lower ≤ efg n (totalEdgeWeight (graph A) (weights w)))
    (fits : residualTotal A w lower ≤ originalTotal A w) :
    let L := (RationalLargeBudgetEdgeFamily.family A w).cuts
    0<L.length ∧ L.length≤RationalWeakFamily.edgeRounds n (originalTotal A w) ∧
    (∀ X ∈ L, Good A w X) ∧ ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
      8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have cap := processed_factor_le hn A w known fits
  have length := RationalLargeBudgetEdgeFamily.family_length A w
  obtain ⟨valid,marginal⟩ := RationalLargeBudgetEdgeFamily.family_spec hn A w
  refine ⟨length.1,length.2,valid,fun e => (marginal e).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cap) (by positivity)

theorem heavy_spec {n : ℕ} (A : Adjacency n) (w : Weights n) {lower : ℕ}
    (known : lower ≤ efg n (totalEdgeWeight (graph A) (weights w)))
    (small : residualTotal A w lower < 1) :
    Good A w (heavy A w lower) ∧
      ∀ e, (if e ∈ heavy A w lower then (1 : ℝ) else 0) ≤
        2*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let q := TinyEdgePreprocessing.weight (weights w)
  let H := heavy A w lower
  have remaining : totalEdgeWeight (edgeDeletedGraph (graph A) H) q < 1 := by
    rw [← residualTotal_value A w lower]
    exact_mod_cast small
  have base := heavy_cut_of_small_residual (graph A) q H remaining
  have actual : H ⊆ graphEdges (graph A) := by
    rw [← arcSet_value]
    exact Finset.filter_subset _ _
  refine ⟨⟨actual,fun s t demand => base s t ?_⟩,fun e => ?_⟩
  · exact TinyEdgePreprocessing.thresholdDemands_subset (graph A) (weights w) ((demands_iff A w (s,t)).mp demand)
  · by_cases selected : e ∈ H
    · have raw := (Finset.mem_filter.mp selected).2
      have paid : (1 : ℝ) ≤ (lower : ℝ)*(modifiedWeight A w e : ℝ) := by exact_mod_cast raw
      have modified : modifiedWeight A w e ≤ 2*originalWeight A w e := by
        change (if originalWeight A w e ≤ (2*(n : ℚ≥0))⁻¹ then 0 else 2*originalWeight A w e) ≤ _
        split
        · exact bot_le
        · exact le_rfl
      have capped : (modifiedWeight A w e : ℝ) ≤ 2*(originalWeight A w e : ℝ) := by exact_mod_cast modified
      have factor : (lower : ℝ) ≤ (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := Nat.cast_le.mpr known
      rw [ite_eq_left selected]
      calc
        _ ≤ (lower : ℝ)*(modifiedWeight A w e : ℝ) := paid
        _ ≤ (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)*(2*(originalWeight A w e : ℝ)) :=
          mul_le_mul factor capped (NNRat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = _ := by ring
    · rw [ite_eq_right selected]
      positivity

def drawSingle {n : ℕ} (A : Adjacency n) (w : Weights n) (lower : ℕ) (tape : List Bool) :
    Option (Finset (Edge n) × List Bool) :=
  if residualTotal A w lower < 1 then some (heavy A w lower,tape) else none

theorem drawSingle_spec {n : ℕ} (A : Adjacency n) (w : Weights n) {lower : ℕ}
    (known : lower ≤ efg n (totalEdgeWeight (graph A) (weights w)))
    (small : residualTotal A w lower < 1) (tape : List Bool) :
    ∃ X, drawSingle A w lower tape = some (X,tape) ∧ Good A w X ∧
      ∀ e, (if e ∈ X then (1 : ℝ) else 0) ≤
        2*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  exact ⟨heavy A w lower,by simp only [drawSingle,ite_eq_left small],(heavy_spec A w known small).1,
    (heavy_spec A w known small).2⟩

end DirectedFlowCutGap.RationalResidualBudgetEdgeFamily
