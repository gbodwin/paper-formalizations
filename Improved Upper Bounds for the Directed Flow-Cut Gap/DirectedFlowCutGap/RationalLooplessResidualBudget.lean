import DirectedFlowCutGap.RationalResidualGuardDominance
import DirectedFlowCutGap.EdgeFactorSearchDomain

/-! Loop weights can be left out of the residual budget because no simple
path uses them. The budget and universal factor are those of the original
graph. -/
namespace DirectedFlowCutGap.RationalLooplessResidualBudget

open scoped NNRat NNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalWeight originalTotal modifiedWeight modifiedWeight_eq)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open RationalResidualBudgetEdgeFamily (heavy)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower)
open EdgeFactorSearchDomain (withoutLoops)
open ExactFlowCutGap (efg factor_of_residual_budget)

def residualTotal {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) : ℚ≥0 :=
  ∑ e ∈ (arcSet A \ heavy A w lower).filter (fun e => e.1 ≠ e.2), modifiedWeight A w e

theorem residualTotal_le {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) :
    residualTotal A w lower ≤ RationalResidualBudgetEdgeFamily.residualTotal A w lower := by
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem residualTotal_mul_le_capacity {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) :
    residualTotal A w lower * (lower : ℚ≥0) ≤ ((n * (n - 1) : Nat) : ℚ≥0) := by
  let remaining := (arcSet A \ heavy A w lower).filter (fun e => e.1 ≠ e.2)
  have subset : remaining ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
    intro e member
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,(Finset.mem_filter.mp member).2⟩
  have cap : remaining.card ≤ n * (n - 1) := by
    simpa only [Finset.offDiag_card,Finset.card_univ,Fintype.card_fin,Nat.mul_sub_left_distrib,Nat.mul_one]
      using Finset.card_le_card subset
  change (∑ e ∈ remaining, modifiedWeight A w e) * (lower : ℚ≥0) ≤ _
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ remaining, (1 : ℚ≥0) := by
      apply Finset.sum_le_sum
      intro e member
      obtain ⟨arc,unpaid⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp member).1
      have below : ¬ 1 ≤ (lower : ℚ≥0) * modifiedWeight A w e :=
        fun cover => unpaid (Finset.mem_filter.mpr ⟨arc,cover⟩)
      rw [mul_comm]
      exact (lt_of_not_ge below).le
    _ = (remaining.card : ℚ≥0) := by simp
    _ ≤ _ := Nat.cast_le.mpr cap

theorem fits_of_useLargeBudget {n : Nat} (A : Adjacency n) (w : Weights n)
    (large : RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w = true) :
    residualTotal A w (certifiedLower A w) ≤ originalTotal A w := by
  obtain ⟨_,positive,paid⟩ := of_decide_eq_true
    (show decide (0 < n ∧ 0 < certifiedLower A w ∧
      ((n * (n - 1) : Nat) : ℚ≥0) ≤ originalTotal A w * (certifiedLower A w : ℚ≥0)) = true from large)
  have cast_positive : (0 : ℚ≥0) < (certifiedLower A w : ℚ≥0) := by exact_mod_cast positive
  exact (mul_le_mul_iff_left₀ cast_positive).mp
    ((residualTotal_mul_le_capacity A w (certifiedLower A w)).trans paid)

theorem fits_of_useResidualBudget {n : Nat} (A : Adjacency n) (w : Weights n)
    (accepted : RationalResidualGuardedEdgeFamily.useResidualBudget A w = true) :
    residualTotal A w (certifiedLower A w) ≤ originalTotal A w :=
  (residualTotal_le A w (certifiedLower A w)).trans
    (of_decide_eq_true (p := 0 < n ∧ _ ≤ originalTotal A w) accepted).2

private theorem adj_withoutLoops {n : Nat} (A : Adjacency n) (e : Edge n) :
    (withoutLoops (graph A)).Adj e.1 e.2 ↔ (graph A).Adj e.1 e.2 ∧ e.1 ≠ e.2 := by
  change ((graph A).Adj e.1 e.2 ∧ e ∈ (Finset.univ : Finset (Edge n)).filter (fun x => x.1 ≠ x.2)) ↔ _
  simp

private theorem arcs_withoutLoops {n : Nat} (A : Adjacency n) :
    graphEdges (withoutLoops (graph A)) ⊆ arcSet A := by
  intro e member
  rw [arcSet_value,mem_graphEdges]
  exact (adj_withoutLoops A e).mp ((mem_graphEdges _ _).mp member) |>.1

private noncomputable def paidArcs {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) : Finset (Edge n) :=
  heavy A w lower ∩ graphEdges (withoutLoops (graph A))

private theorem residual_arcs {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) :
    graphEdges (edgeDeletedGraph (withoutLoops (graph A)) (paidArcs A w lower)) =
      (arcSet A \ heavy A w lower).filter (fun e => e.1 ≠ e.2) := by
  ext e
  simp only [mem_graphEdges,edgeDeletedGraph,Finset.mem_sdiff,Finset.mem_filter,paidArcs,Finset.mem_inter,
    adj_withoutLoops,arcSet_value]
  tauto

private theorem modified_value {n : Nat} (A : Adjacency n) (w : Weights n) {e : Edge n} (arc : e ∈ arcSet A) :
    (modifiedWeight A w e : ℝ≥0) = TinyEdgePreprocessing.weight (weights w) e := by
  have adjacent := (mem_graphEdges (graph A) e).mp (arcSet_value A ▸ arc)
  rw [modifiedWeight_eq,actualEdgeWeight_of_adj _ _ adjacent]

theorem residualTotal_value {n : Nat} (A : Adjacency n) (w : Weights n) (lower : Nat) :
    (residualTotal A w lower : ℝ≥0) =
      totalEdgeWeight (edgeDeletedGraph (withoutLoops (graph A)) (paidArcs A w lower))
        (TinyEdgePreprocessing.weight (weights w)) := by
  simp only [residualTotal,totalEdgeWeight,NNRat.cast_sum,residual_arcs]
  exact Finset.sum_congr rfl fun e member =>
    modified_value A w (Finset.mem_sdiff.mp (Finset.mem_filter.mp member).1).1

theorem processed_factor_le {n : Nat} (hn : 0 < n) (A : Adjacency n) (w : Weights n) {lower : Nat}
    (known : lower ≤ efg n (totalEdgeWeight (graph A) (weights w)))
    (fits : residualTotal A w lower ≤ originalTotal A w) :
    RationalLargeBudgetEdgeFamily.factor A w ≤ efg n (totalEdgeWeight (graph A) (weights w)) := by
  let q := TinyEdgePreprocessing.weight (weights w)
  let G := withoutLoops (graph A)
  let H := paidArcs A w lower
  let W := totalEdgeWeight (graph A) (weights w)
  have actual : H ⊆ graphEdges G := Finset.inter_subset_right
  have within : totalEdgeWeight (edgeDeletedGraph G H) q ≤ W := by
    rw [show totalEdgeWeight (edgeDeletedGraph G H) q = (residualTotal A w lower : ℝ≥0) from
      (residualTotal_value A w lower).symm]
    exact (NNRat.cast_le.mpr fits).trans_eq (RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast A w)
  have paid (e : Edge n) (member : e ∈ H) : 1 ≤ (efg n W : ℝ≥0)*q e := by
    have original := arcs_withoutLoops A (actual member)
    have heavyPayment := (Finset.mem_filter.mp (Finset.mem_inter.mp member).1).2
    have casted : (1 : ℝ≥0) ≤ (lower : ℝ≥0)*(modifiedWeight A w e : ℝ≥0) := by exact_mod_cast heavyPayment
    rw [modified_value A w original] at casted
    exact casted.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr known) bot_le)
  have bound := factor_of_residual_budget hn G q H actual paid within
  have original := EdgeFactorSearchDomain.transfer_factor (graph A) q bound
  unfold RationalLargeBudgetEdgeFamily.factor
  rw [RationalInstanceEdgeFactor.leastSupported_eq]
  apply RationalInstanceEdgeFactor.least_le_of_factor A (RationalLargeBudgetEdgeFamily.processed w)
  rw [RationalLargeBudgetEdgeFamily.processed_value]
  exact original

theorem family_at_original_factor {n : Nat} (hn : 0 < n) (A : Adjacency n) (w : Weights n)
    (fits : residualTotal A w (certifiedLower A w) ≤ originalTotal A w) :
    let L := (RationalLargeBudgetEdgeFamily.family A w).cuts
    0 < L.length ∧ L.length ≤ RationalWeakFamily.edgeRounds n (originalTotal A w) ∧
      (∀ X ∈ L, Good A w X) ∧ ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  have cap := processed_factor_le hn A w (RationalGuardedLargeBudgetEdgeFamily.certifiedLower_le A w) fits
  have length := RationalLargeBudgetEdgeFamily.family_length A w
  obtain ⟨valid,marginal⟩ := RationalLargeBudgetEdgeFamily.family_spec hn A w
  refine ⟨length.1,length.2,valid,fun e => (marginal e).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cap) (by positivity)

end DirectedFlowCutGap.RationalLooplessResidualBudget
