import DirectedFlowCutGap.UniformShortBlocks
import DirectedFlowCutGap.SurplusExcessWire

/-! Short surplus families can be synchronized across dense path blocks.
The per-block factors are each bounded by the original graph factor. -/
namespace DirectedFlowCutGap.RefinedSurplusBlocks

noncomputable section

open scoped NNReal ENNReal NNRat BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (originalWeight originalWeight_eq)
open RationalExactEdgeOracle (Edge)
open ExactFlowCutGap (efg)
open WeakDecomposition (familyLaw)

def restrict {n : Nat} (A : Adjacency n) (S : Finset (Edge n)) : Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v => A[u.val][v.val] && decide ((u,v) ∈ S)

private theorem graph_restrict {n : Nat} (A : Adjacency n) (S : Finset (Edge n)) :
    graph (restrict A S) = restrictEdges (graph A) S := by
  ext u v
  change (restrict A S)[u.val][v.val] = true ↔ A[u.val][v.val] = true ∧ (u,v) ∈ S
  simp [restrict]

private theorem weight_le {n : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    (originalWeight A w e : ℝ) ≤ (weights w e : ℝ) := by
  have bound : (originalWeight A w e : ℝ≥0) ≤ weights w e := by
    rw [originalWeight_eq]
    obtain ⟨u,v⟩ := e
    by_cases actual : (graph A).Adj u v
    · rw [actualEdgeWeight_of_adj _ _ actual]
    · rw [actualEdgeWeight_of_not_adj _ _ actual]
      exact bot_le
  exact_mod_cast bound

theorem uniform {n overlap : Nat} (positive : 0 < n) (A : Adjacency n) (w : Weights n)
    {ι : Type*} [Fintype ι] (blocks : ι → Finset (Edge n))
    (bounded : ∀ e ∈ graphEdges (graph A), 0 < weights w e →
      ((Finset.univ : Finset ι).filter fun i =>
        e ∈ graphEdges (restrictEdges (graph A) (blocks i))).card ≤ overlap)
    (covers : ∀ s t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) →
      ∀ p : SimplePath (graph A) s t, ∃ i, p.edges ⊆ blocks i)
    (guarded : ∀ i,
      let B := restrict A (blocks i)
      totalEdgeWeight (graph B) (weights w) < 1 ∨ SurplusExcessWire.Accepted B w) :
    let α : ℝ := efg n (totalEdgeWeight (graph A) (weights w))
    ∃ X : Fin (2*n) → Finset (Edge n),
      let law := familyLaw (by omega : 0 < 2*n) X
      (∀ Y ∈ law.support, Y ⊆ graphEdges (graph A) ∧
        IsIntegralEdgeCut (graph A) Y (edgeThresholdDemands (graph A) (weights w))) ∧
      ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ 8*(overlap : ℝ)*α*(weights w e : ℝ) := by
  classical
  let G := graph A
  let q := weights w
  let α : ℝ := efg n (totalEdgeWeight G q)
  have aligned := UniformShortBlocks.joinShort (T := 2*n) (by omega) G q (4*α)
    (by positivity) blocks bounded covers
  have groups : ∀ i : ι,
      let H := restrictEdges G (blocks i)
      ∃ L : List (Finset (Edge n)), 0 < L.length ∧ L.length ≤ 2*n ∧
        (∀ X ∈ L, X ⊆ graphEdges H ∧ IsIntegralEdgeCut H X (edgeThresholdDemands H q)) ∧
        ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤ (4*α)*(q e : ℝ) := by
    intro i
    let B := restrict A (blocks i)
    let L := NormalizedSurplusQuota.cuts B w
    have correspondence : graph B = restrictEdges G (blocks i) := graph_restrict A (blocks i)
    rcases guarded i with below | inside
    · refine ⟨[∅], by simp, by simp; omega, ?_, ?_⟩
      · intro X found
        have empty : X = ∅ := List.mem_singleton.mp found
        subst X
        rw [← correspondence]
        refine ⟨Finset.empty_subset _, ?_⟩
        intro s t far path
        exact ((not_le_of_gt below) (((coe_le_edgeDistance_iff (graph B) q s t 1).mp far path).trans
          (path.edgeWeight_le_total q))).elim
      · intro e
        simp
        unfold α
        positivity
    · obtain ⟨existsCut, short, good, marginal⟩ := SurplusExcessWire.family_spec B w inside
      have kept : graphEdges (graph B) ⊆ graphEdges G := by
        rw [correspondence]
        intro e found
        exact (mem_graphEdges G e).mpr
          ((mem_graphEdges (restrictEdges G (blocks i)) e).mp found).1
      have smaller : totalEdgeWeight (graph B) q ≤ totalEdgeWeight G q :=
        Finset.sum_le_sum_of_subset (f := q) kept
      have factorBound : (efg n (totalEdgeWeight (graph B) q) : ℝ) ≤ α :=
        Nat.cast_le.mpr (ExactFlowCutGap.efg_mono_weight positive smaller)
      refine ⟨L, existsCut, short, ?_, ?_⟩
      · intro X found
        rw [← correspondence]
        have localValid := good X found
        refine ⟨localValid.1, ?_⟩
        intro s t far path
        exact localValid.2 s t ((demands_iff B w (s,t)).mpr far) path
      · intro e
        calc
          _ ≤ 4 * (originalWeight B w e : ℝ) * (efg n (totalEdgeWeight (graph B) q) : ℝ) :=
            marginal e
          _ ≤ 4 * (q e : ℝ) * α :=
            mul_le_mul (mul_le_mul_of_nonneg_left (weight_le B w e) (by norm_num))
              factorBound (by positivity) (by positivity)
          _ = (4*α)*(q e : ℝ) := by ring
  obtain ⟨X, good, marginal⟩ := aligned groups
  refine ⟨X, good, fun e => (marginal e).trans_eq ?_⟩
  ring

end -- noncomputable section
end DirectedFlowCutGap.RefinedSurplusBlocks
