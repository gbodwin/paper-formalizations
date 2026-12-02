import DirectedFlowCutGap.NormalizedSurplusQuotaWire
import DirectedFlowCutGap.EdgeFactorResidualBudget

/-! Lift direct surplus quotas after paying for heavy original arcs.
The final marginal is measured at the original budget and original factor. -/
namespace DirectedFlowCutGap.HeavyResidualSurplusQuota

open scoped NNReal NNRat BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open RationalNearUnitEdgeFamily (mandatory)
open ExactFlowCutGap (efg)

def heavy {n : Nat} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  (arcSet A).filter fun e => (1/8 : ℚ≥0) ≤ originalWeight A w e

def remove {n : Nat} (A : Adjacency n) (H : Finset (Edge n)) : Adjacency n :=
  Vector.ofFn fun i => Vector.ofFn fun j => A[i.val][j.val] && !(decide ((i,j) ∈ H))

private theorem graph_remove {n : Nat} (A : Adjacency n) (H : Finset (Edge n)) :
    graph (remove A H) = edgeDeletedGraph (graph A) H := by
  ext u v
  change (remove A H)[u.val][v.val] = true ↔ A[u.val][v.val] = true ∧ (u, v) ∉ H
  simp [remove]

private theorem remove_weight {n : Nat} (A : Adjacency n) (w : Weights n)
    (H : Finset (Edge n)) (e : Edge n) :
    originalWeight (remove A H) w e =
      if e ∈ H then 0 else originalWeight A w e := by
  obtain ⟨u,v⟩ := e
  by_cases inside : (u,v) ∈ H
  · simp [remove, originalWeight, inside]
  · simp [remove, originalWeight, inside]

private theorem remove_total_le {n : Nat} (A : Adjacency n) (w : Weights n) (H : Finset (Edge n)) :
    totalEdgeWeight (graph (remove A H)) (weights w) ≤ totalEdgeWeight (graph A) (weights w) := by
  rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast,
    ← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast]
  apply (NNRat.cast_le (K := ℝ≥0)).mpr
  unfold originalTotal
  refine Finset.sum_le_sum fun e _ => ?_
  rw [remove_weight]
  split
  · exact zero_le
  · exact le_rfl

private theorem join_good {n : Nat} (A : Adjacency n) (w : Weights n) (H X : Finset (Edge n))
    (heavyActual : H ⊆ graphEdges (graph A)) (valid : Good (remove A H) w X) :
    Good A w (X ∪ H) := by
  have arcs : graphEdges (graph (remove A H)) = graphEdges (graph A) \ H := by
    rw [graph_remove]
    ext e
    simp [mem_graphEdges, edgeDeletedGraph, Finset.mem_sdiff]
  have actual : X ⊆ graphEdges (graph A) := by
    have remaining := valid.1
    rw [arcs] at remaining
    exact remaining.trans Finset.sdiff_subset
  refine ⟨Finset.union_subset actual heavyActual, ?_⟩
  intro s t demand path
  have far := (demands_iff A w (s,t)).mp demand
  by_cases met : ∃ e ∈ path.edges, e ∈ H
  · obtain ⟨e, appears, paid⟩ := met
    exact ⟨e, appears, Finset.mem_union_right _ paid⟩
  · have avoids : path.EdgeAvoids H := fun e appears paid => met ⟨e, appears, paid⟩
    have farther : (s,t) ∈ edgeThresholdDemands (graph (remove A H)) (weights w) := by
      rw [graph_remove]
      apply (coe_le_edgeDistance_iff _ _ _ _ 1).mpr
      intro p
      exact (coe_le_edgeDistance_iff _ _ _ _ 1).mp far p.forgetEdgeDeletion
    have cut := valid.2 s t ((demands_iff (remove A H) w (s,t)).mpr farther)
    rw [graph_remove] at cut
    obtain ⟨e, appears, chose⟩ := cut (path.liftEdgeAvoiding H avoids)
    exact ⟨e, appears, Finset.mem_union_left _ chose⟩

def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) :=
  let paid := heavy A w
  (NormalizedSurplusQuota.cuts (remove A paid) w).map fun cut => cut ∪ paid

theorem cuts_spec {n : Nat} (A : Adjacency n) (w : Weights n)
    (accepted : let R := remove A (heavy A w)
      NormalizedSurplusQuota.Band n (originalTotal R w) (mandatory R w).card) :
    let L := cuts A w
    0 < L.length ∧ L.length ≤ 2 * n ∧ (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        4 * (originalWeight A w e : ℝ) * (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let H := heavy A w
  let R := remove A H
  let L := NormalizedSurplusQuota.cuts R w
  let W := totalEdgeWeight (graph A) (weights w)
  let V := totalEdgeWeight (graph R) (weights w)
  have band : NormalizedSurplusQuota.Band n (originalTotal R w) (mandatory R w).card := accepted
  have nodes : 4 ≤ n := band.1
  have positive : 0 < n := by omega
  have ordered : V ≤ W := remove_total_le A w H
  have comparison : efg n V ≤ efg n W := ExactFlowCutGap.efg_mono_weight positive ordered
  have large : (1 : ℝ≥0) < V := by
    change (1 : ℝ≥0) < totalEdgeWeight (graph R) (weights w)
    rw [← RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast R w]
    exact_mod_cast band.2.1
  have factor := (ExactFlowCutGap.two_le_efg_of_four_le_of_one_lt nodes large).trans comparison
  have actual : H ⊆ graphEdges (graph A) := by
    rw [← arcSet_value]
    exact Finset.filter_subset _ _
  obtain ⟨present, short, valid, marginal⟩ := NormalizedSurplusQuota.cuts_spec R w band
  dsimp only
  simp only [cuts, List.length_map]
  refine ⟨present, short, ?_, ?_⟩
  · intro X membership
    obtain ⟨cut, inList, rfl⟩ := List.mem_map.mp membership
    exact join_good A w H cut actual (valid cut inList)
  · intro e
    change ((L.map fun cut => cut ∪ H).countP (fun X => decide (e ∈ X)) : ℝ) /
      (L.length : ℝ) ≤ 4 * (originalWeight A w e : ℝ) * (efg n W : ℝ)
    by_cases selected : e ∈ H
    · have paid : (1/8 : ℚ≥0) ≤ originalWeight A w e := (Finset.mem_filter.mp selected).2
      have a : 1 / 8 ≤ (originalWeight A w e : ℝ) := by
        have casted := (NNRat.cast_le (K := ℝ)).mpr paid
        simpa only [NNRat.cast_div, NNRat.cast_one, NNRat.cast_ofNat] using casted
      have f : 2 ≤ (efg n W : ℝ) := Nat.cast_le.mpr factor
      have length : 0 < (L.length : ℝ) := Nat.cast_pos.mpr present
      simp only [List.countP_map, Function.comp_def, Finset.mem_union, selected, or_true,
        decide_true, List.countP_true]
      rw [div_self length.ne']
      calc
        (1 : ℝ) = 4 * (1/8) * 2 := by norm_num
        _ ≤ 4 * (originalWeight A w e : ℝ) * (efg n W : ℝ) := by gcongr
    · have unchanged : originalWeight R w e = originalWeight A w e := by
        rw [remove_weight, ite_eq_right selected]
      have estimate := marginal e
      rw [unchanged] at estimate
      simp only [List.countP_map, Function.comp_def, Finset.mem_union, selected, or_false]
      exact estimate.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr comparison) (by positivity))

end DirectedFlowCutGap.HeavyResidualSurplusQuota
