import DirectedFlowCutGap.EdgeFactorSearchDomain
import DirectedFlowCutGap.RationalEdgeDecomposition
import DirectedFlowCutGap.WeakDecompositionWeightBudget

/-! Check whether the original edge budget can pay for an individually
adjusted weight vector after light edges receive zero. -/
namespace DirectedFlowCutGap.RationalFlooredEdgeWeights

open scoped NNReal NNRat ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalCoordinateProjection (expand project project_satisfies)
open RationalEdgeFactorRegions (Edge Space Values activeCoordinates length lengthBounds lengthBounds_iff
  mem_pairs pairs rows rows_iff weight weight_budget weight_threshold)
open RationalEdgeDecomposition (originalWeight originalWeight_eq originalTotal)
open RationalEdgeThresholds (Weights far far_iff weights)
open RationalFourierMotzkin (Row Satisfies solve solve_sound solve_complete rational_to_real)
open ExactFlowCutGap (efg edge_uniform_of_floored_reweighting)

def floor (n : ℕ) : ℚ≥0 := (2*(n : ℚ≥0))⁻¹

private def required {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Edge n) :=
  (EdgeFactorSearchDomain.reachablePairs A).filter (far A w)

private def limits {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) : ℚ × ℚ :=
  let old := originalWeight A w e
  if floor n ≤ old then ((floor n : ℚ), (↑(2*old : ℚ≥0) : ℚ)) else (0,0)

private def constraints {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Row (Space n)) :=
  rows A (originalTotal A w) (required A w) ++
    (pairs n).flatMap fun e => lengthBounds e (limits A w e).1 (limits A w e).2

/-- Return one feasible rational reweighting with its distance potentials.
The original budget, floor, and per-edge bounds are checked by the solver. -/
def find {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Values n ℚ) :=
  let C := activeCoordinates A (required A w)
  (solve C.size (project C (constraints A w))).map (expand C)

private theorem total_value {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (originalTotal A w : ℝ≥0) = totalEdgeWeight (graph A) (weights w) := by
  simp only [originalTotal,NNRat.cast_sum,originalWeight_eq]
  apply NNReal.coe_injective
  rw [NNReal.coe_sum]
  exact WeakDecomposition.sum_actualEdgeWeight (graph A) (weights w)

private theorem original_le {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    (originalWeight A w e : ℝ≥0) ≤ weights w e := by
  rw [originalWeight_eq]
  by_cases adj : (graph A).Adj e.1 e.2
  · rw [actualEdgeWeight_of_adj _ _ adj]
  · rw [actualEdgeWeight_of_not_adj _ _ adj]
    exact bot_le

private theorem retained {n : ℕ} (A : Adjacency n) (w : Weights n) {p : Edge n}
    (demand : p ∈ edgeThresholdDemands (graph A) (weights w))
    (path : SimplePath (graph A) p.1 p.2) : p ∈ required A w := by
  have distinct : p.1 ≠ p.2 := by
    rcases p with ⟨u,v⟩
    intro same
    change u = v at same
    subst v
    have impossible : (1 : ℝ≥0∞) ≤ 0 := by
      simpa only [edgeThresholdDemands,Set.mem_ofPred_eq,edgeDistance_self] using demand
    exact (not_le_of_gt zero_lt_one) impossible
  exact List.mem_filter.mpr ⟨(EdgeFactorSearchDomain.mem_reachablePairs A p).mpr ⟨distinct,⟨path⟩⟩,
    (far_iff A w p).mpr demand⟩

set_option maxHeartbeats 1600000 in
theorem find_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (q : Values n ℚ)
    (found : find A w = some q) :
    let new := weight (fun i => (q i : ℝ))
    totalEdgeWeight (graph A) new ≤ totalEdgeWeight (graph A) (weights w) ∧
      edgeThresholdDemands (graph A) (weights w) ⊆ edgeThresholdDemands (graph A) new ∧
      (∀ e ∈ graphEdges (graph A), 0 < new e → (2*(n : ℝ≥0))⁻¹ ≤ new e) ∧
      ∀ e, new e ≤ 2*weights w e := by
  let C := activeCoordinates A (required A w)
  have exactFound : (solve C.size (project C (constraints A w))).map (expand C) = some q := found
  obtain ⟨reduced,witness,rfl⟩ := Option.map_eq_some_iff.mp exactFound
  let x : Values n ℝ := fun i => (expand C reduced i : ℚ)
  have feasible : Satisfies (constraints A w) x := rational_to_real _ _
    ((project_satisfies _ _ _).mp (solve_sound _ _ witness))
  have good := (rows_iff A (originalTotal A w) (required A w) x).mp
    (fun r member => feasible r (List.mem_append_left _ member))
  have coordinate (e : Edge n) : ((weight x e : ℝ≥0) : ℝ) = length x e :=
    Real.coe_toNNReal _ (good.nonneg _)
  have bounds (e : Edge n) :
      ((limits A w e).1 : ℝ) ≤ length x e ∧ length x e ≤ ((limits A w e).2 : ℝ) := by
    apply (lengthBounds_iff x e _ _).mp
    intro r member
    exact feasible r (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,mem_pairs e,member⟩))
  have original := weight_budget good
  rw [total_value] at original
  refine ⟨original,?_,?_,?_⟩
  · rintro ⟨s,t⟩ demand
    apply (coe_le_edgeDistance_iff (graph A) (weight x) s t 1).mpr
    intro p
    exact (coe_le_edgeDistance_iff (graph A) (weight x) s t 1).mp
      (weight_threshold good (retained A w demand p)) p
  · intro e _ positive
    obtain ⟨lo,hi⟩ := bounds e
    by_cases keep : floor n ≤ originalWeight A w e
    · apply NNReal.coe_le_coe.mp
      rw [coordinate]
      have lower : (limits A w e).1 = (floor n : ℚ) := by simp only [limits,ite_eq_left keep]
      rw [lower] at lo
      simpa [floor] using lo
    · have empty : (weight x e : ℝ) ≤ 0 := by
        rw [coordinate]
        simpa [limits,keep] using hi
      exact ((not_lt_of_ge empty) (NNReal.coe_lt_coe.mpr positive)).elim
  · intro e
    have bound := (bounds e).2
    apply NNReal.coe_le_coe.mp
    rw [coordinate]
    by_cases keep : floor n ≤ originalWeight A w e
    · have current : length x e ≤ (2 : ℝ)*(originalWeight A w e : ℝ) := by
        simpa [limits,keep] using bound
      have origin : (originalWeight A w e : ℝ) ≤ (weights w e : ℝ) := by
        change ((originalWeight A w e : ℝ≥0) : ℝ) ≤ _
        exact NNReal.coe_le_coe.mpr (original_le A w e)
      push_cast
      exact current.trans (mul_le_mul_of_nonneg_left origin (by norm_num))
    · exact (by simpa [limits,keep] using bound : length x e ≤ 0).trans (by positivity)

theorem find_complete {n : ℕ} (A : Adjacency n) (w : Weights n)
    (z : Fin (activeCoordinates A (required A w)).size → ℝ)
    (feasible : Satisfies (project (activeCoordinates A (required A w)) (constraints A w)) z) :
    (find A w).isSome := by
  simpa only [find,Option.isSome_map] using solve_complete _ _ feasible

/-- A successful reweighting gives a vertex-sized horizon at the original
exact factor for every source demand. -/
theorem uniform_of_find {n : ℕ} (hn : 0 < n) (A : Adjacency n) (w : Weights n)
    (q : Values n ℚ) (found : find A w = some q) :
    let G := graph A
    let W := totalEdgeWeight G (weights w)
    ∃ T ≤ WeakDecomposition.edgeHorizon n W, 0 < T ∧
      ∃ X : Fin T → Finset (Edge n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G (weights w))) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤
          8*(efg n W : ℝ)*(weights w e : ℝ) := by
  obtain ⟨mass,demands,floored,point⟩ := find_sound A w q found
  obtain ⟨T,cap,positive,X,all,marginal⟩ := edge_uniform_of_floored_reweighting hn (graph A) (weights w)
    (weight (fun i => (q i : ℝ))) 2 mass demands floored point
  refine ⟨T,cap,positive,X,all,fun e => (marginal e).trans_eq ?_⟩
  push_cast
  ring

end DirectedFlowCutGap.RationalFlooredEdgeWeights
