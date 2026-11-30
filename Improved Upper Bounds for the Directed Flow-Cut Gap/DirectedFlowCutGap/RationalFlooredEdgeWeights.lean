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
  exists_active_weight_witness mem_pairs pairs rows rows_iff weight weight_budget weight_threshold)
open RationalEdgeDecomposition (originalWeight originalWeight_eq originalTotal)
open RationalEdgeThresholds (Weights far far_iff weights)
open RationalFourierMotzkin (Row Satisfies solve solve_sound solve_complete rational_to_real)
open ExactFlowCutGap (efg edge_uniform_of_floored_reweighting)

def floor (n : ℕ) : ℚ≥0 := (2*(n : ℚ≥0))⁻¹

private def required {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Edge n) :=
  (EdgeFactorSearchDomain.reachablePairs A).filter (far A w)

private def limitsFor {n : ℕ} (A : Adjacency n) (w : Weights n) (keep : Edge n → Prop)
    [DecidablePred keep] (e : Edge n) : ℚ × ℚ :=
  let old := originalWeight A w e
  if keep e then ((floor n : ℚ), (↑(2*old : ℚ≥0) : ℚ)) else (0,0)

private def constraintsFor {n : ℕ} (A : Adjacency n) (w : Weights n) (keep : Edge n → Prop)
    [DecidablePred keep] : List (Row (Space n)) :=
  rows A (originalTotal A w) (required A w) ++
    (pairs n).flatMap fun e => lengthBounds e (limitsFor A w keep e).1 (limitsFor A w keep e).2

private def constraints {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Row (Space n)) :=
  constraintsFor A w (fun e => floor n ≤ originalWeight A w e)

private def findFor {n : ℕ} (A : Adjacency n) (w : Weights n) (keep : Edge n → Prop)
    [DecidablePred keep] : Option (Values n ℚ) :=
  let C := activeCoordinates A (required A w)
  (solve C.size (project C (constraintsFor A w keep))).map (expand C)

/-- Return one feasible rational reweighting with its distance potentials.
The original budget, floor, and per-edge bounds are checked by the solver. -/
def find {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Values n ℚ) :=
  findFor A w (fun e => floor n ≤ originalWeight A w e)

/-- The floor is compatible with the per-edge upper bound precisely on
these arcs. Each such arc may still be assigned zero. -/
def eligibleForFloor {n : ℕ} (A : Adjacency n) (w : Weights n) : List (Edge n) :=
  (pairs n).filter fun e => decide (floor n ≤ 2*originalWeight A w e)

theorem mem_eligibleForFloor {n : ℕ} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    e ∈ eligibleForFloor A w ↔ floor n ≤ 2*originalWeight A w e := by
  simp [eligibleForFloor,mem_pairs]

/-- Solve the same projected system with a given set of retained arcs. -/
def findOnSupport {n : ℕ} (A : Adjacency n) (w : Weights n) (kept : List (Edge n)) :
    Option (Values n ℚ) :=
  findFor A w (fun e => e ∈ kept)

/-- Try the eligible supports and return the first feasible reweighting. -/
def findAny {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Values n ℚ) :=
  (eligibleForFloor A w).sublists.findSome? (findOnSupport A w)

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
private theorem findFor_sound {n : ℕ} (A : Adjacency n) (w : Weights n)
    (retain : Edge n → Prop) [DecidablePred retain] (q : Values n ℚ)
    (found : findFor A w retain = some q) :
    let new := weight (fun i => (q i : ℝ))
    totalEdgeWeight (graph A) new ≤ totalEdgeWeight (graph A) (weights w) ∧
      edgeThresholdDemands (graph A) (weights w) ⊆ edgeThresholdDemands (graph A) new ∧
      (∀ e ∈ graphEdges (graph A), 0 < new e → (2*(n : ℝ≥0))⁻¹ ≤ new e) ∧
      ∀ e, new e ≤ 2*weights w e := by
  let C := activeCoordinates A (required A w)
  have exactFound : (solve C.size (project C (constraintsFor A w retain))).map (expand C) = some q := found
  obtain ⟨reduced,witness,rfl⟩ := Option.map_eq_some_iff.mp exactFound
  let x : Values n ℝ := fun i => (expand C reduced i : ℚ)
  have feasible : Satisfies (constraintsFor A w retain) x := rational_to_real _ _
    ((project_satisfies _ _ _).mp (solve_sound _ _ witness))
  have good := (rows_iff A (originalTotal A w) (required A w) x).mp
    (fun r member => feasible r (List.mem_append_left _ member))
  have coordinate (e : Edge n) : ((weight x e : ℝ≥0) : ℝ) = length x e :=
    Real.coe_toNNReal _ (good.nonneg _)
  have bounds (e : Edge n) :
      ((limitsFor A w retain e).1 : ℝ) ≤ length x e ∧ length x e ≤ ((limitsFor A w retain e).2 : ℝ) := by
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
    by_cases keep : retain e
    · apply NNReal.coe_le_coe.mp
      rw [coordinate]
      have lower : (limitsFor A w retain e).1 = (floor n : ℚ) := by simp only [limitsFor,ite_eq_left keep]
      rw [lower] at lo
      simpa [floor] using lo
    · have empty : (weight x e : ℝ) ≤ 0 := by
        rw [coordinate]
        simpa [limitsFor,keep] using hi
      exact ((not_lt_of_ge empty) (NNReal.coe_lt_coe.mpr positive)).elim
  · intro e
    have bound := (bounds e).2
    apply NNReal.coe_le_coe.mp
    rw [coordinate]
    by_cases keep : retain e
    · have current : length x e ≤ (2 : ℝ)*(originalWeight A w e : ℝ) := by
        simpa [limitsFor,keep] using bound
      have origin : (originalWeight A w e : ℝ) ≤ (weights w e : ℝ) := by
        change ((originalWeight A w e : ℝ≥0) : ℝ) ≤ _
        exact NNReal.coe_le_coe.mpr (original_le A w e)
      push_cast
      exact current.trans (mul_le_mul_of_nonneg_left origin (by norm_num))
    · exact (by simpa [limitsFor,keep] using bound : length x e ≤ 0).trans (by positivity)

theorem find_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (q : Values n ℚ)
    (found : find A w = some q) :
    let new := weight (fun i => (q i : ℝ))
    totalEdgeWeight (graph A) new ≤ totalEdgeWeight (graph A) (weights w) ∧
      edgeThresholdDemands (graph A) (weights w) ⊆ edgeThresholdDemands (graph A) new ∧
      (∀ e ∈ graphEdges (graph A), 0 < new e → (2*(n : ℝ≥0))⁻¹ ≤ new e) ∧
      ∀ e, new e ≤ 2*weights w e :=
  findFor_sound A w (fun e => floor n ≤ originalWeight A w e) q found

theorem findAny_sound {n : ℕ} (A : Adjacency n) (w : Weights n) (q : Values n ℚ)
    (found : findAny A w = some q) :
    let new := weight (fun i => (q i : ℝ))
    totalEdgeWeight (graph A) new ≤ totalEdgeWeight (graph A) (weights w) ∧
      edgeThresholdDemands (graph A) (weights w) ⊆ edgeThresholdDemands (graph A) new ∧
      (∀ e ∈ graphEdges (graph A), 0 < new e → (2*(n : ℝ≥0))⁻¹ ≤ new e) ∧
      ∀ e, new e ≤ 2*weights w e := by
  obtain ⟨kept,_,witness⟩ := List.exists_of_findSome?_eq_some found
  exact findFor_sound A w (fun e => e ∈ kept) q witness

theorem find_complete {n : ℕ} (A : Adjacency n) (w : Weights n)
    (z : Fin (activeCoordinates A (required A w)).size → ℝ)
    (feasible : Satisfies (project (activeCoordinates A (required A w)) (constraints A w)) z) :
    (find A w).isSome := by
  simpa only [find,findFor,constraints,Option.isSome_map] using solve_complete _ _ feasible

theorem findAny_complete {n : ℕ} (A : Adjacency n) (w : Weights n) (kept : List (Edge n))
    (eligible : List.Sublist kept (eligibleForFloor A w))
    (z : Fin (activeCoordinates A (required A w)).size → ℝ)
    (feasible : Satisfies (project (activeCoordinates A (required A w))
      (constraintsFor A w (fun e => e ∈ kept))) z) : (findAny A w).isSome := by
  apply List.findSome?_isSome_iff.mpr
  refine ⟨kept,List.mem_sublists.mpr eligible,?_⟩
  simpa only [findOnSupport,findFor,Option.isSome_map] using solve_complete _ _ feasible

set_option maxHeartbeats 1800000 in
/-- Every real floor-constrained reweighting at the original budget gives
a feasible projected support. The rational search finds a witness. -/
theorem findAny_of_reweighting {n : ℕ} (A : Adjacency n) (w : Weights n)
    (new : Edge n → ℝ≥0) (mass : totalEdgeWeight (graph A) new ≤ totalEdgeWeight (graph A) (weights w))
    (demands : edgeThresholdDemands (graph A) (weights w) ⊆ edgeThresholdDemands (graph A) new)
    (floored : ∀ e ∈ graphEdges (graph A), 0 < new e → (2*(n : ℝ≥0))⁻¹ ≤ new e)
    (upper : ∀ e, new e ≤ 2*weights w e) : (findAny A w).isSome := by
  classical
  let W := originalTotal A w
  let P := required A w
  let C := activeCoordinates A P
  have massAtW : totalEdgeWeight (graph A) new ≤ (W : ℝ≥0) := by
    simpa only [W,total_value] using mass
  have requested (p : Edge n) (listed : p ∈ P) : p ∈ edgeThresholdDemands (graph A) new :=
    demands ((far_iff A w p).mp (List.mem_filter.mp listed).2)
  obtain ⟨z,inRegion,lengths⟩ := exists_active_weight_witness A W new P massAtW requested
  let kept := (eligibleForFloor A w).filter fun e => decide (0 < actualEdgeWeight (graph A) new e)
  have floorReal : (floor n : ℝ≥0) = (2*(n : ℝ≥0))⁻¹ := by simp [floor]
  have ceiling (e : Edge n) (arc : (graph A).Adj e.1 e.2) :
      ((2*originalWeight A w e : ℚ≥0) : ℝ≥0) = 2*weights w e := by
    simp [originalWeight_eq,actualEdgeWeight_of_adj _ _ arc]
  have liveArc (e : Edge n) (positive : 0 < actualEdgeWeight (graph A) new e) :
      (graph A).Adj e.1 e.2 := by
    by_contra missing
    rw [actualEdgeWeight_of_not_adj _ _ missing] at positive
    exact (lt_irrefl _ positive)
  have everyKept (e : Edge n) : e ∈ kept ↔ 0 < actualEdgeWeight (graph A) new e := by
    simp only [kept,List.mem_filter,decide_eq_true_eq]
    refine ⟨And.right,fun positive => ⟨?_,positive⟩⟩
    have arc := liveArc e positive
    have member : e ∈ graphEdges (graph A) := by simpa [graphEdges] using arc
    have lengthPositive : 0 < new e := by simpa only [actualEdgeWeight_of_adj _ _ arc] using positive
    apply (mem_eligibleForFloor A w e).mpr
    have comparison : (floor n : ℝ≥0) ≤ ((2*originalWeight A w e : ℚ≥0) : ℝ≥0) := by
      rw [floorReal,ceiling e arc]
      exact (floored e member lengthPositive).trans (upper e)
    exact_mod_cast comparison
  have bounds (e : Edge n) :
      ((limitsFor A w (fun e => e ∈ kept) e).1 : ℝ) ≤ length (expand C z) e ∧
        length (expand C z) e ≤ ((limitsFor A w (fun e => e ∈ kept) e).2 : ℝ) := by
    rw [show length (expand C z) e = (actualEdgeWeight (graph A) new e : ℝ) from lengths e]
    by_cases inside : e ∈ kept
    · have positive := (everyKept e).mp inside
      have arc := liveArc e positive
      have member : e ∈ graphEdges (graph A) := by simpa [graphEdges] using arc
      have lengthPositive : 0 < new e := by simpa only [actualEdgeWeight_of_adj _ _ arc] using positive
      have lo : (floor n : ℝ≥0) ≤ new e := by rw [floorReal]; exact floored e member lengthPositive
      have hi : new e ≤ ((2*originalWeight A w e : ℚ≥0) : ℝ≥0) := by rw [ceiling e arc]; exact upper e
      rw [limitsFor,ite_eq_left inside,actualEdgeWeight_of_adj _ _ arc]
      exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩
    · have zero : actualEdgeWeight (graph A) new e = 0 :=
        le_antisymm (le_of_not_gt ((everyKept e).not.mp inside)) bot_le
      simp [limitsFor,inside,zero]
  have feasible : Satisfies (constraintsFor A w (fun e => e ∈ kept)) (expand C z) := by
    intro row included
    rcases List.mem_append.mp included with base | extra
    · exact (rows_iff A W P _).mpr inRegion row base
    · obtain ⟨e,_,fromBounds⟩ := List.mem_flatMap.mp extra
      exact (lengthBounds_iff (expand C z) e _ _).mpr (bounds e) row fromBounds
  exact findAny_complete A w kept List.filter_sublist z ((project_satisfies _ _ _).mpr feasible)

theorem findAny_iff_reweighting {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (findAny A w).isSome ↔ ∃ new : Edge n → ℝ≥0,
      totalEdgeWeight (graph A) new ≤ totalEdgeWeight (graph A) (weights w) ∧
      edgeThresholdDemands (graph A) (weights w) ⊆ edgeThresholdDemands (graph A) new ∧
      (∀ e ∈ graphEdges (graph A), 0 < new e → (2*(n : ℝ≥0))⁻¹ ≤ new e) ∧
      ∀ e, new e ≤ 2*weights w e := by
  constructor
  · intro feasible
    obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp feasible
    exact ⟨weight (fun i => (q i : ℝ)),findAny_sound A w q found⟩
  · rintro ⟨new,mass,demands,floored,upper⟩
    exact findAny_of_reweighting A w new mass demands floored upper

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

theorem uniform_of_findAny {n : ℕ} (hn : 0 < n) (A : Adjacency n) (w : Weights n)
    (q : Values n ℚ) (found : findAny A w = some q) :
    let G := graph A
    let W := totalEdgeWeight G (weights w)
    ∃ T ≤ WeakDecomposition.edgeHorizon n W, 0 < T ∧
      ∃ X : Fin T → Finset (Edge n),
        (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G (weights w))) ∧
        ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ)/(T : ℝ) ≤
          8*(efg n W : ℝ)*(weights w e : ℝ) := by
  obtain ⟨mass,demands,floored,point⟩ := findAny_sound A w q found
  obtain ⟨T,cap,positive,X,all,marginal⟩ := edge_uniform_of_floored_reweighting hn (graph A) (weights w)
    (weight (fun i => (q i : ℝ))) 2 mass demands floored point
  refine ⟨T,cap,positive,X,all,fun e => (marginal e).trans_eq ?_⟩
  push_cast
  ring

end DirectedFlowCutGap.RationalFlooredEdgeWeights
