import DirectedFlowCutGap.ClippedQuadraticThinningFamily
import DirectedFlowCutGap.SortedClippedQuadraticTest
import DirectedFlowCutGap.RationalDemandPathCorridor
import DirectedFlowCutGap.RationalClippedThresholdDistance
import DirectedFlowCutGap.RationalTunableEdgeFamily

/-! A computable walk corridor and rational quadratic guard certify the
original-budget horizon when supplied the exact original factor. -/
namespace DirectedFlowCutGap.RationalQuadraticCorridorGuard

open scoped BigOperators NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (weightQ originalTotal)
open RationalTunableEdgeFamily (processed processed_value originalTotal_value)
open ExactFlowCutGap

private abbrev Edge (n : ℕ) := Fin n × Fin n

def lightAdjacency {n : ℕ} (A : Adjacency n) (w : Weights n) (a : ℕ) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    A[s.val][t.val] && decide (40 * (a : ℚ≥0) * weightQ w (s,t) < 1)

theorem lightAdjacency_graph {n : ℕ} (A : Adjacency n) (w : Weights n) (a : ℕ) :
    graph (lightAdjacency A w a) = edgeDeletedGraph (graph A) (heavyEdges (graph A) (weights w) (40 * (a : ℝ))) := by
  ext s t
  change (lightAdjacency A w a)[s.val][t.val] = true ↔
    (graph A).Adj s t ∧ (s,t) ∉ heavyEdges (graph A) (weights w) (40 * (a : ℝ))
  simp only [lightAdjacency, Vector.getElem_ofFn, Fin.eta, Bool.and_eq_true, decide_eq_true_eq,
    mem_heavyEdges, mem_graphEdges]
  change _ ∧ _ ↔ A[s.val][t.val] = true ∧ _
  have comparison : (40 * (a : ℚ≥0) * weightQ w (s,t) < 1) ↔
      (40 * (a : ℝ) * (weights w (s,t) : ℝ) < 1) := by
    change _ ↔ 40 * (a : ℝ) * ((weightQ w (s,t) : ℝ≥0) : ℝ) < 1
    norm_cast
  rw [comparison]
  constructor
  · intro ⟨edge,light⟩
    exact ⟨edge, fun h => (not_le_of_gt light) h.2⟩
  · intro ⟨edge,light⟩
    exact ⟨edge, lt_of_not_ge (fun h => light ⟨edge,h⟩)⟩

def keptArcs {n : ℕ} (A : Adjacency n) (w : Weights n) (a : ℕ) : Finset (Edge n) :=
  RationalDemandPathCorridor.corridor (lightAdjacency A w a)
    (RationalClippedThresholdDistance.thresholdDemands A w)

private theorem kept_actual {n a : ℕ} {A : Adjacency n} {w : Weights n} {e : Edge n}
    (present : e ∈ keptArcs A w a) : (graph (lightAdjacency A w a)).Adj e.1 e.2 := by
  simp only [keptArcs, RationalDemandPathCorridor.corridor, Finset.mem_filter, Finset.mem_univ,
    true_and, Bool.and_eq_true] at present
  exact present.1

private theorem kept_graphEdges {n a : ℕ} (A : Adjacency n) (w : Weights n) :
    graphEdges (restrictEdges (graph (lightAdjacency A w a)) (keptArcs A w a)) = keptArcs A w a := by
  ext e
  rw [mem_graphEdges]
  exact ⟨And.right, fun present => ⟨kept_actual present,present⟩⟩

def adjacencyFromArcs {n : ℕ} (K : Finset (Edge n)) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide ((s,t) ∈ K)

def corridorAdjacency {n : ℕ} (A : Adjacency n) (w : Weights n) (a : ℕ) : Adjacency n :=
  adjacencyFromArcs (keptArcs A w a)

theorem corridorAdjacency_graph {n : ℕ} (A : Adjacency n) (w : Weights n) (a : ℕ) :
    graph (corridorAdjacency A w a) =
      restrictEdges (graph (lightAdjacency A w a)) (keptArcs A w a) := by
  ext s t
  change (corridorAdjacency A w a)[s.val][t.val] = true ↔
    (graph (lightAdjacency A w a)).Adj s t ∧ (s,t) ∈ keptArcs A w a
  simp only [corridorAdjacency, adjacencyFromArcs, Vector.getElem_ofFn, Fin.eta, decide_eq_true_eq]
  exact ⟨fun member => ⟨kept_actual member,member⟩, And.right⟩

theorem residual_paths_in_corridor {n a : ℕ} (A : Adjacency n) (w : Weights n)
    {s t : Fin n} (demand : (s,t) ∈ edgeThresholdDemands (graph A) (weights w)) :
    ∀ p : SimplePath (edgeDeletedGraph (graph A)
      (heavyEdges (graph A) (weights w) (40 * (a : ℝ)))) s t, p.edges ⊆ keptArcs A w a := by
  rw [← lightAdjacency_graph]
  intro p
  have listed : (s,t) ∈ RationalClippedThresholdDistance.thresholdDemands A w := by
    rw [RationalClippedThresholdDistance.thresholdDemands_eq]
    exact (demands_iff A w (s,t)).mpr demand
  exact RationalDemandPathCorridor.corridor_covers _ _ listed p

/-- Evaluate the budget and quadratic comparisons using nonnegative rationals. -/
def quadraticTest {ι : Type} (K : Finset ι) (q : ι → ℚ≥0) (W : ℚ≥0) (a : ℕ) : Bool :=
  let U := ∑ e ∈ K, q e
  decide (U ≤ W ∨ U + K.sup q ≤ W + 2 * (a : ℚ≥0) * (∑ e ∈ K, (q e)^2))

/-- Compute the conservative residual corridor and test its reweighted masses.
The soundness theorem assumes the supplied factor is exact at the original budget. -/
def guard {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ) : Bool :=
  quadraticTest (keptArcs A w a) (weightQ (processed (a * multiplier) w)) (originalTotal A w) a

/-- The direct threshold search, used as the reference for the sorted test. -/
abbrev clippedQuadraticTest {ι : Type} [DecidableEq ι] (K : Finset ι) (q : ι → ℚ≥0)
    (W : ℚ≥0) (a : ℕ) : Bool :=
  SortedClippedQuadraticTest.direct K q W a

def clippedGuard {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ) : Bool :=
  SortedClippedQuadraticTest.test (keptArcs A w a) (weightQ (processed (a * multiplier) w))
    (originalTotal A w) a

theorem clippedGuard_eq_direct {n : ℕ} (A : Adjacency n) (w : Weights n)
    (a multiplier : ℕ) :
    clippedGuard A w a multiplier =
      clippedQuadraticTest (keptArcs A w a) (weightQ (processed (a * multiplier) w))
        (originalTotal A w) a :=
  SortedClippedQuadraticTest.test_eq ..

theorem clippedQuadraticTest_of_quadraticTest {ι : Type} [DecidableEq ι] (K : Finset ι)
    (q : ι → ℚ≥0) (W : ℚ≥0) (a : ℕ) (accepted : quadraticTest K q W a = true) :
    clippedQuadraticTest K q W a = true := by
  have narrow : (∑ e ∈ K, q e) ≤ W ∨
      (∑ e ∈ K, q e) + K.sup q ≤ W + 2 * (a : ℚ≥0) * (∑ e ∈ K, (q e)^2) :=
    of_decide_eq_true accepted
  unfold clippedQuadraticTest SortedClippedQuadraticTest.direct
  apply decide_eq_true
  rcases narrow with below | bounded
  · exact Or.inl below
  · by_cases empty : K = ∅
    · simp [empty]
    · obtain ⟨t, present, heaviest⟩ := Finset.exists_mem_eq_sup K (Finset.nonempty_iff_ne_empty.mpr empty) q
      apply Or.inr
      refine ⟨t, present, ?_⟩
      have equality : (∑ e ∈ K, q e * min (q t) (q e)) = ∑ e ∈ K, (q e)^2 := by
        apply Finset.sum_congr rfl
        intro e member
        have le : q e ≤ K.sup q := Finset.le_sup member
        rw [heaviest] at le
        rw [min_eq_right le, pow_two]
      rw [equality, ← heaviest]
      exact bounded

theorem clippedGuard_of_guard {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    (accepted : guard A w a multiplier = true) : clippedGuard A w a multiplier = true := by
  rw [clippedGuard_eq_direct]
  exact clippedQuadraticTest_of_quadraticTest _ _ _ _ accepted

private theorem cast_min (x y : ℚ≥0) :
    ((min x y : ℚ≥0) : ℝ≥0) = min (x : ℝ≥0) (y : ℝ≥0) := by
  by_cases ordered : x ≤ y
  · have realOrdered : (x : ℝ≥0) ≤ (y : ℝ≥0) := by exact_mod_cast ordered
    rw [min_eq_left ordered, min_eq_left realOrdered]
  · have other := le_of_not_ge ordered
    have realOther : (y : ℝ≥0) ≤ (x : ℝ≥0) := by exact_mod_cast other
    rw [min_eq_right other, min_eq_right realOther]

theorem clippedGuard_factor_of_upper {n a multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (upper : efg n (totalEdgeWeight (graph A) (weights w)) ≤ a)
    (accepted : clippedGuard A w a multiplier = true) :
    HasEdgeRoundingFactor (graph (corridorAdjacency A w a))
      (weights (processed (a * multiplier) w)) ((5 * a : Nat) : ℝ) := by
  let G := graph A
  let v := weights w
  let W := totalEdgeWeight G v
  let K := keptArcs A w a
  let R := edgeDeletedGraph G (heavyEdges G v (40 * (a : ℝ)))
  let H := restrictEdges R K
  let q := budgetReweight (a * multiplier) v
  let qr := weightQ (processed (a * multiplier) w)
  have corridorGraph : graph (corridorAdjacency A w a) = H := by
    rw [corridorAdjacency_graph, lightAdjacency_graph]
  have edges : graphEdges H = K := by
    unfold H
    rw [← show graph (lightAdjacency A w a) = R by rw [lightAdjacency_graph]]
    exact kept_graphEdges A w
  have castedWeight (e : Edge n) : (qr e : ℝ≥0) = q e :=
    congrFun (processed_value (a * multiplier) w) e
  have original : (originalTotal A w : ℝ≥0) = W := originalTotal_value A w
  have hasBudget : 1 ≤ W := by
    rw [← original]
    exact_mod_cast unit
  have light (e : Edge n) (present : e ∈ graphEdges H) : 40 * (a : ℝ) * (v e : ℝ) < 1 := by
    have arc := (mem_graphEdges H e).mp present
    change (G.Adj e.1 e.2 ∧ e ∉ heavyEdges G v (40 * (a : ℝ))) ∧ _ at arc
    exact lt_of_not_ge fun h => arc.1.2 ((mem_heavyEdges G v _ e).mpr
      ⟨(mem_graphEdges G e).mpr arc.1.1,h⟩)
  rw [clippedGuard_eq_direct] at accepted
  have compare : (∑ e ∈ K, qr e) ≤ originalTotal A w ∨ ∃ t ∈ K,
      (∑ e ∈ K, qr e) + qr t ≤ originalTotal A w + 2 * (a : ℚ≥0) *
        (∑ e ∈ K, qr e * min (qr t) (qr e)) :=
    of_decide_eq_true accepted
  have castTotal : ((∑ e ∈ K, qr e : ℚ≥0) : ℝ≥0) = totalEdgeWeight H q := by
    simp only [totalEdgeWeight, edges, NNRat.cast_sum, castedWeight]
  have atThreshold (threshold : ℝ≥0)
      (affordable : W < totalEdgeWeight H q → (totalEdgeWeight H q : ℝ) - (W : ℝ) +
        (threshold : ℝ) ≤ 2 * (a : ℝ) *
          (∑ e ∈ graphEdges H, (q e : ℝ) * min (threshold : ℝ) (q e : ℝ))) :
      HasEdgeRoundingFactor H q ((5 * a : Nat) : ℝ) := by
    exact edge_factor_of_light_clipped_quadratic_mass_of_upper (threshold := threshold)
      vertices positive H v hasBudget upper light affordable
  have cert : HasEdgeRoundingFactor H q ((5 * a : Nat) : ℝ) := by
    rcases compare with below | ⟨t, _, comparison⟩
    · apply atThreshold 0
      intro exceeds
      have belowR : ((∑ e ∈ K, qr e : ℚ≥0) : ℝ≥0) ≤ (originalTotal A w : ℝ≥0) := by
        exact_mod_cast below
      rw [castTotal, original] at belowR
      exact (not_le_of_gt exceeds belowR).elim
    · apply atThreshold (q t)
      intro _
      have castMass : ((∑ e ∈ K, qr e * min (qr t) (qr e) : ℚ≥0) : ℝ≥0) =
          ∑ e ∈ graphEdges H, q e * min (q t) (q e) := by
        simp only [edges, NNRat.cast_sum, NNRat.cast_mul, cast_min, castedWeight]
      have comparisonR : ((∑ e ∈ K, qr e : ℚ≥0) : ℝ≥0) + (qr t : ℝ≥0) ≤
          (originalTotal A w : ℝ≥0) + 2 * (a : ℝ≥0) *
            ((∑ e ∈ K, qr e * min (qr t) (qr e) : ℚ≥0) : ℝ≥0) := by
        exact_mod_cast comparison
      rw [castTotal, castedWeight, original, castMass] at comparisonR
      have exactR := NNReal.coe_le_coe.mpr comparisonR
      push_cast at exactR
      linarith
  rw [← corridorGraph] at cert
  rw [processed_value]
  exact cert

theorem clippedGuard_factor {n a multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (factor : a = efg n (totalEdgeWeight (graph A) (weights w)))
    (accepted : clippedGuard A w a multiplier = true) :
    HasEdgeRoundingFactor (graph (corridorAdjacency A w a))
      (weights (processed (a * multiplier) w)) ((5 * a : Nat) : ℝ) :=
  clippedGuard_factor_of_upper vertices positive A w unit factor.ge accepted

theorem guard_factor {n a multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (factor : a = efg n (totalEdgeWeight (graph A) (weights w)))
    (accepted : guard A w a multiplier = true) :
    HasEdgeRoundingFactor (graph (corridorAdjacency A w a))
      (weights (processed (a * multiplier) w)) ((5 * a : Nat) : ℝ) :=
  clippedGuard_factor vertices positive A w unit factor (clippedGuard_of_guard A w a multiplier accepted)

theorem guard_sound {n a multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (factor : a = efg n (totalEdgeWeight (graph A) (weights w)))
    (accepted : guard A w a multiplier = true) :
    let G := graph A
    let W := totalEdgeWeight G (weights w)
    let T := factorScaledEdgeHorizon n multiplier W
    ∃ X : Fin T → Finset (Edge n),
      (∀ i, X i ⊆ graphEdges G ∧ IsIntegralEdgeCut G (X i) (edgeThresholdDemands G (weights w))) ∧
      ∀ e, ((Finset.univ.filter fun i => e ∈ X i).card : ℝ) / (T : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  let G := graph A
  let v := weights w
  let W := totalEdgeWeight G v
  let K := keptArcs A w a
  let R := edgeDeletedGraph G (heavyEdges G v (40 * (efg n W : ℝ)))
  let H := restrictEdges R K
  have factorW : a = efg n W := factor
  have original : (originalTotal A w : ℝ≥0) = W := originalTotal_value A w
  have hasBudget : 1 ≤ W := by
    rw [← original]
    exact_mod_cast unit
  have graphEq : graph (corridorAdjacency A w a) = H := by
    rw [corridorAdjacency_graph, lightAdjacency_graph]
    simp only [H, R, G, v, W, K, ← factor]
  have cover (s t : Fin n) (demand : (s,t) ∈ edgeThresholdDemands G v) :
      ∀ p : SimplePath R s t, p.edges ⊆ K := by
    change ∀ p : SimplePath (edgeDeletedGraph G
      (heavyEdges G v (40 * (efg n W : ℝ)))) s t, p.edges ⊆ K
    rw [← factorW]
    exact @residual_paths_in_corridor n a A w s t demand
  have weightBound : totalEdgeWeight H v ≤ W :=
    Finset.sum_le_sum_of_subset fun e he => (mem_graphEdges G e).mpr ((mem_graphEdges H e).mp he).1.1
  have nPos : 0 < n := by omega
  have aPos : 0 < efg n W := efg_pos_of_big_budget vertices hasBudget
  have aLe : efg n W ≤ n := (efg_le_path_length n W).trans (Nat.sub_le ..)
  have cert := guard_factor vertices positive A w unit factor accepted
  rw [graphEq, processed_value, factorW] at cert
  obtain ⟨Y,valid,marginal⟩ := edge_uniform_of_certified_factor_scale_atMost
    nPos positive aPos aLe (by omega : efg n W ≤ 5 * efg n W) H v weightBound cert
  have widened (e : Edge n) : ((Finset.univ.filter fun i => e ∈ Y i).card : ℝ) /
      (factorScaledEdgeHorizon n multiplier W : ℝ) ≤ 40 * (efg n W : ℝ) * (v e : ℝ) := by
    refine (marginal e).trans ?_
    push_cast
    change 8 * (5 * (efg n W : ℝ)) * (v e : ℝ) ≤ 40 * (efg n W : ℝ) * (v e : ℝ)
    nlinarith
  have result := lift_tuned_demand_family_on G v
    (factorScaledEdgeHorizon_pos n multiplier W) K cover Y valid widened
  rw [← factorW] at result
  exact result

end DirectedFlowCutGap.RationalQuadraticCorridorGuard
