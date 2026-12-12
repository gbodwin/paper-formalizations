import DirectedFlowCutGap.ClippedQuadraticCrossing
import DirectedFlowCutGap.SortedClippedQuadraticTest
import DirectedFlowCutGap.PathMassClippedThinning
import DirectedFlowCutGap.RationalQuadraticCorridorWire

/-! Under the original-budget hypotheses, a rational clipping witness
can be replaced by a retained weight tried by the executable guard. -/
namespace DirectedFlowCutGap.SortedClippedQuadraticTest

open scoped BigOperators NNRat
open ClippedQuadraticThreshold (score exists_score_maximizer)

private theorem cast_min_real (x y : ℚ≥0) :
    ((min x y : ℚ≥0) : ℝ) = min (x : ℝ) (y : ℝ) := by
  rcases le_total x y with before | after
  · have same : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast before
    rw [min_eq_left before,min_eq_left same]
  · have same : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast after
    rw [min_eq_right after,min_eq_right same]

theorem test_of_threshold {ι : Type} [DecidableEq ι] (K : Finset ι) (q : ι → ℚ≥0)
    (W : ℚ≥0) (a : ℕ) (unit : 1 ≤ W) (aPositive : 0 < a) (t : ℚ≥0)
    (affordable : let U := ∑ e ∈ K, q e
      U + t ≤ W + 2 * (a : ℚ≥0) * (∑ e ∈ K, q e * min t (q e))) :
    test K q W a = true := by
  rw [test_eq]
  unfold direct
  apply decide_eq_true
  let U := ∑ e ∈ K, q e
  let x (e : ι) := (q e : ℝ)
  let rate : ℝ := 2 * (a : ℝ)
  by_cases fit : U ≤ W
  · exact Or.inl fit
  · right
    have above : W < U := lt_of_not_ge fit
    have live : K.Nonempty := by
      by_contra! empty
      simp [U,empty] at above
    have ux : (U : ℝ) = ∑ e ∈ K, x e := NNRat.cast_sum K q
    have one : (1 : ℝ) ≤ ∑ e ∈ K, x e := by
      rw [← ux]
      exact_mod_cast unit.trans above.le
    have oneA : (1 : ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr aPositive.ne'
    have rateNonnegative : 0 ≤ rate := by dsimp [rate]; positivity
    have sufficient : 1 ≤ rate * (∑ e ∈ K, x e) := by
      calc
        _ ≤ rate * 1 := by dsimp [rate]; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left one rateNonnegative
    obtain ⟨e,member,best⟩ := exists_score_maximizer K live x rateNonnegative
      (fun e _ => by dsimp [x]; positivity) sufficient
    have compare (r : ℚ≥0) :
        U + r ≤ W + 2 * (a : ℚ≥0) * (∑ e ∈ K, q e * min r (q e)) ↔
          (U : ℝ) - (W : ℝ) ≤ score K x rate (r : ℝ) := by
      rw [← NNRat.cast_le (K := ℝ)]
      unfold score rate x
      push_cast [cast_min_real]
      constructor <;> intro h <;> linarith
    exact ⟨e,member,(compare (q e)).mpr ((compare t).mp affordable |>.trans (best (t : ℝ)))⟩

end DirectedFlowCutGap.SortedClippedQuadraticTest

namespace DirectedFlowCutGap.RationalQuadraticCorridorGuard

open scoped BigOperators NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (weightQ originalTotal)
open RationalTunableEdgeFamily (processed processed_value originalTotal_value)
open ExactFlowCutGap

theorem clippedGuard_of_rational_threshold {n a multiplier : ℕ} (aPos : 0 < a)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w) (threshold : ℚ≥0)
    (affordable : let H := graph (corridorAdjacency A w a)
      let q := budgetReweight (a * multiplier) (weights w)
      (totalEdgeWeight H q : ℝ) - (totalEdgeWeight (graph A) (weights w) : ℝ) + (threshold : ℝ) ≤
        2 * (a : ℝ) * (∑ e ∈ graphEdges H, (q e : ℝ) * min (threshold : ℝ) (q e : ℝ))) :
    clippedGuard A w a multiplier = true := by
  let W := totalEdgeWeight (graph A) (weights w)
  let Wq := originalTotal A w
  let H := graph (corridorAdjacency A w a)
  let K := keptArcs A w a
  let q := budgetReweight (a * multiplier) (weights w)
  let qr := weightQ (processed (a * multiplier) w)
  have corridorEdges : graphEdges H = K := by
    ext e
    rw [mem_graphEdges]
    change (corridorAdjacency A w a)[e.1.val][e.2.val] = true ↔ _
    simp only [corridorAdjacency,adjacencyFromArcs,Vector.getElem_ofFn,Fin.eta,decide_eq_true_eq,K]
  have wCast : (Wq : ℝ) = (W : ℝ) := by
    exact congrArg ((↑) : ℝ≥0 → ℝ) (originalTotal_value A w)
  have wordCast (e : Fin n × Fin n) : (qr e : ℝ) = (q e : ℝ) := by
    have each : (qr e : ℝ≥0) = q e := congrFun (processed_value (a * multiplier) w) e
    exact congrArg ((↑) : ℝ≥0 → ℝ) each
  change SortedClippedQuadraticTest.test K qr Wq a = true
  apply SortedClippedQuadraticTest.test_of_threshold K qr Wq a unit aPos threshold
  dsimp only
  rw [← NNRat.cast_le (K := ℝ)]
  push_cast [SortedClippedQuadraticTest.cast_min_real]
  rw [wCast]
  simp only [wordCast,← corridorEdges,← NNReal.coe_sum]
  change (totalEdgeWeight H q : ℝ) + (threshold : ℝ) ≤ _
  change (totalEdgeWeight H q : ℝ) - (W : ℝ) + (threshold : ℝ) ≤
    2 * (a : ℝ) * (∑ e ∈ graphEdges H, (q e : ℝ) * min ((threshold : ℝ)) (q e : ℝ)) at affordable
  linarith

theorem corridor_original_weight_le {n a : ℕ} (A : Adjacency n) (w : Weights n) :
    totalEdgeWeight (graph (corridorAdjacency A w a)) (weights w) ≤
      totalEdgeWeight (graph A) (weights w) := by
  apply Finset.sum_le_sum_of_subset
  intro e present
  change e ∈ graphEdges (graph (corridorAdjacency A w a)) at present
  rw [corridorAdjacency_graph,lightAdjacency_graph] at present
  exact (mem_graphEdges _ _).mpr ((mem_graphEdges _ _).mp present).1.1

theorem clippedGuard_of_positive_path {n a multiplier span : ℕ}
    (nPos : 0 < n) (aPos : 0 < a) (positive : 0 < multiplier) (spanPos : 0 < span)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (budget : (originalTotal A w : ℝ) * (span : ℝ) ≤
      2 * ((a : ℝ) - 1) * ((a : ℝ) * (multiplier : ℝ)))
    {s t : Fin n}
    (demand : (s,t) ∈ edgeThresholdDemands (graph (corridorAdjacency A w a)) (weights w))
    (p : SimplePath (graph (corridorAdjacency A w a)) s t)
    (shortEnough : (p.edges.filter fun e => 0 < budgetReweight (a * multiplier) (weights w) e).card ≤ span) :
    clippedGuard A w a multiplier = true := by
  let W := totalEdgeWeight (graph A) (weights w)
  let H := graph (corridorAdjacency A w a)
  have weightBound := corridor_original_weight_le (a := a) A w
  have wCast : (originalTotal A w : ℝ) = (W : ℝ) := by
    exact congrArg ((↑) : ℝ≥0 → ℝ) (originalTotal_value A w)
  have budgetAtW : (W : ℝ) * (span : ℝ) ≤ 2 * ((a : ℝ) - 1) * ((a : ℝ) * (multiplier : ℝ)) := by
    rw [← wCast]
    exact budget
  have cap := path_mass_affords_clipping (W := W) nPos aPos positive spanPos H (weights w)
    weightBound demand p shortEnough budgetAtW
  exact clippedGuard_of_rational_threshold aPos A w unit ((2 : ℚ≥0) / span)
    (by push_cast; exact cap)

end DirectedFlowCutGap.RationalQuadraticCorridorGuard

namespace DirectedFlowCutGap.RationalQuadraticCorridorWire

open scoped BigOperators NNReal NNRat
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalTotal)
open RationalQuadraticCorridorGuard (corridorAdjacency clippedGuard_of_positive_path)
open ExactFlowCutGap

theorem runClipped_of_positive_path {source : Bits} {n a multiplier span : ℕ}
    (A : Adjacency n) (w : Weights n)
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,(A,w)⟩)
    (vertices : 2 ≤ n) (positive : 0 < multiplier) (spanPos : 0 < span)
    (unit : 1 ≤ originalTotal A w) (factor : a = RationalUniversalEdgeFactor.compute n (originalTotal A w))
    (budget : (originalTotal A w : ℝ) * (span : ℝ) ≤
      2 * ((a : ℝ) - 1) * ((a : ℝ) * (multiplier : ℝ)))
    {s t : Fin n}
    (demand : (s,t) ∈ edgeThresholdDemands (graph (corridorAdjacency A w a)) (weights w))
    (p : SimplePath (graph (corridorAdjacency A w a)) s t)
    (shortEnough : (p.edges.filter fun e => 0 < budgetReweight (a * multiplier) (weights w) e).card ≤ span) :
    runClipped source multiplier = some ⟨n,(a,RationalQuadraticCorridorFamily.cuts A w a multiplier)⟩ := by
  have exactFactor : a = efg n (totalEdgeWeight (graph A) (weights w)) := by
    rw [factor,RationalUniversalEdgeFactor.compute_eq,RationalTunableEdgeFamily.originalTotal_value]
  have aPos : 0 < a := by
    rw [exactFactor]
    apply efg_pos_of_big_budget vertices
    rw [← RationalTunableEdgeFamily.originalTotal_value]
    exact_mod_cast unit
  have accepted := clippedGuard_of_positive_path (by omega) aPos positive spanPos A w unit
    budget demand p shortEnough
  subst a
  exact runClipped_of_accept parsed vertices positive unit accepted

end DirectedFlowCutGap.RationalQuadraticCorridorWire
