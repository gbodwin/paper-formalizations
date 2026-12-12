import DirectedFlowCutGap.QuadraticResidualThinningFamily
import DirectedFlowCutGap.RationalDemandPathCorridor
import DirectedFlowCutGap.RationalTunableEdgeFamily

/-! A computable walk corridor and rational quadratic guard certify the
original-budget horizon when supplied the exact original factor. -/
namespace DirectedFlowCutGap.RationalQuadraticCorridorGuard

open scoped BigOperators NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands demands_iff)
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
  RationalDemandPathCorridor.corridor (lightAdjacency A w a) (demands A w)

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

/-- Evaluate the budget and quadratic comparisons using nonnegative rationals. -/
def quadraticTest {ι : Type} (K : Finset ι) (q : ι → ℚ≥0) (W : ℚ≥0) (a : ℕ) : Bool :=
  let U := ∑ e ∈ K, q e
  decide (U ≤ W ∨ U + K.sup q ≤ W + 2 * (a : ℚ≥0) * (∑ e ∈ K, (q e)^2))

/-- Compute the conservative residual corridor and test its reweighted masses.
The soundness theorem assumes the supplied factor is exact at the original budget. -/
def guard {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ) : Bool :=
  quadraticTest (keptArcs A w a) (weightQ (processed (a * multiplier) w)) (originalTotal A w) a

private theorem cast_sup {ι : Type} (K : Finset ι) (q : ι → ℚ≥0) :
    ((K.sup q : ℚ≥0) : ℝ≥0) = K.sup fun e => (q e : ℝ≥0) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | insert e K fresh ih =>
    simp only [Finset.sup_insert, NNRat.cast_max, ih]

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
  let B := lightAdjacency A w a
  let K := keptArcs A w a
  let R := edgeDeletedGraph G (heavyEdges G v (40 * (efg n W : ℝ)))
  let H := restrictEdges R K
  let q := budgetReweight (a * multiplier) v
  let qr := weightQ (processed (a * multiplier) w)
  have residual : graph B = R := by
    rw [lightAdjacency_graph]
    simp only [R, G, v, W, ← factor]
  have cover (s t : Fin n) (demand : (s,t) ∈ edgeThresholdDemands G v)
      : ∀ p : SimplePath R s t, p.edges ⊆ K := by
    rw [← residual]
    intro p
    exact RationalDemandPathCorridor.corridor_covers B (demands A w)
      ((demands_iff A w (s,t)).mpr demand) p
  have edges : graphEdges H = K := by
    unfold H
    rw [← residual]
    exact kept_graphEdges A w
  have castedWeight (e : Edge n) : (qr e : ℝ≥0) = q e :=
    congrFun (processed_value (a * multiplier) w) e
  have original : (originalTotal A w : ℝ≥0) = W := originalTotal_value A w
  have factorW : a = efg n W := factor
  have hasBudget : 1 ≤ W := by
    rw [← original]
    exact_mod_cast unit
  have weightBound : totalEdgeWeight H v ≤ W :=
    Finset.sum_le_sum_of_subset fun e he => (mem_graphEdges G e).mpr ((mem_graphEdges H e).mp he).1.1
  have light (e : Edge n) (present : e ∈ graphEdges H) : 40 * (efg n W : ℝ) * (v e : ℝ) < 1 := by
    have arc := (mem_graphEdges H e).mp present
    change (G.Adj e.1 e.2 ∧ e ∉ heavyEdges G v (40 * (efg n W : ℝ))) ∧ _ at arc
    exact lt_of_not_ge fun h => arc.1.2 ((mem_heavyEdges G v _ e).mpr
      ⟨(mem_graphEdges G e).mpr arc.1.1,h⟩)
  have affordable (exceeds : W < totalEdgeWeight H q) :
      (totalEdgeWeight H q : ℝ) - (W : ℝ) + (((graphEdges H).sup q : ℝ≥0) : ℝ) ≤
        2 * (a : ℝ) * (∑ e ∈ graphEdges H, (q e : ℝ)^2) := by
    have compare : (∑ e ∈ K, qr e) ≤ originalTotal A w ∨
        (∑ e ∈ K, qr e) + K.sup qr ≤ originalTotal A w + 2 * (a : ℚ≥0) * (∑ e ∈ K, (qr e)^2) :=
      of_decide_eq_true accepted
    have castTotal : ((∑ e ∈ K, qr e : ℚ≥0) : ℝ≥0) = totalEdgeWeight H q := by
      simp only [totalEdgeWeight, edges, NNRat.cast_sum, castedWeight]
    have castMax : ((K.sup qr : ℚ≥0) : ℝ≥0) = (graphEdges H).sup q := by
      simp only [cast_sup, edges, castedWeight]
    have castSquare : ((∑ e ∈ K, (qr e)^2 : ℚ≥0) : ℝ≥0) = ∑ e ∈ graphEdges H, (q e)^2 := by
      simp only [edges, NNRat.cast_sum, NNRat.cast_pow, castedWeight]
    rcases compare with below | quadratic
    · have belowR : ((∑ e ∈ K, qr e : ℚ≥0) : ℝ≥0) ≤ (originalTotal A w : ℝ≥0) := by exact_mod_cast below
      rw [castTotal, original] at belowR
      exact (not_le_of_gt exceeds belowR).elim
    · have quadraticR : ((∑ e ∈ K, qr e : ℚ≥0) : ℝ≥0) + ((K.sup qr : ℚ≥0) : ℝ≥0) ≤
          (originalTotal A w : ℝ≥0) + 2 * (a : ℝ≥0) * ((∑ e ∈ K, (qr e)^2 : ℚ≥0) : ℝ≥0) := by
        exact_mod_cast quadratic
      rw [castTotal, castMax, castSquare, original] at quadraticR
      have exactR := NNReal.coe_le_coe.mpr quadraticR
      push_cast at exactR
      linarith
  obtain ⟨Y, valid, marginal⟩ := edge_uniform_of_light_quadratic_mass
    vertices positive H v hasBudget weightBound light (by simpa only [← factorW, q] using affordable)
  have result := lift_tuned_demand_family_on G v
    (factorScaledEdgeHorizon_pos n multiplier W) K cover Y valid marginal
  rw [← factorW] at result
  exact result

end DirectedFlowCutGap.RationalQuadraticCorridorGuard
