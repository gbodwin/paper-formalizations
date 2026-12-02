import DirectedFlowCutGap.RationalCutPrices
import DirectedFlowCutGap.RationalStrictBudget
import DirectedFlowCutGap.RationalEdgeFactorRegions
import DirectedFlowCutGap.RationalExactEdgeOracle
import DirectedFlowCutGap.WeakDecompositionWeightBudget

/-! Precompute exact rational budget cutovers for a fixed graph, demand
set and proposed factor. The preprocessing enumerates price candidates. -/
namespace DirectedFlowCutGap.RationalEdgeBudgetThreshold

open scoped BigOperators NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeFactorRegions (Edge Space Values Valid rows rows_iff weight activeCoordinates)
open RationalFourierMotzkin (Satisfies)
open RationalStrictBudget (Threshold threshold threshold_correct)
open RationalCoordinateProjection (Coordinates expand restrict project project_satisfies expand_at_index sum_expand)

private def index (n : Nat) : Edge n ≃ Fin (n * n) := finProdFinEquiv

private def cap (n : Nat) : ℚ≥0 := (n * n : Nat)

private def cutIndices {n : Nat} (A : Adjacency n) (demands : List (Edge n)) : List (Finset (Fin (n * n))) :=
  (RationalExactEdgeOracle.candidates A demands ∅).map (fun X => X.map (index n).toEmbedding)

private noncomputable def flatWeight {n : Nat} (A : Adjacency n) (w : Edge n → ℝ≥0) (i : Fin (n * n)) : ℝ :=
  actualEdgeWeight (graph A) w ((index n).symm i)

private def massCoeff {n : Nat} (A : Adjacency n) : Fin (Space n) → ℚ :=
  RationalEdgeFactorRegions.objective A (fun _ => 1)

private def priceCoeff {n : Nat} (A : Adjacency n) (factor : Nat) (q : Fin (n * n) → ℚ) : Fin (Space n) → ℚ :=
  RationalEdgeFactorRegions.objective A (fun e => (factor : ℚ) * q (index n e))

def entries {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (factor : Nat) : List Threshold :=
  let C := activeCoordinates A demands
  (RationalCutPrices.candidates (cutIndices A demands)).filterMap fun q =>
    threshold (project C (rows A (cap n) demands)) (restrict C (massCoeff A)) (restrict C (priceCoeff A factor q)) 1

private theorem projectedObjective {d : Nat} (C : Coordinates d) (coeff : Fin d → ℚ) (z : Fin C.size → ℝ) :
    RationalStrictBudget.objective (restrict C coeff) z = RationalStrictBudget.objective coeff (expand C z) :=
  (sum_expand C (fun i => (coeff i : ℝ)) z).symm

private theorem regionObjective_cast {n : Nat} (A : Adjacency n) (c : Edge n → ℚ) (i : Fin (Space n)) :
    (RationalEdgeFactorRegions.objective (K := ℚ) A c i : ℝ) =
      RationalEdgeFactorRegions.objective A (fun e => (c e : ℝ)) i := by
  unfold RationalEdgeFactorRegions.objective
  split
  · split <;> simp
  · simp

private theorem massCost {n : Nat} (A : Adjacency n) (x : Values n ℝ) (nonnegative : ∀ i, 0 ≤ x i) :
    RationalStrictBudget.objective (massCoeff A) x = (totalEdgeWeight (graph A) (weight x) : ℝ) := by
  unfold RationalStrictBudget.objective massCoeff
  simp_rw [regionObjective_cast, Rat.cast_one]
  have price := RationalEdgeFactorRegions.objective_weight A (fun _ => 1) x nonnegative
  simp only [NNReal.coe_one] at price
  rw [price]
  simp [weightedEdgeCost, totalEdgeWeight]

private theorem flatPrice {n : Nat} (A : Adjacency n) (w : Edge n → ℝ≥0) (c : Fin (n * n) → ℝ)
    (nonnegative : ∀ i, 0 ≤ c i) :
    (weightedEdgeCost (graph A) (fun e => (c (index n e)).toNNReal) w : ℝ) =
      RationalCutPrices.total (flatWeight A w) c := by
  unfold RationalCutPrices.total flatWeight
  rw [← Equiv.sum_comp (index n) (fun i => (actualEdgeWeight (graph A) w ((index n).symm i) : ℝ) * c i),
    coe_weightedEdgeCost_eq_mwPotential, mwPotential]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Equiv.symm_apply_apply, Real.coe_toNNReal _ (nonnegative _), mul_comm]

private theorem priceCost {n : Nat} (A : Adjacency n) (k : Nat) (q : Fin (n * n) → ℚ)
    (x : Values n ℝ) (nonnegative : ∀ i, 0 ≤ x i) (prices : ∀ i, 0 ≤ (q i : ℝ)) :
    RationalStrictBudget.objective (priceCoeff A k q) x =
      (k : ℝ) * RationalCutPrices.total (flatWeight A (weight x)) (fun i => (q i : ℝ)) := by
  let c : Edge n → ℝ≥0 := fun e => (q (index n e) : ℝ).toNNReal
  rw [← flatPrice A (weight x) (fun i => (q i : ℝ)) prices,
    ← RationalEdgeFactorRegions.objective_weight A c x nonnegative, Finset.mul_sum]
  unfold RationalStrictBudget.objective priceCoeff
  apply Finset.sum_congr rfl
  intro i _
  rw [regionObjective_cast]
  unfold RationalEdgeFactorRegions.objective
  split
  · split
    · simp [c, Real.coe_toNNReal _ (prices _), mul_assoc]
    · simp
  · simp

private theorem boxed {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (x : Values n ℝ)
    (good : Satisfies (rows A (cap n) demands) x) (i : Fin (Space n)) :
    -max 1 (((cap n : ℚ≥0) : ℚ) : ℝ) ≤ x i ∧ x i ≤ max 1 (((cap n : ℚ≥0) : ℚ) : ℝ) := by
  have valid := (rows_iff A (cap n) demands x).mp good
  exact ⟨(neg_nonpos.mpr (zero_le_one.trans (le_max_left _ _))).trans (valid.nonneg i), valid.bounded i⟩

private def bad {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (k : Nat) (w : Edge n → ℝ≥0) : Prop :=
  ∃ c : Fin (n * n) → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ cut ∈ cutIndices A demands,
    (k : ℝ) * RationalCutPrices.total (flatWeight A w) c < ∑ i ∈ cut, c i

private theorem lp_entries {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (k : Nat) (W : ℝ≥0) :
    (∃ t ∈ entries A demands k, t.admits (W : ℝ)) ↔
      let C := activeCoordinates A demands
      ∃ z : Fin C.size → ℝ, let x := expand C z
        Valid A (cap n) demands x ∧
        totalEdgeWeight (graph A) (weight x) ≤ W ∧ bad A demands k (weight x) := by
  let cuts := cutIndices A demands
  let rows := rows A (cap n) demands
  let C := activeCoordinates A demands
  let U : ℝ := max 1 (((cap n : ℚ≥0) : ℚ) : ℝ)
  have projectionBox (z : Fin C.size → ℝ) (valid : Satisfies (project C rows) z) (i : Fin C.size) :
      -U ≤ z i ∧ z i ≤ U := by
    have expanded := boxed A demands (expand C z) ((project_satisfies C rows z).mp valid) (C.index i)
    simpa only [expand_at_index] using expanded
  have linearized (q : Fin (n * n) → ℚ) :=
    threshold_correct (project C rows) (restrict C (massCoeff A)) (restrict C (priceCoeff A k q)) 1
      U projectionBox (W : ℝ)
  constructor
  · rintro ⟨t, member, admits⟩
    obtain ⟨q, listed, found⟩ := List.mem_filterMap.mp member
    have prices (i : Fin (n * n)) := ((RationalCutPrices.candidates_valid listed).1 i).1
    obtain ⟨z, valid, violates, fits⟩ := (linearized q).mp ⟨t, found, admits⟩
    let x := expand C z
    have good := (rows_iff A (cap n) demands x).mp ((project_satisfies C rows z).mp valid)
    rw [projectedObjective, massCost A x good.nonneg] at fits
    rw [projectedObjective, priceCost A k q x good.nonneg prices, Rat.cast_one] at violates
    refine ⟨z, good, NNReal.coe_le_coe.mp fits, ?_⟩
    exact (RationalCutPrices.fixed_price_counterexample cuts (flatWeight A (weight x))
      (fun _ => NNReal.coe_nonneg _) (Nat.cast_nonneg k)).mpr ⟨q, listed, violates⟩
  · rintro ⟨z, good, fits, failure⟩
    let x := expand C z
    obtain ⟨q, listed, violates⟩ := (RationalCutPrices.fixed_price_counterexample cuts (flatWeight A (weight x))
      (fun _ => NNReal.coe_nonneg _) (Nat.cast_nonneg k)).mp failure
    have prices (i : Fin (n * n)) := ((RationalCutPrices.candidates_valid listed).1 i).1
    have inside : Satisfies (project C rows) z :=
      (project_satisfies C rows z).mpr ((rows_iff A (cap n) demands x).mpr good)
    have cost : RationalStrictBudget.objective (restrict C (priceCoeff A k q)) z < (1 : ℚ) := by
      rw [projectedObjective, priceCost A k q x good.nonneg prices, Rat.cast_one]
      exact violates
    have mass : RationalStrictBudget.objective (restrict C (massCoeff A)) z ≤ (W : ℝ) := by
      rw [projectedObjective, massCost A x good.nonneg]
      exact NNReal.coe_le_coe.mpr fits
    obtain ⟨t, found, admits⟩ := (linearized q).mpr ⟨z, inside, cost, mass⟩
    exact ⟨t, List.mem_filterMap.mpr ⟨q, listed, found⟩, admits⟩

private theorem cutCost {n : Nat} (A : Adjacency n) (c : Fin (n * n) → ℝ) (nonnegative : ∀ i, 0 ≤ c i)
    {X : Finset (Edge n)} (arcs : X ⊆ graphEdges (graph A)) :
    (edgeCutCost (graph A) (fun e => (c (index n e)).toNNReal) X : ℝ) =
      ∑ i ∈ X.map (index n).toEmbedding, c i := by
  rw [edgeCutCost_eq_sum_of_subset _ _ arcs, NNReal.coe_sum, Finset.sum_map]
  simp only [Equiv.toEmbedding_apply, Real.coe_toNNReal _ (nonnegative _)]

private theorem bad_iff {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (k : Nat) (w : Edge n → ℝ≥0) :
    bad A demands k w ↔ ∃ c : Edge n → ℝ≥0, ∀ X : Finset (Edge n), X ⊆ graphEdges (graph A) →
      IsIntegralEdgeCut (graph A) X {p | p ∈ demands} →
      (k : ℝ) * (weightedEdgeCost (graph A) c w : ℝ) < (edgeCutCost (graph A) c X : ℝ) := by
  constructor
  · rintro ⟨costs, nn, failure⟩
    refine ⟨fun e => (costs (index n e)).toNNReal, fun X edges valid => ?_⟩
    rw [flatPrice A w costs nn, cutCost A costs nn edges]
    apply failure
    exact List.mem_map.mpr ⟨X, (RationalExactEdgeOracle.mem_candidates A demands X ∅).mpr
      ⟨edges, valid, Finset.disjoint_empty_right _⟩, rfl⟩
  · rintro ⟨c, failure⟩
    let costs (i : Fin (n * n)) : ℝ := c ((index n).symm i)
    have nn (i : Fin (n * n)) : 0 ≤ costs i := NNReal.coe_nonneg _
    have same : (fun e => (costs (index n e)).toNNReal) = c := by
      funext e
      simp [costs]
    refine ⟨costs, nn, ?_⟩
    intro C present
    obtain ⟨X, listed, rfl⟩ := List.mem_map.mp present
    obtain ⟨edges, valid, _⟩ := (RationalExactEdgeOracle.mem_candidates A demands X ∅).mp listed
    rw [← flatPrice A w costs nn, ← cutCost A costs nn edges, same]
    exact failure X edges valid

private theorem cap_weight_total {n : Nat} (A : Adjacency n) (w : Edge n → ℝ≥0) :
    totalEdgeWeight (graph A) (fun e => min 1 (w e)) ≤ (cap n : ℝ≥0) := by
  unfold totalEdgeWeight cap
  calc
    _ ≤ ∑ _e ∈ graphEdges (graph A), (1 : ℝ≥0) := Finset.sum_le_sum fun _ _ => min_le_left ..
    _ = ((graphEdges (graph A)).card : ℝ≥0) := by simp
    _ ≤ _ := by
      have number := Finset.card_le_univ (graphEdges (graph A))
      simp only [Fintype.card_prod, Fintype.card_fin] at number
      exact_mod_cast number

/-- Every rational cutover describes a genuinely violating graph weight,
and every violating weight at this budget is detected by a cutover. -/
private theorem entries_correct {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (k : Nat) (W : ℝ≥0) :
    (∃ t ∈ entries A demands k, t.admits (W : ℝ)) ↔
      ∃ w : Edge n → ℝ≥0, totalEdgeWeight (graph A) w ≤ W ∧
        (∀ p ∈ demands, p ∈ edgeThresholdDemands (graph A) w) ∧ bad A demands k w := by
  rw [lp_entries]
  constructor
  · rintro ⟨z, good, fits, failure⟩
    exact ⟨weight (expand (activeCoordinates A demands) z), fits,
      fun _ included => RationalEdgeFactorRegions.weight_threshold good included, failure⟩
  · rintro ⟨w, fits, far, failure⟩
    let capped (e : Edge n) := min 1 (w e)
    have capped_fits : totalEdgeWeight (graph A) capped ≤ W :=
      (Finset.sum_le_sum (fun e _ => min_le_right 1 (w e))).trans fits
    have carries (p : Edge n) (member : p ∈ demands) : p ∈ edgeThresholdDemands (graph A) capped := by
      apply (coe_le_edgeDistance_iff (graph A) capped p.1 p.2 1).mpr
      intro path
      exact ExactFlowCutGap.one_le_clamped_path path w
        ((coe_le_edgeDistance_iff (graph A) w p.1 p.2 1).mp (far p member) path)
    obtain ⟨z, good, observed⟩ := RationalEdgeFactorRegions.exists_active_weight_witness A (cap n) capped demands
      (cap_weight_total A w) carries
    let x := expand (activeCoordinates A demands) z
    have exactWeights (e : Edge n) : weight x e = actualEdgeWeight (graph A) capped e := by
      apply NNReal.coe_injective
      change (Real.toNNReal (RationalEdgeFactorRegions.length x e) : ℝ) = _
      rw [show RationalEdgeFactorRegions.length x e = _ from observed e]
      exact Real.coe_toNNReal _ (NNReal.coe_nonneg _)
    have smaller (e : Edge n) : weight x e ≤ w e := by
      rw [exactWeights]
      unfold actualEdgeWeight
      split
      · exact min_le_right ..
      · exact bot_le
    refine ⟨z, good, ?_, ?_⟩
    · unfold totalEdgeWeight at capped_fits ⊢
      exact (Finset.sum_le_sum (fun e member => (exactWeights e).le.trans
        (le_of_eq (actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp member))))).trans capped_fits
    · obtain ⟨c, nn, proof⟩ := failure
      refine ⟨c, nn, fun C member => ?_⟩
      have weighted : RationalCutPrices.total (flatWeight A (weight x)) c ≤ RationalCutPrices.total (flatWeight A w) c := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (nn i)
        apply NNReal.coe_le_coe.mpr
        unfold actualEdgeWeight
        split
        · exact smaller _
        · exact le_rfl
      exact (mul_le_mul_of_nonneg_left weighted (Nat.cast_nonneg _)).trans_lt (proof C member)

theorem entries_counterprice {n : Nat} (A : Adjacency n) (demands : List (Edge n)) (k : Nat) (W : ℝ≥0) :
    (∃ t ∈ entries A demands k, t.admits (W : ℝ)) ↔
      ∃ w : Edge n → ℝ≥0, totalEdgeWeight (graph A) w ≤ W ∧
        (∀ p ∈ demands, p ∈ edgeThresholdDemands (graph A) w) ∧
        ∃ c : Edge n → ℝ≥0, ∀ X : Finset (Edge n), X ⊆ graphEdges (graph A) →
          IsIntegralEdgeCut (graph A) X {p | p ∈ demands} →
          (k : ℝ) * (weightedEdgeCost (graph A) c w : ℝ) < (edgeCutCost (graph A) c X : ℝ) := by
  simp only [entries_correct, bad_iff]

end DirectedFlowCutGap.RationalEdgeBudgetThreshold
