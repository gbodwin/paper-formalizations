import DirectedFlowCutGap.RationalClippedThresholdDistance
import DirectedFlowCutGap.RationalEdgeDecomposition
import DirectedFlowCutGap.EncodedIntegerShortestPaths

/-! The minimum number of positive arcs in a path is an exact integer
distance with a zero or one charge per arc. -/
namespace DirectedFlowCutGap.RationalPositiveSupportSearch

open scoped NNReal NNRat ENNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (weightQ)
open IntegralNetworkFlow.ResidualSearch (Enumeration)

private def arcCost {n : ℕ} (q : Weights n) (e : Fin n × Fin n) : ℕ :=
  if 0 < weightQ q e then 1 else 0

private def targetTable {n : ℕ} (A : Adjacency n) (q : Weights n) (t : Fin n) :
    IntegerShortestPaths.Table (Fin n) :=
  let vs := (Enumeration.fin n).vertices
  (IntegerShortestPaths.rounds vs (EncodedIntegerShortestPaths.graph A) (arcCost q) t vs.length).1

private def within (limit : ℕ) : WithTop ℕ → Bool
  | none => false
  | some d => decide (d ≤ limit)

private theorem table_distance {n : ℕ} (A : Adjacency n) (q : Weights n) (s t : Fin n) :
    IntegerShortestPaths.scaled 1 (IntegerShortestPaths.read s (targetTable A q t)).1 =
      edgeDistance (graph A) (fun e => (arcCost q e : ℝ≥0)) s t := by
  have exactDistance := IntegerShortestPaths.distance_correct
    (Enumeration.fin n) (EncodedIntegerShortestPaths.graph A) (arcCost q) 1 s t
  simpa only [IntegerShortestPaths.distance, targetTable, Nat.cast_one, div_one] using exactDistance

private theorem path_weight {n : ℕ} (A : Adjacency n) (q : Weights n)
    {s t : Fin n} (p : SimplePath (graph A) s t) :
    p.edgeWeight (fun e => (arcCost q e : ℝ≥0)) =
      ((p.edges.filter fun e => 0 < weights q e).card : ℝ≥0) := by
  calc
    _ = ∑ e ∈ p.edges, if 0 < weights q e then (1 : ℝ≥0) else 0 := by
      unfold SimplePath.edgeWeight
      apply Finset.sum_congr rfl
      intro e _
      have sign : 0 < weightQ q e ↔ 0 < weights q e := by
        change 0 < weightQ q e ↔ (0 : ℝ≥0) < (weightQ q e : ℝ≥0)
        exact_mod_cast Iff.rfl
      simp [arcCost, sign]
    _ = _ := by rw [← Finset.sum_filter]; simp

private theorem within_iff {n : ℕ} (A : Adjacency n) (q : Weights n) (s t : Fin n) (limit : ℕ) :
    within limit (IntegerShortestPaths.read s (targetTable A q t)).1 = true ↔
      ∃ p : SimplePath (graph A) s t, (p.edges.filter fun e => 0 < weights q e).card ≤ limit := by
  have same := table_distance A q s t
  cases computed : (IntegerShortestPaths.read s (targetTable A q t)).1 using WithTop.recTopCoe with
  | top =>
    rw [computed, IntegerShortestPaths.scaled_top] at same
    have unreachable := (edgeDistance_eq_top_iff (graph A) (fun e => (arcCost q e : ℝ≥0)) s t).mp same.symm
    constructor
    · simp [within]
    · rintro ⟨p, _⟩
      exact False.elim (unreachable ⟨p⟩)
  | coe hops =>
    rw [computed] at same
    have distance : (hops : ℝ≥0∞) = edgeDistance (graph A) (fun e => (arcCost q e : ℝ≥0)) s t := by
      simpa only [IntegerShortestPaths.scaled, Nat.cast_one, div_one, ENNReal.coe_natCast] using same
    change decide (hops ≤ limit) = true ↔ _
    rw [decide_eq_true_eq]
    constructor
    · intro fits
      have reachable : Nonempty (SimplePath (graph A) s t) := by
        by_contra absent
        have top := (edgeDistance_eq_top_iff (graph A) (fun e => (arcCost q e : ℝ≥0)) s t).mpr absent
        rw [top] at distance
        exact ENNReal.natCast_ne_top hops distance
      obtain ⟨p, weight⟩ := edgeDistance_attained (fun e => (arcCost q e : ℝ≥0)) reachable
      have total := distance.trans weight
      rw [path_weight, ENNReal.coe_natCast] at total
      have count : hops = (p.edges.filter fun e => 0 < weights q e).card := by exact_mod_cast total
      exact ⟨p, count ▸ fits⟩
    · rintro ⟨p, fits⟩
      have distanceLe := edgeDistance_le_weight (fun e => (arcCost q e : ℝ≥0)) p
      rw [← distance, path_weight, ENNReal.coe_natCast] at distanceLe
      exact (by exact_mod_cast distanceLe : hops ≤ (p.edges.filter fun e => 0 < weights q e).card).trans fits

/-- Detect a reachable threshold pair with bounded positive support.
     Both distance rows for each target are shared across all sources. -/
def check {n : ℕ} (A : Adjacency n) (w q : Weights n) (limit : ℕ) : Bool :=
  let original := RationalClippedThresholdDistance.rows A w
  (List.finRange n).any fun t =>
    let supports := targetTable A q t
    (List.finRange n).any fun s =>
      decide (1 ≤ RationalClippedThresholdDistance.read original s t) &&
        within limit (IntegerShortestPaths.read s supports).1

theorem check_iff {n : ℕ} (A : Adjacency n) (w q : Weights n) (limit : ℕ) :
    check A w q limit = true ↔
      ∃ s t, (s,t) ∈ edgeThresholdDemands (graph A) (weights w) ∧
        ∃ p : SimplePath (graph A) s t, (p.edges.filter fun e => 0 < weights q e).card ≤ limit := by
  have demand (s t : Fin n) :
      1 ≤ RationalClippedThresholdDistance.read (RationalClippedThresholdDistance.rows A w) s t ↔
        (s,t) ∈ edgeThresholdDemands (graph A) (weights w) := by
    rw [RationalClippedThresholdDistance.read_eq, RationalClippedThresholdDistance.le_distance_iff
      A w s t 1 le_rfl]
    change _ ↔ 1 ≤ edgeDistance (graph A) (weights w) s t
    rw [← ENNReal.coe_one, coe_le_edgeDistance_iff, NNRat.cast_one]
  simp only [check, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, demand, within_iff]
  exact ⟨fun ⟨t,s, h⟩ => ⟨s,t,h⟩, fun ⟨s,t,h⟩ => ⟨t,s,h⟩⟩

end DirectedFlowCutGap.RationalPositiveSupportSearch
