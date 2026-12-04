import DirectedFlowCutGap.RationalEdgeThresholds

/-! Exact capped rational distances for testing common rescaling of the retained
weights. Unreachable vertex pairs have capped distance one. -/
namespace DirectedFlowCutGap.RationalClippedThresholdDistance

open scoped NNReal NNRat
open IntegralNetworkFlow IntegralNetworkFlow.Tabulated
open BinaryFractionalWalkOracle
open RationalEdgeThresholds (Weights weights cost)
open FractionalCoverRawCore (rational)

variable {n : ℕ}

def distance (A : Adjacency n) (w : Weights n) (s t : Fin n) : ℚ≥0 :=
  match (shortest (ResidualSearch.Enumeration.fin n) A (cost w) s t).1 with
  | none => 1
  | some q => min 1 (BinaryRational.decode q.cost).value

private theorem path_cost_eq {G : Digraph (Fin n)} {s t : Fin n} (w : Weights n)
    (p : SimplePath G s t) :
    ((FractionalCoverWalkOracle.pathCost (fun e => rational (decodeCost (cost w) e)) p : ℚ) : ℝ) =
      (p.edgeWeight (weights w) : ℝ) := by
  simp only [FractionalCoverWalkOracle.pathCost, SimplePath.edgeWeight, NNReal.coe_sum, Rat.cast_sum,
    weights, rational]
  rfl

theorem le_distance_iff (A : Adjacency n) (w : Weights n) (s t : Fin n)
    (q : ℚ≥0) (cap : q ≤ 1) :
    q ≤ distance A w s t ↔
      ∀ p : SimplePath (graph A) s t, (q : ℝ≥0) ≤ p.edgeWeight (weights w) := by
  let E := ResidualSearch.Enumeration.fin n
  let G := graph A
  let c := fun e => rational (decodeCost (cost w) e)
  let _ : DecidableRel G.Adj := by
    dsimp only [G]
    infer_instance
  have hc (e : Fin n × Fin n) : 0 ≤ c e := NNRat.coe_nonneg _
  have hr := congrArg Prod.fst (FractionalCoverRawOracle.shortest_refines E G (decodeCost (cost w)) s t)
  change ((FractionalCoverRawOracle.shortest E G (decodeCost (cost w)) s t).1.map
    FractionalCoverRawOracle.decode) = _ at hr
  rw [← shortest_decode] at hr
  unfold distance
  cases h : (shortest E A (cost w) s t).1 with
  | none =>
    rw [h] at hr
    have no_path := (FractionalCoverPathOracle.shortest_none_iff E G c hc s t).mp hr.symm
    exact ⟨fun _ p => False.elim (no_path ⟨p⟩), fun _ => cap⟩
  | some r =>
    rw [h] at hr
    rw [le_min_iff, and_iff_right cap]
    constructor
    · intro bound path
      obtain ⟨z, hz, hle⟩ := FractionalCoverPathOracle.shortest_minimum E G c hc s t path
      rw [hz] at hr
      have eq := Option.some.inj hr
      subst z
      have boundRat : (q : ℚ) ≤ rational (BinaryRational.decode r.cost) :=
        NNRat.coe_le_coe.mpr bound
      have cmp : (q : ℚ) ≤ FractionalCoverWalkOracle.pathCost c path := boundRat.trans hle
      have cmpReal : (q : ℝ) ≤ (FractionalCoverWalkOracle.pathCost c path : ℝ) := by exact_mod_cast cmp
      rw [path_cost_eq w path] at cmpReal
      exact_mod_cast cmpReal
    · intro bound
      obtain ⟨path, _, eq⟩ := FractionalCoverPathOracle.shortest_valid E G c s t hr.symm
      change rational (BinaryRational.decode r.cost) = FractionalCoverWalkOracle.pathCost c path at eq
      change (q : ℚ) ≤ rational (BinaryRational.decode r.cost)
      rw [eq]
      have cmpReal : (q : ℝ) ≤ (path.edgeWeight (weights w) : ℝ) := by exact_mod_cast bound path
      rw [← path_cost_eq w path] at cmpReal
      exact_mod_cast cmpReal

end DirectedFlowCutGap.RationalClippedThresholdDistance
