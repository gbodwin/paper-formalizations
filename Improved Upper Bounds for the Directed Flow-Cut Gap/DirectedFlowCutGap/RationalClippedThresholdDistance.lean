import DirectedFlowCutGap.RationalEdgeThresholds

/-! Exact capped rational distances for testing common rescaling of the retained
weights. Unreachable vertex pairs have capped distance one. -/
namespace DirectedFlowCutGap.RationalClippedThresholdDistance

open scoped NNReal NNRat ENNReal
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

/-- Tabulate one backward relaxation row per target. Lookups use the
computed walk cost and require no simple-path reconstruction. -/
def rows (A : Adjacency n) (w : Weights n) : Vector (Table n) n :=
  let vertices := (ResidualSearch.Enumeration.fin n).vertices
  Vector.ofFn fun t => (rounds vertices A (cost w) t vertices).1

def read (tables : Vector (Table n) n) (s t : Fin n) : ℚ≥0 :=
  match (lookup s tables[t.val]).1 with
  | none => 1
  | some q => min 1 (BinaryRational.decode q.cost).value

private theorem le_read_iff (A : Adjacency n) (w : Weights n) (s t : Fin n)
    (q : ℚ≥0) (cap : q ≤ 1) :
    q ≤ read (rows A w) s t ↔
      ∀ p : SimplePath (graph A) s t, (q : ℝ≥0) ≤ p.edgeWeight (weights w) := by
  let E := ResidualSearch.Enumeration.fin n
  let G := graph A
  let c := fun e => rational (decodeCost (cost w) e)
  let _ : DecidableRel G.Adj := by
    dsimp only [G]
    infer_instance
  have hc (e : Fin n × Fin n) : 0 ≤ c e := NNRat.coe_nonneg _
  have raw := minimize_decode E A (cost w) s t
  have ref := congrArg Prod.fst (FractionalCoverRawOracle.minimize_refines E G
    (decodeCost (cost w)) s t)
  change ((FractionalCoverRawOracle.minimize E G (decodeCost (cost w)) s t).1.map
    FractionalCoverRawOracle.decode) = _ at ref
  have hr := (congrArg (Option.map FractionalCoverRawOracle.decode) raw).trans ref
  unfold read rows
  rw [Vector.getElem_ofFn]
  change q ≤ (match (minimize E A (cost w) s t).1 with
    | none => 1
    | some r => min 1 (BinaryRational.decode r.cost).value) ↔ _
  cases h : (minimize E A (cost w) s t).1 with
  | none =>
    rw [h] at hr
    refine ⟨fun _ path => ?_, fun _ => cap⟩
    obtain ⟨r, hr', _⟩ := FractionalCoverWalkOracle.minimize_le_path E G c hc s t path
    rw [hr'] at hr
    contradiction
  | some r =>
    rw [h] at hr
    have walk := FractionalCoverWalkOracle.minimize_valid E G c s t hr.symm
    rw [le_min_iff, and_iff_right cap]
    constructor
    · intro bound path
      obtain ⟨z, hz, hle⟩ := FractionalCoverWalkOracle.minimize_le_path E G c hc s t path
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
      let candidate := FractionalCoverRawOracle.decode (decode r)
      let recovered := FractionalCoverPathOracle.recover E G c s t candidate.edges walk.1
      obtain ⟨path, _, price⟩ := FractionalCoverPathOracle.recover_valid E G c s t candidate.edges walk.1
      have comparison := FractionalCoverPathOracle.recover_cost_le E G c hc s t candidate.edges walk.1
      change recovered.1.cost = _ at price
      change recovered.1.cost ≤ _ at comparison
      have cost_bound : FractionalCoverWalkOracle.pathCost c path ≤ candidate.cost :=
        price.symm.le.trans (comparison.trans_eq walk.2.1.symm)
      have cmpReal : (q : ℝ) ≤ (path.edgeWeight (weights w) : ℝ) := by exact_mod_cast bound path
      rw [← path_cost_eq w path] at cmpReal
      have cmp : (q : ℚ) ≤ FractionalCoverWalkOracle.pathCost c path := by exact_mod_cast cmpReal
      exact NNRat.coe_le_coe.mp (cmp.trans cost_bound)

theorem read_eq (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    read (rows A w) s t = distance A w s t := by
  have leftCap : read (rows A w) s t ≤ 1 := by
    unfold read
    split
    · rfl
    · exact min_le_left _ _
  have rightCap : distance A w s t ≤ 1 := by
    unfold distance
    split
    · rfl
    · exact min_le_left _ _
  exact le_antisymm
    ((le_distance_iff A w s t _ leftCap).mpr ((le_read_iff A w s t _ leftCap).mp le_rfl))
    ((le_read_iff A w s t _ rightCap).mpr ((le_distance_iff A w s t _ rightCap).mp le_rfl))

/-- Compute the original threshold pairs in their existing order, reusing
one row for all sources feeding each target. -/
def thresholdDemands (A : Adjacency n) (w : Weights n) : List (Fin n × Fin n) :=
  let tables := rows A w
  ((List.finRange n).flatMap fun s => (List.finRange n).map (fun t => (s,t))).filter
    (fun e => decide (1 ≤ read tables e.1 e.2))

theorem thresholdDemands_eq (A : Adjacency n) (w : Weights n) :
    thresholdDemands A w = RationalEdgeThresholds.demands A w := by
  unfold thresholdDemands RationalEdgeThresholds.demands
  dsimp only
  congr 1
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, RationalEdgeThresholds.far_iff, read_eq,
    le_distance_iff A w e.1 e.2 1 le_rfl]
  change _ ↔ 1 ≤ edgeDistance (graph A) (weights w) e.1 e.2
  rw [← ENNReal.coe_one, coe_le_edgeDistance_iff, NNRat.cast_one]

end DirectedFlowCutGap.RationalClippedThresholdDistance
