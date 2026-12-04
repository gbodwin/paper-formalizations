import DirectedFlowCutGap.CachedDistanceTable

/-! Exact capped rational distances for testing common rescaling of the retained
weights. Unreachable vertex pairs have capped distance one. -/
namespace DirectedFlowCutGap.RationalClippedThresholdDistance

open scoped NNReal NNRat ENNReal
open IntegralNetworkFlow IntegralNetworkFlow.Tabulated
open BinaryFractionalWalkOracle
open RationalEdgeThresholds (Weights weights cost)

variable {n : ℕ}

private def capDistance : Option ℚ≥0 → ℚ≥0
  | none => 1
  | some d => min 1 d

def distance (A : Adjacency n) (w : Weights n) (s t : Fin n) : ℚ≥0 :=
  capDistance (RationalSparsestEdgeDistances.distance A w (s,t))

theorem le_distance_iff (A : Adjacency n) (w : Weights n) (s t : Fin n)
    (q : ℚ≥0) (cap : q ≤ 1) :
    q ≤ distance A w s t ↔
      ∀ p : SimplePath (graph A) s t, (q : ℝ≥0) ≤ p.edgeWeight (weights w) := by
  have ref := RationalSparsestEdgeDistances.distance_exact A w (s,t)
  rw [← coe_le_edgeDistance_iff, ← ref]
  unfold distance RationalSparsestEdgeDistances.distance RationalSparsestEdgeDistances.observe
  cases (shortest (ResidualSearch.Enumeration.fin n) A (cost w) s t).1 with
  | none => simpa only [Option.map_none, capDistance, le_top, iff_true] using cap
  | some r =>
    rw [Option.map_some, capDistance, le_min_iff, and_iff_right cap, ENNReal.coe_le_coe]
    exact (NNRat.cast_le (K := ℝ≥0)).symm

abbrev Rows (n : ℕ) := Vector (Vector (Option BinaryRational.Fraction) n) n

/-- Tabulate one exact binary relaxation row per target, sharing it across
all sources and retaining the existing bit-operation accounting. -/
def prepareRows (A : Adjacency n) (w : Weights n) : Rows n × ℕ :=
  CachedDistanceTable.binaryTable A w

def rows (A : Adjacency n) (w : Weights n) : Rows n :=
  (prepareRows A w).1

def read (tables : Rows n) (s t : Fin n) : ℚ≥0 :=
  capDistance (((tables.get t).get s).map fun f => (BinaryRational.decode f).value)

theorem read_eq (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    read (rows A w) s t = distance A w s t :=
  congrArg capDistance (CachedDistanceTable.binaryTable_value A w s t)

theorem prepareRows_paid {width : ℕ} (A : Adjacency n) (w : Weights n)
    (bounded : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width) :
    (prepareRows A w).2 ≤ n * CachedDistanceTable.columnWork n width + n + 1 :=
  CachedDistanceTable.binaryTable_paid A w bounded

/-- Compute the original threshold pairs in their existing order, reusing
one row for all sources feeding each target. -/
def demandsFromRows (tables : Rows n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun s => (List.finRange n).map (fun t => (s,t))).filter
    (fun e => decide (1 ≤ read tables e.1 e.2))

def thresholdDemands (A : Adjacency n) (w : Weights n) : List (Fin n × Fin n) :=
  demandsFromRows (rows A w)

theorem thresholdDemands_eq (A : Adjacency n) (w : Weights n) :
    thresholdDemands A w = RationalEdgeThresholds.demands A w := by
  unfold thresholdDemands demandsFromRows RationalEdgeThresholds.demands
  congr 1
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, RationalEdgeThresholds.far_iff, read_eq,
    le_distance_iff A w e.1 e.2 1 le_rfl]
  change _ ↔ 1 ≤ edgeDistance (graph A) (weights w) e.1 e.2
  rw [← ENNReal.coe_one, coe_le_edgeDistance_iff, NNRat.cast_one]

end DirectedFlowCutGap.RationalClippedThresholdDistance
