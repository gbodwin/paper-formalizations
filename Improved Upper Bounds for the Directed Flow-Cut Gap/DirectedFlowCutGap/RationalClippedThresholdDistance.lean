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
private def pairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun s => (List.finRange n).map (fun t => (s,t))

def demandsFromRows (tables : Rows n) : List (Fin n × Fin n) :=
  (pairs n).filter (fun e => decide (1 ≤ read tables e.1 e.2))

def thresholdDemands (A : Adjacency n) (w : Weights n) : List (Fin n × Fin n) :=
  demandsFromRows (rows A w)

theorem thresholdDemands_eq (A : Adjacency n) (w : Weights n) :
    thresholdDemands A w = RationalEdgeThresholds.demands A w := by
  unfold thresholdDemands demandsFromRows pairs RationalEdgeThresholds.demands
  congr 1
  funext e
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, RationalEdgeThresholds.far_iff, read_eq,
    le_distance_iff A w e.1 e.2 1 le_rfl]
  change _ ↔ 1 ≤ edgeDistance (graph A) (weights w) e.1 e.2
  rw [← ENNReal.coe_one, coe_le_edgeDistance_iff, NNRat.cast_one]

private def binaryMinimum (a b : BinaryRational.Fraction) : BinaryRational.Fraction × ℕ :=
  let compare := BinaryRational.le a b
  (if compare.1 then a else b, compare.2 + 3)

private theorem binaryMinimum_value (a b : BinaryRational.Fraction) :
    (BinaryRational.decode (binaryMinimum a b).1).value =
      min (BinaryRational.decode a).value (BinaryRational.decode b).value := by
  unfold binaryMinimum
  dsimp only
  split
  · rename_i pass
    rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true] at pass
    exact (min_eq_left pass).symm
  · rename_i fail
    rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true] at fail
    exact (min_eq_right (le_of_not_ge fail)).symm

private def minimumRaw (tables : Rows n) : List (Fin n × Fin n) → BinaryRational.Fraction × ℕ
  | [] => (BinaryRational.one, 1)
  | (s,t)::pairs =>
    let tail := minimumRaw tables pairs
    match (tables.get t).get s with
    | none => (tail.1, tail.2 + 4)
    | some f =>
      let selected := binaryMinimum f tail.1
      (selected.1, tail.2 + selected.2 + 4)

private theorem minimumRaw_value (tables : Rows n) (pairs : List (Fin n × Fin n)) :
    (BinaryRational.decode (minimumRaw tables pairs).1).value =
      (pairs.map fun e => read tables e.1 e.2).foldr min 1 := by
  induction pairs with
  | nil =>
    change (BinaryRational.decode BinaryRational.one).value = 1
    exact RawNonnegativeRational.Code.value_one
  | cons e pairs ih =>
    obtain ⟨s,t⟩ := e
    let tailValue := (pairs.map fun e => read tables e.1 e.2).foldr min 1
    have cap : tailValue ≤ 1 := by
      let values := pairs.map fun e => read tables e.1 e.2
      change values.foldr min 1 ≤ 1
      induction values with
      | nil => exact le_rfl
      | cons _ _ bound => exact (min_le_right _ _).trans bound
    simp only [minimumRaw, List.map_cons, List.foldr_cons]
    change _ = min (capDistance (((tables.get t).get s).map fun f => (BinaryRational.decode f).value)) tailValue
    change (BinaryRational.decode (minimumRaw tables pairs).1).value = tailValue at ih
    split
    · rename_i absent
      simp only [absent, Option.map_none, capDistance, ih, min_eq_right cap]
    · rename_i f found
      simp only [found, Option.map_some, capDistance, binaryMinimum_value, ih]
      rw [min_assoc, min_eq_right ((min_le_right _ _).trans cap)]

private theorem minimumRaw_spec (tables : Rows n) (pairs : List (Fin n × Fin n)) {width : ℕ}
    (oneFit : 1 ≤ width) (fit : ∀ s t : Fin n, ∀ f,
      (tables.get t).get s = some f → BinaryRational.StoredBounded f width) :
    BinaryRational.StoredBounded (minimumRaw tables pairs).1 width ∧
      (minimumRaw tables pairs).2 ≤ pairs.length * (2048 * (width+1)^2 + 7) + 1 := by
  induction pairs with
  | nil =>
    have bound : BinaryRational.StoredBounded BinaryRational.one width := ⟨oneFit, oneFit⟩
    exact ⟨bound, by simp [minimumRaw]⟩
  | cons e pairs ih =>
    obtain ⟨s,t⟩ := e
    let tail := minimumRaw tables pairs
    obtain ⟨tailFit, paidTail⟩ := ih
    simp only [minimumRaw, List.length_cons, Nat.add_mul, Nat.one_mul]
    split
    · exact ⟨tailFit, by omega⟩
    · rename_i f found
      have thisFit := fit s t f found
      have paid := BinaryRational.le_charge thisFit tailFit
      change (BinaryRational.le f tail.1).2 ≤ _ at paid
      refine ⟨?_, ?_⟩
      · unfold binaryMinimum
        dsimp only
        split
        · exact thisFit
        · exact tailFit
      · change (minimumRaw tables pairs).2 + ((BinaryRational.le f tail.1).2+3) + 4 ≤ _
        omega

/-- Find the capped minimum using binary comparisons and normalize just the
selected word. The fee covers the reached comparisons, modeled pair scan
and final rational decode. -/
def minimumPrepared (tables : Rows n) (pairs : List (Fin n × Fin n)) : ℚ≥0 × ℕ :=
  let selected := minimumRaw tables pairs
  let normalized := MeasuredBinaryRationalDecode.decode selected.1
  (normalized.1, selected.2 + normalized.2)

theorem minimumPrepared_value (tables : Rows n) (pairs : List (Fin n × Fin n)) :
    (minimumPrepared tables pairs).1 = (pairs.map fun e => read tables e.1 e.2).foldr min 1 := by
  simpa only [minimumPrepared, MeasuredBinaryRationalDecode.decode_value] using minimumRaw_value tables pairs

theorem minimumPrepared_paid (tables : Rows n) (pairs : List (Fin n × Fin n)) {width : ℕ}
    (oneFit : 1 ≤ width) (fit : ∀ s t : Fin n, ∀ f,
      (tables.get t).get s = some f → BinaryRational.StoredBounded f width) :
    (minimumPrepared tables pairs).2 ≤
      pairs.length * (2048 * (width+1)^2 + 7) + 1 + MeasuredBinaryRationalDecode.budget width := by
  obtain ⟨bounded, charge⟩ := minimumRaw_spec tables pairs oneFit fit
  exact Nat.add_le_add charge (MeasuredBinaryRationalDecode.decode_paid bounded)

private def isFarRaw (tables : Rows n) (e : Fin n × Fin n) : Bool × ℕ :=
  match (tables.get e.2).get e.1 with
  | none => (true, 4)
  | some f =>
    let compare := BinaryRational.le BinaryRational.one f
    (compare.1, compare.2 + 4)

private theorem isFarRaw_value (tables : Rows n) (e : Fin n × Fin n) :
    (isFarRaw tables e).1 = decide (1 ≤ read tables e.1 e.2) := by
  unfold isFarRaw read
  split
  · rename_i none
    simp [none, capDistance]
  · rename_i f some
    apply Bool.eq_iff_iff.mpr
    rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true, decide_eq_true_eq,
      some, Option.map_some, capDistance, le_min_iff, and_iff_right le_rfl]
    rw [show (BinaryRational.decode BinaryRational.one).value = 1 from RawNonnegativeRational.Code.value_one]

private def filterRaw (tables : Rows n) : List (Fin n × Fin n) → List (Fin n × Fin n) × ℕ
  | [] => ([], 1)
  | e::rest =>
    let high := isFarRaw tables e
    let tail := filterRaw tables rest
    (if high.1 then e::tail.1 else tail.1, high.2 + tail.2 + 3)

private theorem filterRaw_value (tables : Rows n) (es : List (Fin n × Fin n)) :
    (filterRaw tables es).1 = es.filter (fun e => decide (1 ≤ read tables e.1 e.2)) := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp only [filterRaw, List.filter_cons, isFarRaw_value, ih]

/-- Compute threshold pairs from the prepared binary table, preserving the
existing order. The fee includes the reached binary tests and modeled scan. -/
def demandsPrepared (tables : Rows n) : List (Fin n × Fin n) × ℕ :=
  filterRaw tables (pairs n)

theorem demandsPrepared_value (tables : Rows n) :
    (demandsPrepared tables).1 = demandsFromRows tables :=
  filterRaw_value tables (pairs n)

theorem demandsPrepared_length_le (tables : Rows n) :
    (demandsPrepared tables).1.length ≤ n*n := by
  rw [demandsPrepared_value]
  unfold demandsFromRows
  have count : (pairs n).length = n*n := by
    unfold pairs
    simp [List.length_flatMap, List.map_const']
  exact (List.length_filter_le _ _).trans_eq count

theorem preparedRows_width {width : ℕ} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, BinaryRational.StoredBounded ((w.get s).get t) width)
    (s t : Fin n) (f : BinaryRational.Fraction)
    (got : ((rows A w).get t).get s = some f) :
    BinaryRational.StoredBounded f (n*(width+2)+1) := by
  apply CachedDistanceTable.binaryColumn_stored A w s t fit
  simpa only [rows, prepareRows, CachedDistanceTable.binaryTable, Vector.get_map,
    Vector.get_ofFn] using got

theorem demandsPrepared_paid (tables : Rows n) {width : ℕ}
    (oneFit : 1 ≤ width) (fit : ∀ s t : Fin n, ∀ f,
      (tables.get t).get s = some f → BinaryRational.StoredBounded f width) :
    (demandsPrepared tables).2 ≤ n*n * (2048 * (width+1)^2 + 7) + 1 := by
  have count : (pairs n).length = n*n := by
    unfold pairs
    simp [List.length_flatMap, List.map_const']
  rw [← count]
  unfold demandsPrepared
  generalize pairs n = es
  induction es with
  | nil => simp [filterRaw]
  | cons e rest ih =>
    simp only [filterRaw, List.length_cons, Nat.add_mul, Nat.one_mul]
    have paid : (isFarRaw tables e).2 ≤ 2048 * (width+1)^2 + 4 := by
      unfold isFarRaw
      split
      · omega
      · rename_i f found
        exact Nat.add_le_add_right
          (BinaryRational.le_charge ⟨oneFit, oneFit⟩ (fit e.1 e.2 f found)) 4
    omega

/-- Keep the selected minimum in the binary representation for later arithmetic. -/
def minimumPreparedBinary (tables : Rows n) (pairs : List (Fin n × Fin n)) :
    BinaryRational.Fraction × ℕ :=
  minimumRaw tables pairs

theorem minimumPreparedBinary_value (tables : Rows n) (pairs : List (Fin n × Fin n)) :
    (BinaryRational.decode (minimumPreparedBinary tables pairs).1).value =
      (minimumPrepared tables pairs).1 := by
  rw [minimumPrepared_value]
  exact minimumRaw_value tables pairs

theorem minimumPreparedBinary_bounds (tables : Rows n) (pairs : List (Fin n × Fin n)) {width : ℕ}
    (oneFit : 1 ≤ width) (fit : ∀ s t : Fin n, ∀ f,
      (tables.get t).get s = some f → BinaryRational.StoredBounded f width) :
    BinaryRational.StoredBounded (minimumPreparedBinary tables pairs).1 width ∧
      (minimumPreparedBinary tables pairs).2 ≤ pairs.length * (2048 * (width+1)^2 + 7) + 1 :=
  minimumRaw_spec tables pairs oneFit fit

end DirectedFlowCutGap.RationalClippedThresholdDistance
