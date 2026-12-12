import DirectedFlowCutGap.StoredDistanceTable
import DirectedFlowCutGap.RationalQuadraticCorridorGuard

/-! Convert stored distance columns into the row-major threshold and
reflexive reachability masks needed by the demand corridor. -/
namespace DirectedFlowCutGap.AddressedCorridorDistanceFlags

open scoped NNReal NNRat ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open BinaryRational (Fraction StoredBounded)

private abbrev Table (n : ℕ) := Vector (Vector (Option Fraction) n) n

private def threshold : Option Fraction → Bool × ℕ
  | none => (true,1)
  | some d => let compared := BinaryRational.le BinaryRational.one d; (compared.1,compared.2+2)

private def present (entry : Option Fraction) : Bool × ℕ := (entry.isSome,2)

private def project {n : ℕ} (read : Option Fraction → Bool × ℕ) (input : Table n) :
    Adjacency n × ℕ :=
  EncodedRoundingInput.tabulate fun s =>
    let row := EncodedRoundingInput.tabulate fun t =>
      let column := EncodedArrayStorage.readCallback input t
      let entry := EncodedArrayStorage.readCallback column.1 s
      let tested := read entry.1
      (tested.1,column.2+entry.2+tested.2+3)
    (row.1,row.2+2)

private theorem project_cell {n : ℕ} (read : Option Fraction → Bool × ℕ)
    (input : Table n) (s t : Fin n) :
    (project read input).1[s.val][t.val] = (read ((input.get t).get s)).1 := by
  simp only [project,EncodedRoundingInput.tabulate_get,EncodedArrayStorage.readCallback]
  rfl

private def distance {n : ℕ} (A : Adjacency n) (w : Weights n) (s t : Fin n) : Option Fraction :=
  ((StoredDistanceTable.binaryTable A w).1.get t).get s

private theorem distance_exact {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (dimension : n.size ≤ width) (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (s t : Fin n) :
    RationalSparsestEdgeDistances.observe
      ((distance A w s t).map fun d => (BinaryRational.decode d).value) =
        edgeDistance (graph A) (weights w) s t := by
  unfold distance
  rw [(StoredDistanceTable.binaryTable_refines A w dimension fits).1,
    CachedDistanceTable.binaryTable_value,RationalSparsestEdgeDistances.distance_exact]

private theorem threshold_value (entry : Option Fraction) :
    (threshold entry).1 = true ↔ 1 ≤
      RationalSparsestEdgeDistances.observe (entry.map fun d => (BinaryRational.decode d).value) := by
  cases entry with
  | none => simp [threshold,RationalSparsestEdgeDistances.observe]
  | some d =>
    simp only [threshold,BinaryRational.le_decode,RawNonnegativeRational.Code.le_eq_true,
      BinaryRational.decode_one,RawNonnegativeRational.Code.value_one,Option.map_some,
      RationalSparsestEdgeDistances.observe,← ENNReal.coe_one,ENNReal.coe_le_coe]
    have coe : ((1 : ℚ≥0) : ℝ≥0) ≤ ((BinaryRational.decode d).value : ℝ≥0) ↔
        1 ≤ (BinaryRational.decode d).value := NNRat.cast_le
    simpa only [NNRat.cast_one] using coe.symm

private theorem present_value (entry : Option Fraction) :
    (present entry).1 = true ↔ RationalSparsestEdgeDistances.observe
      (entry.map fun d => (BinaryRational.decode d).value) ≠ ⊤ := by
  cases entry <;> simp [present,RationalSparsestEdgeDistances.observe]

def demand {n : ℕ} (A : Adjacency n) (w : Weights n) : Adjacency n × ℕ :=
  let table := StoredDistanceTable.binaryTable A w
  let flags := project threshold table.1
  (flags.1,table.2+flags.2+3)

def reach {n : ℕ} (A : Adjacency n) (w : Weights n) : Adjacency n × ℕ :=
  let table := StoredDistanceTable.binaryTable A w
  let flags := project present table.1
  (flags.1,table.2+flags.2+3)

theorem demand_exact {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (dimension : n.size ≤ width) (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (s t : Fin n) :
    (demand A w).1[s.val][t.val] = true ↔
      (s,t) ∈ RationalClippedThresholdDistance.thresholdDemands A w := by
  unfold demand
  rw [project_cell,threshold_value]
  change 1 ≤ RationalSparsestEdgeDistances.observe
    ((distance A w s t).map fun d => (BinaryRational.decode d).value) ↔ _
  rw [distance_exact A w dimension fits,RationalClippedThresholdDistance.thresholdDemands_eq,
    RationalEdgeThresholds.demands_iff]
  rfl

theorem reach_exact {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (dimension : n.size ≤ width) (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (s t : Fin n) :
    (reach A w).1[s.val][t.val] = true ↔
      s = t ∨ (s,t) ∈ (EdgeFactorSearchDomain.reachablePairs A).toFinset := by
  classical
  unfold reach
  rw [project_cell,present_value]
  change RationalSparsestEdgeDistances.observe
    ((distance A w s t).map fun d => (BinaryRational.decode d).value) ≠ ⊤ ↔ _
  rw [distance_exact A w dimension fits,ne_eq,edgeDistance_eq_top_iff,not_not]
  simp only [List.mem_toFinset,EdgeFactorSearchDomain.mem_reachablePairs]
  constructor
  · intro found
    by_cases same : s = t
    · exact Or.inl same
    · exact Or.inr ⟨same,found⟩
  · rintro (rfl | ⟨_,found⟩)
    · exact ⟨SimplePath.refl (graph A) s⟩
    · exact found

private def projectionBudget (n testCost : ℕ) : ℕ :=
  n*(n*(17+testCost)+EncodedRoundingInput.arrayBound n+2)+EncodedRoundingInput.arrayBound n

private theorem project_paid {n : ℕ} (read : Option Fraction → Bool × ℕ) (input : Table n) (cost : ℕ)
    (paid : ∀ s t : Fin n, (read ((input.get t).get s)).2 ≤ cost) :
    (project read input).2 ≤ projectionBudget n cost := by
  unfold project projectionBudget
  apply EncodedRoundingInput.tabulate_bound
  intro s
  let cell (t : Fin n) :=
    let column := EncodedArrayStorage.readCallback input t
    let entry := EncodedArrayStorage.readCallback column.1 s
    let tested := read entry.1
    (tested.1,column.2+entry.2+tested.2+3)
  have row : (EncodedRoundingInput.tabulate cell).2 ≤ n*(17+cost)+EncodedRoundingInput.arrayBound n := by
    apply EncodedRoundingInput.tabulate_bound
    intro t
    have found := paid s t
    change 7+7+(read ((input.get t).get s)).2+3 ≤ _
    omega
  change (EncodedRoundingInput.tabulate cell).2+2 ≤ _
  omega

private def thresholdBudget (width : ℕ) : ℕ := 2048*(width+1)^2+2

private theorem threshold_paid {width : ℕ} (entry : Option Fraction) (unit : 1 ≤ width)
    (stored : ∀ d, entry = some d → StoredBounded d width) :
    (threshold entry).2 ≤ thresholdBudget width := by
  cases entry with
  | none => simp [threshold,thresholdBudget]
  | some d =>
    have one : StoredBounded BinaryRational.one 1 := by simp [StoredBounded,BinaryRational.one]
    have bounded := BinaryFractionalWalkBounds.stored_mono one unit
    exact Nat.add_le_add_right (BinaryRational.le_charge bounded (stored d rfl)) 2

def demandBudget (n width : ℕ) : ℕ :=
  StoredDistanceTable.tableBudget n width + projectionBudget n (thresholdBudget (n*(width+2)+1)) + 3

theorem demand_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (dimension : n.size ≤ width) (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (demand A w).2 ≤ demandBudget n width := by
  apply Nat.add_le_add_right
  apply Nat.add_le_add (StoredDistanceTable.binaryTable_paid A w dimension fits)
  apply project_paid
  intro s t
  apply threshold_paid _ (Nat.le_add_left 1 _)
  intro d found
  rw [(StoredDistanceTable.binaryTable_refines A w dimension fits).1] at found
  simp only [CachedDistanceTable.binaryTable,Vector.get_ofFn,Vector.get_map] at found
  exact CachedDistanceTable.binaryColumn_stored A w s t fits found

def reachBudget (n width : ℕ) : ℕ :=
  StoredDistanceTable.tableBudget n width + projectionBudget n 2 + 3

theorem reach_paid {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (dimension : n.size ≤ width) (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (reach A w).2 ≤ reachBudget n width :=
  Nat.add_le_add_right (Nat.add_le_add (StoredDistanceTable.binaryTable_paid A w dimension fits)
    (project_paid present _ 2 (fun _ _ => le_rfl))) 3

end DirectedFlowCutGap.AddressedCorridorDistanceFlags
