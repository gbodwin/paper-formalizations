import DirectedFlowCutGap.MeasuredClippedCoordinate
import DirectedFlowCutGap.CachedDistanceTable
import DirectedFlowCutGap.MeasuredPotentialPeriod
import DirectedFlowCutGap.StoredDistanceTable

/-! A retained table can provide both the reachable-threshold flags and the
clipped integer coordinates without normalizing any intermediate rational. -/
namespace DirectedFlowCutGap.MeasuredDistanceCoordinates

open scoped BigOperators NNRat ENNReal
open BinaryArithmetic (Bits value lessEqual lessEqual_spec)
open BinaryRational (Fraction StoredBounded)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalSparsestEdgeDistances (distance)
open MeasuredClippedCoordinate (clipped coordinate)

abbrev Entry := Bool × Nat

private def cell (period : Bits) (input : Option Fraction) : Entry × Nat :=
  let scaled := coordinate period input
  match input with
  | none => ((false,scaled.1),scaled.2+4)
  | some q =>
    let reached := lessEqual q.den q.num
    ((reached.1,scaled.1),scaled.2+reached.2+4)

private theorem cell_value (period : Bits) (input : Option Fraction) :
    let d := input.map (fun q => (BinaryRational.decode q).value)
    (cell period input).1 =
      (decide (∃ r ∈ d, 1 ≤ r), ⌊(value period : ℚ≥0)*clipped d⌋₊) := by
  intro d
  apply Prod.ext
  · cases input with
    | none => simp [cell,d]
    | some q =>
      apply Bool.eq_iff_iff.mpr
      have den : 0 < (value q.den : ℚ≥0) := by exact_mod_cast q.den_pos
      simp only [cell,d,Option.map_some,Option.mem_some_iff,decide_eq_true_eq,lessEqual_spec]
      have atLeast : (∃ r, (BinaryRational.decode q).value = r ∧ 1 ≤ r) ↔
          1 ≤ (BinaryRational.decode q).value := by
        constructor
        · rintro ⟨_,rfl,far⟩
          exact far
        · intro far
          exact ⟨_,rfl,far⟩
      rw [atLeast]
      change value q.den ≤ value q.num ↔ 1 ≤ (value q.num : ℚ≥0)/value q.den
      rw [le_div_iff₀ den,one_mul]
      exact_mod_cast (Iff.rfl : value q.den ≤ value q.num ↔ value q.den ≤ value q.num)
  · cases input with
    | none => exact MeasuredClippedCoordinate.coordinate_value period none
    | some q => exact MeasuredClippedCoordinate.coordinate_value period (some q)

private def cellWork (width : Nat) : Nat :=
  MeasuredClippedCoordinate.budget width+17*(width+1)+4

private theorem cell_paid {period : Bits} {input : Option Fraction} {width : Nat}
    (periodFit : period.length ≤ width)
    (fits : ∀ q, input = some q → period.length+max q.num.length q.den.length ≤ width) :
    (cell period input).2 ≤ cellWork width := by
  have scaled := MeasuredClippedCoordinate.coordinate_paid periodFit fits
  cases input with
  | none => simp only [cell,cellWork]; omega
  | some q =>
    have combined := fits q rfl
    have maxFit : max q.den.length q.num.length ≤ width := by
      rw [max_comm]
      omega
    have compare := (lessEqual_spec q.den q.num).2.trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right maxFit 1))
    simp only [cell,cellWork]
    omega

private def buildFromColumns {n : Nat} (cached : Vector (Vector (Option Fraction) n) n × Nat)
    (period : Bits) : Vector (Vector Entry n) n × Nat :=
  let rows := Vector.ofFn fun s : Fin n => Vector.ofFn fun t : Fin n =>
    cell period ((cached.1.get t).get s)
  (rows.map fun row => row.map Prod.fst, cached.2+(∑ s : Fin n, ∑ t : Fin n, ((rows.get s).get t).2)+n*n+n+1)

/-- Each output stores reachability at threshold one, together with the
coordinate obtained by scaling the clipped distance by the given period. -/
def build {n : Nat} (A : Adjacency n) (w : Weights n) (period : Bits) :
    Vector (Vector Entry n) n × Nat :=
  buildFromColumns (CachedDistanceTable.binaryTable A w) period

def buildWithStoredGraph {n : Nat} (A : Adjacency n) (w : Vector Fraction (n*n)) (period : Bits) :
    Vector (Vector Entry n) n × Nat :=
  buildFromColumns (StoredDistanceTable.binaryTableFlat A w) period

theorem buildWithStoredGraph_refines {n width : Nat} (A : Adjacency n) (w : Weights n) (period : Bits)
    (dimension : n.size ≤ width) (sizes : ∀ a b : Fin n, StoredBounded ((w.get a).get b) width) :
    (buildWithStoredGraph A w.flatten period).1 = (build A w period).1 ∧
      (buildWithStoredGraph A w.flatten period).2 ≤ PhysicalAllowanceFields.prepareBudget n width+
        (build A w period).2+n*StoredDistanceTable.columnReadBudget n width := by
  obtain ⟨same,paid⟩ := StoredDistanceTable.binaryTableFlat_refines A w dimension sizes
  simp only [buildWithStoredGraph,build,buildFromColumns,same,true_and]
  omega

theorem build_value {n : Nat} (A : Adjacency n) (w : Weights n) (period : Bits) (s t : Fin n) :
    ((build A w period).1.get s).get t =
      (decide (∃ r ∈ distance A w (s,t), 1 ≤ r),
        ⌊(value period : ℚ≥0)*clipped (distance A w (s,t))⌋₊) := by
  simp only [build,buildFromColumns,Vector.get_map,Vector.get_ofFn,cell_value,CachedDistanceTable.binaryTable_value]

theorem build_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (period : Bits)
    (bounded : ∀ a b : Fin n, StoredBounded ((w.get a).get b) width) :
    (build A w period).2 ≤ n*CachedDistanceTable.columnWork n width+n+1+
      n*n*cellWork (period.length+n*(width+2)+1)+n*n+n+1 := by
  let limit := n*(width+2)+1
  let cap := period.length+limit
  have each (s t : Fin n) :
      (cell period (((CachedDistanceTable.binaryTable A w).1.get t).get s)).2 ≤ cellWork cap := by
    apply cell_paid (Nat.le_add_right _ _)
    intro q h
    have fromColumn : (CachedDistanceTable.binaryColumn A w t).1.get s = some q := by
      simpa only [CachedDistanceTable.binaryTable,Vector.get_map,Vector.get_ofFn] using h
    obtain ⟨num,den⟩ := CachedDistanceTable.binaryColumn_stored A w s t bounded fromColumn
    exact Nat.add_le_add_left (max_le num den) _
  have rows : (∑ s : Fin n, ∑ t : Fin n, (cell period (((CachedDistanceTable.binaryTable A w).1.get t).get s)).2) ≤
      n*n*cellWork cap := by
    calc
      _ ≤ ∑ _s : Fin n, ∑ _t : Fin n, cellWork cap :=
        Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun t _ => each s t))
      _ = _ := by simp [Nat.mul_assoc]
  simp only [build,buildFromColumns,Vector.get_ofFn]
  simpa only [cap,limit,Nat.add_assoc] using Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add (CachedDistanceTable.binaryTable_paid A w bounded) rows) (n*n)) n) 1

theorem build_coordinate_le {n : Nat} (A : Adjacency n) (w : Weights n) (period : Bits) (s t : Fin n) :
    (((build A w period).1.get s).get t).2 ≤ value period := by
  rw [build_value]
  have atMost : clipped (distance A w (s,t)) ≤ 1 := min_le_left _ _
  have scaled : (value period : ℚ≥0)*clipped (distance A w (s,t)) ≤ (value period : ℚ≥0)*1 := by gcongr
  simpa only [mul_one,Nat.floor_natCast] using Nat.floor_le_floor scaled

abbrev Output (n : Nat) := Adjacency n × Nat × Vector (Vector Entry n) n

structure Retained (n : Nat) where
  adjacency : Adjacency n
  periodBits : Bits
  periodNat : Nat
  period_eq : periodNat = value periodBits
  period_positive : 0 < value periodBits
  entries : Vector (Vector Entry n) n

private def retain {n : Nat} (A : Adjacency n) (w : Weights n) : Retained n × Nat :=
  let binary := MeasuredPotentialPeriod.evaluate w
  let natural := BinaryNaturalView.decode binary.1
  let table := build A w binary.1
  let positive := (MeasuredPotentialPeriod.evaluate_value w).symm ▸ RationalComputedPotential.period_positive w
  (⟨A,binary.1,natural.1,BinaryNaturalView.decode_value binary.1,positive,table.1⟩,
    binary.2+natural.2+table.2)

private def retainWithStoredDistances {n : Nat} (graph : MeasuredRescaleWire.RetainedLengths n) : Retained n × Nat :=
  let binary := MeasuredPotentialPeriod.evaluate graph.matrix
  let natural := BinaryNaturalView.decode binary.1
  let table := buildWithStoredGraph graph.adjacency graph.flat binary.1
  let positive := (MeasuredPotentialPeriod.evaluate_value graph.matrix).symm ▸
    RationalComputedPotential.period_positive graph.matrix
  (⟨graph.adjacency,binary.1,natural.1,BinaryNaturalView.decode_value binary.1,positive,table.1⟩,
    binary.2+natural.2+table.2)

private theorem retainWithStoredDistances_refines {n width : Nat} (graph : MeasuredRescaleWire.RetainedLengths n)
    (dimension : n.size ≤ width) (sizes : ∀ a b : Fin n, StoredBounded ((graph.matrix.get a).get b) width) :
    (retainWithStoredDistances graph).1 = (retain graph.adjacency graph.matrix).1 ∧
      (retainWithStoredDistances graph).2 ≤ PhysicalAllowanceFields.prepareBudget n width+
        (retain graph.adjacency graph.matrix).2+n*StoredDistanceTable.columnReadBudget n width := by
  obtain ⟨same,paid⟩ := buildWithStoredGraph_refines graph.adjacency graph.matrix
    (MeasuredPotentialPeriod.evaluate graph.matrix).1 dimension sizes
  rw [graph.flat_eq] at same paid
  simp only [retainWithStoredDistances,retain,same,true_and]
  omega

@[inline] private def prepareWith {OutputType : Nat → Type} (source : Bits)
    (project : (n : Nat) → Weights n → Retained n → OutputType n) : Option (Σ n, OutputType n) × Nat :=
  let parsed := MeasuredRescaleWire.unpackPaid source
  match parsed.1 with
  | none => (none,parsed.2+4)
  | some ⟨n,A,w⟩ =>
    let prepared := retain A w
    (some ⟨n,project n w prepared.1⟩,parsed.2+prepared.2+12)

/-- Preserve both views of the period from the checked graph-only wire. -/
def prepareRetained (source : Bits) : Option (Σ n, Retained n) × Nat :=
  prepareWith source fun _ _ data => data

/-- Keep the original rational fields with the retained distance table. -/
def prepareRetainedWithWeights (source : Bits) : Option (Σ n, Weights n × Retained n) × Nat :=
  prepareWith source fun _ w data => (w,data)

/-- Retain the parsed row-major graph lengths while preparing the same distance table. -/
def prepareRetainedWithFlat (source : Bits) :
    Option (Σ n, MeasuredRescaleWire.RetainedLengths n × Retained n) × Nat :=
  let parsed := MeasuredRescaleWire.unpackRetainedLengthsPaid source
  match parsed.1 with
  | none => (none,parsed.2+4)
  | some ⟨n,data⟩ =>
    let prepared := retain data.adjacency data.matrix
    (some ⟨n,data,prepared.1⟩,parsed.2+prepared.2+12)

theorem prepareRetainedWithFlat_refines (source : Bits) :
    ((prepareRetainedWithFlat source).1.map (fun ⟨n,graph,data⟩ => ⟨n,graph.matrix,data⟩),
      (prepareRetainedWithFlat source).2) = prepareRetainedWithWeights source := by
  unfold prepareRetainedWithFlat prepareRetainedWithWeights prepareWith
  rw [← MeasuredRescaleWire.unpackRetainedLengthsPaid_refines source]
  dsimp only
  cases (MeasuredRescaleWire.unpackRetainedLengthsPaid source).1 with
  | none => rfl
  | some item => obtain ⟨n,graph⟩ := item; rfl

theorem prepareRetainedWithFlat_adjacency {source : Bits} {n : Nat}
    {graph : MeasuredRescaleWire.RetainedLengths n} {data : Retained n}
    (reached : (prepareRetainedWithFlat source).1 = some ⟨n,graph,data⟩) : data.adjacency = graph.adjacency := by
  unfold prepareRetainedWithFlat at reached
  dsimp only at reached
  cases seen : (MeasuredRescaleWire.unpackRetainedLengthsPaid source).1 with
  | none => simp [seen] at reached
  | some item =>
    obtain ⟨m,parsed⟩ := item
    simp only [seen] at reached
    cases reached
    rfl

def storedDistanceOverhead (width : Nat) : Nat :=
  PhysicalAllowanceFields.prepareBudget width width+width*StoredDistanceTable.columnReadBudget width width

/-- Use physical addressed arc reads in every reached shortest-walk round,
keeping the exact graph layout, periods, and threshold coordinates. -/
def prepareRetainedWithStoredDistances (source : Bits) :
    Option (Σ n, MeasuredRescaleWire.RetainedLengths n × Retained n) × Nat :=
  let parsed := MeasuredRescaleWire.unpackRetainedLengthsPaid source
  match parsed.1 with
  | none => (none,parsed.2+4)
  | some ⟨n,data⟩ =>
    let prepared := retainWithStoredDistances data
    (some ⟨n,data,prepared.1⟩,parsed.2+prepared.2+12)

structure SharedGraph (n : Nat) where
  graph : MeasuredRescaleWire.RetainedLengths n
  distances : Retained n
  fields : PhysicalAllowanceFields.Store
  fields_eq : fields = (PhysicalAllowanceFields.prepareFlat graph.adjacency graph.flat).1

private def retainWithSharedFields {n : Nat} (graph : MeasuredRescaleWire.RetainedLengths n) : SharedGraph n × Nat :=
  let binary := MeasuredPotentialPeriod.evaluateFlat graph.flat
  let natural := BinaryNaturalView.decode binary.1
  let cached := StoredDistanceTable.binaryTableFlatWithStore graph.adjacency graph.flat
  let table := buildFromColumns (cached.1.1,cached.2) binary.1
  have periodValue : value binary.1 = RationalComputedPotential.period graph.matrix := by
    dsimp only [binary]
    rw [← graph.flat_eq,MeasuredPotentialPeriod.evaluateFlat_eq,MeasuredPotentialPeriod.evaluate_value]
  let positive := periodValue.symm ▸ RationalComputedPotential.period_positive graph.matrix
  let data : Retained n := ⟨graph.adjacency,binary.1,natural.1,BinaryNaturalView.decode_value binary.1,positive,table.1⟩
  (⟨graph,data,cached.1.2,(StoredDistanceTable.binaryTableFlatWithStore_refines graph.adjacency graph.flat).2⟩,
    binary.2+natural.2+table.2)

/-- Keep the graph store already installed for all shortest-walk targets. -/
def prepareRetainedWithSharedFields (source : Bits) : Option (Σ n, SharedGraph n) × Nat :=
  let parsed := MeasuredRescaleWire.unpackRetainedLengthsPaid source
  match parsed.1 with
  | none => (none,parsed.2+4)
  | some ⟨n,graph⟩ =>
    let prepared := retainWithSharedFields graph
    (some ⟨n,prepared.1⟩,parsed.2+prepared.2+12)

theorem prepareRetainedWithSharedFields_refines (source : Bits) :
    ((prepareRetainedWithSharedFields source).1.map (fun ⟨n,ready⟩ => ⟨n,ready.graph,ready.distances⟩),
      (prepareRetainedWithSharedFields source).2) = prepareRetainedWithStoredDistances source := by
  unfold prepareRetainedWithSharedFields prepareRetainedWithStoredDistances
  dsimp only
  cases (MeasuredRescaleWire.unpackRetainedLengthsPaid source).1 with
  | none => rfl
  | some item =>
    obtain ⟨n,graph⟩ := item
    have period : MeasuredPotentialPeriod.evaluateFlat graph.flat = MeasuredPotentialPeriod.evaluate graph.matrix := by
      rw [← graph.flat_eq,MeasuredPotentialPeriod.evaluateFlat_eq]
    simp only [retainWithSharedFields,retainWithStoredDistances,period,Option.map_some]
    rfl

theorem prepareRetainedWithStoredDistances_refines (source : Bits) :
    (prepareRetainedWithStoredDistances source).1 = (prepareRetainedWithFlat source).1 ∧
      (prepareRetainedWithStoredDistances source).2 ≤ (prepareRetainedWithFlat source).2+storedDistanceOverhead source.length := by
  have parser := congrArg Prod.fst (MeasuredRescaleWire.unpackRetainedLengthsPaid_refines source)
  unfold prepareRetainedWithStoredDistances prepareRetainedWithFlat
  dsimp only
  cases seen : (MeasuredRescaleWire.unpackRetainedLengthsPaid source).1 with
  | none => exact ⟨rfl,Nat.le_add_right _ _⟩
  | some item =>
    obtain ⟨n,graph⟩ := item
    have parsed : MeasuredRescaleWire.unpack source = some ⟨n,graph.adjacency,graph.matrix⟩ := by
      rw [← MeasuredRescaleWire.unpackPaid_value]
      simpa only [seen,Option.map_some] using parser.symm
    obtain ⟨dim,stored⟩ := MeasuredRescaleWire.unpack_fields parsed
    have dimension : n.size ≤ source.length := (BinaryNaturalOperations.size_le_self n).trans dim
    obtain ⟨same,paid⟩ := retainWithStoredDistances_refines graph dimension stored
    have setup := PhysicalAllowanceFields.prepareBudget_mono dim (le_refl source.length)
    have reads := Nat.mul_le_mul dim (StoredDistanceTable.columnReadBudget_mono dim (le_refl source.length))
    simp only [same,true_and,storedDistanceOverhead]
    omega

theorem prepareRetainedWithWeights_refines (source : Bits) :
    ((prepareRetainedWithWeights source).1.map (fun ⟨n,_,data⟩ => ⟨n,data⟩),
      (prepareRetainedWithWeights source).2) = prepareRetained source := by
  simp only [prepareRetainedWithWeights,prepareRetained,prepareWith]
  split <;> rfl

theorem prepareRetainedWithWeights_value (source : Bits) :
    (prepareRetainedWithWeights source).1 = (MeasuredRescaleWire.unpack source).map
      fun ⟨n,A,w⟩ => ⟨n,(w,(retain A w).1)⟩ := by
  simp only [prepareRetainedWithWeights,prepareWith,MeasuredRescaleWire.unpackPaid_value]
  cases MeasuredRescaleWire.unpack source with
  | none => rfl
  | some graph => obtain ⟨n,A,w⟩ := graph; rfl

/-- The original natural-period view of the checked graph-only wire. -/
def prepare (source : Bits) : Option (Σ n, Output n) × Nat :=
  prepareWith source fun _ _ data => (data.adjacency,data.periodNat,data.entries)

theorem prepareRetained_value (source : Bits) :
    (prepareRetained source).1 = (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ => ⟨n,(retain A w).1⟩ := by
  unfold prepareRetained prepareWith
  dsimp only
  rw [MeasuredRescaleWire.unpackPaid_value]
  cases MeasuredRescaleWire.unpack source with
  | none => rfl
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    rfl

theorem prepareRetained_cells {source : Bits} {n : Nat} {data : Retained n} {A : Adjacency n} {w : Weights n}
    (found : (prepareRetained source).1 = some ⟨n,data⟩)
    (decoded : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    data.adjacency = A ∧ value data.periodBits = RationalComputedPotential.period w ∧
      data.entries = (build A w data.periodBits).1 := by
  rw [prepareRetained_value, decoded, Option.map_some] at found
  have same : (retain A w).1 = data := eq_of_heq (Sigma.mk.inj (Option.some.inj found)).2
  obtain rfl := same.symm
  exact ⟨rfl,MeasuredPotentialPeriod.evaluate_value w,rfl⟩

theorem prepareRetained_bounds {source : Bits} {n : Nat} {data : Retained n}
    (found : (prepareRetained source).1 = some ⟨n,data⟩) :
    n ≤ source.length ∧ data.periodBits.length ≤ source.length^3+1 ∧
      ∀ s t, (((data.entries.get s).get t).2).size ≤ source.length^3+1 := by
  rw [prepareRetained_value] at found
  obtain ⟨⟨m,A,w⟩,parsed,matched⟩ := Option.map_eq_some_iff.mp found
  cases matched
  let binary := (MeasuredPotentialPeriod.evaluate w).1
  have width := MeasuredPotentialPeriod.evaluate_width parsed
  have naturalWidth := (Nat.size_le.mpr (BinaryArithmetic.value_lt binary)).trans width
  refine ⟨(MeasuredRescaleWire.unpack_fields parsed).1,width,?_⟩
  intro s t
  exact (Nat.size_le_size (build_coordinate_le A w binary s t)).trans naturalWidth

theorem prepareRetainedWithSharedFields_bounds {source : Bits} {n : Nat} {ready : SharedGraph n}
    (found : (prepareRetainedWithSharedFields source).1 = some ⟨n,ready⟩) :
    n ≤ source.length ∧ ∀ u v : Fin n, ((ready.distances.entries.get u).get v).2.size ≤ source.length^3+1 := by
  have seen : (prepareRetained source).1 = some ⟨n,ready.distances⟩ := by
    rw [← congrArg Prod.fst (prepareRetainedWithWeights_refines source),
      ← congrArg Prod.fst (prepareRetainedWithFlat_refines source),
      ← (prepareRetainedWithStoredDistances_refines source).1,
      ← congrArg Prod.fst (prepareRetainedWithSharedFields_refines source)]
    simp only [found,Option.map_some]
  obtain ⟨vertices,_,coordinates⟩ := prepareRetained_bounds seen
  exact ⟨vertices,coordinates⟩

theorem prepare_reached (source : Bits) :
    (prepare source).1 = (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
      let period := MeasuredPotentialPeriod.evaluate w
      ⟨n,(A,(BinaryNaturalView.decode period.1).1,(build A w period.1).1)⟩ := by
  unfold prepare prepareWith
  dsimp only
  rw [MeasuredRescaleWire.unpackPaid_value]
  cases MeasuredRescaleWire.unpack source with
  | none => rfl
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    rfl

theorem prepare_value (source : Bits) :
    (prepare source).1 = (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
      let H := RationalComputedPotential.period w
      ⟨n,(A,H, Vector.ofFn fun s : Fin n => Vector.ofFn fun t : Fin n =>
        (decide (∃ r ∈ distance A w (s,t), 1 ≤ r), ⌊(H : ℚ≥0)*clipped (distance A w (s,t))⌋₊))⟩ := by
  unfold prepare prepareWith
  dsimp only
  rw [MeasuredRescaleWire.unpackPaid_value]
  cases MeasuredRescaleWire.unpack source with
  | none => rfl
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    change some (⟨n,(A,(BinaryNaturalView.decode (MeasuredPotentialPeriod.evaluate w).1).1,
      (build A w (MeasuredPotentialPeriod.evaluate w).1).1)⟩ : Σ k, Output k) =
      some ⟨n,(A,RationalComputedPotential.period w,
        Vector.ofFn fun s : Fin n => Vector.ofFn fun t : Fin n =>
          (decide (∃ r ∈ distance A w (s,t), 1 ≤ r),
            ⌊(RationalComputedPotential.period w : ℚ≥0)*clipped (distance A w (s,t))⌋₊))⟩
    apply congrArg some
    apply congrArg (Sigma.mk n)
    apply congrArg (Prod.mk A)
    apply Prod.ext
    · rw [BinaryNaturalView.decode_value,MeasuredPotentialPeriod.evaluate_value]
    · apply Vector.ext
      intro s hs
      apply Vector.ext
      intro t ht
      simpa only [Vector.getElem_ofFn,Vector.get_eq_getElem,MeasuredPotentialPeriod.evaluate_value] using
        build_value A w (MeasuredPotentialPeriod.evaluate w).1 ⟨s,hs⟩ ⟨t,ht⟩

def buildBudget (n width periodWidth : Nat) : Nat :=
  n*CachedDistanceTable.columnWork n width+n+1+
    n*n*cellWork (periodWidth+n*(width+2)+1)+n*n+n+1

theorem buildBudget_mono {n limit width largeWidth period largePeriod : Nat}
    (vertices : n ≤ limit) (weightFit : width ≤ largeWidth) (periodFit : period ≤ largePeriod) :
    buildBudget n width period ≤ buildBudget limit largeWidth largePeriod := by
  unfold buildBudget CachedDistanceTable.columnWork BinaryFractionalWalkBounds.roundsBound
    BinaryFractionalWalkBounds.passBound BinaryFractionalWalkBounds.relaxBound
    cellWork MeasuredClippedCoordinate.budget
  gcongr

theorem build_paid_width {n width periodWidth : Nat} (A : Adjacency n) (w : Weights n) (period : Bits)
    (bounded : ∀ a b : Fin n, StoredBounded ((w.get a).get b) width) (periodFit : period.length ≤ periodWidth) :
    (build A w period).2 ≤ buildBudget n width periodWidth :=
  (build_paid A w period bounded).trans (buildBudget_mono le_rfl le_rfl periodFit)

theorem unpackBudget_mono {n m width : Nat} (fits : n ≤ m) :
    MeasuredRescaleWire.unpackBudget n width ≤ MeasuredRescaleWire.unpackBudget m width := by
  change ChargedSourceAssembly.parseBudget width+(20*n*n+12*n+8)+5 ≤
    ChargedSourceAssembly.parseBudget width+(20*m*m+12*m+8)+5
  gcongr

def prepareBudget (bits : Nat) : Nat :=
  MeasuredRescaleWire.unpackBudget bits bits+(bits^2+1)*(512*(bits^3+2)^2+4)+
    16*(bits^3+2)^2+buildBudget bits bits (bits^3+1)+12

theorem prepare_paid (source : Bits) : (prepare source).2 ≤ prepareBudget source.length := by
  have parser := MeasuredRescaleWire.unpackPaid_paid source
  unfold prepare prepareWith
  dsimp only
  cases scanned : (MeasuredRescaleWire.unpackPaid source).1 with
  | none =>
    simp only [scanned,Option.map_none,Option.getD_none] at parser
    have cost := parser.trans (unpackBudget_mono (n:=0) (m:=source.length) (Nat.zero_le _))
    change (MeasuredRescaleWire.unpackPaid source).2+4 ≤ _
    unfold prepareBudget
    omega
  | some found =>
    obtain ⟨n,A,w⟩ := found
    have parsed := (MeasuredRescaleWire.unpackPaid_value source).symm.trans scanned
    obtain ⟨vertices,width⟩ := MeasuredRescaleWire.unpack_fields parsed
    have cost : (MeasuredRescaleWire.unpackPaid source).2 ≤ MeasuredRescaleWire.unpackBudget source.length source.length := by
      simpa only [scanned,Option.map_some,Option.getD_some] using
        parser.trans (by rw [scanned,Option.map_some,Option.getD_some]; exact unpackBudget_mono vertices)
    have period := MeasuredPotentialPeriod.evaluate_paid parsed
    have periodFit := MeasuredPotentialPeriod.evaluate_width parsed
    have decode : (BinaryNaturalView.decode (MeasuredPotentialPeriod.evaluate w).1).2 ≤
        16*(source.length^3+2)^2 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        (BinaryNaturalView.decode_paid (MeasuredPotentialPeriod.evaluate w).1).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right periodFit 1) 2))
    have cells : (build A w (MeasuredPotentialPeriod.evaluate w).1).2 ≤
        buildBudget source.length source.length (source.length^3+1) := by
      exact (build_paid A w _ width).trans (buildBudget_mono vertices le_rfl periodFit)
    change (MeasuredRescaleWire.unpackPaid source).2+((MeasuredPotentialPeriod.evaluate w).2+
      (BinaryNaturalView.decode (MeasuredPotentialPeriod.evaluate w).1).2+
      (build A w (MeasuredPotentialPeriod.evaluate w).1).2)+12 ≤ _
    unfold prepareBudget
    omega

theorem prepareRetained_paid (source : Bits) :
    (prepareRetained source).2 ≤ prepareBudget source.length := by
  have same : (prepareRetained source).2 = (prepare source).2 := by
    unfold prepareRetained prepare prepareWith
    dsimp only
    cases (MeasuredRescaleWire.unpackPaid source).1 <;> rfl
  rw [same]
  exact prepare_paid source

end DirectedFlowCutGap.MeasuredDistanceCoordinates
