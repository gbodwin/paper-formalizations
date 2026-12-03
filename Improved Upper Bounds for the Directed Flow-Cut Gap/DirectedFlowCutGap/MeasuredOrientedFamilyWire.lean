import DirectedFlowCutGap.SharedMeasuredOrientation
import DirectedFlowCutGap.GroupedEdgeFairTape
import DirectedFlowCutGap.GroupedDrawTransfer

/-! Prepare the original graph once, select an orientation from the retained
threshold table, and draw from its exact ordered family on the literal tape. -/
namespace DirectedFlowCutGap.MeasuredOrientedFamilyWire

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredDistanceCoordinates (prepareRetained prepareRetained_value prepareRetained_bounds)
open DistancePotentialCover.Grouped (FamilyOutput)
open GroupedEdgeFairTape (Draw)

private def rowsFrom {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) :
    List (GroupedCutRows n) × Nat :=
  SharedMeasuredOrientation.familyRows data.adjacency data.periodBits data.periodNat
    data.period_eq data.period_positive data.entries

def familyRowsOnSource (source : Bits) : Option (Σ n, List (GroupedCutRows n)) × Nat :=
  let ready := prepareRetained source
  match ready.1 with
  | none => (none,ready.2+4)
  | some ⟨n,data⟩ =>
    let cuts := rowsFrom data
    (some ⟨n,cuts.1⟩,ready.2+cuts.2+4)

private def rowsWithGraph (source : Bits) :
    Option (Σ n, Adjacency n × Weights n × List (GroupedCutRows n)) × Nat :=
  let ready := MeasuredDistanceCoordinates.prepareRetainedWithWeights source
  match ready.1 with
  | none => (none,ready.2+4)
  | some ⟨n,w,data⟩ =>
    let cuts := rowsFrom data
    (some ⟨n,data.adjacency,w,cuts.1⟩,ready.2+cuts.2+4)

private theorem rowsWithGraph_refines (source : Bits) :
    ((rowsWithGraph source).1.map (fun ⟨n,_,_,rows⟩ => ⟨n,rows⟩),
      (rowsWithGraph source).2) = familyRowsOnSource source := by
  unfold rowsWithGraph familyRowsOnSource
  rw [← MeasuredDistanceCoordinates.prepareRetainedWithWeights_refines source]
  cases seen : (MeasuredDistanceCoordinates.prepareRetainedWithWeights source).1 with
  | none => simp [seen]
  | some graph => obtain ⟨n,w,data⟩ := graph; simp [seen]

/-- Keep the parsed graph and lengths, paying for the additional record fields. -/
def familyWithGraphOnSource (source : Bits) :
    Option (Σ n, Adjacency n × Weights n × List (GroupedCutRows n)) × Nat :=
  let result := rowsWithGraph source
  (result.1,result.2+8)

abbrev FlatFamily := Σ n, MeasuredRescaleWire.RetainedLengths n × List (GroupedCutRows n)

private def flatFamilyFrom
    (ready : Option (Σ n, MeasuredRescaleWire.RetainedLengths n × MeasuredDistanceCoordinates.Retained n) × Nat) :
    Option FlatFamily × Nat :=
  match ready.1 with
  | none => (none,ready.2+4+8)
  | some ⟨n,graph,data⟩ =>
    let cuts := rowsFrom data
    (some ⟨n,graph,cuts.1⟩,ready.2+cuts.2+4+8)

/-- Prepare the same ordered family while keeping the original row-major
weights available to the physical marginal check. -/
def familyWithFlatOnSource (source : Bits) : Option FlatFamily × Nat :=
  flatFamilyFrom (MeasuredDistanceCoordinates.prepareRetainedWithFlat source)

def familyWithStoredDistancesOnSource (source : Bits) : Option FlatFamily × Nat :=
  flatFamilyFrom (MeasuredDistanceCoordinates.prepareRetainedWithStoredDistances source)

theorem familyWithStoredDistancesOnSource_refines (source : Bits) :
    (familyWithStoredDistancesOnSource source).1 = (familyWithFlatOnSource source).1 ∧
      (familyWithStoredDistancesOnSource source).2 ≤ (familyWithFlatOnSource source).2+
        MeasuredDistanceCoordinates.storedDistanceOverhead source.length := by
  obtain ⟨same,paid⟩ := MeasuredDistanceCoordinates.prepareRetainedWithStoredDistances_refines source
  unfold familyWithStoredDistancesOnSource familyWithFlatOnSource flatFamilyFrom
  rw [same]
  cases (MeasuredDistanceCoordinates.prepareRetainedWithFlat source).1 with
  | none => exact ⟨rfl,by dsimp only; omega⟩
  | some item => obtain ⟨n,graph,data⟩ := item; exact ⟨rfl,by dsimp only; omega⟩

structure SharedFamily (n : Nat) where
  graph : MeasuredRescaleWire.RetainedLengths n
  fields : PhysicalAllowanceFields.Store
  fields_eq : fields = (PhysicalAllowanceFields.prepareFlat graph.adjacency graph.flat).1
  rows : List (GroupedCutRows n)

def familyWithSharedFieldsOnSource (source : Bits) : Option (Σ n, SharedFamily n) × Nat :=
  let ready := MeasuredDistanceCoordinates.prepareRetainedWithSharedFields source
  match ready.1 with
  | none => (none,ready.2+4+8)
  | some ⟨n,data⟩ =>
    let cuts := rowsFrom data.distances
    (some ⟨n,⟨data.graph,data.fields,data.fields_eq,cuts.1⟩⟩,ready.2+cuts.2+4+8)

theorem familyWithSharedFieldsOnSource_refines (source : Bits) :
    ((familyWithSharedFieldsOnSource source).1.map (fun ⟨n,ready⟩ => ⟨n,ready.graph,ready.rows⟩),
      (familyWithSharedFieldsOnSource source).2) = familyWithStoredDistancesOnSource source := by
  unfold familyWithSharedFieldsOnSource familyWithStoredDistancesOnSource flatFamilyFrom
  rw [← MeasuredDistanceCoordinates.prepareRetainedWithSharedFields_refines source]
  dsimp only
  cases (MeasuredDistanceCoordinates.prepareRetainedWithSharedFields source).1 with
  | none => rfl
  | some item => obtain ⟨n,data⟩ := item; rfl

/-- Keep the shared graph store and retain the groups selected during the
orientation comparison for subsequent cut construction. -/
def familyWithRetainedGroupsOnSource (source : Bits) : Option (Σ n, SharedFamily n) × Nat :=
  let ready := MeasuredDistanceCoordinates.prepareRetainedWithSharedFields source
  match ready.1 with
  | none => (none,ready.2+4+8)
  | some ⟨n,data⟩ =>
    let distances := data.distances
    let cuts := SharedMeasuredOrientation.familyRowsWithRetainedGroups distances.adjacency distances.periodBits
      distances.periodNat distances.period_eq distances.period_positive distances.entries
    (some ⟨n,⟨data.graph,data.fields,data.fields_eq,cuts.1⟩⟩,ready.2+cuts.2+4+8)

theorem familyWithRetainedGroupsOnSource_refines (source : Bits) :
    (familyWithRetainedGroupsOnSource source).1 = (familyWithSharedFieldsOnSource source).1 ∧
      (familyWithRetainedGroupsOnSource source).2 ≤ (familyWithSharedFieldsOnSource source).2 := by
  unfold familyWithRetainedGroupsOnSource familyWithSharedFieldsOnSource
  dsimp only
  cases (MeasuredDistanceCoordinates.prepareRetainedWithSharedFields source).1 with
  | none => exact ⟨rfl,le_rfl⟩
  | some item =>
    obtain ⟨n,data⟩ := item
    let distances := data.distances
    obtain ⟨same,paid⟩ := SharedMeasuredOrientation.familyRowsWithRetainedGroups_refines distances.adjacency
      distances.periodBits distances.periodNat distances.period_eq distances.period_positive distances.entries
    dsimp only [distances,rowsFrom] at same paid ⊢
    rw [same]
    exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left paid _) _) _⟩

private def entryWidth (bits : Nat) : Nat := bits+bits^3+1

def storedEntrySourceOverhead (bits : Nat) : Nat := SharedMeasuredOrientation.storedEntryOverhead bits (entryWidth bits)

/-- Use addressed threshold and coordinate reads during both retained
orientations, while keeping the previously shared original graph bank. -/
def familyWithStoredEntriesOnSource (source : Bits) : Option (Σ n, SharedFamily n) × Nat :=
  let ready := MeasuredDistanceCoordinates.prepareRetainedWithSharedFields source
  match ready.1 with
  | none => (none,ready.2+4+8)
  | some ⟨n,data⟩ =>
    let distances := data.distances
    let cuts := SharedMeasuredOrientation.familyRowsWithStoredEntries distances.adjacency distances.periodBits
      distances.periodNat distances.period_eq distances.period_positive distances.entries
    (some ⟨n,⟨data.graph,data.fields,data.fields_eq,cuts.1⟩⟩,ready.2+cuts.2+4+8)

theorem familyWithStoredEntriesOnSource_refines (source : Bits) :
    (familyWithStoredEntriesOnSource source).1 = (familyWithRetainedGroupsOnSource source).1 ∧
      (familyWithStoredEntriesOnSource source).2 ≤ (familyWithRetainedGroupsOnSource source).2+
        storedEntrySourceOverhead source.length := by
  unfold familyWithStoredEntriesOnSource familyWithRetainedGroupsOnSource
  dsimp only
  cases found : (MeasuredDistanceCoordinates.prepareRetainedWithSharedFields source).1 with
  | none => exact ⟨rfl,Nat.le_add_right _ _⟩
  | some item =>
    obtain ⟨n,data⟩ := item
    obtain ⟨vertices,coordinates⟩ := MeasuredDistanceCoordinates.prepareRetainedWithSharedFields_bounds found
    let width := entryWidth source.length
    have dimension : n.size ≤ width := (BinaryNaturalOperations.size_le_self n).trans
      (vertices.trans (by unfold width entryWidth; omega))
    have fits (u v : Fin n) : ((data.distances.entries.get u).get v).2.size ≤ width :=
      (coordinates u v).trans (by unfold width entryWidth; omega)
    let distances := data.distances
    obtain ⟨same,paid⟩ := SharedMeasuredOrientation.familyRowsWithStoredEntries_refines distances.adjacency distances.periodBits
      distances.periodNat distances.period_eq distances.period_positive distances.entries dimension fits
    have total := paid.trans (Nat.add_le_add_left (SharedMeasuredOrientation.storedEntryOverhead_mono vertices (le_refl width)) _)
    dsimp only [distances,width] at same total ⊢
    rw [same]
    exact ⟨rfl,by unfold storedEntrySourceOverhead; omega⟩

theorem familyWithFlatOnSource_refines (source : Bits) :
    ((familyWithFlatOnSource source).1.map (fun ⟨n,graph,rows⟩ => ⟨n,graph.adjacency,graph.matrix,rows⟩),
      (familyWithFlatOnSource source).2) = familyWithGraphOnSource source := by
  unfold familyWithFlatOnSource flatFamilyFrom familyWithGraphOnSource rowsWithGraph
  rw [← MeasuredDistanceCoordinates.prepareRetainedWithFlat_refines source]
  dsimp only
  cases seen : (MeasuredDistanceCoordinates.prepareRetainedWithFlat source).1 with
  | none => simp only [Option.map_none]
  | some item =>
    obtain ⟨n,graph,data⟩ := item
    have adjacency := MeasuredDistanceCoordinates.prepareRetainedWithFlat_adjacency seen
    simp only [Option.map_some,adjacency]

theorem familyWithGraphOnSource_refines (source : Bits) :
    ((familyWithGraphOnSource source).1.map (fun ⟨n,_,_,rows⟩ => ⟨n,rows⟩),
      (familyWithGraphOnSource source).2) =
      ((familyRowsOnSource source).1,(familyRowsOnSource source).2+8) := by
  have fields := congrArg Prod.fst (rowsWithGraph_refines source)
  have fee := congrArg Prod.snd (rowsWithGraph_refines source)
  exact Prod.ext fields (congrArg (fun spent => spent+8) fee)

theorem familyWithGraphOnSource_some {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    ∃ rows : List (GroupedCutRows n),
      (familyWithGraphOnSource source).1 = some ⟨n,A,w,rows⟩ ∧
      rows.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w := by
  simp only [familyWithGraphOnSource,rowsWithGraph,MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,parsed,Option.map_some]
  refine ⟨_,rfl,?_⟩
  exact SharedMeasuredOrientation.family_value A w _ _ _ _ (MeasuredPotentialPeriod.evaluate_value w)

theorem familyWithGraphOnSource_none {source : Bits} (parsed : MeasuredRescaleWire.unpack source = none) :
    (familyWithGraphOnSource source).1 = none := by
  simp [familyWithGraphOnSource,rowsWithGraph,MeasuredDistanceCoordinates.prepareRetainedWithWeights_value,parsed]

def familyOnSource (source : Bits) : Option (Σ n, FamilyOutput n) × Nat :=
  let result := familyRowsOnSource source
  (result.1.map (fun ⟨n,rows⟩ => ⟨n,rows.map GroupedCutRows.edges⟩),result.2)

theorem familyOnSource_value (source : Bits) :
    (familyOnSource source).1 = (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
      ⟨n,TwoSidedGroupedDistanceCover.family A w⟩ := by
  unfold familyOnSource familyRowsOnSource
  dsimp only
  rw [prepareRetained_value]
  cases MeasuredRescaleWire.unpack source with
  | none => rfl
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    dsimp only [Option.map_some]
    apply congrArg (fun cuts : FamilyOutput n => some (⟨n,cuts⟩ : Σ k, FamilyOutput k))
    exact SharedMeasuredOrientation.family_value A w _ _ _ _ (MeasuredPotentialPeriod.evaluate_value w)

def familyBudget (bits : Nat) : Nat :=
  MeasuredDistanceCoordinates.prepareBudget bits+SharedMeasuredOrientation.budget bits (bits^3+1)+4

theorem familyOnSource_paid (source : Bits) : (familyOnSource source).2 ≤ familyBudget source.length := by
  have prep : (prepareRetained source).2 ≤ MeasuredDistanceCoordinates.prepareBudget source.length :=
    MeasuredDistanceCoordinates.prepareRetained_paid source
  unfold familyOnSource familyRowsOnSource
  dsimp only
  split
  · unfold familyBudget
    omega
  · rename_i n data ready
    obtain ⟨vertices,period,coordinates⟩ := prepareRetained_bounds ready
    have work : (rowsFrom data).2 ≤ SharedMeasuredOrientation.budget source.length (source.length^3+1) :=
      (SharedMeasuredOrientation.family_paid _ _ _ _ _ _ period coordinates).trans
        (SharedMeasuredOrientation.budget_mono vertices le_rfl)
    exact Nat.add_le_add_right (Nat.add_le_add prep work) 4

theorem familyWithGraphOnSource_paid (source : Bits) :
    (familyWithGraphOnSource source).2 ≤ familyBudget source.length+8 := by
  have equal : (familyWithGraphOnSource source).2 = (familyRowsOnSource source).2+8 :=
    congrArg Prod.snd (familyWithGraphOnSource_refines source)
  rw [equal]
  exact Nat.add_le_add_right (familyOnSource_paid source) 8

def drawOnSource (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, Draw n) × Nat :=
  let cuts := familyOnSource source
  match cuts.1 with
  | none => (none,cuts.2+4)
  | some ⟨n,family⟩ =>
    let picked := MeasuredFamilySampler.draw family trials tape
    (some ⟨n,picked.1⟩,cuts.2+picked.2+4)

theorem drawOnSource_value (source : Bits) (trials : Nat) (tape : Bits) :
    (drawOnSource source trials tape).1 = (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
      ⟨n,(GroupedEdgeFairTape.draw A w trials tape).1⟩ := by
  unfold drawOnSource
  dsimp only
  rw [familyOnSource_value]
  cases MeasuredRescaleWire.unpack source with
  | none => rfl
  | some parsed =>
    obtain ⟨n,A,w⟩ := parsed
    rfl

private theorem family_dimension {source : Bits} {n : Nat} {cuts : FamilyOutput n}
    (result : (familyOnSource source).1 = some ⟨n,cuts⟩) :
    n ≤ source.length ∧ cuts.length ≤ 2*(n*n+1) := by
  rw [familyOnSource_value] at result
  obtain ⟨⟨m,A,w⟩,parsed,matched⟩ := Option.map_eq_some_iff.mp result
  cases matched
  have count := (TwoSidedGroupedDistanceCover.orientationCount_le_endpoints A w).trans (min_le_left _ _)
  have sources : DistancePotentialCover.sourceCount A w ≤ n := by
    unfold DistancePotentialCover.sourceCount
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  exact ⟨(MeasuredRescaleWire.unpack_fields parsed).1,
    (TwoSidedGroupedDistanceCover.family_spec A w).2.1.trans
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (count.trans sources)) 1))⟩

def drawBudget (bits trials : Nat) : Nat :=
  let horizon := 2*(bits*bits+1)
  familyBudget bits+BinaryFamilySampler.budget horizon trials+BinaryFamilySampler.listCharge horizon+4

theorem drawOnSource_paid (source : Bits) (trials : Nat) (tape : Bits) :
    (drawOnSource source trials tape).2 ≤ drawBudget source.length trials := by
  have prep := familyOnSource_paid source
  unfold drawOnSource
  dsimp only
  split
  · unfold drawBudget
    dsimp only
    omega
  · rename_i n cuts found
    obtain ⟨vertices,short⟩ := family_dimension found
    let horizon := 2*(source.length*source.length+1)
    have count : cuts.length ≤ horizon := short.trans
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul vertices vertices) 1))
    have sampler : (MeasuredFamilySampler.draw cuts trials tape).2 ≤
        BinaryFamilySampler.budget horizon trials+BinaryFamilySampler.listCharge horizon := by
      apply (MeasuredFamilySampler.draw_paid cuts trials tape).trans
      unfold BinaryFamilySampler.budget BinaryFamilySampler.listCharge
      gcongr
    simpa only [drawBudget,horizon,Nat.add_assoc] using Nat.add_le_add_right (Nat.add_le_add prep sampler) 4

abbrev RowDraw (n : Nat) := Option ((Option (GroupedCutRows n) × Nat) × EncodedSolverBits.Tape)

/-- Keep the selected row list for direct serialization. -/
def drawRowsOnSource (source : Bits) (trials : Nat) (tape : Bits) : Option (Σ n, RowDraw n) × Nat :=
  let family := familyRowsOnSource source
  match family.1 with
  | none => (none,family.2+4)
  | some ⟨n,rows⟩ =>
    let picked := MeasuredFamilySampler.draw rows trials tape
    (some ⟨n,picked.1⟩,family.2+picked.2+4)

def drawEdges {n : Nat} (draw : RowDraw n) : Draw n :=
  draw.map (fun ((cut,fee),tape) => ((cut.map GroupedCutRows.edges,fee),tape))

theorem drawRowsOnSource_refines (source : Bits) (trials : Nat) (tape : Bits) :
    drawOnSource source trials tape =
      let result := drawRowsOnSource source trials tape
      (result.1.map (fun ⟨n,draw⟩ => ⟨n,drawEdges draw⟩),result.2) := by
  unfold drawOnSource drawRowsOnSource familyOnSource
  dsimp only
  cases (familyRowsOnSource source).1 with
  | none => rfl
  | some value =>
    obtain ⟨n,rows⟩ := value
    simp only [Option.map_some,GroupedDrawTransfer.draw_map]
    rfl

theorem drawRowsOnSource_paid (source : Bits) (trials : Nat) (tape : Bits) :
    (drawRowsOnSource source trials tape).2 ≤ drawBudget source.length trials := by
  have paid := drawOnSource_paid source trials tape
  rw [drawRowsOnSource_refines] at paid
  exact paid

theorem drawRowsOnSource_dimension {source tape : Bits} {trials n : Nat} {draw : RowDraw n}
    (returned : (drawRowsOnSource source trials tape).1 = some ⟨n,draw⟩) : n ≤ source.length := by
  have parsed := drawOnSource_value source trials tape
  rw [drawRowsOnSource_refines] at parsed
  dsimp only at parsed
  rw [returned,Option.map_some] at parsed
  obtain ⟨⟨m,A,w⟩,ready,matchGraph⟩ := Option.map_eq_some_iff.mp parsed.symm
  have dimension : m = n := congrArg Sigma.fst matchGraph
  exact dimension ▸ (MeasuredRescaleWire.unpack_fields ready).1

theorem drawRowsOnSource_metadata {source tape rest : Bits} {trials n fee used : Nat}
    {cut : Option (GroupedCutRows n)}
    (returned : (drawRowsOnSource source trials tape).1 = some ⟨n,some ((cut,fee),(rest,used))⟩) :
    fee ≤ drawBudget source.length trials ∧ rest = tape.drop used ∧ used ≤ tape.length := by
  have total := drawRowsOnSource_paid source trials tape
  unfold drawRowsOnSource at returned total
  dsimp only at returned total
  cases hl : (familyRowsOnSource source).1 with
  | none => simp [hl] at returned
  | some family =>
    obtain ⟨m,rows⟩ := family
    simp only [hl] at returned total
    have same := Option.some.inj returned
    have dimension : m = n := congrArg Sigma.fst same
    subst m
    have observed : (MeasuredFamilySampler.draw rows trials tape).1 = some ((cut,fee),(rest,used)) := by
      simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using same
    have equality := MeasuredFamilySampler.draw_complete_fee rows trials tape observed
    rw [equality] at total
    exact ⟨by omega,GroupedDrawTransfer.draw_trace rows trials tape observed⟩

end DirectedFlowCutGap.MeasuredOrientedFamilyWire
