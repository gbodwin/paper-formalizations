import DirectedFlowCutGap.SharedMeasuredOrientation
import DirectedFlowCutGap.GroupedEdgeFairTape

/-! Prepare the original graph once, select an orientation from the retained
threshold table, and draw from its exact ordered family on the literal tape. -/
namespace DirectedFlowCutGap.MeasuredOrientedFamilyWire

open BinaryArithmetic (Bits)
open MeasuredDistanceCoordinates (prepareRetained prepareRetained_value prepareRetained_bounds)
open DistancePotentialCover.Grouped (FamilyOutput)
open GroupedEdgeFairTape (Draw)

private def cutsFrom {n : Nat} (data : MeasuredDistanceCoordinates.Retained n) :
    FamilyOutput n × Nat :=
  SharedMeasuredOrientation.family data.adjacency data.periodBits data.periodNat
    data.period_eq data.period_positive data.entries

def familyOnSource (source : Bits) : Option (Σ n, FamilyOutput n) × Nat :=
  let ready := prepareRetained source
  match ready.1 with
  | none => (none,ready.2+4)
  | some ⟨n,data⟩ =>
    let cuts := cutsFrom data
    (some ⟨n,cuts.1⟩,ready.2+cuts.2+4)

theorem familyOnSource_value (source : Bits) :
    (familyOnSource source).1 = (MeasuredRescaleWire.unpack source).map fun ⟨n,A,w⟩ =>
      ⟨n,TwoSidedGroupedDistanceCover.family A w⟩ := by
  unfold familyOnSource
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
  unfold familyOnSource
  dsimp only
  split
  · unfold familyBudget
    omega
  · rename_i n data ready
    obtain ⟨vertices,period,coordinates⟩ := prepareRetained_bounds ready
    have work : (cutsFrom data).2 ≤ SharedMeasuredOrientation.budget source.length (source.length^3+1) :=
      (SharedMeasuredOrientation.family_paid _ _ _ _ _ _ period coordinates).trans
        (SharedMeasuredOrientation.budget_mono vertices le_rfl)
    exact Nat.add_le_add_right (Nat.add_le_add prep work) 4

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

end DirectedFlowCutGap.MeasuredOrientedFamilyWire
