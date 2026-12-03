import DirectedFlowCutGap.MeasuredGroupedSerializedWire
import DirectedFlowCutGap.MeasuredCheckedCompaction
import DirectedFlowCutGap.MeasuredCompactBudgets

/-! Compose the measured compact construction, marginal check, literal
bounded draw and addressed frame writer on retained original graph rows. -/
namespace DirectedFlowCutGap.MeasuredCompactRowSampler

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredOrientedFamilyWire (RowDraw drawEdges)
open MeasuredGroupedSerializedWire (writeRowDraw writeRowDraw_value writeRowDraw_paid decode)

variable {n : Nat}

def draw (A : Adjacency n) (w : Weights n) (source : List (GroupedCutRows n))
    (bound : Bits) (trials : Nat) (tape : Bits) : Option (RowDraw n) × Nat :=
  let prepared := MeasuredCheckedCompaction.run A w source bound
  match prepared.1 with
  | none => (none,prepared.2+4)
  | some family =>
    let sample := MeasuredFamilySampler.draw family trials tape
    (some sample.1,prepared.2+sample.2+4)

def run (A : Adjacency n) (w : Weights n) (source : List (GroupedCutRows n))
    (bound : Bits) (trials : Nat) (tape : Bits) : Option Bits × Nat :=
  let reached := draw A w source bound trials tape
  match reached.1 with
  | none => (none,reached.2+4)
  | some result =>
    let written := writeRowDraw result
    (some written.1,reached.2+written.2+4)

theorem run_value (A : Adjacency n) (w : Weights n) (source : List (GroupedCutRows n))
    (bound : Bits) (trials : Nat) (tape : Bits) :
    (run A w source bound trials tape).1.bind decode =
      (draw A w source bound trials tape).1.map (fun result => ⟨n,drawEdges result⟩) := by
  unfold run
  dsimp only
  cases (draw A w source bound trials tape).1 with
  | none => rfl
  | some result => exact writeRowDraw_value result

theorem run_ready (A : Adjacency n) (w : Weights n) (source : List (GroupedCutRows n))
    (bound : Bits) (trials : Nat) (tape : Bits) {family : List (GroupedCutRows n)}
    (ready : (MeasuredCheckedCompaction.run A w source bound).1 = some family) :
    (run A w source bound trials tape).1.bind decode =
      some ⟨n,(MeasuredFamilySampler.draw (family.map GroupedCutRows.edges) trials tape).1⟩ := by
  rw [run_value]
  have same := congrArg Prod.fst (GroupedDrawTransfer.draw_map GroupedCutRows.edges family trials tape)
  change (MeasuredFamilySampler.draw (family.map GroupedCutRows.edges) trials tape).1 =
    drawEdges (MeasuredFamilySampler.draw family trials tape).1 at same
  simp [draw,ready,same]

private def drawBudget (slots trials : Nat) : Nat :=
  BinaryFamilySampler.budget (2*slots) trials+BinaryFamilySampler.listCharge (2*slots)

private theorem draw_length (A : Adjacency n) (w : Weights n) (source : List (GroupedCutRows n)) (bound : Bits)
    {family : List (GroupedCutRows n)}
    (same : source.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w)
    (checked : (MeasuredCheckedCompaction.run A w source bound).1 = some family) :
    family.length ≤ 2*source.length := by
  have limit := (MeasuredCheckedCompaction.run_spec A w source bound same checked).2.1
  rw [← same] at limit
  exact limit.trans (Nat.mul_le_mul_left _ ((List.dedup_sublist _).length_le.trans_eq (List.length_map ..)))

private theorem sample_paid (family : List (GroupedCutRows n)) {slots : Nat} (fits : family.length ≤ 2*slots)
    (trials : Nat) (tape : Bits) : (MeasuredFamilySampler.draw family trials tape).2 ≤ drawBudget slots trials := by
  apply (MeasuredFamilySampler.draw_paid ..).trans
  unfold drawBudget BinaryFamilySampler.budget BinaryFamilySampler.listCharge
  gcongr

def budget (n slots width trials tapeLength : Nat) : Nat :=
  MeasuredCheckedCompaction.budget n slots width+drawBudget slots trials+
    MeasuredGroupedCutMask.maskBudget n+MeasuredGroupedDrawFrame.budget n (drawBudget slots trials+tapeLength)+12

theorem run_paid (A : Adjacency n) (w : Weights n) (source : List (GroupedCutRows n))
    (bound : Bits) (trials : Nat) (tape : Bits) {width : Nat}
    (same : source.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w)
    (dimension : n.size ≤ width) (slots : source.length ≤ width) (word : bound.length ≤ width)
    (fields : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (run A w source bound trials tape).2 ≤ budget n source.length width trials tape.length := by
  have compactFee := MeasuredCheckedCompaction.run_paid A w source bound dimension slots word fields
  unfold run draw
  dsimp only
  cases returned : (MeasuredCheckedCompaction.run A w source bound).1 with
  | none =>
    change (MeasuredCheckedCompaction.run A w source bound).2+4+4 ≤ _
    unfold budget
    omega
  | some family =>
    let sample := MeasuredFamilySampler.draw family trials tape
    let cap := drawBudget source.length trials
    have drawFee : sample.2 ≤ cap :=
      sample_paid family (draw_length A w source bound same returned) trials tape
    have widths (cut : Option (GroupedCutRows n)) (fee : Nat) (rest : Bits) (used : Nat)
        (h : sample.1 = some ((cut,fee),(rest,used))) :
        fee.size ≤ cap+tape.length ∧ used.size ≤ cap+tape.length := by
      have charged := MeasuredFamilySampler.draw_complete_fee family trials tape h
      have feeBound := charged ▸ drawFee
      obtain ⟨_,usedBound⟩ := GroupedDrawTransfer.draw_trace family trials tape h
      exact ⟨(BinaryNaturalOperations.size_le_self fee).trans (feeBound.trans (Nat.le_add_right _ _)),
        (BinaryNaturalOperations.size_le_self used).trans (usedBound.trans (Nat.le_add_left _ _))⟩
    have writer := writeRowDraw_paid sample.1 (vertices := n) le_rfl widths
    change (MeasuredCheckedCompaction.run A w source bound).2+sample.2+4+
      (writeRowDraw sample.1).2+4 ≤ _
    change _ ≤ MeasuredCheckedCompaction.budget n source.length width+cap+
      MeasuredGroupedCutMask.maskBudget n+MeasuredGroupedDrawFrame.budget n (cap+tape.length)+12
    omega

theorem budget_mono {n m l k width wide : Nat} (dim : n ≤ m) (slots : l ≤ k)
    (stored : width ≤ wide) (trials tapeLength : Nat) :
    budget n l width trials tapeLength ≤ budget m k wide trials tapeLength := by
  have compaction := MeasuredCompactBudgets.compaction_mono dim slots stored
  have drew : drawBudget l trials ≤ drawBudget k trials := by
    unfold drawBudget BinaryFamilySampler.budget BinaryFamilySampler.listCharge
    gcongr
  have mask := MeasuredGroupedCutMask.maskBudget_mono dim
  let numberBudget (x : Nat) := 16*(x+1)^2+4*x+6
  have framed : MeasuredGroupedDrawFrame.budget n (drawBudget l trials+tapeLength) ≤
      MeasuredGroupedDrawFrame.budget m (drawBudget k trials+tapeLength) := by
    change 3*numberBudget n+n*(4*n+6)+4*n+24+numberBudget n+
        2*numberBudget (drawBudget l trials+tapeLength)+6 ≤
      3*numberBudget m+m*(4*m+6)+4*m+24+numberBudget m+
        2*numberBudget (drawBudget k trials+tapeLength)+6
    unfold numberBudget
    gcongr
  unfold budget
  gcongr

end DirectedFlowCutGap.MeasuredCompactRowSampler
