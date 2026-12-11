import DirectedFlowCutGap.MachineRowMajorMaskRead
import DirectedFlowCutGap.MeasuredFallbackCutMasks

/-! Addressed mask reads in the exact corridor feasibility and
single-restoration branches. -/
namespace DirectedFlowCutGap.MachineCheckedCorridorMask

open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge corridorFeasible)
open StoredCorridorCutMask (Mask toCut)
open MeasuredDirectDemandMask (table table_cell tableBudget table_paid)

private def flags {n : ℕ} (mask : Mask n) :=
  table fun s t => MachineRowMajorMaskRead.read mask (s,t)

private theorem flags_value {n : ℕ} (mask : Mask n) : (flags mask).1 = DirectDemandWire.mask (toCut mask) := by
  apply Vector.ext
  intro s hs
  apply Vector.ext
  intro t ht
  rw [flags,table_cell _ ⟨s,hs⟩ ⟨t,ht⟩,MachineRowMajorMaskRead.read_value]
  simp only [DirectDemandWire.mask,Vector.getElem_ofFn,StoredCorridorCutMask.mem_toCut]
  cases StoredCorridorCutMask.read mask (⟨s,hs⟩,⟨t,ht⟩) with
  | mk bit paid => cases bit <;> rfl

def check {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) : Bool × ℕ :=
  if D.isEmpty then (true,1)
  else
    let packed := flags mask
    let reached := MeasuredDirectDemandClosure.packedChecks A D packed.1
    (reached.1,packed.2+reached.2+2)

theorem check_value {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) :
    (check A D mask).1 = corridorFeasible A D (toCut mask) := by
  apply Bool.eq_iff_iff.mpr
  rw [RationalExactEdgeOracle.corridorFeasible_iff]
  cases D with
  | nil => simp [check,IsIntegralEdgeCut]
  | cons first rest =>
    simp only [check,List.isEmpty_cons,Bool.false_eq_true,ite_false,flags_value,
      MeasuredDirectDemandClosure.packedChecks_value,MeasuredDirectDemandClosure.checks_value]

def checkBudget (n demands : ℕ) : ℕ :=
  tableBudget n (MachineRowMajorMaskRead.budget n.size)+MeasuredDirectDemandClosure.packedChecksBudget n demands+2

theorem check_paid {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) :
    (check A D mask).2 ≤ checkBudget n D.length := by
  unfold check
  split
  · unfold checkBudget; omega
  · have packed : (flags mask).2 ≤ tableBudget n (MachineRowMajorMaskRead.budget n.size) :=
      table_paid _ (fun s t => MachineRowMajorMaskRead.read_paid mask (s,t) (Nat.le_refl _))
    exact Nat.add_le_add_right (Nat.add_le_add packed
      (MeasuredDirectDemandClosure.packedChecks_paid A D (flags mask).1)) 2

def erase {n : ℕ} (mask : Mask n) (edge : Edge n) : Mask n × ℕ :=
  MachineRowMajorMaskRead.write mask edge false

theorem erase_value {n : ℕ} (mask : Mask n) (edge : Edge n) :
    toCut (erase mask edge).1 = (toCut mask).erase edge := by
  ext other
  rw [erase,MachineRowMajorMaskRead.write_member]
  by_cases same : edge=other
  · simp [same]
  · simp [same,Ne.symm same]

def eraseBudget (n : ℕ) : ℕ := MachineRowMajorMaskRead.writeBudget n n.size

theorem erase_paid {n : ℕ} (mask : Mask n) (edge : Edge n) : (erase mask edge).2 ≤ eraseBudget n :=
  MachineRowMajorMaskRead.write_paid mask edge false (Nat.le_refl _)

/-- Test single restoration only when the selected arc was removed. -/
def restore {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) (edge : Edge n) : Bool × ℕ :=
  let checked := MachineRowMajorMaskRead.locate edge
  if mask.get checked.1 then
    let restored := MachineRowMajorMaskRead.writeAt mask checked.1 false
    let reached := check A D restored
    (!reached.1,checked.2+MachineRowMajorMaskRead.patchBudget n+reached.2)
  else (true,checked.2)

theorem restore_value {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) (edge : Edge n) :
    (restore A D mask edge).1 =
      if edge ∈ toCut mask then !(corridorFeasible A D ((toCut mask).erase edge)) else true := by
  simp only [restore,MachineRowMajorMaskRead.locate_value]
  have read : mask.get (finProdFinEquiv edge) = (StoredCorridorCutMask.read mask edge).1 := rfl
  have cleared : MachineRowMajorMaskRead.writeAt mask (finProdFinEquiv edge) false = (erase mask edge).1 := by
    simp only [erase,MachineRowMajorMaskRead.write,MachineRowMajorMaskRead.locate_value]
  rw [read,cleared]
  by_cases present : edge ∈ toCut mask
  · simp only [ite_eq_left present,ite_eq_left ((StoredCorridorCutMask.mem_toCut mask edge).mp present),check_value,erase_value]
  · simp only [ite_eq_right present,ite_eq_right (fun read => present ((StoredCorridorCutMask.mem_toCut mask edge).mpr read))]

def restoreBudget (n demands : ℕ) : ℕ :=
  MachineRowMajorMaskRead.budget n.size+MachineRowMajorMaskRead.patchBudget n+checkBudget n demands

theorem restore_paid {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) (edge : Edge n) :
    (restore A D mask edge).2 ≤ restoreBudget n D.length := by
  let location := MachineRowMajorMaskRead.locate edge
  have tested : location.2 ≤ MachineRowMajorMaskRead.budget n.size :=
    MachineRowMajorMaskRead.locate_paid edge (Nat.le_refl n.size)
  have checked := check_paid A D (MachineRowMajorMaskRead.writeAt mask location.1 false)
  dsimp only [location] at tested checked
  unfold restore restoreBudget
  dsimp only
  split <;> dsimp only <;> omega

end DirectedFlowCutGap.MachineCheckedCorridorMask
