import DirectedFlowCutGap.MachineRowMajorMaskRead
import DirectedFlowCutGap.MeasuredFallbackCutMasks

/-! Addressed mask reads in the exact corridor feasibility and
single-restoration branches. -/
namespace DirectedFlowCutGap.MachineCheckedCorridorMask

open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge corridorFeasible)
open StoredCorridorCutMask (Mask toCut)
open MeasuredDirectDemandMask (table table_cell tableBudget table_paid labelEq labelEq_paid labelEq_value)
open EncodedRoundingInput (tabulate tabulate_get tabulate_bound arrayBound)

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

private def eraseCell {n : ℕ} (mask : Mask n) (edge : Edge n) (i : Fin (n*n)) : Bool × ℕ :=
  let other := finProdFinEquiv.symm i
  let row := labelEq edge.1 other.1
  let column := labelEq edge.2 other.2
  if row.1 && column.1 then (false,row.2+column.2+2)
  else
    let old := MachineRowMajorMaskRead.read mask other
    (old.1,row.2+column.2+old.2+2)

def erase {n : ℕ} (mask : Mask n) (edge : Edge n) : Mask n × ℕ :=
  tabulate (eraseCell mask edge)

theorem erase_value {n : ℕ} (mask : Mask n) (edge : Edge n) :
    toCut (erase mask edge).1 = (toCut mask).erase edge := by
  ext other
  simp only [StoredCorridorCutMask.mem_toCut,Finset.mem_erase,erase,StoredCorridorCutMask.read,
    EncodedArrayStorage.readCallback,tabulate_get,eraseCell,Equiv.symm_apply_apply,labelEq_value,
    MachineRowMajorMaskRead.read_value]
  by_cases same : edge=other
  · simp [same]
  · have different : ¬ (edge.1=other.1 ∧ edge.2=other.2) := fun eq => same (Prod.ext eq.1 eq.2)
    simp [different,Ne.symm same]

private def eraseCellBudget (n : ℕ) : ℕ :=
  2*MeasuredDirectDemandMask.comparisonCap n+MachineRowMajorMaskRead.budget n.size+2

def eraseBudget (n : ℕ) : ℕ := (n*n)*eraseCellBudget n+arrayBound (n*n)

theorem erase_paid {n : ℕ} (mask : Mask n) (edge : Edge n) : (erase mask edge).2 ≤ eraseBudget n := by
  apply tabulate_bound
  intro i
  have row := labelEq_paid edge.1 (finProdFinEquiv.symm i).1
  have column := labelEq_paid edge.2 (finProdFinEquiv.symm i).2
  have read := MachineRowMajorMaskRead.read_paid mask (finProdFinEquiv.symm i) (Nat.le_refl n.size)
  simp only [eraseCell,eraseCellBudget]
  split <;> dsimp only <;> omega

/-- Test single restoration only when the selected arc was removed. -/
def restore {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) (edge : Edge n) : Bool × ℕ :=
  let removed := MachineRowMajorMaskRead.read mask edge
  if removed.1 then
    let restored := erase mask edge
    let reached := check A D restored.1
    (!reached.1,removed.2+restored.2+reached.2)
  else (true,removed.2)

theorem restore_value {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) (edge : Edge n) :
    (restore A D mask edge).1 =
      if edge ∈ toCut mask then !(corridorFeasible A D ((toCut mask).erase edge)) else true := by
  unfold restore
  dsimp only
  rw [MachineRowMajorMaskRead.read_value]
  by_cases present : edge ∈ toCut mask
  · simp only [ite_eq_left present,ite_eq_left ((StoredCorridorCutMask.mem_toCut mask edge).mp present),check_value,erase_value]
  · simp only [ite_eq_right present,ite_eq_right (fun read => present ((StoredCorridorCutMask.mem_toCut mask edge).mpr read))]

def restoreBudget (n demands : ℕ) : ℕ :=
  MachineRowMajorMaskRead.budget n.size+eraseBudget n+checkBudget n demands

theorem restore_paid {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) (edge : Edge n) :
    (restore A D mask edge).2 ≤ restoreBudget n D.length := by
  have tested := MachineRowMajorMaskRead.read_paid mask edge (Nat.le_refl n.size)
  have erased := erase_paid mask edge
  have checked := check_paid A D (erase mask edge).1
  unfold restore restoreBudget
  dsimp only
  split <;> dsimp only <;> omega

end DirectedFlowCutGap.MachineCheckedCorridorMask
