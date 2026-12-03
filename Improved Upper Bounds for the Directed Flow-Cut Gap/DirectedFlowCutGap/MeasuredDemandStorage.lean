import DirectedFlowCutGap.MeasuredDirectDemandWire
import DirectedFlowCutGap.BinaryArrayNestedStorage
import DirectedFlowCutGap.EncodedCandidateCapacity

/-! A concrete ordered array schedule for the compulsory and residual masks
in the measured direct-demand edge branch. Binary allocation retains its
checked positions when the starting address word has leading zero bits.
The schedule covers the two output grids of the masking phases. -/
namespace DirectedFlowCutGap.MeasuredDemandStorage

open BinaryArithmetic
open EncodedArrayStorage (fresh allocateTrace allocated_address)
open BinaryArrayNestedStorage (Code Grid gridSchedule grid_bounds copyBudget cellBudget)
open BinaryArrayBatch (runWithChildWork runWithChildWork_storage)
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge)
open Polynomial

theorem table_grid {n : Nat} (observe : Fin n → Fin n → Bool × Nat) :
    Grid (MeasuredDirectDemandMask.table observe).1 (gridSchedule n n) := by
  unfold MeasuredDirectDemandMask.table
  apply BinaryArrayNestedStorage.grid_schedule
  intro row
  apply runWithChildWork_storage

def schedule (n : Nat) : Code := gridSchedule n n ++ gridSchedule n n

def copyCap {R : Type*} [Semiring R] (n : R) : R := 2*((n+1)*copyBudget n)

def extentCap {R : Type*} [Semiring R] (n : R) : R := 2*((n+1)*cellBudget n)

theorem extentCap_mono {n m : Nat} (sizes : n ≤ m) : extentCap n ≤ extentCap m := by
  unfold extentCap
  gcongr
  exact BinaryArrayNestedStorage.cellBudget_mono sizes

theorem copyCap_mono {n m : Nat} (sizes : n ≤ m) : copyCap n ≤ copyCap m := by
  unfold copyCap
  gcongr
  exact BinaryArrayNestedStorage.copyBudget_mono sizes

theorem schedule_bounds (n : Nat) :
    (schedule n).length ≤ copyCap n ∧ fresh (schedule n) ≤ extentCap n := by
  have ⟨count,extent⟩ := grid_bounds n
  unfold schedule copyCap extentCap
  simp only [List.length_append,EncodedArrayStorage.fresh_append,Nat.two_mul]
  exact ⟨Nat.add_le_add count count,Nat.add_le_add extent extent⟩

theorem masks_grid {n : Nat} (A : Adjacency n) (D : List (Edge n)) :
    let compulsory := (MeasuredDirectDemandMask.forced A D).1
    let residual := (MeasuredDirectDemandClosure.residual A compulsory).1
    Grid compulsory (gridSchedule n n) ∧ Grid residual (gridSchedule n n) :=
  ⟨table_grid _,table_grid _⟩

theorem packed_masks_grid {n : Nat} (A : Adjacency n) (D : List (Edge n)) :
    let compulsory := (MeasuredDirectDemandMask.packed A D).1
    let residual := (PackedResidualMask.run A compulsory).1
    Grid compulsory (gridSchedule n n) ∧ Grid residual (gridSchedule n n) := by
  simp only [MeasuredDirectDemandMask.packed_value,MeasuredDirectDemandClosure.packed_residual_value]
  exact masks_grid A D

def allocate (n : Nat) (start : Bits) : BinaryAllocationTrace.Result :=
  BinaryAllocationTrace.allocate start ((schedule n).map BinaryAllocationTrace.reservation)

def widthCap (size count : Nat) : Nat := size+extentCap count+1

theorem allocate_spec (n : Nat) (start : Bits) :
    let run := allocate n start
    let trace := allocateTrace (value start) (schedule n)
    (value run.stop,run.blocks.map (fun (p,q) => (value p,value q))) = trace ∧
      run.charge ≤ BinaryAllocationTrace.chargeBound (copyCap n) (widthCap start.length n) ∧
      ∀ a ∈ trace.2, ∀ i < a.2, (a.1+i).size ≤ widthCap start.length n := by
  have ⟨ops,extent⟩ := schedule_bounds n
  have pointer : (value start).size ≤ start.length := Nat.size_le.mpr (value_lt start)
  have cells : (fresh (schedule n)).size ≤ extentCap n :=
    (Nat.size_le.mpr (Nat.lt_two_pow_self)).trans extent
  have address : (value start+fresh (schedule n)).size ≤ widthCap start.length n :=
    (EncodedCandidateCapacity.Input.size_add_le _ _).trans
      (Nat.add_le_add_right (Nat.add_le_add pointer cells) 1)
  have storage : start.length ≤ widthCap start.length n := by unfold widthCap; omega
  have fees := (BinaryAllocationTrace.allocate_charge (schedule n) start storage address).trans
    (show BinaryAllocationTrace.chargeBound (schedule n).length (widthCap start.length n) ≤
        BinaryAllocationTrace.chargeBound (copyCap n) (widthCap start.length n) by
      unfold BinaryAllocationTrace.chargeBound
      gcongr)
  refine ⟨BinaryAllocationTrace.allocate_refines (schedule n) start,fees,?_⟩
  intro a current i inside
  exact (Nat.size_le_size (allocated_address (schedule n) (value start) a current i inside).2.le).trans address

def setupBudget {R : Type*} [Semiring R] (size : R) : R :=
  copyCap size * (32 * (size+extentCap size+3) + 8) + 1

theorem setupBudget_eval (p : Polynomial Nat) (x : Nat) :
    (setupBudget p).eval x = setupBudget (p.eval x) := by
  simp only [setupBudget,copyCap,extentCap,copyBudget,cellBudget,
    eval_ofNat,eval_add,eval_mul,eval_one]

theorem original_allocation_paid {n : Nat} {source start : Bits} {D : EncodedEdgeInput.Input n}
    (parsed : (ChargedSourceAssembly.edge source).1 = some ⟨n,D⟩) :
    (allocate n start).charge ≤ (setupBudget Polynomial.X).eval (source.length+start.length) := by
  let size := source.length+start.length
  have fit : n ≤ size :=
    (ChargedSourceAssembly.edge_dimensions parsed).1.trans (Nat.le_add_right source.length start.length)
  have addressFit : start.length ≤ size := Nat.le_add_left _ _
  have cap := (allocate_spec n start).2.1
  have grow : extentCap n ≤ extentCap size := extentCap_mono fit
  rw [setupBudget_eval,eval_X]
  unfold BinaryAllocationTrace.chargeBound widthCap at cap
  unfold setupBudget
  apply cap.trans
  have codes : copyCap n ≤ copyCap size := copyCap_mono fit
  have increase : start.length+extentCap n+1+2 ≤ size+extentCap size+3 := by omega
  exact Nat.add_le_add_right
    (Nat.mul_le_mul codes (Nat.add_le_add_right (Nat.mul_le_mul_left 32 increase) 8)) 1

end DirectedFlowCutGap.MeasuredDemandStorage
