import DirectedFlowCutGap.MeasuredDirectDemandMask

/-! Build the residual adjacency with addressed reads of both stored
Boolean matrices, while retaining the same residual graph. -/
namespace DirectedFlowCutGap.PackedResidualMask

open ImmutableReferenceSimulation (BitState)
open BinaryFractionalWalkOracle (Adjacency)
open MeasuredDirectDemandMask (table table_cell table_paid tableBudget)
open Polynomial

private def cell {n : Nat} (before removed : BitState 1) (s t : Fin n) : Bool × Nat :=
  let present := AddressedClosedBooleanMatrix.read before s t
  let excluded := AddressedClosedBooleanMatrix.read removed s t
  (present.1 && !excluded.1,present.2+excluded.2+4)

def run {n : Nat} (A removed : Adjacency n) : Adjacency n × Nat :=
  let before := AddressedClosedBooleanMatrix.pack A []
  let masked := AddressedClosedBooleanMatrix.pack removed []
  let result := table (cell before.1 masked.1)
  (result.1,before.2+masked.2+result.2+4)

theorem run_cell {n : Nat} (A removed : Adjacency n) (s t : Fin n) :
    (run A removed).1[s.val][t.val] = (A[s.val][t.val] && !removed[s.val][t.val]) := by
  unfold run
  dsimp only
  rw [table_cell]
  simp only [cell,AddressedClosedBooleanMatrix.read_value]

def budget {R : Type*} [Semiring R] (n : R) : R :=
  2*AddressedClosedBooleanMatrix.packBudget n+tableBudget n (2*AddressedClosedBooleanMatrix.readBudget n+4)+4

theorem budget_eval (n : Polynomial Nat) (size : Nat) :
    (budget n).eval size = budget (n.eval size) := by
  simp only [budget,AddressedClosedBooleanMatrix.packBudget_eval,AddressedClosedBooleanMatrix.readBudget_eval,
    tableBudget,BinaryArrayBatch.childCeiling,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one,eval_zero]

theorem run_paid {n : Nat} (A removed : Adjacency n) :
    (run A removed).2 ≤ budget n := by
  have before := AddressedClosedBooleanMatrix.pack_paid A []
  have masked := AddressedClosedBooleanMatrix.pack_paid removed []
  have paid (s t : Fin n) :
      (cell (AddressedClosedBooleanMatrix.pack A []).1 (AddressedClosedBooleanMatrix.pack removed []).1 s t).2 ≤
        2*AddressedClosedBooleanMatrix.readBudget n+4 := by
    have one := AddressedClosedBooleanMatrix.read_paid A [] s t
    have two := AddressedClosedBooleanMatrix.read_paid removed [] s t
    unfold cell
    dsimp only
    omega
  have finished := table_paid _ paid
  unfold run budget
  dsimp only
  omega

end DirectedFlowCutGap.PackedResidualMask
