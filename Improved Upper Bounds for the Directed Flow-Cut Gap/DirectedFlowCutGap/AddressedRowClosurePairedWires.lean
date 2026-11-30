import DirectedFlowCutGap.AddressedPortLayoutPairedWires
import DirectedFlowCutGap.AddressedShortcutRows

/-! The original paired vertex and edge entries can fetch each immutable
shortcut row once per phase. The original cut and tape observations agree. -/
namespace DirectedFlowCutGap.AddressedRowClosurePairedWires

open BinaryArithmetic (Bits)
open Polynomial
open AddressedVertexRounding (Runner)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open PaidVertexRounding (MeasuredPreparation PreparationAccountingRefines closedLayoutPreparation)
open PhysicalCoverAccess (Read)

def prepare : MeasuredPreparation :=
  AddressedPortLayoutPairedWires.prepareWithClosure AddressedShortcutRows.run

def budget {R : Type*} [Semiring R] (n : R) : R :=
  AddressedPortLayoutPairedWires.budgetWithClosure n (AddressedShortcutRows.budget (3*n))

theorem prepare_refines : PreparationAccountingRefines prepare closedLayoutPreparation (fun n => budget n) :=
  AddressedPortLayoutPairedWires.prepareWithClosure_refines AddressedShortcutRows.run
    (fun m => AddressedShortcutRows.budget m) AddressedShortcutRows.run_matches AddressedShortcutRows.run_paid

theorem budget_mono {n m : ℕ} (fit : n ≤ m) : budget n ≤ budget m :=
  Nat.add_le_add (Nat.add_le_add (AddressedShortcutRows.budget_mono (Nat.mul_le_mul_left 3 fit))
    (AddressedPortInputLayout.budget_mono fit)) (AddressedHeapReplicaPreparation.budgetWithPortReads_mono fit)

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x = budget (n.eval x) := by
  simp only [budget, AddressedPortLayoutPairedWires.budgetWithClosure, AddressedShortcutRows.budget_eval,
    AddressedPortInputLayout.budget_eval, AddressedHeapReplicaPreparation.budgetWithPortReads_eval,
    eval_add, eval_mul, eval_ofNat]

def run : Runner := AddressedRationalPairedWires.runUsing prepare

theorem run_observe : Runner.Sound run :=
  AddressedClosurePairedWires.runUsing_observe prepare _ (fun _ _ => budget_mono) prepare_refines

theorem run_accounted : Runner.Accounted run := AddressedClosurePairedWires.runUsing_accounted prepare

theorem run_polynomial : Runner.PolynomialWork run :=
  AddressedClosurePairedWires.runUsing_polynomial prepare _ (fun _ _ => budget_mono) prepare_refines (budget X)
    (fun fit => by rw [budget_eval, eval_X]; exact budget_mono fit)

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  AddressedReplicaPairedWires.vertexUsing run κ source tape

def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  AddressedReplicaPairedWires.edgeUsing run κ source tape

theorem vertex_value (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1 = (AddressedPortLayoutPairedWires.vertex κ source tape).1 :=
  (AddressedReplicaPairedWires.vertexUsing_value run run_observe run_accounted run_polynomial κ source tape).trans
    (AddressedReplicaPairedWires.vertexUsing_value AddressedPortLayoutPairedWires.run
      AddressedPortLayoutPairedWires.run_observe AddressedPortLayoutPairedWires.run_accounted
      AddressedPortLayoutPairedWires.run_polynomial κ source tape).symm

theorem edge_value (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1 = (AddressedPortLayoutPairedWires.edge κ source tape).1 :=
  (AddressedReplicaPairedWires.edgeUsing_value run run_observe run_accounted run_polynomial κ source tape).trans
    (AddressedReplicaPairedWires.edgeUsing_value AddressedPortLayoutPairedWires.run
      AddressedPortLayoutPairedWires.run_observe AddressedPortLayoutPairedWires.run_accounted
      AddressedPortLayoutPairedWires.run_polynomial κ source tape).symm

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (vertex κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.vertexUsing_polynomial run run_observe run_accounted run_polynomial

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (edge κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.edgeUsing_polynomial run run_observe run_accounted run_polynomial

end DirectedFlowCutGap.AddressedRowClosurePairedWires
