import DirectedFlowCutGap.AddressedClosurePairedWires
import DirectedFlowCutGap.AddressedPortInputLayout

/-! The original paired solvers read the initial adjacency, removal bits,
and every shortcut table from addressed storage. -/
namespace DirectedFlowCutGap.AddressedPortLayoutPairedWires

open BinaryArithmetic (Bits)
open Polynomial
open AddressedVertexRounding (Runner)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open AddressedHeapReplicaPreparation (budgetWithPortReads)
open PaidVertexRounding (MeasuredPreparation PreparationAccountingRefines closedLayoutPreparation)
open PhysicalCoverAccess (Read)

private def portBuilder (close : BinaryPortPreparation.ShortcutClosure) : BinaryPortPreparation.MeasuredBuilder :=
  BinaryPortPreparation.buildWithLayoutAndClosure AddressedPortInputLayout.run
    close AddressedHeapHeavyResidual.matrixReusingPack

def prepareWithClosure (close : BinaryPortPreparation.ShortcutClosure) : MeasuredPreparation := fun D =>
  MeasuredVertexReplicaPreparation.prepareWithBuilders (portBuilder close) AddressedCostReplica.buildReusingPack D

def prepare : MeasuredPreparation := prepareWithClosure AddressedShortcutMatrix.runWithAddressedFlags

def budgetWithClosure {R : Type*} [Semiring R] (n closure : R) : R :=
  closure+AddressedPortInputLayout.budget n+budgetWithPortReads n

def budget {R : Type*} [Semiring R] (n : R) : R :=
  budgetWithClosure n (AddressedShortcutMatrix.addressedFlagsBudget (3*n))

theorem prepareWithClosure_refines (close : BinaryPortPreparation.ShortcutClosure) (closure : ℕ → ℕ)
    (sameClosure : ∀ {m : ℕ} (input : EncodedShortcutReachability.Input m),
      (close input).1=(ClosedShortcutMatrix.run input).1)
    (paidClosure : ∀ {m : ℕ} (input : EncodedShortcutReachability.Input m), (close input).2≤closure m) :
    PreparationAccountingRefines (prepareWithClosure close) closedLayoutPreparation
      (fun n => budgetWithClosure n (closure (3*n))) := by
  intro n D
  let prior := BinaryPortPreparation.prepareAndReduceClosedLayout D
  obtain ⟨work,arithmetic,fee,same,workPaid,layoutPaid,extraPaid⟩ :=
    MeasuredVertexReplicaPreparation.prepareWithBuilders_accounting (portBuilder close) AddressedCostReplica.buildReusingPack
      (fun P counts => AddressedCostReplica.buildReusingPack_value P counts) D
      (BinaryPortPreparation.buildWithLayoutAndClosure_charge AddressedPortInputLayout.run
        close AddressedHeapHeavyResidual.matrixReusingPack
        AddressedHeapHeavyResidual.matrixReusingPack_value D
        (AddressedPortInputLayout.run_value D) (AddressedPortInputLayout.run_paid D)
        sameClosure paidClosure
        AddressedHeapHeavyResidual.matrixReusingPack_paid)
      (fun P counts vertices copies => AddressedCostReplica.buildReusingPack_paid P counts vertices copies)
  refine ⟨work,arithmetic,fee,?_,?_⟩
  · change MeasuredVertexReplicaPreparation.prepareWithBuilders (portBuilder close) AddressedCostReplica.buildReusingPack D=
      ((prior.1.withPreparationWork work,arithmetic),0+fee)
    rw [Nat.zero_add]
    exact same
  · change fee ≤ budgetWithPortReads n at extraPaid
    change work+arithmetic+fee ≤ prior.1.prepared.work+prior.2+budgetWithClosure n (closure (3*n))
    calc
      _ ≤ (prior.1.prepared.work+closure (3*n))+
          (prior.2+AddressedPortInputLayout.budget n)+budgetWithPortReads n :=
        Nat.add_le_add (Nat.add_le_add workPaid layoutPaid) extraPaid
      _ = _ := by unfold budgetWithClosure; ac_rfl

theorem prepare_refines : PreparationAccountingRefines prepare closedLayoutPreparation (fun n => budget n) :=
  prepareWithClosure_refines AddressedShortcutMatrix.runWithAddressedFlags
    (fun m => AddressedShortcutMatrix.addressedFlagsBudget m)
    AddressedShortcutMatrix.runWithAddressedFlags_matches AddressedShortcutMatrix.runWithAddressedFlags_paid

theorem budget_mono {n m : ℕ} (fit : n ≤ m) : budget n ≤ budget m :=
  Nat.add_le_add (Nat.add_le_add (AddressedShortcutMatrix.addressedFlagsBudget_mono (Nat.mul_le_mul_left 3 fit))
    (AddressedPortInputLayout.budget_mono fit)) (AddressedHeapReplicaPreparation.budgetWithPortReads_mono fit)

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,budgetWithClosure,AddressedShortcutMatrix.addressedFlagsBudget_eval,AddressedPortInputLayout.budget_eval,
    AddressedHeapReplicaPreparation.budgetWithPortReads_eval,eval_add,eval_mul,eval_ofNat]

def run : Runner := AddressedRationalPairedWires.runUsing prepare

theorem run_observe : Runner.Sound run :=
  AddressedClosurePairedWires.runUsing_observe prepare _ (fun _ _ => budget_mono) prepare_refines

theorem run_accounted : Runner.Accounted run := AddressedClosurePairedWires.runUsing_accounted prepare

theorem run_polynomial : Runner.PolynomialWork run :=
  AddressedClosurePairedWires.runUsing_polynomial prepare _ (fun _ _ => budget_mono) prepare_refines (budget X)
    (fun fit => by rw [budget_eval,eval_X]; exact budget_mono fit)

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput := AddressedReplicaPairedWires.vertexUsing run κ source tape
def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput := AddressedReplicaPairedWires.edgeUsing run κ source tape

theorem vertex_value (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1=(AddressedClosurePairedWires.vertex κ source tape).1 :=
  (AddressedReplicaPairedWires.vertexUsing_value run run_observe run_accounted run_polynomial κ source tape).trans
    (AddressedReplicaPairedWires.vertexUsing_value AddressedClosurePairedWires.run AddressedClosurePairedWires.run_observe
      AddressedClosurePairedWires.run_accounted AddressedClosurePairedWires.run_polynomial κ source tape).symm

theorem edge_value (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1=(AddressedClosurePairedWires.edge κ source tape).1 :=
  (AddressedReplicaPairedWires.edgeUsing_value run run_observe run_accounted run_polynomial κ source tape).trans
    (AddressedReplicaPairedWires.edgeUsing_value AddressedClosurePairedWires.run AddressedClosurePairedWires.run_observe
      AddressedClosurePairedWires.run_accounted AddressedClosurePairedWires.run_polynomial κ source tape).symm

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (vertex κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.vertexUsing_polynomial run run_observe run_accounted run_polynomial

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ κ source tape, (edge κ source tape).2 ≤ p.eval (source.length+κ) :=
  AddressedReplicaPairedWires.edgeUsing_polynomial run run_observe run_accounted run_polynomial

end DirectedFlowCutGap.AddressedPortLayoutPairedWires
