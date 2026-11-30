import DirectedFlowCutGap.AddressedRowClosurePairedWires
import DirectedFlowCutGap.AddressedFinalFramedPairedWires

/-! Combine compact literal framing, shortcut row snapshots, and the
addressed uniform, weighted, and heavy mask projections. -/
namespace DirectedFlowCutGap.AddressedRowFramedPairedWires

open BinaryArithmetic (Bits)
open BinaryUniformChainControl (materializeClosed materializeClosed_value)
open EncodedUnitCostReplication (Input)
open AddressedVertexRounding (Runner)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open AddressedRowClosurePairedWires (prepare prepare_refines)
open AddressedFinalFramedPairedWires (vertexEntry edgeEntry vertexEntry_value edgeEntry_value
  vertexEntry_polynomial edgeEntry_polynomial)
open PhysicalCoverAccess (Read)
open PaidVertexRounding
open Polynomial

private theorem preparationDimensions : PreparationDimensions prepare :=
  preparationDimensions_of_accounting prepare_refines

private theorem residualDimensions {n : ℕ} (D : Input n) :
    (AddressedHeapRationalResidual.prepare D).1.1.1.size ≤ n := by
  obtain ⟨_, fits⟩ := AddressedRationalPairedWires.finiteWidth D
  obtain ⟨_, _, same⟩ := AddressedHeapRationalResidual.prepare_charge D fits
  rw [same]
  exact (BinaryHeavyPreparation.prepare_value D).symm ▸
    EncodedHeavyVertexPreparation.build_size_le D (EncodedCubeRootThreshold.threshold n)

def run : Runner :=
  runnerUsingAddressedFinalPullbacks prepare AddressedHeapRationalResidual.prepare
    AddressedUniformChain.materialize AddressedCompactIntegerCutoff.runBinary

def projectionBudget {R : Type*} [Semiring R] (n : R) : R :=
  AddressedUniformChain.budget (6*(4*n^2)) + AddressedProjectionPullbacks.weightedBudget n +
    AddressedFinalPullbacks.finalBudget n

private theorem projectionBudget_mono {m n : ℕ} (fit : m ≤ n) : projectionBudget m ≤ projectionBudget n :=
  Nat.add_le_add (Nat.add_le_add
    (AddressedUniformChain.budget_mono (by gcongr)) (AddressedProjectionPullbacks.weightedBudget_mono fit))
    (AddressedFinalPullbacks.finalBudget_mono fit)

private theorem projectionBudget_eval (n : Polynomial ℕ) (x : ℕ) :
    (projectionBudget n).eval x = projectionBudget (n.eval x) := by
  simp only [projectionBudget, AddressedUniformChain.budget_eval, AddressedProjectionPullbacks.weightedBudget_eval,
    AddressedFinalPullbacks.finalBudget_eval, eval_add, eval_mul, eval_pow, eval_ofNat]

theorem run_refines {n : ℕ} (mode : ChargedVertexModes.Mode) (T : ℕ) (D : Input n) (tape : Bits) :
    let previous := AddressedRowClosurePairedWires.run mode T D tape
    let actual := run mode T D tape
    actual.1.map PhysicalIntegerRounding.Result.observe=
      previous.1.map PhysicalIntegerRounding.Result.observe ∧
      actual.2 ≤ previous.2 + projectionBudget n := by
  let residual : MeasuredResidual := AddressedHeapRationalResidual.prepare
  let cutoff : Cutoff := AddressedCompactIntegerCutoff.runBinary
  have chain := runnerUsingMeasuredPreparation_builder_refines prepare residual prepare_refines
    AddressedUniformChain.materialize materializeClosed (fun d => AddressedUniformChain.budget d)
    AddressedUniformChain.materialize_value materializeClosed_value AddressedUniformChain.materialize_paid
    (fun _ _ fit => AddressedUniformChain.budget_mono fit) cutoff mode T D tape (residualDimensions D)
  have weighted := runnerUsingAddressedWeightedPullbacks_refines prepare preparationDimensions residual
    (fun input => residualDimensions input) AddressedUniformChain.materialize cutoff mode T D tape
  have final := runnerUsingAddressedFinalPullbacks_refines prepare preparationDimensions residual
    (fun input => residualDimensions input) AddressedUniformChain.materialize
    AddressedUniformChain.materialize_value cutoff mode T D tape
  refine ⟨(congrArg (Option.map PhysicalIntegerRounding.Result.observe) final.1).trans
    ((congrArg (Option.map PhysicalIntegerRounding.Result.observe) weighted.1).trans chain.1), ?_⟩
  have combined := final.2.trans (Nat.add_le_add_right
    (weighted.2.trans (Nat.add_le_add_right chain.2 _)) _)
  simpa only [run, AddressedRowClosurePairedWires.run, AddressedRationalPairedWires.runUsing,
    residual, cutoff, projectionBudget, Nat.add_assoc] using combined

theorem run_observe : Runner.Sound run := by
  intro n mode T D tape
  exact (run_refines mode T D tape).1.trans (AddressedRowClosurePairedWires.run_observe mode T D tape)

theorem run_accounted : Runner.Accounted run := by
  intro n mode T D tape out reached
  exact runnerUsingAddressedFinalPullbacks_result_paid prepare AddressedHeapRationalResidual.prepare
    AddressedUniformChain.materialize (fun d => AddressedUniformChain.budget d) AddressedUniformChain.materialize_value
    AddressedUniformChain.materialize_paid AddressedCompactIntegerCutoff.runBinary
    (fun T adj L tape _ found => AddressedCompactIntegerCutoff.result_paid T adj L tape found)
    mode T D tape out reached

theorem run_polynomial : Runner.PolynomialWork run := by
  obtain ⟨base, paid⟩ := AddressedRowClosurePairedWires.run_polynomial
  refine ⟨base + projectionBudget X, ?_⟩
  intro n b T y dimension trials width mode D fits tape
  simp only [eval_add, projectionBudget_eval, eval_X]
  exact (run_refines mode T D tape).2.trans
    (Nat.add_le_add (paid dimension trials width mode D fits tape) (projectionBudget_mono dimension))

def vertex (κ : ℕ) (source tape : Bits) : Read VertexOutput :=
  AddressedSharedPairedWires.vertexUsingRounding run vertexEntry κ source tape

def edge (κ : ℕ) (source tape : Bits) : Read EdgeOutput :=
  AddressedSharedPairedWires.edgeUsingRounding run edgeEntry κ source tape

theorem vertex_value (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1 = (AddressedFinalFramedPairedWires.vertex κ source tape).1 := by
  obtain ⟨cost, paid⟩ := AddressedPackedVertexWire.vertexUsing_polynomial run run_accounted run_polynomial
    vertexEntry vertexEntry_value vertexEntry_polynomial
  obtain ⟨previous, previousPaid⟩ := AddressedPackedVertexWire.vertexUsing_polynomial
    AddressedFinalProjectionWires.run AddressedFinalProjectionWires.run_accounted AddressedFinalProjectionWires.run_polynomial
    vertexEntry vertexEntry_value vertexEntry_polynomial
  exact (AddressedSharedPairedWires.vertexUsingRounding_refines run run_observe
    vertexEntry vertexEntry_value cost paid κ source tape).1.trans
    (AddressedSharedPairedWires.vertexUsingRounding_refines AddressedFinalProjectionWires.run
      AddressedFinalProjectionWires.run_observe vertexEntry vertexEntry_value previous previousPaid κ source tape).1.symm

theorem edge_value (κ : ℕ) (source tape : Bits) :
    (edge κ source tape).1 = (AddressedFinalFramedPairedWires.edge κ source tape).1 := by
  obtain ⟨cost, paid⟩ := AddressedPackedEdgeWire.edgeUsing_polynomial run run_accounted run_polynomial
    edgeEntry edgeEntry_value edgeEntry_polynomial
  obtain ⟨previous, previousPaid⟩ := AddressedPackedEdgeWire.edgeUsing_polynomial
    AddressedFinalProjectionWires.run AddressedFinalProjectionWires.run_accounted AddressedFinalProjectionWires.run_polynomial
    edgeEntry edgeEntry_value edgeEntry_polynomial
  exact (AddressedSharedPairedWires.edgeUsingRounding_refines run run_observe
    edgeEntry edgeEntry_value cost paid κ source tape).1.trans
    (AddressedSharedPairedWires.edgeUsingRounding_refines AddressedFinalProjectionWires.run
      AddressedFinalProjectionWires.run_observe edgeEntry edgeEntry_value previous previousPaid κ source tape).1.symm

theorem vertex_polynomial :
    ∃ p : Polynomial ℕ, ∀ κ source tape, (vertex κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨base, basePaid⟩ := AddressedSharedPairedWires.vertex_polynomial
  obtain ⟨entry, entryPaid⟩ := vertexEntry_polynomial
  obtain ⟨round, roundPaid⟩ := AddressedPackedVertexWire.vertexUsing_polynomial run run_accounted run_polynomial
    vertexEntry vertexEntry_value vertexEntry_polynomial
  refine ⟨base+entry+round+round, fun κ source tape => ?_⟩
  simp only [eval_add]
  have same := (vertexEntry_value source).trans (AddressedCompactFramedWires.vertexEntry_value source).symm
  have prep := (AddressedSharedPairedWires.vertexUsing_replace vertexEntry κ source tape same).2
  have output := (AddressedSharedPairedWires.vertexUsingRounding_refines run run_observe
    vertexEntry vertexEntry_value round roundPaid κ source tape).2
  have previous := basePaid κ source tape
  have entryCost := (entryPaid source).trans (PhysicalIntegerRoundingCost.eval_mono entry (Nat.le_add_right _ κ))
  change (AddressedSharedPairedWires.vertexUsingRounding run vertexEntry κ source tape).2 ≤ _
  omega

theorem edge_polynomial :
    ∃ p : Polynomial ℕ, ∀ κ source tape, (edge κ source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨base, basePaid⟩ := AddressedSharedPairedWires.edge_polynomial
  obtain ⟨entry, entryPaid⟩ := edgeEntry_polynomial
  obtain ⟨round, roundPaid⟩ := AddressedPackedEdgeWire.edgeUsing_polynomial run run_accounted run_polynomial
    edgeEntry edgeEntry_value edgeEntry_polynomial
  refine ⟨base+entry+round+round, fun κ source tape => ?_⟩
  simp only [eval_add]
  have same := (edgeEntry_value source).trans (AddressedCompactFramedWires.edgeEntry_value source).symm
  have prep := (AddressedSharedPairedWires.edgeUsing_replace edgeEntry κ source tape same).2
  have output := (AddressedSharedPairedWires.edgeUsingRounding_refines run run_observe
    edgeEntry edgeEntry_value round roundPaid κ source tape).2
  have previous := basePaid κ source tape
  have entryCost := (entryPaid source).trans (PhysicalIntegerRoundingCost.eval_mono entry (Nat.le_add_right _ κ))
  change (AddressedSharedPairedWires.edgeUsingRounding run edgeEntry κ source tape).2 ≤ _
  omega

end DirectedFlowCutGap.AddressedRowFramedPairedWires
