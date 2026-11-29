import DirectedFlowCutGap.AddressedFractionalWires
import DirectedFlowCutGap.AddressedPlanAmplification
import DirectedFlowCutGap.PaidFramedVertexCost

/-! Start with the original vertex source and run the addressed fractional
cover, packed rounding and amplification on the literal random tape. -/
namespace DirectedFlowCutGap.AddressedPackedVertexWire

open BinaryArithmetic Polynomial
open PhysicalCoverAccess (Read)
open PhysicalAmplifiedVertexSolver (Result)
open AddressedFractionalWires (VertexOutput observeVertex)
open PhysicalIntegerRoundingCost (eval_mono)

private def finish (κ : ℕ) (mode : ChargedVertexModes.Mode) (tape : Bits)
    (prepared : Σ n, AddressedFractionalEntry.VertexData n) : Read VertexOutput :=
  let ran := AddressedPlanAmplification.vertexWithPlan κ mode prepared.2.1 prepared.2.2 tape
  (ran.1.map (fun result => ⟨prepared.1,result.observe⟩),ran.2)

def vertex (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read VertexOutput :=
  AddressedFractionalEntry.vertex source >>= finish κ mode tape

theorem vertex_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (vertex κ mode source tape).1 = (AddressedOriginalWires.vertex κ mode source tape).1.map observeVertex := by
  simp only [vertex,AddressedOriginalWires.vertex,Read.bind_value,AddressedFractionalEntry.vertex_value,
    AddressedCachedSourceInput.vertex_value]
  cases original : EncodedVertexInput.parse source with
  | none => rfl
  | some x =>
    have same := AddressedPlanAmplification.vertex_observe κ mode x.2 tape
    have lifted := congrArg (Option.map (fun value : EncodedVertexSolver.Output x.1 × Bits =>
      (⟨x.1,value⟩ : VertexOutput))) same
    simpa only [Option.map_some,Option.bind_some,Option.map_map,Function.comp_def,observeVertex,
      AddressedFractionalEntry.vertexSpec,finish] using lifted

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (vertex κ mode source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨prepare,preparePaid⟩ := AddressedFractionalEntry.vertex_polynomial
  obtain ⟨round,roundPaid⟩ := AddressedPlanAmplification.vertex_paid
  refine ⟨prepare+round.comp PaidFramedVertexWire.vertexMeasureBound,fun κ mode source tape => ?_⟩
  simp only [eval_add,eval_comp]
  unfold vertex
  apply Read.bind_bound ((preparePaid source).trans (eval_mono _ (Nat.le_add_right _ κ)))
  intro packet stored
  rw [AddressedFractionalEntry.vertex_value] at stored
  cases accepted : EncodedVertexInput.parse source with
  | none => simp only [accepted,Option.map_none,reduceCtorEq] at stored
  | some x =>
    rw [accepted,Option.map_some] at stored
    obtain rfl := Option.some.inj stored
    exact (roundPaid κ mode x.2 tape).trans (eval_mono _ (PaidFramedVertexWire.vertexMeasure_le accepted κ))

theorem vertex_complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (source tape : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩)
    (enough : EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ≤ tape.length) :
    ∃ out used, (vertex κ mode source tape).1 = some ⟨n,out,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ∧
      EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) out := by
  obtain ⟨r,used,reached,rest,within,valid⟩ := AddressedOriginalWires.vertex_complete κ mode D source tape parsed enough
  refine ⟨r.output,used,?_,within,valid⟩
  rw [vertex_value,reached]
  simp only [Option.map_some,observeVertex,Result.observe,rest]

end DirectedFlowCutGap.AddressedPackedVertexWire
