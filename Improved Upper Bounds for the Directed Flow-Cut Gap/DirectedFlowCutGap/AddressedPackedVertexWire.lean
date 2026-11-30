import DirectedFlowCutGap.AddressedFractionalWires
import DirectedFlowCutGap.AddressedPlanAmplification
import DirectedFlowCutGap.PaidFramedVertexCost

/-! Start with the original vertex source and run the addressed fractional
cover, packed rounding and amplification on the literal random tape. -/
namespace DirectedFlowCutGap.AddressedPackedVertexWire

open BinaryArithmetic Polynomial
open PhysicalCoverAccess (Read)
open AddressedVertexRounding (Runner)
open PhysicalAmplifiedVertexSolver (Result)
open AddressedFractionalWires (VertexOutput observeVertex)
open PhysicalIntegerRoundingCost (eval_mono)

private def finishUsing (round : Runner) (κ : ℕ) (mode : ChargedVertexModes.Mode) (tape : Bits)
    (prepared : Σ n, AddressedFractionalEntry.VertexData n) : Read VertexOutput :=
  let ran := AddressedPlanAmplification.vertexWithRounding round κ mode prepared.2.1 prepared.2.2 tape
  (ran.1.map (fun result => ⟨prepared.1,result.observe⟩),ran.2)

def vertexUsing (round : Runner) (prepare : Bits → Read (Σ n, AddressedFractionalEntry.VertexData n))
    (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read VertexOutput :=
  prepare source >>= finishUsing round κ mode tape

def vertexWith (prepare : Bits → Read (Σ n, AddressedFractionalEntry.VertexData n))
    (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read VertexOutput :=
  vertexUsing AddressedVertexRounding.run prepare κ mode source tape

def vertex (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read VertexOutput :=
  vertexWith AddressedFractionalEntry.vertex κ mode source tape

theorem vertexUsing_value (round : Runner) (roundSound : Runner.Sound round)
    (prepare : Bits → Read (Σ n, AddressedFractionalEntry.VertexData n))
    (sound : ∀ source, (prepare source).1 = (EncodedVertexInput.parse source).map AddressedFractionalEntry.vertexSpec)
    (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (vertexUsing round prepare κ mode source tape).1 = (AddressedOriginalWires.vertex κ mode source tape).1.map observeVertex := by
  simp only [vertexUsing,AddressedOriginalWires.vertex,Read.bind_value,sound,
    AddressedCachedSourceInput.vertex_value]
  cases original : EncodedVertexInput.parse source with
  | none => rfl
  | some x =>
    have same := AddressedPlanAmplification.vertexWithRounding_observe round roundSound κ mode x.2 tape
    have lifted := congrArg (Option.map (fun value : EncodedVertexSolver.Output x.1 × Bits =>
      (⟨x.1,value⟩ : VertexOutput))) same
    simpa only [Option.map_some,Option.bind_some,Option.map_map,Function.comp_def,observeVertex,
      AddressedFractionalEntry.vertexSpec,finishUsing] using lifted

theorem vertexWith_value (prepare : Bits → Read (Σ n, AddressedFractionalEntry.VertexData n))
    (sound : ∀ source, (prepare source).1 = (EncodedVertexInput.parse source).map AddressedFractionalEntry.vertexSpec)
    (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (vertexWith prepare κ mode source tape).1 = (AddressedOriginalWires.vertex κ mode source tape).1.map observeVertex :=
  vertexUsing_value AddressedVertexRounding.run AddressedVertexRounding.run_observe prepare sound κ mode source tape

theorem vertex_value (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (vertex κ mode source tape).1 = (AddressedOriginalWires.vertex κ mode source tape).1.map observeVertex :=
  vertexWith_value AddressedFractionalEntry.vertex AddressedFractionalEntry.vertex_value κ mode source tape

theorem vertexUsing_polynomial (round : Runner) (roundAccounted : Runner.Accounted round)
    (roundBounded : Runner.PolynomialWork round) (entry : Bits → Read (Σ n, AddressedFractionalEntry.VertexData n))
    (sound : ∀ source, (entry source).1 = (EncodedVertexInput.parse source).map AddressedFractionalEntry.vertexSpec)
    (metered : ∃ p : Polynomial ℕ, ∀ source : Bits, (entry source).2 ≤ p.eval source.length) :
    ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
      (vertexUsing round entry κ mode source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨prepare,preparePaid⟩ := metered
  obtain ⟨roundWork,roundPaid⟩ := AddressedPlanAmplification.vertexWithRounding_paid round roundAccounted roundBounded
  refine ⟨prepare+roundWork.comp PaidFramedVertexWire.vertexMeasureBound,fun κ mode source tape => ?_⟩
  simp only [eval_add,eval_comp]
  unfold vertexUsing
  apply Read.bind_bound ((preparePaid source).trans (eval_mono _ (Nat.le_add_right _ κ)))
  intro packet stored
  rw [sound] at stored
  cases accepted : EncodedVertexInput.parse source with
  | none => simp only [accepted,Option.map_none,reduceCtorEq] at stored
  | some x =>
    rw [accepted,Option.map_some] at stored
    obtain rfl := Option.some.inj stored
    exact (roundPaid κ mode x.2 tape).trans (eval_mono _ (PaidFramedVertexWire.vertexMeasure_le accepted κ))

theorem vertexWith_polynomial (entry : Bits → Read (Σ n, AddressedFractionalEntry.VertexData n))
    (sound : ∀ source, (entry source).1 = (EncodedVertexInput.parse source).map AddressedFractionalEntry.vertexSpec)
    (metered : ∃ p : Polynomial ℕ, ∀ source : Bits, (entry source).2 ≤ p.eval source.length) :
    ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
      (vertexWith entry κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  vertexUsing_polynomial AddressedVertexRounding.run AddressedVertexRounding.result_paid AddressedVertexRounding.polynomial_bound
    entry sound metered

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (vertex κ mode source tape).2 ≤ p.eval (source.length+κ) :=
  vertexWith_polynomial AddressedFractionalEntry.vertex AddressedFractionalEntry.vertex_value
    AddressedFractionalEntry.vertex_polynomial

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
