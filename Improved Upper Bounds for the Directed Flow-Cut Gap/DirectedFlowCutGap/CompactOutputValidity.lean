import DirectedFlowCutGap.CompactPriceLaw

/-! The price guarantee and a separate totality guarantee for each
successfully parsed instance on every sufficiently long tape. -/
namespace DirectedFlowCutGap.CompactOutputValidity
open BinaryArithmetic (Bits)
open CompactPaidFrame (vertex edge)
open Polynomial

def VertexValid : Prop :=
  ∀ {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (source tape : Bits),
    EncodedVertexInput.parse source = some ⟨n,D⟩ →
    PhysicalPairedVertex.tapeBudget κ D ≤ tape.length →
    ∃ frame out used, (vertex κ source tape).1 = some frame ∧
      MeasuredPairedOutputCodec.readVertex frame = some ⟨n,out,tape.drop used⟩ ∧
      used ≤ PhysicalPairedVertex.tapeBudget κ D ∧
      EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) out

def EdgeValid : Prop :=
  ∀ {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (source tape : Bits),
    EncodedEdgeInput.parse source = some ⟨n,D⟩ →
    PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length →
    ∃ frame out used, (edge κ source tape).1 = some frame ∧
      MeasuredPairedOutputCodec.readEdge frame = some ⟨n,out,tape.drop used⟩ ∧
      used ≤ PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) out

theorem valid : VertexValid ∧ EdgeValid := by
  constructor
  · intro n κ D source tape parsed enough
    obtain ⟨out,used,found,len,ok⟩ := AddressedPairedVertex.complete κ D source tape parsed enough
    obtain ⟨frame,eq,read⟩ := Option.bind_eq_some_iff.mp
      ((CompactPaidFrame.outcomes κ source tape).1.trans found)
    exact ⟨frame,out,used,eq,read,len,ok⟩
  · intro n κ D source tape parsed enough
    obtain ⟨out,used,found,len,ok⟩ := AddressedPairedEdge.complete κ D source tape parsed enough
    obtain ⟨frame,eq,read⟩ := Option.bind_eq_some_iff.mp
      ((CompactPaidFrame.outcomes κ source tape).2.trans found)
    exact ⟨frame,out,used,eq,read,len,ok⟩

/-- Both solvers have a common polynomial bound on their recorded work.
For each ε, one common constant controls the probability of exceeding
any comparator on the same draw within each model. -/
theorem paired :
    VertexValid ∧ EdgeValid ∧
    (∃ p : Polynomial ℕ, ∀ κ (source tape : Bits),
      (vertex κ source tape).2 + (edge κ source tape).2 ≤ p.eval (source.length + κ)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      CompactPriceLaw.VertexBound ε C ∧ CompactPriceLaw.EdgeBound ε C := by
  obtain ⟨p,fee⟩ := CompactPaidFrame.paired
  exact ⟨valid.1,valid.2,⟨p,fun κ source tape => (fee κ source tape).2.2⟩,
    CompactPriceLaw.simultaneous⟩

end DirectedFlowCutGap.CompactOutputValidity
