import DirectedFlowCutGap.MachineSolverClampedControls
import DirectedFlowCutGap.ChargedSourceAssembly
import DirectedFlowCutGap.PhysicalIntegerRoundingCost

/-! Compose charged original graph parsing with the addressed setup
controls, retaining the parsed graph for the subsequent solver phase. -/
namespace DirectedFlowCutGap.MachineClampedSourceControls

open BinaryArithmetic (Bits)
open BinarySolverOuterControls (Controls vertexWithMachineArithmetic edgeWithMachineArithmetic)
open PhysicalCoverAccess (Read)
open Polynomial

private def prepare {Input : ℕ → Type} (parse : Read (Σ n, Input n))
    (setup : ℕ → Controls) : Read (Σ n, Input n × Controls) :=
  match parse.1 with
  | none => (none,parse.2)
  | some ⟨n,graph⟩ =>
    let computed := setup n
    (some ⟨n,(graph,computed)⟩,parse.2+computed.paid)

def vertex (κ : ℕ) (source : Bits) : Read (Σ n, BinaryFractionalGuesses.Input n × Controls) :=
  prepare (ChargedSourceAssembly.vertex source) (fun n => MachineSolverClampedControls.vertex n κ)

def edge (κ : ℕ) (source : Bits) : Read (Σ n, EncodedEdgeInput.Input n × Controls) :=
  prepare (ChargedSourceAssembly.edge source) (fun n => MachineSolverClampedControls.edge n κ)

theorem vertex_value (κ : ℕ) (source : Bits) :
    (vertex κ source).1 = (EncodedVertexInput.parse source).map
      (fun ⟨n,D⟩ => ⟨n,(D,{vertexWithMachineArithmetic n κ with paid :=
        (vertexWithMachineArithmetic n κ).paid+
          (MachineNaturalMaximum.runNat 1 (MachineNaturalSize.runNat n).1).2})⟩) := by
  unfold vertex prepare
  rw [ChargedSourceAssembly.vertex_value]
  cases parsed : EncodedVertexInput.parse source with
  | none => rfl
  | some packet =>
    obtain ⟨n,D⟩ := packet
    simp only [Option.map_some,MachineSolverClampedControls.vertex_value]

theorem edge_value (κ : ℕ) (source : Bits) :
    (edge κ source).1 = (EncodedEdgeInput.parse source).map
      (fun ⟨n,D⟩ => ⟨n,(D,{edgeWithMachineArithmetic n κ with paid :=
        (edgeWithMachineArithmetic n κ).paid+
          (MachineNaturalMaximum.runNat 1 (MachineNaturalSize.runNat n).1).2})⟩) := by
  unfold edge prepare
  rw [ChargedSourceAssembly.edge_value]
  cases parsed : EncodedEdgeInput.parse source with
  | none => rfl
  | some packet =>
    obtain ⟨n,D⟩ := packet
    simp only [Option.map_some,MachineSolverClampedControls.edge_value]

private theorem budget_mono {a b : ℕ} (h : a ≤ b) :
    MachineSolverClampedControls.budget a ≤ MachineSolverClampedControls.budget b := by
  have cap : 2*(a+8) ≤ 2*(b+8) := by omega
  have setupWidth : BinarySolverSetupWork.widthBudget a ≤ BinarySolverSetupWork.widthBudget b := by
    unfold BinarySolverSetupWork.widthBudget
    dsimp only
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (MachineNaturalSize.naturalBudget_mono cap)
        (Nat.mul_le_mul_left 3 (MachineNaturalProduct.naturalBudget_mono cap)))
        (Nat.mul_le_mul_left 2 (MachineNaturalSum.naturalBudget_mono cap)))
      (MachineRoundDrawBound.naturalBudget_mono cap)) 12
  exact Nat.add_le_add setupWidth (MachineNaturalMaximum.naturalBudget_mono (Nat.add_le_add_left h 1))

noncomputable def sourceBudget : Polynomial ℕ :=
  ChargedSourceAssembly.parsePolynomial + MachineSolverClampedControls.budget X

private theorem prepare_paid {Input : ℕ → Type} (parse : Read (Σ n, Input n))
    (setup : ℕ → Controls) (κ length : ℕ)
    (parserBound : parse.2 ≤ ChargedSourceAssembly.parseBudget length)
    (fits : ∀ {n : ℕ} {D : Input n}, parse.1 = some ⟨n,D⟩ → n ≤ length)
    (controls : ∀ n, (setup n).paid ≤ MachineSolverClampedControls.budget (n.size+κ.size)) :
    (prepare parse setup).2 ≤ sourceBudget.eval (length+κ) := by
  have parserMono : ChargedSourceAssembly.parsePolynomial.eval length ≤
      ChargedSourceAssembly.parsePolynomial.eval (length+κ) :=
    PhysicalIntegerRoundingCost.eval_mono ChargedSourceAssembly.parsePolynomial (Nat.le_add_right length κ)
  have parseWithin := parserBound.trans ((ChargedSourceAssembly.parsePolynomial_eval length).symm.le.trans parserMono)
  rw [sourceBudget,eval_add,MachineSolverClampedControls.budget_eval,eval_X]
  cases decoded : parse.1 with
  | none =>
    simp only [prepare,decoded]
    exact parseWithin.trans (Nat.le_add_right _ _)
  | some packet =>
    obtain ⟨n,D⟩ := packet
    have dim := (BinaryNaturalOperations.size_le_self n).trans (fits decoded)
    have conf := BinaryNaturalOperations.size_le_self κ
    have paid := (controls n).trans (budget_mono (Nat.add_le_add dim conf))
    simp only [prepare,decoded]
    exact Nat.add_le_add parseWithin paid

/-- Parsing failure pays only for the parser. On acceptance, the same
decoded graph and the clamped setup share one source-size budget. -/
theorem vertex_paid (κ : ℕ) (source : Bits) : (vertex κ source).2 ≤ sourceBudget.eval (source.length+κ) :=
  prepare_paid (ChargedSourceAssembly.vertex source) _ κ source.length (ChargedSourceAssembly.vertex_paid source)
    (fun decoded => (ChargedSourceAssembly.vertex_dimensions decoded).1)
    (fun n => MachineSolverClampedControls.vertex_paid n κ)

theorem edge_paid (κ : ℕ) (source : Bits) : (edge κ source).2 ≤ sourceBudget.eval (source.length+κ) :=
  prepare_paid (ChargedSourceAssembly.edge source) _ κ source.length (ChargedSourceAssembly.edge_paid source)
    (fun decoded => (ChargedSourceAssembly.edge_dimensions decoded).1)
    (fun n => MachineSolverClampedControls.edge_paid n κ)

end DirectedFlowCutGap.MachineClampedSourceControls
