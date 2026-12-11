import DirectedFlowCutGap.MachineNaturalMaximum
import DirectedFlowCutGap.BinarySolverSetupWork

/-! Move the width clamp in the original solver setup to the fixed
addressed maximum, preserving the prior arithmetic and its recorded fees. -/
namespace DirectedFlowCutGap.MachineSolverClampedControls

open BinarySolverOuterControls (Controls vertexWithMachineArithmetic edgeWithMachineArithmetic)

private def padded (n width : ℕ) : ℕ × ℕ :=
  let endpoints := MachineNaturalProduct.runNat 2 n
  let layers := MachineNaturalSum.runNat width 3
  let product := MachineNaturalProduct.runNat endpoints.1 layers.1
  (product.1,endpoints.2+layers.2+product.2)

private def assemble (n κ : ℕ) (useLine : Bool) (raw : ℕ × ℕ) (width : ℕ) : Controls :=
  let dimension := if useLine then padded n width else (n,0)
  let exponent := MachineNaturalProduct.runNat width κ
  let trials := MachineNaturalSum.runNat exponent.1 1
  let draws := MachineRoundDrawBound.runNat dimension.1
  ⟨draws.1,exponent.1,trials.1,raw.2+dimension.2+exponent.2+trials.2+draws.2+12⟩

private def prepare (n κ : ℕ) (useLine : Bool) : Controls :=
  let raw := MachineNaturalSize.runNat n
  let clamp := MachineNaturalMaximum.runNat 1 raw.1
  let controls := assemble n κ useLine raw clamp.1
  {controls with paid := controls.paid+clamp.2}

def vertex (n κ : ℕ) : Controls := prepare n κ false

def edge (n κ : ℕ) : Controls := prepare n κ true

private theorem prepare_value (n κ : ℕ) (useLine : Bool) :
    let prior := if useLine then edgeWithMachineArithmetic n κ else vertexWithMachineArithmetic n κ
    let clamp := MachineNaturalMaximum.runNat 1 (MachineNaturalSize.runNat n).1
    prepare n κ useLine = {prior with paid := prior.paid+clamp.2} := by
  let raw := MachineNaturalSize.runNat n
  have width : (MachineNaturalMaximum.runNat 1 raw.1).1 = max 1 raw.1 :=
    (MachineNaturalMaximum.runNat_spec 1 raw.1).1
  change {assemble n κ useLine raw (MachineNaturalMaximum.runNat 1 raw.1).1 with
      paid := (assemble n κ useLine raw (MachineNaturalMaximum.runNat 1 raw.1).1).paid +
        (MachineNaturalMaximum.runNat 1 raw.1).2} = _
  rw [width]
  cases useLine <;> rfl

theorem vertex_value (n κ : ℕ) :
    let prior := vertexWithMachineArithmetic n κ
    vertex n κ = {prior with paid := prior.paid +
      (MachineNaturalMaximum.runNat 1 (MachineNaturalSize.runNat n).1).2} := prepare_value n κ false

theorem edge_value (n κ : ℕ) :
    let prior := edgeWithMachineArithmetic n κ
    edge n κ = {prior with paid := prior.paid +
      (MachineNaturalMaximum.runNat 1 (MachineNaturalSize.runNat n).1).2} := prepare_value n κ true

def budget {R : Type*} [Semiring R] (width : R) : R :=
  BinarySolverSetupWork.widthBudget width+MachineNaturalMaximum.naturalBudget (1+width)

open Polynomial in
theorem budget_eval (width : Polynomial ℕ) (x : ℕ) :
    (budget width).eval x = budget (width.eval x) := by
  simp only [budget,eval_add,eval_one,BinarySolverSetupWork.widthBudget_eval,MachineNaturalMaximum.naturalBudget_eval]

private theorem clamp_paid (n κ : ℕ) :
    (MachineNaturalMaximum.runNat 1 (MachineNaturalSize.runNat n).1).2 ≤
      MachineNaturalMaximum.naturalBudget (1+(n.size+κ.size)) := by
  apply (MachineNaturalMaximum.runNat_spec 1 _).2.trans
  apply MachineNaturalMaximum.naturalBudget_mono
  rw [(MachineNaturalSize.runNat_spec n).1]
  have width := BinaryNaturalOperations.size_le_self n.size
  change 1+n.size.size ≤ 1+(n.size+κ.size)
  omega

theorem vertex_paid (n κ : ℕ) : (vertex n κ).paid ≤ budget (n.size+κ.size) := by
  rw [vertex_value]
  exact Nat.add_le_add (BinarySolverSetupWork.vertex_paid n κ) (clamp_paid n κ)

theorem edge_paid (n κ : ℕ) : (edge n κ).paid ≤ budget (n.size+κ.size) := by
  rw [edge_value]
  exact Nat.add_le_add (BinarySolverSetupWork.edge_paid n κ) (clamp_paid n κ)

end DirectedFlowCutGap.MachineSolverClampedControls
