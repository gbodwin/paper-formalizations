import DirectedFlowCutGap.BinarySolverOuterControls
import DirectedFlowCutGap.CandidateEnumeration

/-! The reached setup arithmetic of the original projected solvers has a
recorded bound in the binary widths of the dimension and confidence. -/
namespace DirectedFlowCutGap.BinarySolverSetupWork

open BinaryNaturalOperations (size_le_self)

-- Proof-side expressions for the fee already returned by the two solvers.
private def paddedMachineDimension (n width : ℕ) : ℕ × ℕ :=
  let endpoints := MachineNaturalProduct.runNat 2 n
  let layers := MachineNaturalSum.runNat width 3
  let final := MachineNaturalProduct.runNat endpoints.1 layers.1
  (final.1,endpoints.2+layers.2+final.2)

private def assembledFee (size draw : ℕ → ℕ × ℕ)
    (pad product sum : ℕ → ℕ → ℕ × ℕ) (n κ : ℕ) (useLine : Bool) : ℕ :=
  let count := size n
  let width := max 1 count.1
  let dimension := if useLine then pad n width else (n,0)
  let exponent := product width κ
  let trials := sum exponent.1 1
  let bound := draw dimension.1
  count.2+dimension.2+exponent.2+trials.2+bound.2+12

attribute [local irreducible] MachineNaturalProduct.runNat MachineNaturalSum.runNat in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem paddedMachine_bit_work (n width cap : ℕ) (room : n.size+width+5 ≤ cap) :
    let padded := paddedMachineDimension n width
    padded.1.size ≤ cap ∧ padded.2 ≤
      2*MachineNaturalProduct.naturalBudget cap+MachineNaturalSum.naturalBudget cap := by
  let first := MachineNaturalProduct.runNat 2 n
  let second := MachineNaturalSum.runNat width 3
  let padded := MachineNaturalProduct.runNat first.1 second.1
  obtain ⟨firstValue,firstFee⟩ := MachineNaturalProduct.runNat_spec 2 n
  obtain ⟨secondValue,secondFee⟩ := MachineNaturalSum.runNat_spec width 3
  obtain ⟨finalValue,finalFee⟩ := MachineNaturalProduct.runNat_spec first.1 second.1
  have firstWidth : (2 : ℕ).size+n.size ≤ cap := by
    have := size_le_self 2
    omega
  have secondWidth : width.size+(3 : ℕ).size ≤ cap := by
    have := size_le_self width
    have := size_le_self 3
    omega
  have finalWidth : first.1.size+second.1.size ≤ cap := by
    change first.1 = 2*n at firstValue
    change second.1 = width+3 at secondValue
    rw [firstValue,secondValue]
    have := CandidateEnumeration.size_mul_le 2 n
    have := size_le_self 2
    have := size_le_self (width+3)
    omega
  have finalSize : padded.1.size ≤ cap :=
    (congrArg Nat.size finalValue).trans_le
      ((CandidateEnumeration.size_mul_le first.1 second.1).trans finalWidth)
  have firstPaid := firstFee.trans (MachineNaturalProduct.naturalBudget_mono firstWidth)
  have secondPaid := secondFee.trans (MachineNaturalSum.naturalBudget_mono secondWidth)
  have finalPaid := finalFee.trans (MachineNaturalProduct.naturalBudget_mono finalWidth)
  change first.2 ≤ MachineNaturalProduct.naturalBudget cap at firstPaid
  change second.2 ≤ MachineNaturalSum.naturalBudget cap at secondPaid
  change padded.2 ≤ MachineNaturalProduct.naturalBudget cap at finalPaid
  unfold paddedMachineDimension
  change padded.1.size ≤ cap ∧ first.2+second.2+padded.2 ≤
    2*MachineNaturalProduct.naturalBudget cap+MachineNaturalSum.naturalBudget cap
  exact ⟨finalSize,by omega⟩

def widthBudget {R : Type*} [Semiring R] (inputWidth : R) : R :=
  let cap := 2*(inputWidth+8)
  MachineNaturalSize.naturalBudget cap+3*MachineNaturalProduct.naturalBudget cap+
    2*MachineNaturalSum.naturalBudget cap+MachineRoundDrawBound.naturalBudget cap+12

open Polynomial in
theorem widthBudget_eval (w : Polynomial ℕ) (x : ℕ) :
    (widthBudget w).eval x = widthBudget (w.eval x) := by
  simp only [widthBudget,MachineNaturalSize.naturalBudget_eval,MachineNaturalProduct.naturalBudget_eval,
    MachineNaturalSum.naturalBudget_eval,MachineRoundDrawBound.naturalBudget_eval,eval_add,eval_mul,eval_ofNat]

private theorem assembledFee_bit_work (size draw : ℕ → ℕ × ℕ)
    (pad product sum : ℕ → ℕ → ℕ × ℕ)
    (sizeSpec : ∀ n, (size n).1 = n.size ∧ (size n).2 ≤ MachineNaturalSize.naturalBudget n.size)
    (padSpec : ∀ n width cap, n.size+width+5 ≤ cap →
      (pad n width).1.size ≤ cap ∧ (pad n width).2 ≤
        2*MachineNaturalProduct.naturalBudget cap+MachineNaturalSum.naturalBudget cap)
    (productSpec : ∀ a b, (product a b).1 = a*b ∧
      (product a b).2 ≤ MachineNaturalProduct.naturalBudget (a.size+b.size))
    (sumPaid : ∀ a b, (sum a b).2 ≤ MachineNaturalSum.naturalBudget (a.size+b.size))
    (drawPaid : ∀ n, (draw n).2 ≤ MachineRoundDrawBound.naturalBudget n.size)
    (n κ : ℕ) (useLine : Bool) :
    assembledFee size draw pad product sum n κ useLine ≤ widthBudget (n.size+κ.size) := by
  let cap := 2*(n.size+κ.size+8)
  let count := size n
  let width := max 1 n.size
  let dimension := if useLine then pad n width else (n,0)
  let exponent := product width κ
  let trials := sum exponent.1 1
  let bound := draw dimension.1
  have widthValue : max 1 (size n).1 = width := congrArg (max 1) (sizeSpec n).1
  have widthBound : width ≤ n.size+1 := max_le (by omega) (Nat.le_succ _)
  have sizeBound : n.size ≤ cap := by dsimp only [cap]; omega
  have dimRoom : n.size+width+5 ≤ cap := by dsimp only [cap]; omega
  have smallDim : dimension.1.size ≤ cap ∧ dimension.2 ≤
      2*MachineNaturalProduct.naturalBudget cap+MachineNaturalSum.naturalBudget cap := by
    cases useLine
    · exact ⟨sizeBound,Nat.zero_le _⟩
    · exact padSpec n width cap dimRoom
  have expWidth : width.size+κ.size+1 ≤ cap := by
    have := size_le_self width
    dsimp only [cap]
    omega
  have trialWidth : exponent.1.size+(1 : ℕ).size ≤ cap := by
    have expValue : exponent.1 = width*κ := (productSpec width κ).1
    rw [expValue]
    have := CandidateEnumeration.size_mul_le width κ
    have := size_le_self 1
    omega
  have sizePaid := (sizeSpec n).2.trans (MachineNaturalSize.naturalBudget_mono sizeBound)
  have expPaid := (productSpec width κ).2.trans
    (MachineNaturalProduct.naturalBudget_mono (Nat.le_of_succ_le expWidth))
  have trialPaid := (sumPaid exponent.1 1).trans (MachineNaturalSum.naturalBudget_mono trialWidth)
  have boundPaid := (drawPaid dimension.1).trans (MachineRoundDrawBound.naturalBudget_mono smallDim.1)
  change count.2 ≤ MachineNaturalSize.naturalBudget cap at sizePaid
  change exponent.2 ≤ MachineNaturalProduct.naturalBudget cap at expPaid
  change trials.2 ≤ MachineNaturalSum.naturalBudget cap at trialPaid
  change bound.2 ≤ MachineRoundDrawBound.naturalBudget cap at boundPaid
  have dimPaid := smallDim.2
  simp only [assembledFee,widthValue,widthBudget]
  change count.2+dimension.2+exponent.2+trials.2+bound.2+12 ≤
    MachineNaturalSize.naturalBudget cap+3*MachineNaturalProduct.naturalBudget cap+
      2*MachineNaturalSum.naturalBudget cap+MachineRoundDrawBound.naturalBudget cap+12
  omega

private theorem setupFee_paid (n κ : ℕ) (useLine : Bool) :
    assembledFee MachineNaturalSize.runNat MachineRoundDrawBound.runNat paddedMachineDimension
      MachineNaturalProduct.runNat MachineNaturalSum.runNat n κ useLine ≤ widthBudget (n.size+κ.size) :=
  assembledFee_bit_work MachineNaturalSize.runNat MachineRoundDrawBound.runNat paddedMachineDimension
    MachineNaturalProduct.runNat MachineNaturalSum.runNat MachineNaturalSize.runNat_spec paddedMachine_bit_work
    MachineNaturalProduct.runNat_spec (fun a b => (MachineNaturalSum.runNat_spec a b).2)
    (fun d => (MachineRoundDrawBound.runNat_spec d).2) n κ useLine

theorem vertex_paid (n κ : ℕ) :
    (BinarySolverOuterControls.vertexWithMachineArithmetic n κ).paid ≤ widthBudget (n.size+κ.size) :=
  setupFee_paid n κ false

theorem edge_paid (n κ : ℕ) :
    (BinarySolverOuterControls.edgeWithMachineArithmetic n κ).paid ≤ widthBudget (n.size+κ.size) :=
  setupFee_paid n κ true

end DirectedFlowCutGap.BinarySolverSetupWork
