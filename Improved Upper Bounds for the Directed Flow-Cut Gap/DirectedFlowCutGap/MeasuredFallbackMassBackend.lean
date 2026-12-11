import DirectedFlowCutGap.MeasuredFallbackAddressedMass

/-! Share the fallback's exact mass use across its checked-vector and
binary-record readers. The guarantee compares stored fractions, including
their encoding, and keeps the address ledger separate. -/
namespace DirectedFlowCutGap.MeasuredFallbackMassBackend

open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredFallbackCheckedMass (Result)

structure Backend where
  build : {n : Nat} → Adjacency n → Weights n → Result
  budget : Nat → Nat → Nat
  exactValue : ∀ {n : Nat} (A : Adjacency n) (w : Weights n),
    let result := build A w
    (result.mass,result.arithmeticWork) = MeasuredUnitBudgetPreparation.arcMass A w
  paid : ∀ {n width : Nat} (A : Adjacency n) (w : Weights n),
    n.size ≤ width → (build A w).addressWork ≤ budget n width
  budgetMono : ∀ {n m width wider : Nat}, n ≤ m → width ≤ wider → budget n width ≤ budget m wider

def checked : Backend :=
  ⟨MeasuredFallbackCheckedMass.build,MeasuredFallbackCheckedMass.budget,
    MeasuredFallbackCheckedMass.build_value,MeasuredFallbackCheckedMass.build_paid,
    MeasuredFallbackCheckedMass.budget_mono⟩

def bitAddressed : Backend :=
  ⟨MeasuredFallbackAddressedMass.build,MeasuredFallbackAddressedMass.budget,
    MeasuredFallbackAddressedMass.build_value,MeasuredFallbackAddressedMass.build_paid,
    MeasuredFallbackAddressedMass.budget_mono⟩

end DirectedFlowCutGap.MeasuredFallbackMassBackend
