import DirectedFlowCutGap.FallbackMeasuredBankLayout
import DirectedFlowCutGap.MeasuredFallbackMassBackend

/-! Pack the two record banks in the measured mass reader. Each scan
constructs exactly the banks used by its binary row and cell reads. -/
namespace DirectedFlowCutGap.MeasuredFallbackPackedBanks

open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open FallbackMeasuredBankLayout (pack)
open MeasuredFallbackCheckedMass (Result)
open MeasuredFallbackMassBackend (Backend)

def build {n : Nat} (A : Adjacency n) (w : Weights n) : Result :=
  let adjacency := pack A
  let weights := pack w
  let found := MeasuredFallbackAddressedMass.buildFrom (n := n) adjacency.1 weights.1
  { found with addressWork := adjacency.2+weights.2+found.addressWork }

theorem build_refines {n : Nat} (A : Adjacency n) (w : Weights n) :
    let old := MeasuredFallbackAddressedMass.build A w
    build A w = { old with addressWork := 2*FallbackMeasuredBankLayout.budget n n+old.addressWork } := by
  simp only [build,FallbackMeasuredBankLayout.pack_spec,MeasuredFallbackAddressedMass.build,two_mul]

theorem build_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    let result := build A w
    (result.mass,result.arithmeticWork) = MeasuredUnitBudgetPreparation.arcMass A w := by
  rw [build_refines]
  exact MeasuredFallbackAddressedMass.build_value A w

def budget (n width : Nat) : Nat :=
  2*FallbackMeasuredBankLayout.budget n n+MeasuredFallbackAddressedMass.budget n width

theorem build_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (size : n.size ≤ width) :
    (build A w).addressWork ≤ budget n width := by
  rw [build_refines]
  exact Nat.add_le_add_left (MeasuredFallbackAddressedMass.build_paid A w size) _

theorem budget_mono {n m width wider : Nat} (vertices : n ≤ m) (fit : width ≤ wider) :
    budget n width ≤ budget m wider := by
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (FallbackMeasuredBankLayout.budget_mono vertices vertices))
    (MeasuredFallbackAddressedMass.budget_mono vertices fit)

def backend : Backend :=
  ⟨build,budget,build_value,build_paid,budget_mono⟩

end DirectedFlowCutGap.MeasuredFallbackPackedBanks
