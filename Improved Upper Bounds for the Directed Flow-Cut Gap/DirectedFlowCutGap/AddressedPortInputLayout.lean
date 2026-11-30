import DirectedFlowCutGap.ClosedPortInputLayout
import DirectedFlowCutGap.AddressedClosedBooleanMatrix

/-! Store original adjacency and low-core flags in addressed tries before
constructing the port graph. -/
namespace DirectedFlowCutGap.AddressedPortInputLayout

open EncodedUnitCostReplication (Input)
open RetainedGridState (Flags)
open ClosedPortInputLayout (runWithReaders budgetWithReaders)
open Polynomial

def run {n : ℕ} (D : Input n) (low : Flags n) : EncodedShortcutReachability.Input (3*n) × ℕ :=
  let arcs := AddressedClosedBooleanMatrix.pack D.adjacency []
  let flags := AddressedFlagVector.pack low []
  runWithReaders (AddressedClosedBooleanMatrix.read arcs.1) (AddressedFlagVector.read flags.1) arcs.2 flags.2

private def runRetained {n : ℕ} (D : Input n) (low : Flags n) :
    EncodedShortcutReachability.Input (3*n) × ℕ :=
  let arcs := AddressedClosedBooleanMatrix.packRetained D.adjacency []
  let flags := AddressedFlagVector.packRetained low []
  runWithReaders (AddressedClosedBooleanMatrix.readRetained arcs.1)
    (AddressedFlagVector.readRetained flags.1) arcs.2 flags.2

@[csimp] theorem run_compiler_eq : @run = @runRetained := by
  funext n D low
  have arcs : AddressedClosedBooleanMatrix.readRetained (m := n) (AddressedClosedBooleanMatrix.packRetained D.adjacency []).1 =
      AddressedClosedBooleanMatrix.read (m := n) (AddressedClosedBooleanMatrix.pack D.adjacency []).1 := by
    funext s t
    exact AddressedClosedBooleanMatrix.readRetained_pack D.adjacency [] s t
  have flags : AddressedFlagVector.readRetained (n := n) (AddressedFlagVector.packRetained low []).1 =
      AddressedFlagVector.read (n := n) (AddressedFlagVector.pack low []).1 :=
    funext (AddressedFlagVector.readRetained_pack low [])
  simp only [run,runRetained,arcs,flags,AddressedClosedBooleanMatrix.packRetained_fee,
    AddressedFlagVector.packRetained_fee]

theorem run_value {n : ℕ} (D : Input n) (low : Flags n) :
    (run D low).1=(ClosedPortInputLayout.run D low).1 := by
  rw [ClosedPortInputLayout.run_value]
  exact ClosedPortInputLayout.runWithReaders_value D low _ _ _ _
    (AddressedClosedBooleanMatrix.read_value D.adjacency []) (AddressedFlagVector.read_value low [])

def budget {R : Type*} [Semiring R] (n : R) : R :=
  budgetWithReaders n (AddressedClosedBooleanMatrix.packBudget n) (AddressedClosedBooleanMatrix.readBudget n)
    (AddressedFlagVector.packBudget n) (AddressedFlagVector.readBudget n)

theorem run_paid {n : ℕ} (D : Input n) (low : Flags n) : (run D low).2 ≤ budget n :=
  ClosedPortInputLayout.runWithReaders_paid _ _ (AddressedClosedBooleanMatrix.pack_paid D.adjacency [])
    (AddressedFlagVector.pack_paid low []) (AddressedClosedBooleanMatrix.read_paid D.adjacency [])
    (AddressedFlagVector.read_paid low [])

theorem budget_mono {n m : ℕ} (fit : n ≤ m) : budget n ≤ budget m :=
  ClosedPortInputLayout.budgetWithReaders_mono fit (AddressedClosedBooleanMatrix.packBudget_mono fit)
    (AddressedClosedBooleanMatrix.readBudget_mono fit) (AddressedFlagVector.packBudget_mono fit)
    (AddressedFlagVector.readBudget_mono fit)

theorem budget_eval (n : Polynomial ℕ) (x : ℕ) : (budget n).eval x=budget (n.eval x) := by
  simp only [budget,ClosedPortInputLayout.budgetWithReaders_eval,AddressedClosedBooleanMatrix.packBudget_eval,
    AddressedClosedBooleanMatrix.readBudget_eval,AddressedFlagVector.packBudget_eval,AddressedFlagVector.readBudget_eval]

end DirectedFlowCutGap.AddressedPortInputLayout
