import DirectedFlowCutGap.ClosedShortcutMatrix
import DirectedFlowCutGap.AddressedClosedBooleanMatrix

/-! Each admitted pivot reads the preceding Boolean table through actual
addressed heap lookups. An addressed read also supplies the final cells
whose diagonal is cleared by the closure controller. -/
namespace DirectedFlowCutGap.AddressedShortcutMatrix

open EncodedShortcutReachability (Input)
open RetainedGridState (PairFlags)
open ImmutableReferenceSimulation (BitState)
open ClosedShortcutMatrix (Storage runUsing budgetWithStorage)
open AddressedClosedBooleanMatrix (pack read packBudget readBudget)

private def storage : Storage := ⟨BitState 1,fun table => pack table [],read⟩

private theorem storage_sound : storage.Sound := fun table s t =>
  AddressedClosedBooleanMatrix.read_value table [] s t

def run {m : ℕ} (D : Input m) : PairFlags m × ℕ := runUsing storage D

theorem run_value {m : ℕ} (D : Input m) : (run D).1=D.materialize.adjacency :=
  ClosedShortcutMatrix.runUsing_value storage storage_sound D

theorem run_matches {m : ℕ} (D : Input m) : (run D).1=(ClosedShortcutMatrix.run D).1 :=
  (run_value D).trans (ClosedShortcutMatrix.run_value D).symm

def budget {R : Type*} [Semiring R] (m : R) : R := budgetWithStorage m (packBudget m) (readBudget m)

theorem run_paid {m : ℕ} (D : Input m) : (run D).2 ≤ budget m :=
  ClosedShortcutMatrix.runUsing_paid storage
    ⟨fun table => AddressedClosedBooleanMatrix.pack_paid table [],
     fun table s t => AddressedClosedBooleanMatrix.read_paid table [] s t⟩ D

theorem budget_mono {m n : ℕ} (fit : m ≤ n) : budget m ≤ budget n :=
  ClosedShortcutMatrix.budgetWithStorage_mono fit
    (AddressedClosedBooleanMatrix.packBudget_mono fit) (AddressedClosedBooleanMatrix.readBudget_mono fit)

theorem budget_eval (m : Polynomial ℕ) (x : ℕ) : (budget m).eval x=budget (m.eval x) := by
  simp only [budget,ClosedShortcutMatrix.budgetWithStorage_eval,AddressedClosedBooleanMatrix.packBudget_eval,
    AddressedClosedBooleanMatrix.readBudget_eval]

end DirectedFlowCutGap.AddressedShortcutMatrix
