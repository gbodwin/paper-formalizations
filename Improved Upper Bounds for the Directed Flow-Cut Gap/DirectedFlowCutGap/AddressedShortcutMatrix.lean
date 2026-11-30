import DirectedFlowCutGap.ClosedShortcutMatrix
import DirectedFlowCutGap.AddressedClosedBooleanMatrix

/-! Each admitted pivot reads the preceding Boolean table through actual
addressed heap lookups. An addressed read also supplies the final cells
whose diagonal is cleared by the closure controller. -/
namespace DirectedFlowCutGap.AddressedShortcutMatrix

open EncodedShortcutReachability (Input)
open RetainedGridState (PairFlags)
open ImmutableReferenceSimulation (BitState)
open ClosedShortcutMatrix (Storage runUsing runUsingFlags budgetWithStorage budgetWithFlags)
open AddressedClosedBooleanMatrix (pack read packBudget readBudget)

private def storage : Storage := ⟨BitState 1,fun table => pack table [],read⟩

private theorem storage_sound : storage.Sound := fun table s t =>
  AddressedClosedBooleanMatrix.read_value table [] s t

private theorem storage_paid : storage.Paid (fun m => packBudget m) (fun m => readBudget m) :=
  ⟨fun table => AddressedClosedBooleanMatrix.pack_paid table [],
   fun table s t => AddressedClosedBooleanMatrix.read_paid table [] s t⟩

def run {m : ℕ} (D : Input m) : PairFlags m × ℕ := runUsing storage D

theorem run_value {m : ℕ} (D : Input m) : (run D).1=D.materialize.adjacency :=
  ClosedShortcutMatrix.runUsing_value storage storage_sound D

theorem run_matches {m : ℕ} (D : Input m) : (run D).1=(ClosedShortcutMatrix.run D).1 :=
  (run_value D).trans (ClosedShortcutMatrix.run_value D).symm

def budget {R : Type*} [Semiring R] (m : R) : R := budgetWithStorage m (packBudget m) (readBudget m)

theorem run_paid {m : ℕ} (D : Input m) : (run D).2 ≤ budget m :=
  ClosedShortcutMatrix.runUsing_paid storage storage_paid D

theorem budget_mono {m n : ℕ} (fit : m ≤ n) : budget m ≤ budget n :=
  ClosedShortcutMatrix.budgetWithStorage_mono fit
    (AddressedClosedBooleanMatrix.packBudget_mono fit) (AddressedClosedBooleanMatrix.readBudget_mono fit)

theorem budget_eval (m : Polynomial ℕ) (x : ℕ) : (budget m).eval x=budget (m.eval x) := by
  simp only [budget,ClosedShortcutMatrix.budgetWithStorage_eval,AddressedClosedBooleanMatrix.packBudget_eval,
    AddressedClosedBooleanMatrix.readBudget_eval]

def runWithAddressedFlags {m : ℕ} (D : Input m) : PairFlags m × ℕ :=
  let flags := AddressedFlagVector.pack D.removed []
  let closure := runUsingFlags storage D (AddressedFlagVector.read flags.1)
  (closure.1,flags.2+closure.2+4)

private def retainedStorage : Storage :=
  ⟨CachedReferenceExecution.FastState 1,fun table => AddressedClosedBooleanMatrix.packRetained table [],
    AddressedClosedBooleanMatrix.readRetained⟩

private theorem retainedStorage_eq {m : ℕ} (D : Input m) (flags : ClosedShortcutMatrix.FlagReader m) :
    runUsingFlags retainedStorage D flags=runUsingFlags storage D flags :=
  ClosedShortcutMatrix.runUsingFlags_storage_eq storage retainedStorage D flags
    (fun table => AddressedClosedBooleanMatrix.packRetained_fee table [])
    (fun table s t => AddressedClosedBooleanMatrix.readRetained_pack table [] s t)

private def runRetained {m : ℕ} (D : Input m) : PairFlags m × ℕ := runUsing retainedStorage D

@[csimp] theorem run_compiler_eq : @run = @runRetained := by
  funext m D
  exact (retainedStorage_eq D (BinaryVectorAccess.read D.removed)).symm

private def runFlagsRetained {m : ℕ} (D : Input m) : PairFlags m × ℕ :=
  let flags := AddressedFlagVector.packRetained D.removed []
  let closure := runUsingFlags retainedStorage D (AddressedFlagVector.readRetained flags.1)
  (closure.1,flags.2+closure.2+4)

/-- Keep the physical matrix and pivot flags in one retained representation per
phase. Every addressed lookup, return value, and recorded charge is identical. -/
@[csimp] theorem runWithAddressedFlags_compiler_eq : @runWithAddressedFlags = @runFlagsRetained := by
  funext m D
  have same : AddressedFlagVector.readRetained (n := m) (AddressedFlagVector.packRetained D.removed []).1 =
      AddressedFlagVector.read (n := m) (AddressedFlagVector.pack D.removed []).1 :=
    funext (AddressedFlagVector.readRetained_pack D.removed [])
  simp only [runWithAddressedFlags,runFlagsRetained,same,AddressedFlagVector.packRetained_fee,retainedStorage_eq]

def addressedFlagsBudget {R : Type*} [Semiring R] (m : R) : R :=
  AddressedFlagVector.packBudget m+budgetWithFlags m (packBudget m) (readBudget m)
    (AddressedFlagVector.readBudget m)+4

theorem runWithAddressedFlags_matches {m : ℕ} (D : Input m) :
    (runWithAddressedFlags D).1=(ClosedShortcutMatrix.run D).1 := by
  rw [ClosedShortcutMatrix.run_value]
  exact ClosedShortcutMatrix.runUsingFlags_value storage storage_sound D _
    (AddressedFlagVector.read_value D.removed [])

theorem runWithAddressedFlags_paid {m : ℕ} (D : Input m) :
    (runWithAddressedFlags D).2 ≤ addressedFlagsBudget m := by
  have packFee := AddressedFlagVector.pack_paid D.removed []
  have advance := ClosedShortcutMatrix.runUsingFlags_paid storage storage_paid D _
    (AddressedFlagVector.read_paid D.removed [])
  exact Nat.add_le_add_right (Nat.add_le_add packFee advance) 4

theorem addressedFlagsBudget_mono {m n : ℕ} (fit : m ≤ n) : addressedFlagsBudget m ≤ addressedFlagsBudget n := by
  have table := ClosedShortcutMatrix.budgetWithFlags_mono fit (AddressedClosedBooleanMatrix.packBudget_mono fit)
    (AddressedClosedBooleanMatrix.readBudget_mono fit) (AddressedFlagVector.readBudget_mono fit)
  exact Nat.add_le_add_right (Nat.add_le_add (AddressedFlagVector.packBudget_mono fit) table) 4

theorem addressedFlagsBudget_eval (m : Polynomial ℕ) (x : ℕ) :
    (addressedFlagsBudget m).eval x=addressedFlagsBudget (m.eval x) := by
  simp only [addressedFlagsBudget,ClosedShortcutMatrix.budgetWithFlags_eval,AddressedClosedBooleanMatrix.packBudget_eval,
    AddressedClosedBooleanMatrix.readBudget_eval,AddressedFlagVector.packBudget_eval,AddressedFlagVector.readBudget_eval,
    Polynomial.eval_add,Polynomial.eval_ofNat]

end DirectedFlowCutGap.AddressedShortcutMatrix
