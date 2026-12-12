import DirectedFlowCutGap.AddressedShortcutMatrix
import DirectedFlowCutGap.EncodedRoundingInput
import DirectedFlowCutGap.EncodedArrayStorage

/-! Store each immutable Boolean row in its own addressed trie. The
closure controller keeps the same graph and pivot semantics. The fee
includes the modeled row-bank access and the addressed read in the row. -/
namespace DirectedFlowCutGap.AddressedClosureRows

open ClosedShortcutMatrix (Storage runUsingFlags budgetWithFlags)
open EncodedShortcutReachability (Input)
open RetainedGridState (PairFlags)

private abbrev Rows := Σ n, Vector (CachedReferenceExecution.FastState 1) n

private def pack {n : ℕ} (table : PairFlags n) : Rows × ℕ :=
  let rows := EncodedRoundingInput.tabulate fun s => AddressedFlagVector.packRetained (table.get s) []
  (⟨n,rows.1⟩,rows.2)

private def read {n : ℕ} (stored : Rows) (s t : Fin n) : Bool × ℕ :=
  if size : stored.1 = n then
    let row := EncodedArrayStorage.readCallback (size ▸ stored.2) s
    let cell := AddressedFlagVector.readRetained row.1 t
    (cell.1,row.2+cell.2+1)
  else (false,1)

private def storage : Storage := ⟨Rows,pack,read⟩

private theorem read_packed {n : ℕ} (table : PairFlags n) (s t : Fin n) :
    read (pack table).1 s t =
      let cell := AddressedFlagVector.read (AddressedFlagVector.pack (table.get s) []).1 t
      (cell.1,7+cell.2+1) := by
  simp only [read,pack,dite_eq_left rfl,EncodedArrayStorage.readCallback,
    EncodedRoundingInput.tabulate_get,AddressedFlagVector.readRetained_pack]

private theorem sound : storage.Sound := by
  intro n table s t
  change (read (pack table).1 s t).1 = _
  rw [read_packed]
  exact AddressedFlagVector.read_value (table.get s) [] t

private def packBudget {R : Type*} [Semiring R] (n : R) : R :=
  n*AddressedFlagVector.packBudget n + (n^2+15*n+2)

private def readBudget {R : Type*} [Semiring R] (n : R) : R :=
  AddressedFlagVector.readBudget n+8

private theorem storage_paid : storage.Paid (fun n => packBudget n) (fun n => readBudget n) := by
  constructor
  · intro n table
    change (pack table).2 ≤ _
    apply EncodedRoundingInput.tabulate_bound
    intro s
    rw [AddressedFlagVector.packRetained_fee]
    exact AddressedFlagVector.pack_paid (table.get s) []
  · intro n table s t
    change (read (pack table).1 s t).2 ≤ _
    rw [read_packed]
    have paid := AddressedFlagVector.read_paid (table.get s) [] t
    change 7+(AddressedFlagVector.read (AddressedFlagVector.pack (table.get s) []).1 t).2+1 ≤
      AddressedFlagVector.readBudget n+8
    omega

def run {n : ℕ} (D : Input n) : PairFlags n × ℕ :=
  let flags := AddressedFlagVector.packRetained D.removed []
  let closure := runUsingFlags storage D (AddressedFlagVector.readRetained flags.1)
  (closure.1,flags.2+closure.2+4)

theorem run_value {n : ℕ} (D : Input n) :
    (run D).1 = D.materialize.adjacency := by
  apply ClosedShortcutMatrix.runUsingFlags_value storage sound D
  intro pivot
  rw [AddressedFlagVector.readRetained_pack]
  exact AddressedFlagVector.read_value D.removed [] pivot

def budget {R : Type*} [Semiring R] (n : R) : R :=
  AddressedFlagVector.packBudget n + budgetWithFlags n (packBudget n) (readBudget n)
    (AddressedFlagVector.readBudget n) + 4

theorem run_paid {n : ℕ} (D : Input n) : (run D).2 ≤ budget n := by
  unfold run budget
  dsimp only
  rw [AddressedFlagVector.packRetained_fee]
  apply Nat.add_le_add_right
  apply Nat.add_le_add (AddressedFlagVector.pack_paid D.removed [])
  apply ClosedShortcutMatrix.runUsingFlags_paid storage storage_paid D
  intro pivot
  rw [AddressedFlagVector.readRetained_pack]
  exact AddressedFlagVector.read_paid D.removed [] pivot

theorem budget_eval (n : Polynomial ℕ) (length : ℕ) :
    (budget n).eval length = budget (n.eval length) := by
  simp only [budget,ClosedShortcutMatrix.budgetWithFlags_eval,packBudget,readBudget,
    AddressedFlagVector.packBudget_eval,AddressedFlagVector.readBudget_eval,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat]

end DirectedFlowCutGap.AddressedClosureRows
