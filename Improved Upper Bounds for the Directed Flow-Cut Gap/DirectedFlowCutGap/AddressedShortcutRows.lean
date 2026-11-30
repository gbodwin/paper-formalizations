import DirectedFlowCutGap.AddressedShortcutMatrix

/-! Fetch each predecessor row as a single addressed word before the next
pivot. The Floyd update works on the recovered immutable row snapshot. -/
namespace DirectedFlowCutGap.AddressedShortcutRows

open BinaryArithmetic (Bits)
open ClosedShortcutMatrix (Storage)
open EncodedShortcutReachability (Input)
open RetainedGridState (PairFlags)
open Polynomial

private def restore {m : ℕ} (words : List Bits) : PairFlags m :=
  let stored := words.toArray.map List.toArray
  Vector.ofFn fun row =>
    let word := (stored[row.val]?).getD #[]
    Vector.ofFn fun col => (word[col.val]?).getD false

private theorem restore_value {m : ℕ} (table : PairFlags m) :
    restore (table.toList.map Vector.toList) = table := by
  apply Vector.ext
  intro row rowFit
  apply Vector.ext
  intro col colFit
  simp [restore]

private def rows {m : ℕ} (table : PairFlags m) : Vector Bits m := table.map Vector.toList

private theorem requests {m : ℕ} (table : PairFlags m) :
    (List.finRange m).map (fun i => (rows table)[i.val]) = table.toList.map Vector.toList := by
  have listValue : (Vector.ofFn fun i : Fin m => (rows table)[i.val]) = rows table := by
    apply Vector.ext
    intro i _
    exact Vector.getElem_ofFn ..
  simpa only [List.finRange, List.map_ofFn, Function.comp_def, Vector.toList_ofFn, rows, Vector.toList_map]
    using congrArg Vector.toList listValue

private def Snapshot := Σ n : ℕ, PairFlags n

private def pack {m : ℕ} (table : PairFlags m) : Snapshot × ℕ :=
  match AddressedVectorSetup.readMany [] (rows table) (List.finRange m) [] with
  | none => (⟨m, Vector.replicate m (Vector.replicate m false)⟩, 4)
  | some (words, work) => (⟨m, restore words⟩, work + 16*m*m + 16*m + 8)

def packBudget {R : Type*} [Semiring R] (m : R) : R :=
  AddressedVectorSetup.readManyBudget m m (m+1) m + 16*m*m + 16*m + 8

private theorem pack_spec {m : ℕ} (table : PairFlags m) :
    (pack table).1 = ⟨m, table⟩ ∧ (pack table).2 ≤ packBudget m := by
  have widths (i : Fin m) : ((rows table)[i.val]).length ≤ m := by
    simp [rows, Vector.getElem_map]
  obtain ⟨work, paid, ran⟩ := AddressedVectorSetup.readMany_spec [] (rows table) (List.finRange m) []
    (Nat.zero_le _) (BinaryNaturalOperations.size_le_self _) widths
  rw [requests] at ran
  rw [List.length_finRange] at paid
  have ready : pack table = (⟨m, table⟩, work + 16*m*m + 16*m + 8) := by
    simp only [pack, ran, restore_value]
  rw [ready]
  refine ⟨rfl, ?_⟩
  unfold packBudget
  omega

private def read {m : ℕ} (s : Snapshot) (row col : Fin m) : Bool × ℕ :=
  if size : s.1 = m then
    let table : PairFlags m := size ▸ s.2
    let word := BinaryVectorAccess.read table row
    let bit := BinaryVectorAccess.read word.1 col
    (bit.1, word.2 + bit.2 + 4)
  else (false, 4)

def readBudget {R : Type*} [Semiring R] (m : R) : R := 2 * BinaryVectorAccess.budget m + 4

private def storage : Storage := ⟨Snapshot, pack, read⟩

private theorem storage_sound : storage.Sound := by
  intro m table row col
  change (read (pack table).1 row col).1 = table[row.val][col.val]
  rw [(pack_spec table).1]
  simp [read, BinaryVectorAccess.read_value]

private theorem storage_paid : storage.Paid (fun m => packBudget m) (fun m => readBudget m) := by
  refine ⟨fun table => (pack_spec table).2, ?_⟩
  intro m table row col
  change (read (pack table).1 row col).2 ≤ readBudget m
  rw [(pack_spec table).1]
  have first := BinaryVectorAccess.read_paid table row (BinaryNaturalOperations.size_le_self _)
  have second := BinaryVectorAccess.read_paid table[row.val] col
    (BinaryNaturalOperations.size_le_self _)
  simp [read]
  unfold readBudget
  omega

def run {m : ℕ} (input : Input m) : PairFlags m × ℕ :=
  let flags := AddressedFlagVector.packRetained input.removed []
  let done := ClosedShortcutMatrix.runUsingFlags storage input (AddressedFlagVector.readRetained flags.1)
  (done.1, flags.2 + done.2 + 4)

def budget {R : Type*} [Semiring R] (m : R) : R :=
  AddressedFlagVector.packBudget m +
    ClosedShortcutMatrix.budgetWithFlags m (packBudget m) (readBudget m) (AddressedFlagVector.readBudget m) + 4

theorem run_value {m : ℕ} (input : Input m) : (run input).1 = input.materialize.adjacency :=
  ClosedShortcutMatrix.runUsingFlags_value storage storage_sound input _ fun i => by
    rw [AddressedFlagVector.readRetained_pack, AddressedFlagVector.read_value]

theorem run_paid {m : ℕ} (input : Input m) : (run input).2 ≤ budget m := by
  let flags := AddressedFlagVector.packRetained input.removed []
  have readFlag (i : Fin m) : (AddressedFlagVector.readRetained flags.1 i).2 ≤ AddressedFlagVector.readBudget m := by
    change (AddressedFlagVector.readRetained (AddressedFlagVector.packRetained input.removed []).1 i).2 ≤ _
    rw [AddressedFlagVector.readRetained_pack]
    exact AddressedFlagVector.read_paid input.removed [] i
  have closure := ClosedShortcutMatrix.runUsingFlags_paid storage storage_paid input
    (AddressedFlagVector.readRetained flags.1) readFlag
  exact Nat.add_le_add_right (Nat.add_le_add (AddressedFlagVector.pack_paid input.removed []) closure) 4

theorem run_matches {m : ℕ} (input : Input m) : (run input).1 = (ClosedShortcutMatrix.run input).1 :=
  (run_value input).trans (ClosedShortcutMatrix.run_value input).symm

private theorem packBudget_mono {m n : ℕ} (size : m ≤ n) : packBudget m ≤ packBudget n := by
  unfold packBudget AddressedVectorSetup.readManyBudget AddressedVectorSetup.packBudget AddressedVectorSetup.heapBudget
    AddressedVectorRead.budget AddressedVectorRead.keyBudget
  dsimp only
  gcongr

private theorem readBudget_mono {m n : ℕ} (size : m ≤ n) : readBudget m ≤ readBudget n := by
  unfold readBudget BinaryVectorAccess.budget
  gcongr

theorem budget_mono {m n : ℕ} (size : m ≤ n) : budget m ≤ budget n :=
  Nat.add_le_add_right
    (Nat.add_le_add (AddressedFlagVector.packBudget_mono size)
      (ClosedShortcutMatrix.budgetWithFlags_mono size (packBudget_mono size)
        (readBudget_mono size) (AddressedFlagVector.readBudget_mono size))) 4

theorem budget_eval (m : Polynomial ℕ) (x : ℕ) : (budget m).eval x = budget (m.eval x) := by
  simp only [budget, AddressedFlagVector.packBudget_eval, AddressedFlagVector.readBudget_eval,
    ClosedShortcutMatrix.budgetWithFlags_eval, packBudget, AddressedVectorSetup.readManyBudget_eval,
    readBudget, BinaryVectorAccess.budget, eval_add, eval_mul, eval_pow, eval_ofNat, eval_one]

end DirectedFlowCutGap.AddressedShortcutRows
