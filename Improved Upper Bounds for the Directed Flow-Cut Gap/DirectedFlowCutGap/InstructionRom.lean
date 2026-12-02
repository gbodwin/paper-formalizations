import DirectedFlowCutGap.InstructionBitCodec

/-! Load immutable instruction records from a serialized program prefix.
The source after the last requested row remains available to the caller. -/
namespace DirectedFlowCutGap.InstructionRom

open BinaryArithmetic (Bits)
open DispatchCore
open PhysicalCoverAccess (Read)

private def writeRows {slots : Nat} (records : List (Instruction slots)) (rest : Bits) : Bits :=
  records.foldr InstructionBitCodec.write rest

private structure Loaded (slots count : Nat) where
  records : List (Instruction slots)
  rest : Bits
  size : records.length = count

private def readRows (slots : Nat) : (count : Nat) → Bits → Read (Loaded slots count)
  | 0, source => (some ⟨[], source, rfl⟩, 1)
  | count + 1, source =>
    Read.bind (InstructionBitCodec.read slots source) fun (word, rest) =>
      Read.bind (readRows slots count rest) fun later =>
        (some ⟨word :: later.records, later.rest, congrArg Nat.succ later.size⟩, 2)

private theorem readRows_exact {slots : Nat} (records : List (Instruction slots)) (rest : Bits) :
    (readRows slots records.length (writeRows records rest)).1 = some ⟨records, rest, rfl⟩ ∧
      (readRows slots records.length (writeRows records rest)).2 ≤
        1 + records.length * (InstructionBitCodec.readBudget slots + 2) := by
  induction records with
  | nil => exact ⟨rfl, by simp [writeRows, readRows]⟩
  | cons word later ih =>
    have step := InstructionBitCodec.read_spec word (writeRows later rest)
    change (readRows slots (later.length + 1) (InstructionBitCodec.write word (writeRows later rest))).1 =
      some ⟨word :: later, rest, rfl⟩ ∧
      (readRows slots (later.length + 1) (InstructionBitCodec.write word (writeRows later rest))).2 ≤
        1 + (later.length + 1) * (InstructionBitCodec.readBudget slots + 2)
    simp only [readRows, Read.bind, step.1, ih.1, true_and]
    rw [Nat.succ_mul]
    have first := step.2
    have suffix := ih.2
    omega

def write {slots : Nat} (table : Vector (Instruction slots) slots) (rest : Bits) : Bits :=
  writeRows table.toArray.toList rest

private theorem writeRows_length {slots : Nat} (records : List (Instruction slots)) (rest : Bits) :
    (writeRows records rest).length ≤ rest.length + records.length * (8 * slots.size + 16) := by
  induction records with
  | nil => simp [writeRows]
  | cons word later ih =>
    have first := InstructionBitCodec.write_length word (writeRows later rest)
    change (InstructionBitCodec.write word (writeRows later rest)).length ≤
      rest.length + (later.length + 1) * (8 * slots.size + 16)
    rw [Nat.succ_mul]
    omega

theorem write_length {slots : Nat} (table : Vector (Instruction slots) slots) (rest : Bits) :
    (write table rest).length ≤ rest.length + slots * (8 * slots.size + 16) := by
  simpa only [write, Array.length_toList, Vector.size_toArray] using writeRows_length table.toArray.toList rest

def read (slots : Nat) (source : Bits) : Read (Vector (Instruction slots) slots × Bits) :=
  let parsed := readRows slots slots source
  (parsed.1.map (fun found => (⟨found.records.toArray, by simpa using found.size⟩, found.rest)),
    parsed.2 + 2 * slots + 1)

def readBudget (slots : Nat) : Nat :=
  2 + slots * (InstructionBitCodec.readBudget slots + 2) + 2 * slots

private theorem readRows_work (slots count : Nat) (source : Bits) :
    (readRows slots count source).2 ≤ 1 + count * (InstructionBitCodec.readBudget slots + 2) := by
  induction count generalizing source with
  | zero => simp [readRows]
  | succ count ih =>
    rw [readRows, Nat.succ_mul]
    refine (Read.bind_bound (InstructionBitCodec.read_work slots source)
      (later := 1 + count * (InstructionBitCodec.readBudget slots + 2) + 2) ?_).trans ?_
    · rintro ⟨word, rest⟩ _
      exact Read.bind_bound (ih rest) (fun _ _ => (le_rfl : 2 ≤ 2))
    · omega

/-- The loader incurs at most the stated record budget on any source,
including a rejected or truncated program. -/
theorem read_work (slots : Nat) (source : Bits) : (read slots source).2 ≤ readBudget slots := by
  have paid := readRows_work slots slots source
  unfold read readBudget
  dsimp only
  omega

theorem read_spec {slots : Nat} (table : Vector (Instruction slots) slots) (rest : Bits) :
    (read slots (write table rest)).1 = some (table, rest) ∧
      (read slots (write table rest)).2 ≤ readBudget slots := by
  let rows := table.toArray.toList
  have count : rows.length = slots := by simp [rows]
  obtain ⟨reached, charged⟩ := readRows_exact rows rest
  have observation : ((readRows slots rows.length (writeRows rows rest)).1.map
      (fun found => (found.records, found.rest))) = some (rows, rest) := by rw [reached]; rfl
  rw [count] at observation charged
  change ((readRows slots slots (writeRows rows rest)).1.map (fun found =>
    (⟨found.records.toArray, by simpa using found.size⟩, found.rest))) = some (table, rest) ∧ _
  cases result : (readRows slots slots (writeRows rows rest)).1 with
  | none => simp [result] at observation
  | some found =>
    simp only [result, Option.map_some, Option.some.injEq, Prod.mk.injEq] at observation ⊢
    refine ⟨⟨?_, observation.2⟩, ?_⟩
    · apply Vector.toArray_inj.mp
      change found.records.toArray = table.toArray
      simp only [observation.1, rows, Array.toArray_toList]
    · change (readRows slots slots (writeRows rows rest)).2 + 2 * slots + 1 ≤ readBudget slots
      unfold readBudget
      omega

end DirectedFlowCutGap.InstructionRom
