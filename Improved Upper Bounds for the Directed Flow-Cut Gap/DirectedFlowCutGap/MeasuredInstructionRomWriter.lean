import DirectedFlowCutGap.MeasuredInstructionWriter
import DirectedFlowCutGap.InstructionRom

/-! Serialize the typed table using the paid instruction writer and
charge the traversal that visits each table entry. -/
namespace DirectedFlowCutGap.MeasuredInstructionRomWriter

open BinaryArithmetic (Bits)
open DispatchCore (Instruction)

private def writeRows {slots : Nat} : List (Instruction slots) → Bits → Bits × Nat
  | [], rest => (rest, 1)
  | word :: later, rest =>
    let tail := writeRows later rest
    let output := MeasuredInstructionWriter.encode word tail.1
    (output.1, tail.2 + output.2 + 3)

private theorem writeRows_value {slots : Nat} (words : List (Instruction slots)) (rest : Bits) :
    (writeRows words rest).1 = words.foldr InstructionBitCodec.write rest := by
  induction words with
  | nil => rfl
  | cons word later ih =>
    simp only [writeRows, MeasuredInstructionWriter.encode_value, List.foldr_cons, ih]

private theorem writeRows_paid {slots : Nat} (words : List (Instruction slots)) (rest : Bits) :
    (writeRows words rest).2 ≤ 1 + words.length * (MeasuredInstructionWriter.encodeBudget slots + 3) := by
  induction words with
  | nil => simp [writeRows]
  | cons word later ih =>
    have charged := MeasuredInstructionWriter.encode_paid word (writeRows later rest).1
    simp only [writeRows, List.length_cons, Nat.succ_mul]
    omega

def write {slots : Nat} (table : Vector (Instruction slots) slots) (rest : Bits) : Bits × Nat :=
  let written := writeRows table.toArray.toList rest
  (written.1, written.2 + 2 * slots + 1)

def budget (slots : Nat) : Nat := 1 + slots * (MeasuredInstructionWriter.encodeBudget slots + 3) + 2 * slots + 1

theorem write_value {slots : Nat} (table : Vector (Instruction slots) slots) (rest : Bits) :
    (write table rest).1 = InstructionRom.write table rest := by
  exact writeRows_value table.toArray.toList rest

theorem write_paid {slots : Nat} (table : Vector (Instruction slots) slots) (rest : Bits) :
    (write table rest).2 ≤ budget slots := by
  have rows := writeRows_paid table.toArray.toList rest
  simp only [Array.length_toList, Vector.size_toArray] at rows
  simp only [write, budget]
  omega

def roundtrip {slots : Nat} (table : Vector (Instruction slots) slots) (rest : Bits) :
    PhysicalCoverAccess.Read (Vector (Instruction slots) slots × Bits) :=
  let encoded := write table rest
  let decoded := InstructionRom.read slots encoded.1
  (decoded.1, encoded.2 + decoded.2)

theorem roundtrip_spec {slots : Nat} (table : Vector (Instruction slots) slots) (rest : Bits) :
    (roundtrip table rest).1 = some (table, rest) ∧
      (roundtrip table rest).2 ≤ budget slots + InstructionRom.readBudget slots := by
  have read := InstructionRom.read_spec table rest
  simp only [roundtrip, write_value]
  exact ⟨read.1, Nat.add_le_add (write_paid table rest) read.2⟩

end DirectedFlowCutGap.MeasuredInstructionRomWriter
