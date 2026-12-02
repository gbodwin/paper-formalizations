import DirectedFlowCutGap.MeasuredInstructionRomWriter

/-! Write the instruction ROM by requesting one compiler slot at a time.
The writer does not first materialize a typed instruction vector. -/
namespace DirectedFlowCutGap.MeasuredIndexedInstructionRom

open BinaryArithmetic (Bits)
open DispatchCore (Instruction)

private def ordinalFee (slots : Nat) : Nat := 2 * (slots.size + 1) + 3

private def writeFrom {slots : Nat} (program : Fin slots → Instruction slots) :
    (length : Nat) → length ≤ slots → Bits → Bits × Nat
  | 0, _, suffix => (suffix, 1)
  | k + 1, within, suffix =>
    let address : Fin slots := ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) within⟩
    let encoded := MeasuredInstructionWriter.encode (program address) suffix
    let earlier := writeFrom program k (Nat.le_of_succ_le within) encoded.1
    (earlier.1, earlier.2 + encoded.2 + ordinalFee slots)

private theorem writeFrom_value {slots : Nat} (program : Fin slots → Instruction slots)
    (length : Nat) (within : length ≤ slots) (suffix : Bits) :
    (writeFrom program length within suffix).1 =
      (List.ofFn (fun address : Fin length => program (address.castLE within))).foldr InstructionBitCodec.write suffix := by
  induction length generalizing suffix with
  | zero => simp [writeFrom]
  | succ k ih =>
    rw [List.ofFn_succ_last, List.foldr_append, List.foldr_cons, List.foldr_nil]
    simp only [writeFrom, ih, MeasuredInstructionWriter.encode_value]
    rfl

private theorem writeFrom_paid {slots : Nat} (program : Fin slots → Instruction slots)
    (length : Nat) (within : length ≤ slots) (suffix : Bits) :
    (writeFrom program length within suffix).2 ≤
      1 + length * (MeasuredInstructionWriter.encodeBudget slots + ordinalFee slots) := by
  induction length generalizing suffix with
  | zero => simp [writeFrom]
  | succ k ih =>
    let address : Fin slots := ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) within⟩
    let encoded := MeasuredInstructionWriter.encode (program address) suffix
    have earlier := ih (Nat.le_of_succ_le within) encoded.1
    have word := MeasuredInstructionWriter.encode_paid (program address) suffix
    change (writeFrom program k (Nat.le_of_succ_le within) encoded.1).2 + encoded.2 + ordinalFee slots ≤ _
    rw [Nat.succ_mul]
    change encoded.2 ≤ MeasuredInstructionWriter.encodeBudget slots at word
    omega

private def writeLoop {slots : Nat} (program : Fin slots → Instruction slots) :
    (length : Nat) → length ≤ slots → Bits → Nat → Bits × Nat
  | 0, _, suffix, paid => (suffix, paid + 1)
  | k + 1, within, suffix, paid =>
    let address : Fin slots := ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) within⟩
    let encoded := MeasuredInstructionWriter.encode (program address) suffix
    writeLoop program k (Nat.le_of_succ_le within) encoded.1 (paid + encoded.2 + ordinalFee slots)

private theorem writeLoop_eq {slots : Nat} (program : Fin slots → Instruction slots)
    (length : Nat) (within : length ≤ slots) (suffix : Bits) (paid : Nat) :
    writeLoop program length within suffix paid =
      ((writeFrom program length within suffix).1, paid + (writeFrom program length within suffix).2) := by
  induction length generalizing suffix paid with
  | zero => rfl
  | succ k ih =>
    simp only [writeLoop, writeFrom, ih]
    congr 1
    ac_rfl

def write {slots : Nat} (program : Fin slots → Instruction slots) (suffix : Bits) : Bits × Nat :=
  writeLoop program slots le_rfl suffix 0

def budget (slots : Nat) : Nat :=
  1 + slots * (MeasuredInstructionWriter.encodeBudget slots + ordinalFee slots)

theorem write_value {slots : Nat} (program : Fin slots → Instruction slots) (suffix : Bits) :
    (write program suffix).1 = InstructionRom.write (Vector.ofFn program) suffix := by
  simp only [write, writeLoop_eq, writeFrom_value]
  change (List.ofFn (fun address : Fin slots => program (address.castLE le_rfl))).foldr
    InstructionBitCodec.write suffix = (Vector.ofFn program).toList.foldr InstructionBitCodec.write suffix
  simp only [Vector.toList_ofFn, Fin.castLE_refl]

theorem write_paid {slots : Nat} (program : Fin slots → Instruction slots) (suffix : Bits) :
    (write program suffix).2 ≤ budget slots := by
  simp only [write, writeLoop_eq, Nat.zero_add]
  exact writeFrom_paid program slots le_rfl suffix

theorem roundtrip_spec {slots : Nat} (program : Fin slots → Instruction slots) (suffix : Bits) :
    let encoded := write program suffix
    let decoded := InstructionRom.read slots encoded.1
    decoded.1 = some (Vector.ofFn program, suffix) ∧ decoded.2 + encoded.2 ≤ InstructionRom.readBudget slots + budget slots := by
  dsimp only
  rw [write_value]
  have decoded := InstructionRom.read_spec (Vector.ofFn program) suffix
  exact ⟨decoded.1, Nat.add_le_add decoded.2 (write_paid program suffix)⟩

end DirectedFlowCutGap.MeasuredIndexedInstructionRom
