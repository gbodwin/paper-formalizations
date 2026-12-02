import DirectedFlowCutGap.InstructionBitCodec
import DirectedFlowCutGap.BinaryNaturalView

/-! Write the checked instruction format with an explicit bit ledger.
The existing codec determines the output, including the full suffix. -/
namespace DirectedFlowCutGap.MeasuredInstructionWriter

open BinaryArithmetic (Bits)
open DispatchCore

private abbrev Output := Bits × Nat

private def prependBits (bits : Bits) (out : Output) : Output :=
  (bits ++ out.1, out.2 + 2 * bits.length + 1)

private def registerBits : Register → Bits
  | .r0 => [false, false]
  | .r1 => [false, true]
  | .r2 => [true, false]
  | .r3 => [true, true]

private def putRegister (r : Register) (out : Output) : Output := prependBits (registerBits r) out

private def putRecipe (recipe : Recipe) (out : Output) : Output :=
  match recipe with
  | .nil => prependBits [false, false] out
  | .flag bit => prependBits [false, true, bit] out
  | .pair a b => prependBits [true, false] (putRegister a (putRegister b out))

private def putWord : Bits → Bits → Output
  | [], rest => (false :: rest, 1)
  | bit :: tail, rest =>
    let write := putWord tail rest
    (true :: bit :: write.1, write.2 + 4)

private theorem putWord_spec (bits rest : Bits) :
    putWord bits rest = (SelfDelimitedWordProgram.encode bits ++ rest, 4 * bits.length + 1) := by
  induction bits with
  | nil => rfl
  | cons bit tail ih =>
    simp only [putWord, ih, SelfDelimitedWordProgram.encode, List.cons_append, List.length_cons]
    congr 1

private def putLabel {slots : Nat} (address : Fin slots) (out : Output) : Output :=
  let encoded := BinaryNaturalView.encode address.val
  let written := putWord encoded.1 out.1
  (written.1, out.2 + encoded.2 + written.2 + 1)

private theorem putLabel_value {slots : Nat} (address : Fin slots) (out : Output) :
    (putLabel address out).1 = SelfDelimitedWordProgram.encode address.val.bits ++ out.1 := by
  simp only [putLabel, putWord_spec, BinaryNaturalView.encode_bits]

private theorem putRegister_paid (r : Register) (out : Output) :
    (putRegister r out).2 = out.2 + 5 := by
  cases r <;> rfl

private theorem putRecipe_paid (recipe : Recipe) (out : Output) : (putRecipe recipe out).2 ≤ out.2 + 15 := by
  cases recipe <;> simp only [putRecipe, prependBits, List.length_cons, List.length_nil, putRegister_paid] <;> omega

def labelBudget (width : Nat) : Nat := 16 * (width + 1)^2 + 4 * width + 2

private theorem putLabel_paid {slots : Nat} (address : Fin slots) (out : Output) :
    (putLabel address out).2 ≤ out.2 + labelBudget slots.size := by
  have size := Nat.size_le_size address.isLt.le
  have encoded := BinaryNaturalView.encode_paid address.val
  have degree : (address.val.size + 1)^2 ≤ (slots.size + 1)^2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right size 1) _
  simp only [putLabel, putWord_spec, BinaryNaturalView.encode_bits, Nat.size_eq_bits_len, labelBudget]
  omega

def encode {slots : Nat} (word : Instruction slots) (rest : Bits) : Bits × Nat :=
  let tail := (rest, 0)
  match word with
  | .halt => prependBits [false, false, false, false] tail
  | .ret value => prependBits [true, false, false, false] (putRegister value tail)
  | .request dst next => prependBits [false, true, false, false] (putRegister dst (putLabel next tail))
  | .emit value next => prependBits [true, true, false, false] (putRegister value (putLabel next tail))
  | .move dst value next => prependBits [false, false, true, false] (putRegister dst (putRegister value (putLabel next tail)))
  | .make dst recipe next => prependBits [true, false, true, false] (putRegister dst (putRecipe recipe (putLabel next tail)))
  | .field dst value right next =>
    prependBits [false, true, true, false] (putRegister dst (putRegister value (prependBits [right] (putLabel next tail))))
  | .call entry continuation dst =>
    prependBits [true, true, true, false] (putLabel entry (putLabel continuation (putRegister dst tail)))
  | .branch value empty no yes pair =>
    prependBits [false, false, false, true] (putRegister value (putLabel empty (putLabel no (putLabel yes (putLabel pair tail)))))

theorem encode_value {slots : Nat} (word : Instruction slots) (rest : Bits) :
    (encode word rest).1 = InstructionBitCodec.write word rest := by
  cases word with
  | halt => rfl
  | ret value => cases value <;> rfl
  | request dst next => cases dst <;> simp only [encode, prependBits, putRegister, registerBits, putLabel_value] <;> rfl
  | emit value next => cases value <;> simp only [encode, prependBits, putRegister, registerBits, putLabel_value] <;> rfl
  | move dst value next | field dst value _ next =>
    cases dst <;> cases value <;> simp only [encode, prependBits, putRegister, registerBits, putLabel_value] <;> rfl
  | make dst recipe next =>
    cases recipe with
    | nil | flag _ =>
      cases dst <;> simp only [encode, prependBits, putRegister, putRecipe, registerBits, putLabel_value] <;> rfl
    | pair left right =>
      cases dst <;> cases left <;> cases right <;>
        simp only [encode, prependBits, putRegister, putRecipe, registerBits, putLabel_value] <;> rfl
  | call entry continuation dst =>
    cases dst <;> simp only [encode, prependBits, putRegister, registerBits, putLabel_value] <;> rfl
  | branch value empty no yes pair =>
    cases value <;> simp only [encode, prependBits, putRegister, registerBits, putLabel_value] <;> rfl

def encodeBudget (slots : Nat) : Nat := 4 * labelBudget slots.size + 32

theorem encode_paid {slots : Nat} (word : Instruction slots) (rest : Bits) :
    (encode word rest).2 ≤ encodeBudget slots := by
  let out : Output := (rest, 0)
  cases word with
  | halt | ret _ =>
    simp only [encode, prependBits, encodeBudget, putRegister_paid, List.length_cons, List.length_nil]
    omega
  | request dst next | emit dst next | move dst _ next | field dst _ _ next =>
    have fee := putLabel_paid next out
    simp only [encode, prependBits, encodeBudget, putRegister_paid, List.length_cons, List.length_nil]
    dsimp only [out] at fee
    omega
  | make dst recipe next =>
    have address := putLabel_paid next out
    have fields := putRecipe_paid recipe (putLabel next out)
    simp only [encode, prependBits, encodeBudget, putRegister_paid, List.length_cons, List.length_nil]
    dsimp only [out] at address fields
    omega
  | call entry continuation dst =>
    have continuationPaid := putLabel_paid continuation (putRegister dst out)
    have entryPaid := putLabel_paid entry (putLabel continuation (putRegister dst out))
    simp only [encode, prependBits, encodeBudget, List.length_cons, List.length_nil]
    rw [putRegister_paid] at continuationPaid
    dsimp only [out] at continuationPaid entryPaid
    omega
  | branch value empty no yes pair =>
    have pairPaid := putLabel_paid pair out
    have yesPaid := putLabel_paid yes (putLabel pair out)
    have noPaid := putLabel_paid no (putLabel yes (putLabel pair out))
    have emptyPaid := putLabel_paid empty (putLabel no (putLabel yes (putLabel pair out)))
    simp only [encode, prependBits, encodeBudget, putRegister_paid, List.length_cons, List.length_nil]
    dsimp only [out] at pairPaid yesPaid noPaid emptyPaid
    omega

theorem read_encode {slots : Nat} (word : Instruction slots) (rest : Bits) :
    (InstructionBitCodec.read slots (encode word rest).1).1 = some (word, rest) := by
  rw [encode_value]
  exact (InstructionBitCodec.read_spec word rest).1

end DirectedFlowCutGap.MeasuredInstructionWriter
