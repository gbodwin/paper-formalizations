import DirectedFlowCutGap.CheckedCompactionLayout
import DirectedFlowCutGap.BitRecordCopies

/-! Compute the original binary copy and comparison charges from word
widths and the suffix inspected by the binary comparison. -/
namespace DirectedFlowCutGap

namespace BinaryNaturalView

open BinaryArithmetic

def exactEncodeFee (width : Nat) : Nat := 4 * width * width + 12 * width + 1

theorem encode_fee (n : Nat) : (encode n).2 = exactEncodeFee n.size := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n haveBit ih =>
    rw [encode, Nat.binaryRec_eq b n (Or.inr haveBit), ← Nat.size_eq_bits_len (n.bit b),
      Nat.bits_append_bit n b haveBit]
    change (encode n).2 + 8 * ((encode n).1.length + 1) + 8 = exactEncodeFee (b :: n.bits).length
    rw [ih, encode_bits, List.length_cons, Nat.size_eq_bits_len]
    unfold exactEncodeFee
    ring

def exactDecodeFee (width : Nat) : Nat := 4 * width * width + 8 * width + 1

theorem decode_fee (bits : Bits) : (decode bits).2 = exactDecodeFee bits.length := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    simp only [decode, ih, List.length_cons, exactDecodeFee]
    ring

def fastEncode (n : Nat) : Bits × Nat := (n.bits, exactEncodeFee n.size)

@[csimp] theorem encode_compiler_eq : encode = fastEncode := by
  funext n
  exact Prod.ext (encode_bits n) (encode_fee n)

def fastDecode (bits : Bits) : Nat × Nat := (value bits, exactDecodeFee bits.length)

@[csimp] theorem decode_compiler_eq : decode = fastDecode := by
  funext bits
  exact Prod.ext (decode_value bits) (decode_fee bits)

end BinaryNaturalView

namespace BinaryArithmetic

theorem compare_fee (xs ys : Bits) :
    let common := min xs.length ys.length
    (compare xs ys).steps = 16 * common + (isZero (xs.drop common ++ ys.drop common)).2 + 4 := by
  induction xs generalizing ys with
  | nil => simp [compare]
  | cons x xs ih =>
    cases ys with
    | nil => simp [compare]
    | cons y ys =>
      have overlap : min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 := by omega
      have previous := ih ys
      dsimp only at previous ⊢
      simp only [compare, List.length_cons, overlap, List.drop_succ_cons, previous]
      omega

end BinaryArithmetic

namespace CheckedCompactionLayout

def fastLessNatural (a b : Nat) : Bool × Nat :=
  let common := min a.size b.size
  let suffix := if a.size ≤ b.size then b.bits.drop common else a.bits.drop common
  (decide (a < b), BinaryNaturalView.exactEncodeFee a.size + BinaryNaturalView.exactEncodeFee b.size +
    (16 * common + (BinaryArithmetic.isZero suffix).2 + 4))

theorem fastLessNatural_eq (a b : Nat) : fastLessNatural a b = lessNatural a b := by
  apply Prod.ext
  · exact (lessNatural_value a b).symm
  · change BinaryNaturalView.exactEncodeFee a.size + BinaryNaturalView.exactEncodeFee b.size + _ =
      (BinaryNaturalView.encode a).2 + (BinaryNaturalView.encode b).2 +
        (BinaryArithmetic.compare (BinaryNaturalView.encode a).1 (BinaryNaturalView.encode b).1).steps
    rw [BinaryNaturalView.encode_fee, BinaryNaturalView.encode_fee, BinaryNaturalView.encode_bits,
      BinaryNaturalView.encode_bits, BinaryArithmetic.compare_fee]
    simp only [Nat.size_eq_bits_len]
    by_cases fit : a.size ≤ b.size
    · have empty : a.bits.drop a.size = [] := by rw [← Nat.size_eq_bits_len a, List.drop_length]
      simp only [fit, ite_true, min_eq_left fit, empty, List.nil_append]
    · have fit' : b.size ≤ a.size := by omega
      have empty : b.bits.drop b.size = [] := by rw [← Nat.size_eq_bits_len b, List.drop_length]
      simp only [fit, ite_false, min_eq_right fit', empty, List.append_nil]

@[csimp] theorem lessNatural_compiler_eq : lessNatural = fastLessNatural :=
  funext fun a => funext fun b => (fastLessNatural_eq a b).symm

end CheckedCompactionLayout

namespace BitRecordCopies

open BinaryNaturalView DispatchCore

def fastNatural (n : Nat) : Nat × Nat :=
  let width := n.size
  (n, exactEncodeFee width + exactDecodeFee width)

@[csimp] theorem natural_compiler_eq : natural = fastNatural := by
  funext n
  apply Prod.ext
  · exact natural_value n
  · simp only [natural, fastNatural, encode_fee, decode_fee, encode_bits, Nat.size_eq_bits_len]

def fastCell : Cell → Cell × Nat
  | .nil => (.nil, 1)
  | .flag bit => (.flag bit, 2)
  | .pair a b => (.pair a b, (fastNatural a).2 + (fastNatural b).2 + 3)

@[csimp] theorem cell_compiler_eq : cell = fastCell := by
  funext c
  cases c with
  | nil | flag => rfl
  | pair a b => simp only [cell, fastCell, natural_compiler_eq, fastNatural]

def fastRegisters (r : Registers) : Registers × Nat :=
  (r, (fastNatural r.a).2 + (fastNatural r.b).2 + (fastNatural r.c).2 + (fastNatural r.d).2 + 4)

@[csimp] theorem registers_compiler_eq : registers = fastRegisters := by
  funext r
  apply Prod.ext
  · exact registers_value r
  · simp only [registers, fastRegisters, natural_compiler_eq]

def fastLabel {slots : Nat} (i : Fin slots) : Fin slots × Nat := (i, (fastNatural i.val).2)

@[csimp] theorem label_compiler_eq : @label = @fastLabel := by
  funext slots i
  apply Prod.ext
  · exact label_value i
  · simp only [label, fastLabel, natural_compiler_eq]

def fastFrame {slots : Nat} (f : Frame slots) : Frame slots × Nat :=
  (f, (fastLabel f.continuation).2 + (fastRegisters f.saved).2 + 2)

@[csimp] theorem frame_compiler_eq : @frame = @fastFrame := by
  funext slots f
  apply Prod.ext
  · exact frame_value f
  · simp only [frame, fastFrame, label_compiler_eq, registers_compiler_eq]

end BitRecordCopies

end DirectedFlowCutGap
