import DirectedFlowCutGap.PaidCanonicalSlotsRom

/-! A fixed serialized ROM can be assembled from small kernel-checked
packed segments without executing its raw compiler at runtime. -/
namespace DirectedFlowCutGap.LiteralRomSegments

open BinaryArithmetic (Bits)
open DispatchCore (Instruction)

private def emitAt (index : Nat) (tail : Bits) : Bits :=
  if h : index < 13384 then
    InstructionBitCodec.write (PhysicalCanonicalChecked.program ⟨index, h⟩) tail
  else tail

def referenceRange (start count : Nat) (tail : Bits) : Bits :=
  (List.range' start count).foldr emitAt tail

theorem referenceRange_append (start first rest : Nat) (tail : Bits) :
    referenceRange start (first + rest) tail =
      referenceRange start first (referenceRange (start + first) rest tail) := by
  unfold referenceRange
  rw [← List.range'_append_1, List.foldr_append]

inductive Digit where
  | d00
  | d01
  | d02
  | d03
  | d04
  | d05
  | d06
  | d07
  | d08
  | d09
  | d10
  | d11
  | d12
  | d13
  | d14
  | d15
  | d16
  | d17
  | d18
  | d19
  | d20
  | d21
  | d22
  | d23
  | d24
  | d25
  | d26
  | d27
  | d28
  | d29
  | d30
  | d31
  | d32
  | d33
  | d34
  | d35
  | d36
  | d37
  | d38
  | d39
  | d40
  | d41
  | d42
  | d43
  | d44
  | d45
  | d46
  | d47
  | d48
  | d49
  | d50
  | d51
  | d52
  | d53
  | d54
  | d55
  | d56
  | d57
  | d58
  | d59
  | d60
  | d61
  | d62
  | d63

def digitBits : Digit → Bits
  | .d00 => [false, false, false, false, false, false]
  | .d01 => [false, false, false, false, false, true]
  | .d02 => [false, false, false, false, true, false]
  | .d03 => [false, false, false, false, true, true]
  | .d04 => [false, false, false, true, false, false]
  | .d05 => [false, false, false, true, false, true]
  | .d06 => [false, false, false, true, true, false]
  | .d07 => [false, false, false, true, true, true]
  | .d08 => [false, false, true, false, false, false]
  | .d09 => [false, false, true, false, false, true]
  | .d10 => [false, false, true, false, true, false]
  | .d11 => [false, false, true, false, true, true]
  | .d12 => [false, false, true, true, false, false]
  | .d13 => [false, false, true, true, false, true]
  | .d14 => [false, false, true, true, true, false]
  | .d15 => [false, false, true, true, true, true]
  | .d16 => [false, true, false, false, false, false]
  | .d17 => [false, true, false, false, false, true]
  | .d18 => [false, true, false, false, true, false]
  | .d19 => [false, true, false, false, true, true]
  | .d20 => [false, true, false, true, false, false]
  | .d21 => [false, true, false, true, false, true]
  | .d22 => [false, true, false, true, true, false]
  | .d23 => [false, true, false, true, true, true]
  | .d24 => [false, true, true, false, false, false]
  | .d25 => [false, true, true, false, false, true]
  | .d26 => [false, true, true, false, true, false]
  | .d27 => [false, true, true, false, true, true]
  | .d28 => [false, true, true, true, false, false]
  | .d29 => [false, true, true, true, false, true]
  | .d30 => [false, true, true, true, true, false]
  | .d31 => [false, true, true, true, true, true]
  | .d32 => [true, false, false, false, false, false]
  | .d33 => [true, false, false, false, false, true]
  | .d34 => [true, false, false, false, true, false]
  | .d35 => [true, false, false, false, true, true]
  | .d36 => [true, false, false, true, false, false]
  | .d37 => [true, false, false, true, false, true]
  | .d38 => [true, false, false, true, true, false]
  | .d39 => [true, false, false, true, true, true]
  | .d40 => [true, false, true, false, false, false]
  | .d41 => [true, false, true, false, false, true]
  | .d42 => [true, false, true, false, true, false]
  | .d43 => [true, false, true, false, true, true]
  | .d44 => [true, false, true, true, false, false]
  | .d45 => [true, false, true, true, false, true]
  | .d46 => [true, false, true, true, true, false]
  | .d47 => [true, false, true, true, true, true]
  | .d48 => [true, true, false, false, false, false]
  | .d49 => [true, true, false, false, false, true]
  | .d50 => [true, true, false, false, true, false]
  | .d51 => [true, true, false, false, true, true]
  | .d52 => [true, true, false, true, false, false]
  | .d53 => [true, true, false, true, false, true]
  | .d54 => [true, true, false, true, true, false]
  | .d55 => [true, true, false, true, true, true]
  | .d56 => [true, true, true, false, false, false]
  | .d57 => [true, true, true, false, false, true]
  | .d58 => [true, true, true, false, true, false]
  | .d59 => [true, true, true, false, true, true]
  | .d60 => [true, true, true, true, false, false]
  | .d61 => [true, true, true, true, false, true]
  | .d62 => [true, true, true, true, true, false]
  | .d63 => [true, true, true, true, true, true]

def unpack (data : List Digit) (tail : Bits) : Bits :=
  data.foldr (fun digit rest => digitBits digit ++ rest) tail

structure Segment (start count : Nat) where
  digits : List Digit
  crumb : Bits
  digitCount : Nat
  crumbCount : Nat
  digits_size : digits.length = digitCount
  crumb_size : crumb.length = crumbCount
  verified : ∀ suffix : Bits, referenceRange start count suffix = unpack digits (crumb ++ suffix)

inductive Segments : Nat → Nat → Type where
  | nil {start : Nat} : Segments start 0
  | cons {start first rest : Nat} :
      Segment start first → Segments (start + first) rest → Segments start (first + rest)

private def copy : Bits → Bits → Bits × Nat
  | [], suffix => (suffix, 1)
  | bit :: rest, suffix =>
    let copied := copy rest suffix
    (bit :: copied.1, copied.2 + 2)

private theorem copy_spec (source suffix : Bits) :
    copy source suffix = (source ++ suffix, 2 * source.length + 1) := by
  induction source with
  | nil => rfl
  | cons bit tail ih =>
      simp only [copy, ih, List.cons_append, List.length_cons, Prod.mk.injEq, true_and]
      omega

private def writeDigits : List Digit → Bits → Bits × Nat
  | [], suffix => (suffix, 1)
  | digit :: rest, suffix =>
    let written := writeDigits rest suffix
    (digitBits digit ++ written.1, written.2 + 24)

private theorem writeDigits_spec (data : List Digit) (suffix : Bits) :
    writeDigits data suffix = (unpack data suffix, 24 * data.length + 1) := by
  induction data with
  | nil => rfl
  | cons d rest ih =>
      simp only [writeDigits, ih, unpack, List.foldr_cons, List.length_cons, Prod.mk.injEq, true_and]
      omega

def bitCount {start count : Nat} : Segments start count → Nat
  | .nil => 0
  | .cons first rest => 6 * first.digitCount + first.crumbCount + bitCount rest

def budget {start count : Nat} : Segments start count → Nat
  | .nil => 1
  | .cons first rest => 24 * first.digitCount + 2 * first.crumbCount + budget rest + 6

def emit {start count : Nat} : Segments start count → Bits → Bits × Nat
  | .nil, suffix => (suffix, 1)
  | .cons first rest, suffix =>
    let later := emit rest suffix
    let remainder := copy first.crumb later.1
    let written := writeDigits first.digits remainder.1
    (written.1, written.2 + remainder.2 + later.2 + 4)

theorem emit_spec {start count : Nat} (rows : Segments start count) (suffix : Bits) :
    emit rows suffix = (referenceRange start count suffix, budget rows) := by
  induction rows with
  | nil => rfl
  | cons first rest ih =>
      simp only [emit, ih, copy_spec, writeDigits_spec, referenceRange_append, first.verified,
        first.digits_size, first.crumb_size, budget, Prod.mk.injEq, true_and]
      omega

private theorem finRange_values (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i before after
    simp

theorem reference_canonical (suffix : Bits) :
    referenceRange 0 13384 suffix =
      InstructionRom.write PhysicalCanonicalChecked.checkedInstructions suffix := by
  have same : PhysicalCanonicalChecked.checkedInstructions =
      Vector.ofFn PhysicalCanonicalChecked.program := by
    apply Vector.ext
    intro i within
    rw [Vector.getElem_ofFn]
    exact congrFun PhysicalCanonicalChecked.checkedInstructions_value ⟨i, within⟩
  rw [same]
  change (List.range' 0 13384).foldr (fun index tail =>
    if h : index < 13384 then
      InstructionBitCodec.write (PhysicalCanonicalChecked.program ⟨index, h⟩) tail
    else tail) suffix = (Vector.ofFn PhysicalCanonicalChecked.program).toArray.toList.foldr
      InstructionBitCodec.write suffix
  rw [← List.range_eq_range', ← finRange_values, List.foldr_map, Vector.toList_toArray,
    Vector.toList_ofFn, List.ofFn_eq_map, List.foldr_map]
  apply congrArg (fun emit => (List.finRange 13384).foldr emit suffix)
  funext pc tail
  simp only [pc.isLt, dite_eq_left, Fin.eta]

end DirectedFlowCutGap.LiteralRomSegments
