import DirectedFlowCutGap.MeasuredProgramLabels

/-! Rebuild a fixed instruction with charged slot tests, offset
calculation, and continuation-label relocation. -/
namespace DirectedFlowCutGap.MeasuredCanonicalSlot

open scoped NNRat
open ImmutableReferenceSimulation (Instruction)
open RawNonnegativeRational (Code)
open BinaryArithmetic (value)

private def atMost (a b : Nat) : Bool × Nat :=
  BinaryRawRational.le (Code.ofNat a) (Code.ofNat b)

private theorem atMost_iff (a b : Nat) : (atMost a b).1 = true ↔ a ≤ b := by
  simp only [atMost, BinaryRawRational.le_value, Code.le_eq_true, Code.value_ofNat, Nat.cast_le]

private theorem atMost_paid {a b : Nat} (left : a.size ≤ 14) (right : b.size ≤ 14) :
    (atMost a b).2 ≤ BinaryRawRational.budget 14 :=
  BinaryRawRational.le_paid (BinaryNaturalOperations.ofNat_fit left) (BinaryNaturalOperations.ofNat_fit right)

private theorem slot_width (pc : Fin 13384) : pc.val.size ≤ 14 :=
  Nat.size_le.mpr (pc.isLt.trans (by decide))

private def offset (pc : Fin 13384) : Nat × Nat :=
  let address := BinaryNaturalView.encode pc.val
  let difference := BinaryDivision.sub address.1 (64 : Nat).bits
  let decoded := BinaryNaturalView.decode difference.1
  (decoded.1, address.2 + difference.2 + decoded.2 + 4)

private theorem offset_value (pc : Fin 13384) : (offset pc).1 = pc.val - 64 := by
  simp only [offset, BinaryNaturalView.decode_value, (BinaryDivision.sub_spec ..).1,
    BinaryNaturalView.encode_value, BinaryArithmetic.value_bits]

private def offsetBudget : Nat := 32 * 15^2 + 64 * (14 + 7 + 1) + 4

private theorem offset_paid (pc : Fin 13384) : (offset pc).2 ≤ offsetBudget := by
  let address := BinaryNaturalView.encode pc.val
  let difference := BinaryDivision.sub address.1 (64 : Nat).bits
  have readWidth : address.1.length ≤ 14 := by
    simpa only [address, BinaryNaturalView.encode_bits, ← Nat.size_eq_bits_len] using slot_width pc
  have spec := BinaryDivision.sub_spec address.1 (64 : Nat).bits
  have diffWidth : difference.1.length ≤ 14 := by
    change (BinaryDivision.sub address.1 (64 : Nat).bits).1.length ≤ 14
    rw [spec.2.1, show value address.1 = pc.val from BinaryNaturalView.encode_value pc.val,
      BinaryArithmetic.value_bits]
    exact (Nat.size_le_size (Nat.sub_le pc.val 64)).trans (slot_width pc)
  have first := (BinaryNaturalView.encode_paid pc.val).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right (slot_width pc) 1) 2))
  have last := (BinaryNaturalView.decode_paid difference.1).trans
    (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right diffWidth 1) 2))
  have middle := spec.2.2
  have fixed : (64 : Nat).bits.length = 7 := by decide
  rw [fixed] at middle
  change address.2 + difference.2 + (BinaryNaturalView.decode difference.1).2 + 4 ≤ offsetBudget
  change address.2 ≤ 16 * (14 + 1)^2 at first
  change (BinaryNaturalView.decode difference.1).2 ≤ 16 * (14 + 1)^2 at last
  change difference.2 ≤ _ at middle
  unfold offsetBudget
  omega

private def handoff (pc : Fin 13384) : Bool × Nat :=
  let upper := atMost pc.val 56
  let lower := atMost 56 pc.val
  (upper.1 && lower.1, upper.2 + lower.2 + 4)

private theorem handoff_iff (pc : Fin 13384) : (handoff pc).1 = true ↔ pc.val = 56 := by
  unfold handoff
  dsimp only
  rw [Bool.and_eq_true, atMost_iff, atMost_iff]
  exact le_antisymm_iff.symm

def compile (pc : Fin 13384) : Instruction 13384 × Nat :=
  let setup := handoff pc
  if setup.1 then
    let label := MeasuredProgramLabels.solveAddress (13318 : Fin 13320)
    (.move .r2 .r3 label.1, setup.2 + label.2 + 4)
  else
    let test := atMost pc.val 63
    if inside : test.1 = true then
      let address : Fin 64 := ⟨pc.val, Nat.lt_succ_iff.mpr ((atMost_iff pc.val 63).mp inside)⟩
      let reached := MeasuredProgramLabels.parser address
      (reached.1, setup.2 + test.2 + reached.2 + 4)
    else
      let relative := offset pc
      let address : Fin 13320 := ⟨relative.1, by
        change (offset pc).1 < 13320
        rw [offset_value]
        have valid := pc.isLt
        omega⟩
      let reached := MeasuredProgramLabels.solver address
      (reached.1, setup.2 + test.2 + relative.2 + reached.2 + 4)

theorem compile_value (pc : Fin 13384) : (compile pc).1 = PhysicalSourceDispatch.program pc := by
  by_cases boundary : pc.val = 56
  · have yes : (handoff pc).1 = true := (handoff_iff pc).mpr boundary
    simp only [compile, PhysicalSourceDispatch.program, ite_eq_left yes, ite_eq_left boundary,
      MeasuredProgramLabels.solveAddress_value]
  · have noHandoff : ¬ (handoff pc).1 = true := fun yes => boundary ((handoff_iff pc).mp yes)
    by_cases parsed : pc.val < 64
    · have success : (atMost pc.val 63).1 = true := (atMost_iff pc.val 63).mpr (Nat.lt_succ_iff.mp parsed)
      simp only [compile, PhysicalSourceDispatch.program, ite_eq_right noHandoff, dite_eq_left success,
        ite_eq_right boundary, dite_eq_left parsed, (MeasuredProgramLabels.parser_spec _).1]
    · have rejected : ¬ (atMost pc.val 63).1 = true :=
        fun yes => parsed (Nat.lt_succ_iff.mpr ((atMost_iff pc.val 63).mp yes))
      have relative : (offset pc).1 < 13320 := by
        rw [offset_value]
        have valid := pc.isLt
        omega
      have reference : pc.val - 64 < 13320 := by have valid := pc.isLt; omega
      have same : (⟨(offset pc).1, relative⟩ : Fin 13320) = ⟨pc.val - 64, reference⟩ :=
        Fin.ext (offset_value pc)
      simp only [compile, PhysicalSourceDispatch.program, ite_eq_right noHandoff, dite_eq_right rejected,
        ite_eq_right boundary, dite_eq_right parsed, same, (MeasuredProgramLabels.solver_spec _).1]

def budget : Nat :=
  3 * BinaryRawRational.budget 14 + offsetBudget + 4 * (BinaryRawRational.budget 14 + 4) + 20

theorem compile_paid (pc : Fin 13384) : (compile pc).2 ≤ budget := by
  have lhs := atMost_paid (a := pc.val) (b := 56) (slot_width pc) (by decide)
  have rhs := atMost_paid (a := 56) (b := pc.val) (by decide) (slot_width pc)
  have cut := atMost_paid (a := pc.val) (b := 63) (slot_width pc) (by decide)
  have shifted := offset_paid pc
  unfold compile
  dsimp only [handoff]
  split
  · have paid := MeasuredProgramLabels.solveAddress_paid (13318 : Fin 13320)
    unfold budget
    omega
  · split
    · have paid := (MeasuredProgramLabels.parser_spec ⟨pc.val, Nat.lt_succ_iff.mpr ((atMost_iff pc.val 63).mp ‹_›)⟩).2
      unfold budget
      omega
    · have valid : (offset pc).1 < 13320 := by
        rw [offset_value]
        have bound := pc.isLt
        omega
      have paid := (MeasuredProgramLabels.solver_spec ⟨(offset pc).1, valid⟩).2
      unfold budget
      omega

end DirectedFlowCutGap.MeasuredCanonicalSlot
