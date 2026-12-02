import DirectedFlowCutGap.LabelledSurplusDraw
import DirectedFlowCutGap.BitIndexedRecords
import DirectedFlowCutGap.BinaryDivision

/-! A local quota lookup computes the remainder in binary and visits the
reached list cells with the existing bit-indexed reader. -/
namespace DirectedFlowCutGap.MeteredSurplusSlots

open BinaryArithmetic (value)
open RationalExactEdgeOracle (Edge)

private def lookup {A : Type} (items : List A) (slot : Nat) : Option A × Nat :=
  let index := BinaryNaturalView.encode slot
  let length := BinaryNaturalView.encode items.length
  let reduced := BinaryDivision.divide index.1 length.1
  let found := BitIndexedRecords.read items reduced.remainder
  (found.1,index.2+length.2+reduced.steps+found.2+8)

def lookupBudget (count width : Nat) : Nat :=
  32*(width+1)^2 + 256*(2*width+2)^2 + BitIndexedRecords.scanBound count width + 8

private theorem lookup_spec {A : Type} (items : List A) (slot count : Nat)
    (fit : items.length ≤ count) (within : slot ≤ count) :
    (lookup items slot).1 = items[slot % items.length]? ∧
      (lookup items slot).2 ≤ lookupBudget count count.size := by
  let index := BinaryNaturalView.encode slot
  let length := BinaryNaturalView.encode items.length
  let reduced := BinaryDivision.divide index.1 length.1
  have remValue : value reduced.remainder = slot % items.length := by
    unfold reduced
    rw [(BinaryDivision.divide_spec _ _).2.1, BinaryNaturalView.encode_value, BinaryNaturalView.encode_value]
  have indexSize := Nat.size_le_size within
  have lengthSize := Nat.size_le_size fit
  have fitIndex : index.1.length ≤ count.size := by
    simpa only [index, BinaryNaturalView.encode_bits, Nat.size_eq_bits_len] using indexSize
  have fitLength : length.1.length ≤ count.size := by
    simpa only [length, BinaryNaturalView.encode_bits, Nat.size_eq_bits_len] using lengthSize
  have fitRem : reduced.remainder.length ≤ count.size := by
    unfold reduced
    rw [(BinaryDivision.divide_spec _ _).2.2.2, BinaryNaturalView.encode_value, BinaryNaturalView.encode_value]
    exact (Nat.size_le_size (Nat.mod_le slot items.length)).trans indexSize
  have paidIndex : index.2 ≤ 16*(count.size+1)^2 := (BinaryNaturalView.encode_paid _).trans (by gcongr)
  have paidLength : length.2 ≤ 16*(count.size+1)^2 := (BinaryNaturalView.encode_paid _).trans (by gcongr)
  have paidDivision : reduced.steps ≤ 256*(2*count.size+2)^2 := by
    apply (BinaryDivision.divide_charge index.1 length.1).trans
    gcongr
    omega
  have paidRead : (BitIndexedRecords.read items reduced.remainder).2 ≤
      BitIndexedRecords.scanBound count count.size := by
    apply (BitIndexedRecords.read_work _ _ fitRem).trans
    unfold BitIndexedRecords.scanBound
    gcongr
  constructor
  · change (BitIndexedRecords.read items reduced.remainder).1 = _
    rw [BitIndexedRecords.read_value, remValue]
  · change index.2 + length.2 + reduced.steps + (BitIndexedRecords.read items reduced.remainder).2 + 8 ≤ _
    unfold lookupBudget
    omega

def slot {n : Nat} (family : List (Finset (Edge n))) (i : Fin (2*n)) : Finset (Edge n) × Nat :=
  let observed := lookup family i.val
  (observed.1.getD ∅, observed.2+4)

theorem slot_spec {n : Nat} (family : List (Finset (Edge n))) (i : Fin (2*n))
    (short : family.length ≤ 2*n) :
    (slot family i).1 = UniformShortBlocks.atPadded family i ∧
      (slot family i).2 ≤ lookupBudget (2*n) (2*n).size+4 := by
  obtain ⟨found,paid⟩ := lookup_spec family i.val (2*n) short i.isLt.le
  exact ⟨by simp only [slot, found, UniformShortBlocks.atPadded], Nat.add_le_add_right paid 4⟩

end DirectedFlowCutGap.MeteredSurplusSlots
