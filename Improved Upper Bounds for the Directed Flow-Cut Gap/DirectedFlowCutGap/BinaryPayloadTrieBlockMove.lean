import DirectedFlowCutGap.BinaryPayloadTrie
import DirectedFlowCutGap.BinaryPayloadBlockMove

/-! Copy a block using trie-backed reads and writes. The refinement covers
every literal source, destination and count, including overlap and failure. -/
namespace DirectedFlowCutGap.BinaryPayloadTrieBlockMove

open BinaryArithmetic BinaryPayloadTrie

def run (source destination : Bits) (s : Store) : ℕ → Option Store × ℕ
  | 0 => (some s,1)
  | count+1 =>
    let fetched := read s source
    match fetched.1 with
    | none => (none,fetched.2+4)
    | some payload =>
      let updated := write s destination payload
      match updated.1 with
      | none => (none,fetched.2+updated.2+4)
      | some next =>
        let src := addCanonical source [true]
        let dst := addCanonical destination [true]
        let tail := run src.1 dst.1 next count
        (tail.1,fetched.2+updated.2+src.2+dst.2+tail.2+8)

theorem run_refines (source destination : Bits) (count : ℕ)
    {s : Store} {reference : BinaryPayloadStore.Store} (same : s.Represents reference) :
    Option.Rel Store.Represents (run source destination s count).1
      (BinaryPayloadBlockMove.run source destination reference count).1 := by
  induction count generalizing source destination s reference with
  | zero => exact .some same
  | succ count ih =>
    rw [run,BinaryPayloadBlockMove.run]
    dsimp only
    rw [← same.2 source]
    cases fetched : (read s source).1 with
    | none => exact .none
    | some word =>
      dsimp only
      have written := write_refines same destination word
      generalize (write s destination word).1 = fastResult at written ⊢
      generalize (BinaryPayloadStore.write reference destination word).1 = legacyResult at written ⊢
      cases written with
      | none => exact .none
      | some rep => exact ih _ _ rep

def stepBudget {R : Type*} [Semiring R] (B W : R) : R :=
  readBudget B W + writeBudget B W + 64*(B+2)+8

private theorem advanced_width (word : Bits) (count B : ℕ) (endWidth : (value word+(count+1)).size ≤ B) :
    let next := (addCanonical word [true]).1
    next.length ≤ B ∧ (value next+count).size ≤ B := by
  have last : value ([true] : Bits) = 1 := rfl
  have valueNext : value (addCanonical word [true]).1 = value word+1 :=
    last ▸ (canonical_values word [true]).1
  have lengthNext : (addCanonical word [true]).1.length = (value (addCanonical word [true]).1).size :=
    (canonical_values word [true]).2.2.1.trans (congrArg Nat.size (canonical_values word [true]).1).symm
  have extent : (value (addCanonical word [true]).1+count).size ≤ B := by
    rw [valueNext,show value word+1+count=value word+(count+1) by omega]
    exact endWidth
  exact ⟨lengthNext ▸ (Nat.size_le_size (Nat.le_add_right ..)).trans extent,extent⟩

theorem run_paid (source destination : Bits) (count : ℕ) {s : Store} {reference : BinaryPayloadStore.Store}
    (same : s.Represents reference) {B W : ℕ} (src : source.length ≤ B) (dst : destination.length ≤ B)
    (next : s.next.length ≤ B) (sourceEnd : (value source+count).size ≤ B)
    (destinationEnd : (value destination+count).size ≤ B)
    (fits : ∀ slot ∈ reference.slots, slot.payload.length ≤ W) :
    (run source destination s count).2 ≤ count*stepBudget B W+1 := by
  induction count generalizing source destination s reference with
  | zero => simp [run]
  | succ count ih =>
    have readPaid := read_paid_of_represents same source src fits
    have one : ([true] : Bits).length ≤ B :=
      (Nat.succ_le_of_lt (Nat.size_pos.mpr (show 0 < value source+(count+1) by omega))).trans sourceEnd
    have advanceSource := (canonical_charges src one).1
    have advanceDestination := (canonical_charges dst one).1
    obtain ⟨newSource, sourceWidth⟩ := advanced_width source count B sourceEnd
    obtain ⟨newDestination, destinationWidth⟩ := advanced_width destination count B destinationEnd
    rw [run,Nat.succ_mul]
    dsimp only
    cases loaded : (read s source).1 with
    | none =>
      dsimp only
      unfold stepBudget
      omega
    | some word =>
      dsimp only
      have readValue := (same.2 source).symm.trans loaded
      have wordWidth := BinaryPayloadStore.found_word_fits source reference.slots word readValue fits
      have writePaid := write_paid s destination word next dst wordWidth
      cases written : (write s destination word).1 with
      | none =>
        dsimp only
        unfold stepBudget
        omega
      | some out =>
        dsimp only
        have writtenLegacy := write_refines same destination word
        rw [written] at writtenLegacy
        cases readback : (BinaryPayloadStore.write reference destination word).1 with
        | none => rw [readback] at writtenLegacy; cases writtenLegacy
        | some oldOut =>
          have rep : out.Represents oldOut := by
            rw [readback] at writtenLegacy
            cases writtenLegacy with | some h => exact h
          have shape : oldOut = ⟨reference.next,⟨destination,word⟩::reference.slots⟩ := by
            rw [BinaryPayloadStore.write_value] at readback
            split at readback
            · exact (Option.some.inj readback).symm
            · cases readback
          have outNext : out.next.length ≤ B := by
            rw [rep.1,shape,← same.1]
            exact next
          have outFits : ∀ slot ∈ oldOut.slots, slot.payload.length ≤ W := by
            rw [shape]
            intro slot inSlots
            rcases List.mem_cons.mp inSlots with rfl | old
            · exact wordWidth
            · exact fits slot old
          have later := ih (addCanonical source [true]).1 (addCanonical destination [true]).1
            rep newSource newDestination outNext sourceWidth destinationWidth outFits
          unfold stepBudget at later ⊢
          omega

end DirectedFlowCutGap.BinaryPayloadTrieBlockMove
