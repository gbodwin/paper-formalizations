import Spanning.LevelMass
import Spanning.LevelClock

namespace Spanning.Levels
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Leave the boundary cell undecided. On a w-bit grid at most one
point per mark is lost. -/
def markBit (p x : ℕ) : Option Bool :=
  if x < p then some true else if p < x then some false else none

theorem miss_bit (p x : ℕ) : markBit p x = none ↔ x = p := by
  unfold markBit
  split
  · simp; omega
  · split <;> simp <;> omega

theorem mark_false (p M : ℕ) :
    ((range M).filter fun x => markBit p x = some false).card ≤ M-(p+1) := by
  let U := (range M).filter fun x => markBit p x = some false
  have a : U ⊆ range M \ range (p+1) := by
    intro x hx
    obtain ⟨m,h⟩ := mem_filter.mp hx
    have e : p < x := by
      unfold markBit at h
      split at h
      · contradiction
      · split at h <;> first | assumption | contradiction
    exact mem_sdiff.mpr ⟨m,fun z => by have := mem_range.mp z; omega⟩
  apply le_trans (card_le_card a)
  by_cases b : p+1 ≤ M
  · rw [card_sdiff_of_subset (range_mono b),card_range,card_range]
  · rw [sdiff_eq_empty_iff_subset.mpr (range_mono (by omega)),card_empty]
    exact Nat.zero_le _

theorem mark_dom [FloorSemiring K] (b : Bias K) (M : ℕ) :
    Dominated (range M) (markBit ⌊(M:K)*b.p⌋₊) b.flip := by
  let p := ⌊(M:K)*b.p⌋₊
  have hi : (M:K)*b.p ≤ M := mul_le_of_le_one_right (Nat.cast_nonneg _) b.small
  have lo : (p:K) ≤ (M:K)*b.p := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) b.pos.le)
  intro y
  cases y with
  | true =>
    have sub : ((range M).filter fun x => markBit p x = some true) ⊆ range p := by
      intro x hx
      obtain ⟨_,h⟩ := mem_filter.mp hx
      apply mem_range.mpr
      unfold markBit at h
      split at h
      · assumption
      · split at h <;> contradiction
    rw [card_range]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans (by rw [card_range]; exact lo)
  | false =>
    rw [card_range]
    apply le_trans (Nat.cast_le.mpr (mark_false p M))
    change _ ≤ (M:K)*(1-b.p)
    by_cases le : p+1 ≤ M
    · rw [Nat.cast_sub le,Nat.cast_add,Nat.cast_one]
      have t : (M:K)*b.p < p+1 := Nat.lt_floor_add_one _
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
      linarith

end Spanning.Levels
