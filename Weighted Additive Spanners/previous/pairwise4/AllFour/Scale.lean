import AllFour.Law
open Finset
namespace WA.Exec.Four

/-- Number of nonnegative integers strictly below the real fifth root. -/
def fifth (n : ℕ) := #((range n).filter fun k => k^5 < n)

theorem fifth_min (n k : ℕ) : fifth n ≤ k ↔ n ≤ k^5 := by
  constructor
  · intro h
    by_contra! bad
    have sub : range (k+1) ⊆ (range n).filter (fun i => i^5 < n) := by
      intro i hi
      have le : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      have p := Nat.le_self_pow (by decide : 5 ≠ 0) k
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),(Nat.pow_le_pow_left le _).trans_lt bad⟩
    have := (card_le_card sub).trans h
    simp at this
  intro h
  have sub : (range n).filter (fun i => i^5 < n) ⊆ range k := by
    intro i hi
    apply mem_range.mpr
    exact Nat.lt_of_not_ge fun hki =>
      (Nat.not_lt.mpr (h.trans (Nat.pow_le_pow_left hki _))) (mem_filter.mp hi).2
  exact (card_le_card sub).trans (card_range _).le

theorem fifth_bounds (n : ℕ) : n ≤ (fifth n)^5 ∧ (fifth n)^5 ≤ 2^5*n := by
  obtain ⟨q,lo,hi⟩ := ceilRoot (n := n) (k := 5) (by decide)
  exact ⟨(fifth_min ..).mp le_rfl,(Nat.pow_le_pow_left ((fifth_min ..).mpr lo) 5).trans hi⟩

theorem fifth_pos {n : ℕ} (h : 0 < n) : 0 < fifth n := by
  have := (fifth_bounds n).1
  exact Nat.pos_of_ne_zero fun hz => by simp [hz] at this; omega

end WA.Exec.Four
